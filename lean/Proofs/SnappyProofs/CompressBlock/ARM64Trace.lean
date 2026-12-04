import SnappyProofs.CompressBlock.ARM64ABI

namespace Snappy.CompressBlock.ARM64
open Arm64

inductive Access where
  | fetch (address : Addr)
  | read (address : Addr) (bytes : Nat)
  | write (address : Addr) (bytes : Nat)
  | retire (nextPC : Addr)
  deriving DecidableEq, Repr

private def pairLoadWidth (width : Width) (signed : Bool) : Nat :=
  if signed then 4 else match width with | .W32 => 4 | .W64 => 8

private def pairStoreWidth (width : Width) : Nat :=
  match width with | .W32 => 4 | .W64 => 8

/-- Each listed data access comes from the decoded operation's actual
effective address and width on the pre-retirement state. -/
def dataAccess (s : State) : Instr → List Access
  | .ldr _ size _ _ mode => [.read (evalAddrMode s mode).1 size.bytes]
  | .ldp w signed _ _ mode =>
    let base := (evalAddrMode s mode).1
    let bytes := pairLoadWidth w signed
    [.read base bytes, .read (base + BitVec.ofNat 64 bytes) bytes]
  | .str size _ mode => [.write (evalAddrMode s mode).1 size.bytes]
  | .stp w _ _ mode =>
    let base := (evalAddrMode s mode).1
    let bytes := pairStoreWidth w
    [.write base bytes, .write (base + BitVec.ofNat 64 bytes) bytes]
  | _ => []

def observation (before after : State) (op : Instr) : List Access :=
  .fetch before.pc :: dataAccess before op ++ [.retire after.pc]

/-- A successful retirement of one fetched instruction within the exact
linked function. -/
structure Retirement (base : Addr) (op : Instr) (before after : State) : Type where
  index : Fin Image.arm64Words.length
  pc : before.pc = base + BitVec.ofNat 64 (4 * index.val)
  opcode : decode Image.arm64Words[index] = some op
  image : HasImage base before.mem
  running : before.status = .Running
  afterRunning : after.status = .Running
  evaluated : (program base).evalInst op before = after

theorem Retirement.machine {base : Addr} {op : Instr} {before after : State}
    (retired : Retirement base op before after) : Step (program base) before after :=
  retired.evaluated ▸ stepAt retired.image retired.running retired.pc retired.opcode

theorem Retirement.abi {base : Addr} {op : Instr} {before after : State}
    (retired : Retirement base op before after) : PreservesAbi before after :=
  retired.evaluated ▸ site_preserves_abi retired.opcode

/-- The invocation ends at its own return retirement. Intermediate
instructions are all fetched from the function and did not return. -/
inductive Invocation (base : Addr) : State → State → Nat → List Access → Prop where
  | returned {s t : State} (last : Retirement base (.ret .lr) s t) :
      Invocation base s t 1 (observation s t (.ret .lr))
  | executed {s middle t : State} {op : Instr} {count : Nat} {trace : List Access}
      (first : Retirement base op s middle) (returns : ∀ r, op ≠ .ret r)
      (rest : Invocation base middle t count trace) :
      Invocation base s t (count + 1) (observation s middle op ++ trace)

theorem Invocation.machine {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (invocation : Invocation base s t count trace) : Steps (program base) s t := by
  induction invocation with
  | returned last => exact .step last.machine (.refl _)
  | executed first _ _ rest => exact .step first.machine rest

theorem Invocation.abi {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (invocation : Invocation base s t count trace) : PreservesAbi s t := by
  induction invocation with
  | returned last => exact last.abi
  | executed first _ _ rest => exact first.abi.trans rest

theorem Invocation.returnsToLink {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (invocation : Invocation base s t count trace) : t.pc = s.readReg64 .lr := by
  induction invocation with
  | returned last =>
    rw [← last.evaluated]
    rfl
  | executed first _ _ rest =>
    exact rest.trans first.abi.link

/-- A callable release target lies outside the linked compressor image. -/
def ReturnOutside (base : Addr) (s : State) : Prop :=
  ∀ i : Fin Image.arm64Words.length, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

theorem Invocation.entry {base : Addr} {s t : State} {count : Nat} {trace : List Access}
    (invocation : Invocation base s t count trace) :
    s.status = .Running ∧
      ∃ i : Fin Image.arm64Words.length, s.pc = base + BitVec.ofNat 64 (4 * i.val) := by
  cases invocation with
  | returned last => exact ⟨last.running, last.index, last.pc⟩
  | executed first _ _ => exact ⟨first.running, first.index, first.pc⟩

theorem FetchedStep.prepend {base : Addr} {s m t : State} {count : Nat} {trace : List Access}
    (first : FetchedStep base s m) (outside : ReturnOutside base s)
    (tail : Invocation base m t count trace) :
    ∃ trace', Invocation base s t (count + 1) trace' := by
  obtain ⟨live, index, pc⟩ := tail.entry
  cases first with
  | @exec site op image running beforePC opcode evaluated =>
    have noReturn : ∀ r, op ≠ .ret r := by
      intro r returned
      subst op
      have lr := site_return_register opcode
      subst r
      have linked : m.pc = s.readReg64 .lr := by rw [← evaluated]; rfl
      exact outside index (linked.symm.trans pc)
    let retired : Retirement base op s m := ⟨site, beforePC, opcode, image, running, live, evaluated⟩
    exact ⟨_, .executed retired noReturn tail⟩

/-- A checked fetched prefix before a traced return contributes every
retirement and its data addresses to that same invocation. -/
theorem FetchedSteps.prepend {base : Addr} {s m t : State} {count : Nat} {trace : List Access}
    (path : FetchedSteps base s m) (outside : ReturnOutside base s)
    (tail : Invocation base m t count trace) :
    ∃ n log, Invocation base s t n log := by
  induction path with
  | refl => exact ⟨count, trace, tail⟩
  | @step before middle final first path rest =>
    have outside' : ReturnOutside base middle := by
      intro i
      have h : middle.readReg64 .lr = before.readReg64 .lr := first.abi.link
      rw [h]
      exact outside i
    obtain ⟨n, log, invoked⟩ := rest outside' tail
    obtain ⟨extended, all⟩ := first.prepend outside invoked
    exact ⟨n + 1, extended, all⟩

theorem linked_site_unique (base : Addr) (a b : Fin Image.arm64Words.length)
    (eq : base + BitVec.ofNat 64 (4 * a.val) = base + BitVec.ofNat 64 (4 * b.val)) : a = b := by
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  have ha : a.val < 206 := Nat.lt_of_lt_of_eq a.isLt Image.arm64_size
  have hb : b.val < 206 := Nat.lt_of_lt_of_eq b.isLt Image.arm64_size
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * a.val < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 4 * b.val < 2 ^ 64 by omega)] at h
  apply Fin.ext
  omega

theorem Retirement.unique {base : Addr} {s m n : State} {op other : Instr}
    (a : Retirement base op s m) (b : Retirement base other s n) : op = other ∧ m = n := by
  have site := linked_site_unique base a.index b.index (a.pc.symm.trans b.pc)
  have opcode : op = other := Option.some.inj (a.opcode.symm.trans (site.symm ▸ b.opcode))
  subst other
  exact ⟨rfl, a.evaluated.symm.trans b.evaluated⟩

/-- Every invocation from the same architectural input has the same
output state, number of retirements and observable trace. -/
theorem Invocation.deterministic {base : Addr} {s a b : State} {n m : Nat} {xs ys : List Access}
    (first : Invocation base s a n xs) (second : Invocation base s b m ys) :
    a = b ∧ n = m ∧ xs = ys := by
  induction first generalizing b m ys with
  | returned last =>
    cases second with
    | returned last' =>
      have ⟨_, outcome⟩ := last.unique last'
      subst b
      exact ⟨rfl, rfl, rfl⟩
    | executed start next _ =>
      exact (next .lr (last.unique start).1.symm).elim
  | executed start next _ ih =>
    cases second with
    | returned last =>
      exact (next .lr (start.unique last).1).elim
    | executed start' _ rest =>
      obtain ⟨rfl, rfl⟩ := start.unique start'
      obtain ⟨rfl, rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl, rfl⟩

end Snappy.CompressBlock.ARM64
