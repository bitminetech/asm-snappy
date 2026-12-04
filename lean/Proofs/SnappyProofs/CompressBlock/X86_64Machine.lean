import SnappyProofs.CompressBlock.X86_64Decode

namespace Snappy.CompressBlock.X86_64

open X86

inductive Access where
  | fetch (address : Val) (bytes : Nat)
  | read (address : Val) (bytes : Nat)
  | write (address : Val) (bytes : Nat)
  | retire (nextPC : Val)
  deriving DecidableEq, Repr

private def registerOperand : Operand → Bool
  | .reg _ => true
  | _ => false

private def localOperand : Operand → Bool
  | .reg _ | .imm _ => true
  | _ => false

/-- The linked leaf uses scalar integer operations, direct branches,
and declared stack saves, with no environment instructions. -/
def admitted : Op → Bool
  | .push .q (.reg _) | .pop .q (.reg _) | .ret => true
  | .mov _ (.reg _) _ | .movx .zero _ _ _ _ | .lea _ _ _ => true
  | .mov _ (.mem _) source => localOperand source
  | .bin .cmp _ left right => localOperand left || localOperand right
  | .bin _ _ (.reg _) source => localOperand source
  | .imulr _ _ source _ => registerOperand source
  | .un .inc _ (.reg _) | .un .dec _ (.reg _) | .shift _ _ (.reg _) _ => true
  | .jcc _ _ | .jmp (.rel _) => true
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem linked_admitted : sites.all (fun site => admitted site.instruction.op) = true := by
  decide +kernel

def readOperandAccess (size : Size) (s : Cpu) (next : Val) : Operand → List Access
  | .mem address => [.read (address.addr s next) size.bytes]
  | _ => []

/-- The observations of data accesses made by the linked instruction. -/
def Site.dataAccesses (site : Site) (before : Cpu) : List Access :=
  let next := before.rip + BitVec.ofNat 64 site.instruction.len
  match site.instruction.op with
  | .mov size (.mem address) source =>
    readOperandAccess size before next source ++ [.write (address.addr before next) size.bytes]
  | .mov size _ source => readOperandAccess size before next source
  | .movx _ _ size _ source => readOperandAccess size before next source
  | .bin .cmp size left right => readOperandAccess size before next left ++ readOperandAccess size before next right
  | .push size _ => [.write (before.regs.rsp - BitVec.ofNat 64 size.bytes) size.bytes]
  | .pop size _ => [.read before.regs.rsp size.bytes]
  | .ret => [.read before.regs.rsp 8]
  | _ => []

/-- Architectural observations of a decoded instruction, including
the actual next instruction address. -/
def Site.observation (site : Site) (before after : Cpu) : List Access :=
  .fetch before.rip site.bytes.length :: site.dataAccesses before ++ [.retire after.rip]

private theorem data_operand_no_fetch (size : Size) (s : Cpu) (next address : Val)
    (width : Nat) (source : Operand) : .fetch address width ∉ readOperandAccess size s next source := by
  cases source <;> simp [readOperandAccess]

/-- Every fetch event records the complete instruction at the actual
pre-state program counter. -/
theorem Site.observation_fetch {site : Site} {before after : Cpu} {address : Val} {width : Nat}
    (event : .fetch address width ∈ site.observation before after) :
    address = before.rip ∧ width = site.bytes.length := by
  unfold Site.observation at event
  rcases List.mem_cons.mp event with recorded | data
  · cases recorded
    exact ⟨rfl, rfl⟩
  · rcases List.mem_append.mp data with carried | retirement
    · revert carried
      unfold Site.dataAccesses
      split <;> simp [data_operand_no_fetch]
    · simp at retirement

/-- A successful instruction retired using the actual executable bytes. -/
structure Retirement (base : Val) (site : Site) (before after : Cpu) : Prop where
  fetched : fetch base before = some site
  evaluated : step site.instruction before = after
  running : before.ms = none
  succeeded : after.ms = none

/-- A returned invocation ends with its own return instruction, with
all earlier instructions fetched from the same symbol. -/
inductive Invocation (base : Val) : Cpu → Cpu → Nat → List Access → Prop where
  | returned {entry final : Cpu} {site : Site}
      (last : Retirement base site entry final) (ret : site.instruction.op = .ret) :
      Invocation base entry final 1 (site.observation entry final)
  | executed {entry next final : Cpu} {site : Site} {count : Nat} {trace : List Access}
      (first : Retirement base site entry next) (more : site.instruction.op ≠ .ret)
      (rest : Invocation base next final count trace) :
      Invocation base entry final (count + 1) (site.observation entry next ++ trace)

theorem Retirement.deterministic {base : Val} {site other : Site} {s t u : Cpu}
    (a : Retirement base site s t) (b : Retirement base other s u) : site = other ∧ t = u := by
  have decoded := Option.some.inj (a.fetched.symm.trans b.fetched)
  subst other
  exact ⟨rfl, a.evaluated.symm.trans b.evaluated⟩

theorem Invocation.deterministic {base : Val} {s t u : Cpu} {n m : Nat} {seen other : List Access}
    (a : Invocation base s t n seen) (b : Invocation base s u m other) :
    t = u ∧ n = m ∧ seen = other := by
  induction a generalizing u m other with
  | returned last ret =>
    cases b with
    | returned right _ =>
      obtain ⟨rfl, rfl⟩ := last.deterministic right
      exact ⟨rfl, rfl, rfl⟩
    | executed right next _ =>
      cases (last.deterministic right).1
      exact (next ret).elim
  | executed first next _ ih =>
    cases b with
    | returned right ret =>
      cases (first.deterministic right).1
      exact (next ret).elim
    | executed right _ continuation =>
      obtain ⟨rfl, rfl⟩ := first.deterministic right
      obtain ⟨rfl, rfl, rfl⟩ := ih continuation
      exact ⟨rfl, rfl, rfl⟩

end Snappy.CompressBlock.X86_64
