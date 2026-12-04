import SnappyProofs.Compress.ARM64Machine
import SnappyProofs.CompressBlock.ARM64Trace

namespace Snappy.Compress.ARM64

open Arm64

def CodePC (base pc : Addr) : Prop :=
  (∃ i : Fin Image.arm64Words.length, pc = base + BitVec.ofNat 64 (4 * i.val)) ∨
  (∃ i : Fin Snappy.CompressBlock.Image.arm64Words.length, pc = blockBase base + BitVec.ofNat 64 (4 * i.val))

def CodeDecode (base pc : Addr) (op : Instr) : Prop :=
  (∃ i : Fin Image.arm64Words.length,
    pc = base + BitVec.ofNat 64 (4 * i.val) ∧ decoded i = some op) ∨
  (∃ i : Fin Snappy.CompressBlock.Image.arm64Words.length,
    pc = blockBase base + BitVec.ofNat 64 (4 * i.val) ∧
      decode Snappy.CompressBlock.Image.arm64Words[i] = some op)

theorem CodeDecode.address {base pc : Addr} {op : Instr} (source : CodeDecode base pc op) :
    CodePC base pc := by
  rcases source with ⟨i, addr, _⟩ | ⟨i, addr, _⟩
  · exact .inl ⟨i, addr⟩
  · exact .inr ⟨i, addr⟩

/-- Executable, counted steps that use the active memory mapping and record
the effective memory accesses. Each fetch belongs to one of the two fully
local symbol images linked into this routine. -/
inductive ActualPath (base : Addr) : Nat → List Access → State → State → Prop where
  | stop (state : State) : ActualPath base 0 [] state state
  | step {first final : State} {n : Nat} {events : List Access} {instruction : Instr}
      (localPC : CodeDecode base first.pc instruction) (running : first.status = .Running)
      (fetch : (program base).fetchMem first.mem first.pc = some instruction)
      (tail : ActualPath base n events ((program base).evalInst instruction first) final) :
      ActualPath base (n + 1) (instructionAccess first instruction ++ events) first final

theorem ActualPath.append {base : Addr} {n m : Nat} {first second : List Access}
    {st middle last : State} (head : ActualPath base n first st middle)
    (tail : ActualPath base m second middle last) : ActualPath base (n + m) (first ++ second) st last := by
  induction head with
  | stop _ => simpa only [Nat.zero_add, List.nil_append] using tail
  | step site running fetched _ rest =>
    simpa only [Nat.succ_add, List.append_assoc] using ActualPath.step site running fetched (rest tail)

theorem ActualPath.deterministic {base : Addr} {first left right : State}
    {n m : Nat} {x y : List Access} (l : ActualPath base n x first left)
    (r : ActualPath base m y first right) (outLeft : ¬ CodePC base left.pc) (outRight : ¬ CodePC base right.pc) :
    left = right ∧ n = m ∧ x = y := by
  induction l generalizing m y right with
  | stop state =>
    cases r with
    | stop => exact ⟨rfl, rfl, rfl⟩
    | step wherePC _ _ _ => exact False.elim (outLeft wherePC.address)
  | @step state _ n x instruction localPC running fetched tail ih =>
    cases r with
    | stop => exact False.elim (outRight localPC.address)
    | step _ _ another rightTail =>
      have same := Option.some.inj (fetched.symm.trans another)
      subst_vars
      obtain ⟨final, count, trace⟩ := ih rightTail outLeft outRight
      exact ⟨final, congrArg (· + 1) count, by rw [trace]⟩

theorem wrapper_path {base : Addr} {n : Nat} {events : List Access} {first final : State}
    (steps : WrapperSteps base n events first final) : ActualPath base n events first final := by
  induction steps with
  | rest state => exact .stop state
  | @take first _ _ _ instruction site wherePC decode loaded running _ ih =>
    have localPC : CodeDecode base first.pc instruction := .inl ⟨site, wherePC, decode⟩
    have fetched : (program base).fetchMem first.mem first.pc = some instruction := by
      rw [wherePC, fetch loaded site, decode]
    exact .step localPC running fetched ih

/-- Executable, counted steps that use the active memory mapping and record
the effective memory accesses. Each fetch belongs to one of the two fully
local symbol images linked into this routine. -/
inductive NativePath (base : Addr) : Nat → List Access → State → State → Prop where
  | stop (state : State) : NativePath base 0 [] state state
  | step {first final : State} {n : Nat} {events : List Access} {instruction : Instr}
      (localPC : CodePC base first.pc) (running : first.status = .Running)
      (fetch : (program base).fetchMem first.mem first.pc = some instruction)
      (tail : NativePath base n events ((program base).evalInst instruction first) final) :
      NativePath base (n + 1) (instructionAccess first instruction ++ events) first final

theorem NativePath.append {base : Addr} {n m : Nat} {first second : List Access}
    {st middle last : State} (head : NativePath base n first st middle)
    (tail : NativePath base m second middle last) : NativePath base (n + m) (first ++ second) st last := by
  induction head with
  | stop _ => simpa only [Nat.zero_add, List.nil_append] using tail
  | step site running fetched _ rest =>
    simpa only [Nat.succ_add, List.append_assoc] using NativePath.step site running fetched (rest tail)

theorem NativePath.deterministic {base : Addr} {first left right : State}
    {n m : Nat} {x y : List Access} (l : NativePath base n x first left)
    (r : NativePath base m y first right) (outLeft : ¬ CodePC base left.pc) (outRight : ¬ CodePC base right.pc) :
    left = right ∧ n = m ∧ x = y := by
  induction l generalizing m y right with
  | stop state =>
    cases r with
    | stop => exact ⟨rfl, rfl, rfl⟩
    | step wherePC _ _ _ => exact False.elim (outLeft wherePC)
  | @step state _ n x instruction localPC running fetched tail ih =>
    cases r with
    | stop => exact False.elim (outRight localPC)
    | step _ _ another rightTail =>
      have same := Option.some.inj (fetched.symm.trans another)
      subst_vars
      obtain ⟨final, count, trace⟩ := ih rightTail outLeft outRight
      exact ⟨final, congrArg (· + 1) count, by rw [trace]⟩

theorem ActualPath.native {base : Addr} {n : Nat} {trace : List Access} {s t : State}
    (path : ActualPath base n trace s t) : NativePath base n trace s t := by
  induction path with
  | stop s => exact .stop s
  | step declared running fetched _ ih => exact .step declared.address running fetched ih

namespace Encoder

open Snappy.CompressBlock.ARM64 (observation dataAccess Retirement)

def accesses : List Snappy.CompressBlock.ARM64.Access → List Access
  | [] => []
  | .fetch pc :: rest => ⟨.fetch, pc, 4⟩ :: accesses rest
  | .read a n :: rest => ⟨.read, a, n⟩ :: accesses rest
  | .write a n :: rest => ⟨.write, a, n⟩ :: accesses rest
  | .retire _ :: rest => accesses rest

theorem accesses_append (left right : List Snappy.CompressBlock.ARM64.Access) :
    accesses (left ++ right) = accesses left ++ accesses right := by
  induction left with
  | nil => rfl
  | cons access rest ih => cases access <;> simp [accesses, ih]

theorem access_observed (s t : State) (op : Instr) :
    accesses (observation s t op) = instructionAccess s op := by
  cases op <;> try rfl
  case ldp width signed _ _ _ => cases width <;> cases signed <;> rfl
  case stp width _ _ _ => cases width <;> rfl

private theorem one {base : Addr} {s t : State} {op : Instr}
    (retired : Retirement (blockBase base) op s t) :
    ActualPath base 1 (accesses (observation s t op)) s t := by
  have machine : Step (program base) s t := transport_step retired.machine
  have fetched : (program base).fetchMem s.mem s.pc = some op := by
    obtain ⟨aligned, executable, bytes⟩ := retired.image retired.index
    rw [retired.pc]
    change (if (blockBase base + BitVec.ofNat 64 (4 * retired.index.val)).toNat % 4 ≠ 0 then none
      else if !(s.mem.canExec (blockBase base + BitVec.ofNat 64 (4 * retired.index.val)) 4) then none
      else decode (s.mem.read32 (blockBase base + BitVec.ofNat 64 (4 * retired.index.val)))) = some op
    rw [ite_eq_right (not_not_intro aligned)]
    simpa only [executable, Bool.not_true, Bool.false_eq_true, ite_false, bytes] using retired.opcode
  have state : (program base).evalInst op s = t := by
    cases machine with
    | exec _ other => exact congrArg (fun i => (program base).evalInst i s) (Option.some.inj (fetched.symm.trans other))
    | halt_unmapped _ none _ => rw [fetched] at none; contradiction
    | extern _ hook _ _ => cases hook
    | extern_fault _ hook _ => cases hook
  rw [access_observed, ← state]
  simpa only [List.append_nil] using ActualPath.step (.inr ⟨retired.index, retired.pc, retired.opcode⟩)
    retired.running fetched (ActualPath.stop _)

theorem path {base : Addr} {s t : State} {count : Nat} {trace : List Snappy.CompressBlock.ARM64.Access}
    (run : Snappy.CompressBlock.ARM64.Invocation (blockBase base) s t count trace) :
    ActualPath base count (accesses trace) s t := by
  induction run with
  | returned last => exact one last
  | executed first _ _ ih =>
    simpa only [accesses_append, Nat.add_comm 1] using (one first).append ih

end Encoder
end Snappy.Compress.ARM64
