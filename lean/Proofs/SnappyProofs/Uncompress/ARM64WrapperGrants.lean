import SnappyProofs.Uncompress.ARM64Shape
import SnappyProofs.Uncompress.ARM64Access

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (stackBase)

private def offsetInFrame (site : Nat) (op : Operand) : Nat :=
  (op.offset + if site = 0 then 128#64 else 0#64).toNat

private def authorizedOperand (site : Nat) (op : Operand) : Bool :=
  if op.register = .sp then
    decide (op.kind ≠ .fetch ∧ offsetInFrame site op + op.width ≤ 128)
  else if op.register = .x0 then
    decide (op.kind = .read ∧ op.offset.toNat + op.width ≤ 24)
  else
    decide (op.register = .x19 ∧
      ((site = 17 ∧ op.kind = .read ∧ op.offset.toNat + op.width ≤ 8) ∨
       (site = 34 ∧ op.kind = .write ∧ op.offset.toNat + op.width ≤ 24)))

private theorem all_operands : ∀ site : Fin Image.arm64Words.length,
    (memoryOperands site.val).all (authorizedOperand site.val) = true := by decide +kernel

private theorem add_stack_bias (s : Invocation) (op : Operand) :
    s.cpu.sp + op.offset = (frameRegion s).base + BitVec.ofNat 64 (offsetInFrame 0 op) := by
  change s.cpu.sp + op.offset = stackBase s.cpu + BitVec.ofNat 64 ((op.offset + 128#64).toNat)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm op.offset 128#64, ← BitVec.add_assoc, stackBase,
    BitVec.sub_add_cancel]

private theorem nominal_operand_owned {s : Invocation} {site : Nat} {prior : List Access} {op : Operand}
    (entry : Entry s) (known : site < Image.arm64Words.length)
    (room : site = 34 → 24 ≤ s.capacity) (member : op ∈ memoryOperands site) :
    Owned s prior ⟨op.kind, (callerAddresses s).register site op.register + op.offset, op.width⟩ := by
  have authorized := List.all_eq_true.mp (all_operands ⟨site, known⟩) op member
  intro address belongs
  obtain ⟨i, within, eq⟩ := belongs
  change i < op.width at within
  by_cases stack : op.register = .sp
  · have bounds : op.kind ≠ .fetch ∧ offsetInFrame site op + op.width ≤ 128 := by
      simpa only [authorizedOperand, stack, ite_true, decide_eq_true_eq] using authorized
    have byte : ByteIn (frameRegion s) address := by
      refine ⟨offsetInFrame site op + i, by change offsetInFrame site op + i < 128; omega, ?_⟩
      rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc]
      congr 1
      by_cases entrySite : site = 0
      · subst site
        change (callerAddresses s).register 0 op.register + op.offset = _
        rw [WrapperAddresses.register, ite_eq_left stack]
        exact add_stack_bias s op
      · simp [callerAddresses, WrapperAddresses.register, offsetInFrame, stack, entrySite]
    cases kind : op.kind
    · exact (bounds.1 kind).elim
    · exact .inr (.inl byte)
    · exact .inl byte
  · by_cases header : op.register = .x0
    · have bounds : op.kind = .read ∧ op.offset.toNat + op.width ≤ 24 := by
        unfold authorizedOperand at authorized
        rw [ite_eq_right stack, ite_eq_left header, decide_eq_true_eq] at authorized
        exact authorized
      rw [bounds.1]
      refine .inl (.inr ⟨op.offset.toNat + i, by change op.offset.toNat + i < 24; omega, ?_⟩)
      rw [eq, WrapperAddresses.register, ite_eq_right stack, ite_eq_left header]
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc]
      rfl
    · have bounds : op.register = .x19 ∧
        ((site = 17 ∧ op.kind = .read ∧ op.offset.toNat + op.width ≤ 8) ∨
          (site = 34 ∧ op.kind = .write ∧ op.offset.toNat + op.width ≤ 24)) := by
        simpa only [authorizedOperand, stack, header, ite_false, decide_eq_true_eq] using authorized
      have shape : address = s.outputBase + BitVec.ofNat 64 (op.offset.toNat + i) := by
        rw [eq, WrapperAddresses.register, ite_eq_right stack, ite_eq_right header]
        rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc]
        rfl
      rcases bounds.2 with ⟨_, read, fits⟩ | ⟨wherePC, write, fits⟩
      · rw [read]
        exact .inr (.inr (.inl ⟨op.offset.toNat + i, by change op.offset.toNat + i < 8; omega, shape⟩))
      · rw [write]
        apply Or.inr
        refine ⟨op.offset.toNat + i, ?_, shape⟩
        change op.offset.toNat + i < s.outputExtent
        have size := entry.capacityFits
        have allowed := room wherePC
        omega

theorem nominal_event_owned {s : Invocation} {site : Nat} {prior : List Access} {access : Access}
    (entry : Entry s) (known : site < Image.arm64Words.length)
    (room : site = 34 → 24 ≤ s.capacity)
    (member : access ∈ nominalEvent s.cpu.pc (callerAddresses s) site) :
    Owned s prior access := by
  rcases List.mem_cons.mp member with fetch | cpuData
  · subst access
    intro address belongs
    obtain ⟨i, within, addressEq⟩ := belongs
    refine .inl ⟨4 * site + i, ?_, ?_⟩
    · change 4 * site + i < 4 * Image.arm64Words.length
      change i < 4 at within
      omega
    · rw [addressEq, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
  · obtain ⟨op, inOps, eq⟩ := List.mem_map.mp cpuData
    rw [← eq]
    exact nominal_operand_owned entry known room inOps

theorem nominal_trace_owned {s : Invocation} {sites : List Nat} {prior : List Access}
    (entry : Entry s) (known : ∀ i ∈ sites, i < Image.arm64Words.length)
    (room : 34 ∈ sites → 24 ≤ s.capacity) :
    OwnedSequence s prior (nominalTrace s.cpu.pc (callerAddresses s) sites) := by
  have all (access : Access) (member : access ∈ nominalTrace s.cpu.pc (callerAddresses s) sites)
      (before : List Access) : Owned s before access := by
    obtain ⟨i, found, data⟩ := List.mem_flatMap.mp member
    exact nominal_event_owned entry (known i found) (fun eq => room (eq ▸ found)) data
  generalize exactRows : nominalTrace s.cpu.pc (callerAddresses s) sites = rows at all ⊢
  clear exactRows known room sites
  induction rows generalizing prior with
  | nil => exact .done prior
  | cons row tail ih =>
    refine .next (all row List.mem_cons_self prior) (ih ?_)
    intro other found previous
    exact all other (List.mem_cons_of_mem _ found) previous

end Snappy.Uncompress.ARM64
