import SnappyProofs.Uncompress.X86_64DecoderProjection

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (CallState)
open Snappy.UncompressBlock.X86_64 (eraseMemory HeaderRead PublicEquivalent)

private theorem same_capacity_word {left right : Invocation} (a : Entry left) (b : Entry right)
    (same : PublicEq left right) :
    left.cpu.mem.readSize .q left.place.output = right.cpu.mem.readSize .q right.place.output := by
  apply BitVec.eq_of_toNat_eq
  exact a.capacityWord.trans (same.capacity.trans b.capacityWord.symm)

private theorem reader_projection_inputs {s : Invocation} {reader : CallState} {count : Nat} {trace}
    {n used : Nat} (entry : Entry s) (transition : ReadTransition s reader count trace)
    (parsed : SnappyReference.readLength s.place.bytes = some (n, used)) :
    let checked := readerDecision reader.cpu
    checked.ms = none ∧
    checked.mem.readSize .q (checked.regs.rsp + 16#64) = BitVec.ofNat 64 n ∧
    checked.mem.readSize .q (checked.regs.rsp + 24#64) = BitVec.ofNat 64 used ∧
    checked.mem.readSize .q checked.regs.rbx = s.cpu.mem.readSize .q s.place.output ∧
    checked.rip = s.place.code + 46#64 := by
  obtain ⟨stack, output, before⟩ := readerKeepsAddresses entry transition.abi
  have target : canonical (reader.cpu.rip + 96#64) = true := by
    rw [before]
    simpa [BitVec.add_assoc] using entry.layout.wrapperValid.2 137 (by change 137 < 143; decide)
  obtain ⟨live, pc, regs, memory⟩ := reader_decision_effect reader.cpu transition.live.2.2.2.1 target
  obtain ⟨status, first, second⟩ := readerValues entry parsed transition.reference
  have declared : (readerDecision reader.cpu).mem.readSize .q ((readerDecision reader.cpu).regs.rsp + 16#64) =
      BitVec.ofNat 64 n := by rw [memory, regs, stack, slot_add s.place 8 16, first]
  have used : (readerDecision reader.cpu).mem.readSize .q ((readerDecision reader.cpu).regs.rsp + 24#64) =
      BitVec.ofNat 64 used := by rw [memory, regs, stack, slot_add s.place 8 24, second]
  have capacity : (readerDecision reader.cpu).mem.readSize .q (readerDecision reader.cpu).regs.rbx =
      s.cpu.mem.readSize .q s.place.output := by
    rw [memory, regs, output, capacity_word entry transition.reference]
  refine ⟨live, declared, used, capacity, ?_⟩
  rw [pc, status, ite_eq_left rfl, before, BitVec.add_assoc]
  rfl

private theorem passed_checks_equal {left right : Invocation} {lr rr : CallState}
    {lc rc n used : Nat} {lt rt} {la ra : Cpu} (a : Entry left) (b : Entry right) (same : PublicEq left right)
    (lread : ReadTransition left lr lc lt) (rread : ReadTransition right rr rc rt)
    (lp : SnappyReference.readLength left.place.bytes = some (n, used))
    (rp : SnappyReference.readLength right.place.bytes = some (n, used))
    (lready : GuardReady left lr la n used) (rready : GuardReady right rr ra n used)
    (readers : eraseMemory lr.cpu = eraseMemory rr.cpu) : eraseMemory la = eraseMemory ra := by
  let l := readerDecision lr.cpu
  let r := readerDecision rr.cpu
  let ll := limitInputs l
  let rl := limitInputs r
  have checkL := reader_projection_inputs a lread lp
  have checkR := reader_projection_inputs b rread rp
  have decisions : eraseMemory l = eraseMemory r := by
    change eraseMemory (readerDecision lr.cpu) = eraseMemory (readerDecision rr.cpu)
    rw [erase_reader_decision _ lread.live.2.2.2.1, erase_reader_decision _ rread.live.2.2.2.1, readers]
  have limits : eraseMemory ll = eraseMemory rl := by
    change eraseMemory (limitInputs l) = eraseMemory (limitInputs r)
    rw [erase_limits _ checkL.1, erase_limits _ checkR.1]
    have lN : l.mem.readSize .q (l.regs.rsp + 16#64) = BitVec.ofNat 64 n := checkL.2.1
    have rN : r.mem.readSize .q (r.regs.rsp + 16#64) = BitVec.ofNat 64 n := checkR.2.1
    have lU : l.mem.readSize .q (l.regs.rsp + 24#64) = BitVec.ofNat 64 used := checkL.2.2.1
    have rU : r.mem.readSize .q (r.regs.rsp + 24#64) = BitVec.ofNat 64 used := checkR.2.2.1
    have lC : l.mem.readSize .q l.regs.rbx = left.cpu.mem.readSize .q left.place.output := checkL.2.2.2.1
    have rC : r.mem.readSize .q r.regs.rbx = right.cpu.mem.readSize .q right.place.output := checkR.2.2.2.1
    have pc := congrArg Cpu.rip decisions
    have regs := congrArg Cpu.regs decisions
    change l.rip = r.rip at pc
    change l.regs = r.regs at regs
    rw [lN, rN, lU, rU, lC, rC, same_capacity_word a b same, decisions, pc, regs]
  have llive := (limits_effect l checkL.1).1
  have rlive := (limits_effect r checkR.1).1
  have fixed : eraseMemory (fixedDecision ll) = eraseMemory (fixedDecision rl) := by
    rw [erase_fixed_decision _ llive, erase_fixed_decision _ rlive, limits]
  have ltarget : canonical (ll.rip + 73#64) = true := by
    have pc : ll.rip = left.place.code + 59#64 := by
      rw [show ll.rip = _ from (limits_effect l checkL.1).2.1, (show l.rip = _ from checkL.2.2.2.2), BitVec.add_assoc]
      rfl
    rw [pc]
    simpa [BitVec.add_assoc] using a.layout.wrapperValid.2 132 (by change 132 < 143; decide)
  have rtarget : canonical (rl.rip + 73#64) = true := by
    have pc : rl.rip = right.place.code + 59#64 := by
      rw [show rl.rip = _ from (limits_effect r checkR.1).2.1, (show r.rip = _ from checkR.2.2.2.2), BitVec.add_assoc]
      rfl
    rw [pc]
    simpa [BitVec.add_assoc] using b.layout.wrapperValid.2 132 (by change 132 < 143; decide)
  rw [lready.canonical, rready.canonical]
  change eraseMemory (lengthDecision (fixedDecision ll)) = eraseMemory (lengthDecision (fixedDecision rl))
  rw [erase_length_decision _ (fixed_decision_effect ll llive ltarget).1,
    erase_length_decision _ (fixed_decision_effect rl rlive rtarget).1, fixed]

theorem prepared_public_cpu {left right : Invocation} {lr rr : CallState}
    {lc rc n used : Nat} {lt rt} {la ra : Cpu} (verified : CalleeProofs)
    (a : Entry left) (b : Entry right) (same : PublicEq left right)
    (lread : ReadTransition left lr lc lt) (rread : ReadTransition right rr rc rt)
    (lp : SnappyReference.readLength left.place.bytes = some (n, used))
    (rp : SnappyReference.readLength right.place.bytes = some (n, used))
    (lready : GuardReady left lr la n used) (rready : GuardReady right rr ra n used) :
    eraseMemory (decoderPreparation la) = eraseMemory (decoderPreparation ra) := by
  have readers := reader_public_cpu verified.reader a b (public_reader_contract a b same)
    lread rread (public_reader_projection a b same) (public_reader_bytes a b same)
  have guards := passed_checks_equal a b same lread rread lp rp lready rready readers
  have regs := congrArg Cpu.regs guards
  have flags := congrArg Cpu.flags guards
  change la.regs = ra.regs at regs
  change la.flags = ra.flags at flags
  rw [erase_preparation a lready lread.reference, erase_preparation b rready rread.reference]
  unfold decoderProjection
  rw [guards, same.code, same.input, public_count a b same, regs, flags]

private theorem public_decoder_header {left right : Invocation} {la ra : Cpu} {n used : Nat}
    (a : Entry left) (b : Entry right) (same : PublicEq left right)
    (l : DecoderLayout left la n used) (r : DecoderLayout right ra n used) :
    Snappy.UncompressBlock.X86_64.agreeOn (HeaderRead (decoderPreparation la))
      (decoderPreparation la).mem (decoderPreparation ra).mem := by
  intro address allowed
  have source := congrArg Snappy.ReadLength.X86_64.Region.base same.input
  have writes : decoderSlots left n used = decoderSlots right n used := by
    simp only [decoderSlots, source, public_count a b same, same.output, same.code]
  have equal (slot : Nat) (word : Val) (member : (slot, word) ∈ decoderSlots left n used)
      (lane : Nat) (small : lane < 8) (inside : address = left.place.slot slot + BitVec.ofNat 64 lane) :
      (decoderPreparation la).mem.read address = (decoderPreparation ra).mem.read address := by
    rw [l.written, r.written, ← writes]
    have unified : storeStack right.place ra.mem (decoderSlots left n used) =
        storeStack left.place ra.mem (decoderSlots left n used) := by
      simp [storeStack, Placement.slot, same.frame]
    rw [unified]
    exact same_written_bytes left.place la.mem ra.mem (decoderSlots left n used) address
      ⟨(slot, word), member, lane, small, inside⟩
  rcases allowed with ⟨lane, inside, addr⟩ | ⟨lane, inside, addr⟩ | ⟨lane, inside, addr⟩
  · rw [l.inputDescriptor] at addr
    by_cases lower : lane < 8
    · exact equal 8 (left.place.input.base + BitVec.ofNat 64 used) (by simp [decoderSlots]) lane lower addr
    · apply equal 16 (inputCount left - BitVec.ofNat 64 used) (by simp [decoderSlots]) (lane - 8) (by omega)
      rw [addr, slot_add, slot_add]
      rw [show 8 + lane = 16 + (lane - 8) by omega]
  · rw [l.outputDescriptor] at addr
    by_cases lower : lane < 8
    · exact equal 24 (left.place.output + 24#64) (by simp [decoderSlots]) lane lower addr
    · apply equal 32 (BitVec.ofNat 64 n) (by simp [decoderSlots]) (lane - 8) (by omega)
      rw [addr, slot_add, slot_add]
      rw [show 24 + lane = 32 + (lane - 8) by omega]
  · rw [l.stack] at addr
    apply equal 0 (left.place.code + 106#64) (by simp [decoderSlots]) lane inside
    simpa [Placement.slot] using addr

private theorem decoder_metadata {s : Invocation} {reader : CallState} {cpu : Cpu} {n used : Nat}
    (entry : Entry s) (ready : GuardReady s reader cpu n used) (layout : DecoderLayout s cpu n used)
    (parsed : SnappyReference.readLength s.place.bytes = some (n, used))
    (reference : Snappy.ReadLength.X86_64.callReference (readerStart s) reader) :
    Snappy.UncompressBlock.X86_64.publicEncoding (decoderPreparation cpu) = metadata s := by
  unfold Snappy.UncompressBlock.X86_64.publicEncoding metadata
  rw [decoder_source_bytes entry ready layout reference, layout.outputSize, layout.inputSize, parsed]
  simp [Nat.not_lt.mpr ready.capacity, List.length_drop]

theorem public_decoder_call {left right : Invocation} {lr rr : CallState}
    {lc rc n used : Nat} {lt rt} {la ra : Cpu} (verified : CalleeProofs)
    (a : Entry left) (b : Entry right) (same : PublicEq left right)
    (lread : ReadTransition left lr lc lt) (rread : ReadTransition right rr rc rt)
    (lp : SnappyReference.readLength left.place.bytes = some (n, used))
    (rp : SnappyReference.readLength right.place.bytes = some (n, used))
    (lready : GuardReady left lr la n used) (rready : GuardReady right rr ra n used)
    (llayout : DecoderLayout left la n used) (rlayout : DecoderLayout right ra n used) :
    PublicEquivalent (decoderState left (decoderPreparation la)) (decoderState right (decoderPreparation ra)) := by
  refine ⟨prepared_public_cpu verified a b same lread rread lp rp lready rready,
    public_decoder_header a b same llayout rlayout, ?_⟩
  exact (decoder_metadata a lready llayout lp lread.reference).trans
    (same.control.trans (decoder_metadata b rready rlayout rp rread.reference).symm)

end Snappy.Uncompress.X86_64
