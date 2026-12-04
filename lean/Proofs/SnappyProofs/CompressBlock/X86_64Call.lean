import SnappyProofs.CompressBlock.X86_64CallLayout
import SnappyProofs.CompressBlock.X86_64SavedRegisters
import SnappyProofs.CompressBlock.X86_64Publish
import SnappyProofs.CompressBlock.X86_64ABI

namespace Snappy.CompressBlock.X86_64

open X86

def callInput (s : Cpu) : ByteArray :=
  inputView s.mem (sourceBase s) (sourceLength s).toNat

def callRetirementBound (length : Nat) := 22 + bodyRetirementBound length

structure PreservesCaller (s t : Cpu) : Prop where
  returned : t.rip = callerTarget s
  stack : t.regs.rsp = s.regs.rsp + 8#64
  rbx : t.regs.rbx = s.regs.rbx
  rbp : t.regs.rbp = s.regs.rbp
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  r14 : t.regs.r14 = s.regs.r14
  r15 : t.regs.r15 = s.regs.r15
  environment : world t = world s

def OutsideCallWrites (s : Cpu) (bytes : Nat) (addr : Val) : Prop :=
  ¬ContainsByte (outputBase s) bytes addr ∧ ¬(tableExtent s).contains addr ∧
    ¬(cursorExtent s).contains addr ∧ ¬stackPrivate s addr

private theorem stack_relative_slot {s : Cpu} {off i : Nat} (inside : off + 8 ≤ 56) (width : i < 8) :
    (stackExtent s).contains (s.regs.rsp - 56#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  refine ⟨off + i, by change off + i < 56; omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rfl

private theorem return_not_private (s : Cpu) (i : Nat) (inside : i < 8) :
    ¬stackPrivate s (s.regs.rsp + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, equal⟩
  have offset : s.regs.rsp + BitVec.ofNat 64 i = (s.regs.rsp - 56#64) + BitVec.ofNat 64 (56 + i) := by
    rw [← BitVec.ofNat_add_ofNat]
    change _ = s.regs.rsp - 56#64 + (56#64 + BitVec.ofNat 64 i)
    bv_omega
  rw [offset] at equal
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp equal)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56 + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at same
  omega

private theorem frame_protected {ram : UserRAM} {base : Val} {s : Cpu} (entry : TightCallEntry ram base s)
    {before after : Mem} {bytes : Nat} (frame : BodyFrame (blockPlacement base s) before after bytes)
    (fits : bytes ≤ tightOutput (sourceLength s).toNat)
    (region : Extent) (known : region = stackExtent s ∨ region = returnExtent s)
    (address : Val) (inside : region.contains address) :
    after.read address = before.read address := by
  have out : (tightOutputExtent s).separate region := by
    rcases known with rfl | rfl <;> exact entry.separation.output _ (by simp)
  have table : (tableExtent s).separate region := by
    rcases known with rfl | rfl <;> exact entry.separation.table _ (by simp)
  apply frame.unaffected
  · rintro ⟨i, hi, eq⟩
    exact out address ⟨i, by exact Nat.lt_of_lt_of_le hi fits, eq⟩ inside
  · intro index mapped
    rintro ⟨j, hj, equal⟩
    apply table _ (table_address_in s mapped hj)
    exact equal ▸ inside

private theorem cursor_keeps {ram : UserRAM} {base : Val} {s : Cpu} (entry : TightCallEntry ram base s)
    (m : Mem) (value : Val) (region : Extent)
    (known : region = stackExtent s ∨ region = returnExtent s)
    (address : Val) (inside : region.contains address) :
    (m.writeSize .q s.regs.rdx value).read address = m.read address := by
  apply preserve_read_outside_writeN
  have separate : (cursorExtent s).separate region := by
    rcases known with rfl | rfl <;> exact entry.separation.cursor _ (by simp)
  exact fun touch => separate address touch inside

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The callable linked x86-64 compressor terminates at its caller's
return link, restores the SysV registers and publishes a valid encoding. -/
theorem compress_block_call_tight {ram : UserRAM} {base : Val} {s : Cpu} (entry : TightCallEntry ram base s) :
    ∃ t bytes n trace, Invocation base s t n trace ∧ n ≤ callRetirementBound (sourceLength s).toNat ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ PreservesCaller s t ∧
      SnappyReference.blockElementsEncoding (callInput s) bytes ∧
      spanBytes t.mem (outputBase s) bytes.size = bytes.toList ∧
      t.mem.readSize .q s.regs.rdx = outputBase s + BitVec.ofNat 64 bytes.size ∧
      (∀ loc, OutsideCallWrites s bytes.size loc → t.mem.read loc = s.mem.read loc) ∧
      DataTrace (CallReadByte s) (TightCallWriteByte s) trace ∧ ReadHistory (InitialKnown s) trace ∧
      bytes.size ≤ (sourceLength s).toNat + (sourceLength s).toNat / 15 + 1 ∧
      ∃ learned, ScopedInvocation base (InitialKnown s) s t n trace learned ∧
        (∀ loc, ContainsByte (outputBase s) bytes.size loc → learned loc) ∧
        (∀ loc, (cursorExtent s).contains loc → learned loc) := by
  let p := blockPlacement base s
  have geometry : Geometry p := entry.geometry
  obtain ⟨a, first, started, aPC, aLive, aImage, prepared, prologueTrace, prologueScope, privateWritten⟩ :=
    prepare_compress_call entry.image entry.atEntry entry.runtime entry.stackCode entry.descriptors
  have aPlacement : BodyRegisters p a 0 := by
    refine ⟨prepared.source, congrArg BitVec.toNat prepared.count, prepared.table, ?_, prepared.sp⟩
    change a.regs.r10 = outputBase s + 0#64
    rw [BitVec.add_zero]
    exact prepared.output
  obtain ⟨b, bytes, n₂, second, bodyRun, bodyCost, complete, bodyFrame, bodyTrace, bodyWritten, bodyScope⟩ :=
    compress_block_body geometry aImage aPC aLive aPlacement
  have original : inputView a.mem p.source p.length = callInput s := by
    unfold inputView callInput
    congr 1
    apply spanBytes_eq_of_reads
    intro i hi
    apply prepared.memory
    exact fun touch => entry.separation.stack (inputExtent s) (by simp) _ touch ⟨i, hi, rfl⟩
  have referenceSpec := original ▸ complete.reference
  have outputBound : bytes.size ≤ (sourceLength s).toNat + (sourceLength s).toNat / 15 + 1 := by
    have fit := complete.tight
    rw [inputView_size] at fit
    exact fit
  have sizeFits : bytes.size ≤ tightOutput (sourceLength s).toNat := by
    unfold tightOutput
    have le : (sourceLength s).toNat / 15 ≤ (sourceLength s).toNat / 6 := by omega
    omega
  have bStack : b.regs.rsp = s.regs.rsp - 56#64 := complete.stack
  have aStack : a.regs.rsp = s.regs.rsp - 56#64 := prepared.sp
  have sameStack : b.regs.rsp = a.regs.rsp := bStack.trans aStack.symm
  have wordIn (off : Nat) (inside : off + 8 ≤ 56) (i : Nat) (width : i < 8) :
      (stackExtent s).contains (b.regs.rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [bStack]
    exact stack_relative_slot inside width
  have spill : cursorSlot b = s.regs.rdx := by
    unfold cursorSlot
    have unchanged : b.mem.readSize .q b.regs.rsp = a.mem.readSize .q b.regs.rsp := by
      apply readWord_stable
      intro i hi
      apply frame_protected entry bodyFrame sizeFits (stackExtent s) (.inl rfl)
      have inside := wordIn 0 (by decide) i hi
      simpa using inside
    rw [unchanged, sameStack]
    exact prepared.cursor
  have cursorCode : ∀ offset < 864, ¬ContainsByte (cursorSlot b) 8 (base + BitVec.ofNat 64 offset) := by
    rw [spill]
    intro i hi touch
    exact entry.separation.cursor (codeExtent base) (by simp) _ touch ⟨i, hi, rfl⟩
  have returnAddress : b.regs.rsp + 56#64 = s.regs.rsp := by rw [bStack]; bv_omega
  have bReturn (i : Nat) (inside : i < 8) :
      b.mem.read (s.regs.rsp + BitVec.ofNat 64 i) = s.mem.read (s.regs.rsp + BitVec.ofNat 64 i) :=
    (frame_protected entry bodyFrame sizeFits (returnExtent s) (.inr rfl) _ ⟨i, inside, rfl⟩).trans
      (prepared.memory _ (return_not_private s i inside))
  have storedLink : ((b.mem.writeSize .q (cursorSlot b) b.regs.r10).readSize .q (b.regs.rsp + 56#64)) =
      callerTarget s := by
    rw [returnAddress, spill]
    apply readWord_stable
    intro i hi
    exact (cursor_keeps entry b.mem b.regs.r10 (returnExtent s) (.inr rfl) _ ⟨i, hi, rfl⟩).trans (bReturn i hi)
  have canReturn : canonical ((b.mem.writeSize .q (cursorSlot b) b.regs.r10).readSize .q (b.regs.rsp + 56#64)) = true := by
    rw [storedLink]
    exact entry.validReturn
  obtain ⟨t, third, done, alive, status, stack, memory, ret, restored, epilogueTrace, epilogueScope⟩ :=
    publish_and_return complete.image complete.pc complete.runtime cursorCode canReturn
  have ran := started.finish (bodyRun.finish done)
  have exactMemory : t.mem = b.mem.writeSize .q s.regs.rdx b.regs.r10 := by rwa [spill] at memory
  have finalAddr : t.rip = callerTarget s := by rw [ret, memory, storedLink]
  have callee := prologue_saved_registers prepared
  have unchanged (off : Nat) (inside : off + 8 ≤ 56) :
      t.mem.readSize .q (b.regs.rsp + BitVec.ofNat 64 off) =
        a.mem.readSize .q (b.regs.rsp + BitVec.ofNat 64 off) := by
    apply readWord_stable
    intro i hi
    have ready := wordIn off inside i hi
    rw [exactMemory]
    exact (cursor_keeps entry b.mem b.regs.r10 (stackExtent s) (.inl rfl) _ ready).trans
      (frame_protected entry bodyFrame sizeFits (stackExtent s) (.inl rfl) _ ready)
  have preserves : PreservesCaller s t := by
    refine ⟨finalAddr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ran.world⟩
    · rw [stack, bStack]; bv_omega
    · have keep := unchanged 48 (by decide)
      change t.mem.readSize .q (b.regs.rsp + 48#64) = a.mem.readSize .q (b.regs.rsp + 48#64) at keep
      rw [restored.rbx, keep, bStack]
      have place : s.regs.rsp - 56#64 + 48#64 = s.regs.rsp - 8#64 := by bv_omega
      rw [place, callee.rbx]
    · have keep := unchanged 40 (by decide)
      change t.mem.readSize .q (b.regs.rsp + 40#64) = a.mem.readSize .q (b.regs.rsp + 40#64) at keep
      rw [restored.rbp, keep, bStack]
      have place : s.regs.rsp - 56#64 + 40#64 = s.regs.rsp - 16#64 := by bv_omega
      rw [place, callee.rbp]
    · have keep := unchanged 32 (by decide)
      change t.mem.readSize .q (b.regs.rsp + 32#64) = a.mem.readSize .q (b.regs.rsp + 32#64) at keep
      rw [restored.r12, keep, bStack]
      have place : s.regs.rsp - 56#64 + 32#64 = s.regs.rsp - 24#64 := by bv_omega
      rw [place, callee.r12]
    · have keep := unchanged 24 (by decide)
      change t.mem.readSize .q (b.regs.rsp + 24#64) = a.mem.readSize .q (b.regs.rsp + 24#64) at keep
      rw [restored.r13, keep, bStack]
      have place : s.regs.rsp - 56#64 + 24#64 = s.regs.rsp - 32#64 := by bv_omega
      rw [place, callee.r13]
    · have keep := unchanged 16 (by decide)
      change t.mem.readSize .q (b.regs.rsp + 16#64) = a.mem.readSize .q (b.regs.rsp + 16#64) at keep
      rw [restored.r14, keep, bStack]
      have place : s.regs.rsp - 56#64 + 16#64 = s.regs.rsp - 40#64 := by bv_omega
      rw [place, callee.r14]
    · have keep := unchanged 8 (by decide)
      change t.mem.readSize .q (b.regs.rsp + 8#64) = a.mem.readSize .q (b.regs.rsp + 8#64) at keep
      rw [restored.r15, keep, bStack]
      have place : s.regs.rsp - 56#64 + 8#64 = s.regs.rsp - 48#64 := by bv_omega
      rw [place, callee.r15]
  have descriptorKnown (loc : Val) (read : DescriptorReadByte s.regs.rdi s.regs.rdx loc) :
      InitialKnown s loc := by
    rcases read with descriptor | cursor
    · exact .inr (.inl descriptor)
    · exact .inr (.inr (.inl cursor))
  refine ⟨t, bytes, 11 + (n₂ + 11), first ++ (second ++ third), ran, ?_, alive, status, preserves, referenceSpec, ?_, ?_, ?_, ?_, ?_, outputBound, ?_⟩
  · unfold callRetirementBound
    change n₂ ≤ bodyRetirementBound (sourceLength s).toNat at bodyCost
    omega
  · rw [← complete.contents]
    apply spanBytes_eq_of_reads
    intro i hi
    rw [exactMemory]
    apply preserve_read_outside_writeN
    have output : (tightOutputExtent s).contains (outputBase s + BitVec.ofNat 64 i) := ⟨i, Nat.lt_of_lt_of_le hi sizeFits, rfl⟩
    exact entry.separation.output (cursorExtent s) (by simp) _ output
  · rw [exactMemory, read_saved_word]
    exact complete.cursor
  · intro address away
    rw [exactMemory]
    change (b.mem.writeN s.regs.rdx b.regs.r10 8).read address = _
    rw [preserve_read_outside_writeN b.mem s.regs.rdx address b.regs.r10 8 away.2.2.1]
    have outsideTable : OutsideTable p.table 16384 address := by
      intro i hi
      rintro ⟨j, hj, hit⟩
      exact away.2.1 (hit.symm ▸ table_address_in s hi hj)
    exact (bodyFrame.unaffected _ away.1 outsideTable).trans (prepared.memory _ away.2.2.2)
  · have startData : DataTrace (CallReadByte s) (TightCallWriteByte s) first := by
      apply prologueTrace.weaken
      · rintro addr (descriptor | cursor)
        · exact ⟨descriptorExtent s, by simp, descriptor⟩
        · exact ⟨cursorExtent s, by simp, cursor⟩
      · exact fun addr stack => ⟨stackExtent s, by simp, stack⟩
    have middleData : DataTrace (CallReadByte s) (TightCallWriteByte s) second := by
      apply bodyTrace.weaken
      · rintro address (source | scratch)
        · exact ⟨inputExtent s, by simp, source⟩
        · exact ⟨tableExtent s, by simp, scratch⟩
      · rintro address (output | scratch)
        · exact ⟨tightOutputExtent s, by simp, output⟩
        · exact ⟨tableExtent s, by simp, scratch⟩
    have endData : DataTrace (CallReadByte s) (TightCallWriteByte s) third := by
      apply epilogueTrace.weaken
      · rintro loc ⟨i, hi, equal⟩
        by_cases privateStack : i < 56
        · exact ⟨stackExtent s, by simp, ⟨i, privateStack, equal.trans (by rw [bStack]; rfl)⟩⟩
        · refine ⟨returnExtent s, by simp, ⟨i - 56, by change i - 56 < 8; omega, ?_⟩⟩
          rw [equal, bStack]
          have offset : BitVec.ofNat 64 i = 56#64 + BitVec.ofNat 64 (i - 56) := by
            change BitVec.ofNat 64 i = BitVec.ofNat 64 56 + _
            rw [BitVec.ofNat_add_ofNat, Nat.add_sub_of_le (by omega : 56 ≤ i)]
          rw [offset, ← BitVec.add_assoc, BitVec.sub_add_cancel]
          rfl
      · rw [spill]
        exact fun addr wrote => ⟨cursorExtent s, by simp, wrote⟩
    exact startData.append (middleData.append endData)
  · have starts := ReadHistory.from_bounds prologueTrace descriptorKnown
    have readsSource (loc : Val) (fromInput : ContainsByte p.source p.length loc) :
        KnownAfter (InitialKnown s) first loc := .inl (.inl fromInput)
    have runsBody := (bodyScope (KnownAfter (InitialKnown s) first) readsSource).2
    have completed (loc : Val) (read : ContainsByte b.regs.rsp 64 loc) :
        KnownAfter (KnownAfter (InitialKnown s) first) second loc := by
      obtain ⟨i, hi, equal⟩ := read
      apply Or.inl
      by_cases privateStack : i < 56
      · apply Or.inr
        apply privateWritten loc
        exact ⟨i, privateStack, equal.trans (by rw [bStack])⟩
      · apply Or.inl
        apply Or.inr
        apply Or.inr
        apply Or.inr
        refine ⟨i - 56, by change i - 56 < 8; omega, ?_⟩
        rw [equal, bStack]
        have offset : BitVec.ofNat 64 i = 56#64 + BitVec.ofNat 64 (i - 56) := by
          change BitVec.ofNat 64 i = BitVec.ofNat 64 56 + _
          rw [BitVec.ofNat_add_ofNat, Nat.add_sub_of_le (by omega : 56 ≤ i)]
        rw [offset, ← BitVec.add_assoc, BitVec.sub_add_cancel]
        rfl
    exact starts.append (runsBody.append (ReadHistory.from_bounds epilogueTrace completed))
  · have startApart (loc : Val) (saved : SavedStackByte s.regs.rsp loc) : ¬InitialKnown s loc := by
      rintro (input | descriptor | cursor | ret)
      · exact entry.separation.stack (inputExtent s) (by simp) loc saved input
      · exact entry.separation.stack (descriptorExtent s) (by simp) loc saved descriptor
      · exact entry.separation.cursor (stackExtent s) (by simp) loc cursor saved
      · exact entry.separation.stack (returnExtent s) (by simp) loc saved ret
    obtain ⟨learned, startScoped, retained, spillKnown⟩ := prologueScope _ startApart descriptorKnown
    have bodyScoped := (bodyScope learned (fun loc input => retained loc (.inl input))).1
    have returnKnown (loc : Val) (inside : ContainsByte (b.regs.rsp + 56#64) 8 loc) : learned loc := by
      rw [returnAddress] at inside
      exact retained loc (.inr (.inr (.inr inside)))
    obtain ⟨finalKnown, endScoped, endRetains, cursorKnown⟩ := epilogueScope (KnownAfter learned second)
      (fun loc inside => .inl (spillKnown loc (bStack ▸ inside)))
      (fun loc inside => .inl (returnKnown loc inside))
    refine ⟨finalKnown, startScoped.finish (bodyScoped.finish endScoped), ?_, ?_⟩
    · intro loc inside
      exact endRetains loc (.inr (bodyWritten loc inside))
    · intro loc inside
      change ContainsByte s.regs.rdx 8 loc at inside
      rw [← spill] at inside
      exact cursorKnown loc inside

/-- The registered leaf accepts the documented standalone output grant. -/
theorem compress_block_call {ram : UserRAM} {base : Val} {s : Cpu} (entry : CallEntry ram base s) :
    ∃ t bytes n trace, Invocation base s t n trace ∧ n ≤ callRetirementBound (sourceLength s).toNat ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ PreservesCaller s t ∧
      SnappyReference.blockElementsEncoding (callInput s) bytes ∧
      spanBytes t.mem (outputBase s) bytes.size = bytes.toList ∧
      t.mem.readSize .q s.regs.rdx = outputBase s + BitVec.ofNat 64 bytes.size ∧
      (∀ loc, OutsideCallWrites s bytes.size loc → t.mem.read loc = s.mem.read loc) ∧
      DataTrace (CallReadByte s) (CallWriteByte s) trace ∧ ReadHistory (InitialKnown s) trace ∧
      ∃ learned, ScopedInvocation base (InitialKnown s) s t n trace learned ∧
        (∀ loc, ContainsByte (outputBase s) bytes.size loc → learned loc) ∧
        (∀ loc, (cursorExtent s).contains loc → learned loc) := by
  obtain ⟨t, bytes, n, trace, run, cost, live, status, abi, reference, output, cursor, retained,
    access, history, _, known⟩ := compress_block_call_tight entry.tight
  exact ⟨t, bytes, n, trace, run, cost, live, status, abi, reference, output, cursor, retained,
    access.weaken (fun _ read => read) (fun _ write => TightCallWriteByte.widen write), history, known⟩

end Snappy.CompressBlock.X86_64
