import SnappyProofs.CompressBlock.X86_64TableProbe
import SnappyProofs.CompressBlock.X86_64NextProbeHash

namespace Snappy.CompressBlock.X86_64

open X86

def probeSlotMemory (s : Cpu) : Mem :=
  s.mem.writeSize .w (slotAddress s .r15) (Value.trunc .w s.regs.r14)

def probePredecessor (s : Cpu) : Val :=
  Value.writeView .d s.regs.rdi (Value.zext .w (s.mem.readSize .w (slotAddress s .r15)))

def probeWord (s : Cpu) (position : Val) : Val :=
  (probeSlotMemory s).readSize .d (s.regs.r8 + position)

def nextProbeIndex (s : Cpu) : Val :=
  (hashWord (BitVec.ofNat 32 (probeWord s s.regs.rbp).toNat) s.regs.rcx.toNat).zeroExtend 64

def probeOutput (s : Cpu) : Regs :=
  ((s.regs.set .rdi (probePredecessor s)).set .r15 (nextProbeIndex s)).set .rax (probeWord s s.regs.r14)

/-- One linked candidate probe replaces its current table slot, hashes
the next source word, then branches on the complete candidate comparison. -/
theorem candidate_probe_body {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 155#64) (live : s.ms = none) (shift : s.regs.rcx.toNat < 32)
    (canonicalLoop : canonical (base + 129#64) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte (slotAddress s .r15) 2 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 9 trace ∧ t.ms = none ∧ t.mem = probeSlotMemory s ∧
      t.regs = probeOutput s ∧
      t.rip = (base + if probeWord s s.regs.r14 = probeWord s (probePredecessor s) then 190#64 else 129#64) ∧
      DataTrace (fun loc => ContainsByte (slotAddress s .r15) 2 loc ∨
        ContainsByte (s.regs.r8 + s.regs.rbp) 4 loc ∨
        ContainsByte (s.regs.r8 + s.regs.r14) 4 loc ∨
        ContainsByte (s.regs.r8 + probePredecessor s) 4 loc)
        (ContainsByte (slotAddress s .r15) 2) trace := by
  let a := afterWriteSlot (afterReadSlot s .r15 5) .r15 .r14 5
  obtain ⟨trace0, replaced, aPC, aLive, aMem, aPred, tableTrace⟩ := probe_replace_slot_observed image pc live
  have aImage : ImageLoaded base a.mem := by
    change ImageLoaded base (probeSlotMemory s)
    exact image_after_slot image disjoint
  have aShift : a.regs.rcx.toNat < 32 := shift
  obtain ⟨b, trace1, hashed, bPC, bLive, bMem, bRegs, hashTrace⟩ :=
    next_probe_hash_observed aImage aPC aLive aShift
  have bImage : ImageLoaded base b.mem := by rw [bMem]; exact aImage
  have bMem' : b.mem = probeSlotMemory s := bMem.trans aMem
  have bRegisters : b.regs =
      ((s.regs.set .rdi (probePredecessor s)).set .rax (nextProbeIndex s)).set .r15 (nextProbeIndex s) := bRegs
  obtain ⟨t, trace2, tested, tLive, tMem, tRegs, tPC, compareTrace⟩ :=
    compare_probe_words_observed bImage bPC bLive canonicalLoop
  have currentWord : sourceWord b .d .r14 = probeWord s s.regs.r14 := by
    rw [sourceWord, bMem', bRegisters]
    rfl
  have priorWord : sourceWord b .d .rdi = probeWord s (probePredecessor s) := by
    rw [sourceWord, bMem', bRegisters]
    rfl
  rw [currentWord, priorWord] at tPC
  refine ⟨t, trace0 ++ (trace1 ++ trace2), replaced.append (hashed.append tested), tLive, tMem.trans bMem', ?_, tPC, ?_⟩
  · rw [tRegs, currentWord, bRegisters]
    rfl
  · change DataTrace (ContainsByte (s.regs.r8 + s.regs.rbp) 4) (fun _ => False) trace1 at hashTrace
    rw [bRegisters] at compareTrace
    change DataTrace (fun loc => ContainsByte (s.regs.r8 + s.regs.r14) 4 loc ∨
      ContainsByte (s.regs.r8 + probePredecessor s) 4 loc) (fun _ => False) trace2 at compareTrace
    exact (tableTrace.weaken (fun _ touch => .inl touch) (fun _ touch => touch)).append
      ((hashTrace.weaken (fun _ touch => .inr (.inl touch)) (fun _ bad => bad.elim)).append
        (compareTrace.weaken (fun _ touch => .inr (.inr touch)) (fun _ bad => bad.elim)))

end Snappy.CompressBlock.X86_64
