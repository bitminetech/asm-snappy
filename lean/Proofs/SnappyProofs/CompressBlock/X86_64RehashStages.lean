import SnappyProofs.CompressBlock.X86_64RehashControls
import SnappyProofs.CompressBlock.X86_64RehashSlots
import SnappyProofs.CompressBlock.X86_64ProbeStep

namespace Snappy.CompressBlock.X86_64

open X86

def refreshIndex (word shift : Val) : Val :=
  (hashWord (BitVec.ofNat 32 word.toNat) shift.toNat).zeroExtend 64

def oldRefreshSlot (s : Cpu) : Val :=
  tableEntry s.regs.rsi (refreshIndex (refreshWord s) s.regs.rcx).toNat

def currentRefreshSlot (s : Cpu) : Val :=
  tableEntry s.regs.rsi (refreshIndex (s.regs.rdx >>> (8 : Nat)) s.regs.rcx).toNat

def currentRefreshCandidate (s : Cpu) : Val :=
  s.mem.readSize .w (currentRefreshSlot s)

/-- The oldest dword of the refresh window updates the predecessor
entry for the position immediately before the new scan position. -/
theorem refresh_first {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 488#64) (live : s.ms = none) (shift : s.regs.rcx.toNat < 32) :
    ∃ t trace, Prefix base s t 6 trace ∧ t.rip = base + 512#64 ∧ t.ms = none ∧
      t.regs = ((s.regs.set .rdx (refreshWord s)).set .rax (refreshIndex (refreshWord s) s.regs.rcx)).set .r11 (s.regs.r14 - 1) ∧
      t.mem = s.mem.writeSize .w (oldRefreshSlot s) (Value.trunc .w (s.regs.r14 - 1)) ∧
      DataTrace (ContainsByte (s.regs.r8 + s.regs.r14 - 1#64) 8) (ContainsByte (oldRefreshSlot s) 2) trace := by
  let a := refreshWordLoaded s
  obtain ⟨first, readWindow, aPC, sourceRead⟩ := load_refresh_word image pc live
  obtain ⟨b, second, hashed, bPC, bLive, bMem, bRegs, hashData⟩ :=
    hash_refresh_word (offset := 493) (Or.inl rfl) (s := a) image aPC live shift
  have bImage : ImageLoaded base b.mem := by rw [bMem]; exact image
  obtain ⟨t, third, stored, tPC, tLive, tRegs, tMem, storedData⟩ := refresh_previous_slot bImage bPC bLive
  have address : slotAddress b .rax = oldRefreshSlot s := by
    rw [addressed_entry, bRegs]
    rfl
  refine ⟨t, first ++ (second ++ third), readWindow.append (hashed.append stored), tPC, tLive, ?_, ?_, ?_⟩
  · rw [tRegs, bRegs]
    rfl
  · rw [tMem, address, bMem, bRegs]
    rfl
  · rw [address] at storedData
    exact (sourceRead.weaken (fun _ inside => inside) (fun _ bad => bad.elim)).append
      ((hashData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)).append
        (storedData.weaken (fun _ bad => bad.elim) (fun _ inside => inside)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- The middle dword reads its old predecessor and replaces the current
position's hash slot before the actual source comparison. -/
theorem refresh_second {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 512#64) (live : s.ms = none) (shift : s.regs.rcx.toNat < 32) :
    ∃ t trace, Prefix base s t 6 trace ∧ t.rip = base + 535#64 ∧ t.ms = none ∧
      t.regs = ((s.regs.set .rdx (s.regs.rdx >>> (8 : Nat))).set .rax
        (refreshIndex (s.regs.rdx >>> (8 : Nat)) s.regs.rcx)).set .rdi (currentRefreshCandidate s) ∧
      t.mem = s.mem.writeSize .w (currentRefreshSlot s) (Value.trunc .w s.regs.r14) ∧
      DataTrace (ContainsByte (currentRefreshSlot s) 2) (ContainsByte (currentRefreshSlot s) 2) trace := by
  obtain ⟨a, first, shifted, aPC, aLive, aMem, aRegs, shiftedData⟩ :=
    shift_refresh_window (offset := 512) (Or.inl rfl) image pc live
  have aShift : a.regs.rcx.toNat < 32 := by rw [aRegs]; exact shift
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  obtain ⟨b, second, hashed, bPC, bLive, bMem, bRegs, hashData⟩ :=
    hash_refresh_word (offset := 516) (Or.inr (Or.inl rfl)) aImage aPC aLive aShift
  have aWord : a.regs.rdx = s.regs.rdx >>> (8 : Nat) := by rw [aRegs]; rfl
  have aCount : a.regs.rcx = s.regs.rcx := by rw [aRegs]; rfl
  have hHash : refreshHashValue a = refreshIndex (s.regs.rdx >>> (8 : Nat)) s.regs.rcx := by
    unfold refreshHashValue refreshIndex
    rw [aWord, aCount]
  have bRegs' : b.regs = (s.regs.set .rdx (s.regs.rdx >>> (8 : Nat))).set .rax
      (refreshIndex (s.regs.rdx >>> (8 : Nat)) s.regs.rcx) := by
    rw [bRegs, hHash, aRegs]
  have bImage : ImageLoaded base b.mem := by rwa [bMem]
  obtain ⟨t, third, stored, tPC, tLive, tRegs, tMem, slotData⟩ := refresh_current_slot bImage bPC bLive
  have bAddress : tableEntry b.regs.rsi b.regs.rax.toNat = currentRefreshSlot s := by
    rw [bRegs']
    rfl
  refine ⟨t, first ++ (second ++ third), shifted.append (hashed.append stored), tPC, tLive, ?_, ?_, ?_⟩
  · rw [tRegs, refreshPredecessor_value]
    unfold tableRead
    rw [bAddress, bMem, aMem, bRegs']
    rfl
  · rw [tMem, addressed_entry]
    change b.mem.writeSize .w (tableEntry b.regs.rsi b.regs.rax.toNat) _ = _
    rw [bAddress, bMem, aMem, bRegs']
    rfl
  · rw [addressed_entry] at slotData
    change DataTrace (ContainsByte (tableEntry b.regs.rsi b.regs.rax.toNat) 2)
      (ContainsByte (tableEntry b.regs.rsi b.regs.rax.toNat) 2) third at slotData
    rw [bAddress] at slotData
    exact (shiftedData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)).append
      ((hashData.weaken (fun _ bad => bad.elim) (fun _ bad => bad.elim)).append slotData)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- A failed current-word comparison hashes the last dword of the
loaded window and returns to the linked search reset. -/
theorem refresh_third {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 545#64) (live : s.ms = none) (shift : s.regs.rcx.toNat < 32)
    (canonicalRestart : canonical (base + 121#64) = true) :
    ∃ t trace, Prefix base s t 7 trace ∧ t.rip = base + 121#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs.r15 = refreshIndex (s.regs.rdx >>> (8 : Nat)) s.regs.rcx ∧
      t.regs.r14 = s.regs.r14 + 1 ∧
      (probeSaved t.regs).set .rdx 0 = (probeSaved s.regs).set .rdx 0 ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  obtain ⟨a, first, shifted, aPC, aLive, aMem, aRegs, shiftedData⟩ :=
    shift_refresh_window (offset := 545) (Or.inr rfl) image pc live
  have aShift : a.regs.rcx.toNat < 32 := by rw [aRegs]; exact shift
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  obtain ⟨b, second, hashed, bPC, bLive, bMem, bRegs, hashData⟩ :=
    hash_refresh_word (offset := 549) (Or.inr (Or.inr rfl)) aImage aPC aLive aShift
  have aWord : a.regs.rdx = s.regs.rdx >>> (8 : Nat) := by rw [aRegs]; rfl
  have aCount : a.regs.rcx = s.regs.rcx := by rw [aRegs]; rfl
  have hHash : refreshHashValue a = refreshIndex (s.regs.rdx >>> (8 : Nat)) s.regs.rcx := by
    unfold refreshHashValue refreshIndex
    rw [aWord, aCount]
  have bRegs' : b.regs = (s.regs.set .rdx (s.regs.rdx >>> (8 : Nat))).set .rax
      (refreshIndex (s.regs.rdx >>> (8 : Nat)) s.regs.rcx) := by
    rw [bRegs, hHash, aRegs]
  have bImage : ImageLoaded base b.mem := by rwa [bMem]
  obtain ⟨t, third, reset, tPC, tLive, tMem, tRegs, restartData⟩ :=
    restart_after_refresh bImage bPC bLive canonicalRestart
  refine ⟨t, first ++ (second ++ third), shifted.append (hashed.append reset), tPC, tLive,
    tMem.trans (bMem.trans aMem), ?_, ?_, ?_, shiftedData.append (hashData.append restartData)⟩
  · have bValue : b.regs.rax = refreshIndex (s.regs.rdx >>> (8 : Nat)) s.regs.rcx := by rw [bRegs']; rfl
    rw [tRegs]
    change Value.trunc .d b.regs.rax = _
    rw [bValue]
    apply BitVec.eq_of_toNat_eq
    rw [truncateNat]
    exact Nat.mod_eq_of_lt (by unfold refreshIndex; rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]; exact BitVec.isLt _)
  · rw [tRegs, bRegs']
    rfl
  · rw [tRegs, bRegs']
    rfl

end Snappy.CompressBlock.X86_64
