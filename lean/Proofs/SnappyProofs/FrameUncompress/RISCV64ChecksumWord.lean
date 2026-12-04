import SnappyProofs.FrameUncompress.RISCV64HeaderRows

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event site)

def checksumLaneOffset (i : Nat) : Nat := 158 + 10 * i

def checksumLaneEvents (p : Placement) (payload i : Nat) : List Event :=
  [site p.code (checksumLaneOffset i) 4 [⟨.read, p.data + BitVec.ofNat 64 (payload + i), 1⟩],
   site p.code (checksumLaneOffset i + 4) 2, site p.code (checksumLaneOffset i + 6) 4]

private theorem checksumLaneRows (i : Fin 4) (positive : i.val ≠ 0) :
    AtRow (checksumLaneOffset i.val) 4 (.LOAD (BitVec.ofNat 12 i.val, .Regidx 7, .Regidx 5, true, 1)) ∧
    AtRow (checksumLaneOffset i.val + 4) 2 (.C_SLLI (BitVec.ofNat 6 (8 * i.val), .Regidx 5)) ∧
    AtRow (checksumLaneOffset i.val + 6) 4 (.RTYPE (.Regidx 5, .Regidx 29, .Regidx 29, .OR)) := by
  have := i.isLt
  have cases : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases cases with h | h | h <;> rw [h] <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem keepsRegister (cpu : CPU) (width : Nat) (r dst : Reg) (word : Addr) (different : r ≠ dst) :
    ((cpu.put dst word).advance width).reg r = cpu.reg r := by
  change (cpu.put dst word).reg r = _
  rw [reg_put, ite_eq_right different]
  split
  · rename_i zero
    subst r
    exact (reg_zero cpu).symm
  · rfl

theorem checksumLaneReplay {start : Invocation} (entry : Entry start) (before : Cursor start) (i : Fin 4)
    (positive : i.val ≠ 0) (payload : Nat) (fits : payload + i.val < start.place.bytes.size)
    (pc : before.cpu.pc = start.place.code + BitVec.ofNat 64 (checksumLaneOffset i.val))
    (pointer : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 payload) :
    ∃ after : Cursor start, Path start.place.code (checksumLaneEvents start.place payload i.val)
      before.machine after.machine ∧
      after.cpu.pc = start.place.code + BitVec.ofNat 64 (checksumLaneOffset (i.val + 1)) ∧
      after.cpu.reg 29 = before.cpu.reg 29 ||| (laneWord (start.place.bytes[payload + i.val]'fits) <<< (8 * i.val)) ∧
      (∀ r : Reg, r ≠ 5 → r ≠ 29 → after.cpu.reg r = before.cpu.reg r) ∧
      after.memory = before.memory := by
  obtain ⟨r0, r1, r2⟩ := checksumLaneRows i positive
  obtain ⟨a, s0, v0, m0⟩ := headerByte entry before 5 r0 pc pointer i.isLt fits
  have apc : a.cpu.pc = start.place.code + BitVec.ofNat 64 (checksumLaneOffset i.val + 4) :=
    advancedPC (offset := checksumLaneOffset i.val) (width := 4) pc (by rw [v0]; rfl)
  obtain ⟨b, s1, v1, m1⟩ := slliRow entry a 5 _ r1 apc
  have bpc : b.cpu.pc = start.place.code + BitVec.ofNat 64 (checksumLaneOffset i.val + 6) :=
    advancedPC (offset := checksumLaneOffset i.val + 4) (width := 2) apc (by rw [v1]; rfl)
  obtain ⟨c, s2, v2, m2⟩ := orRow entry b 29 29 5 r2 bpc
  have cpc : c.cpu.pc = start.place.code + BitVec.ofNat 64 (checksumLaneOffset i.val + 6 + 4) :=
    advancedPC (offset := checksumLaneOffset i.val + 6) (width := 4) bpc (by rw [v2]; rfl)
  have advance : checksumLaneOffset i.val + 6 + 4 = checksumLaneOffset (i.val + 1) := by
    simp only [checksumLaneOffset]
    omega
  refine ⟨c, Path.step s0 (Path.step s1 (Path.step s2 (.done _))), advance ▸ cpc, ?_, ?_,
    m2.trans (m1.trans m0)⟩
  · have acc : b.cpu.reg 29 = before.cpu.reg 29 := by
      rw [v1, keepsRegister _ _ _ _ _ (by decide), v0, keepsRegister _ _ _ _ _ (by decide)]
    have shift : (BitVec.ofNat 6 (8 * i.val)).toNat = 8 * i.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    have lane : b.cpu.reg 5 = laneWord (start.place.bytes[payload + i.val]'fits) <<< (8 * i.val) := by
      rw [v1]
      change a.cpu.reg 5 <<< _ = _
      rw [v0, shift]
      rfl
    rw [v2]
    change b.cpu.reg 29 ||| b.cpu.reg 5 = _
    rw [acc, lane]
  · intro r h5 h29
    rw [v2, keepsRegister _ _ _ _ _ h29, v1, keepsRegister _ _ _ _ _ h5, v0, keepsRegister _ _ _ _ _ h5]

def checksumWord (a b c d : UInt8) : Addr :=
  ((laneWord a ||| (laneWord b <<< 8)) ||| (laneWord c <<< 16)) ||| (laneWord d <<< 24)

def checksumWordEvents (p : Placement) (payload : Nat) : List Event :=
  [site p.code 164 4 [⟨.read, p.data + BitVec.ofNat 64 payload, 1⟩]] ++
    checksumLaneEvents p payload 1 ++ checksumLaneEvents p payload 2 ++ checksumLaneEvents p payload 3

set_option maxRecDepth 4096 in
theorem checksumWordReplay {start : Invocation} (entry : Entry start) (before : Cursor start)
    {payload : Nat} (fits : payload + 4 ≤ start.place.bytes.size)
    (pc : before.cpu.pc = start.place.code + 164#64)
    (ptr : before.cpu.reg 7 = start.place.data + BitVec.ofNat 64 payload) :
    ∃ after : Cursor start, Path start.place.code (checksumWordEvents start.place payload) before.machine after.machine ∧
      after.cpu.pc = start.place.code + 198#64 ∧
      after.cpu.reg 29 = checksumWord (start.place.bytes[payload]'(by omega))
        (start.place.bytes[payload + 1]'(by omega)) (start.place.bytes[payload + 2]'(by omega))
        (start.place.bytes[payload + 3]'(by omega)) ∧
      (∀ r : Reg, r ≠ 5 → r ≠ 29 → after.cpu.reg r = before.cpu.reg r) ∧
      after.memory = before.memory := by
  let row : AtRow 164 4 (.LOAD (0, .Regidx 7, .Regidx 29, true, 1)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, t0, aView, aMem⟩ := headerByte entry before (i := 0) 29 row pc ptr (by decide) (by omega)
  simp only [Nat.add_zero] at t0 aView
  have aPC : a.cpu.pc = start.place.code + 168#64 :=
    advancedPC (offset := 164) (width := 4) pc (by rw [aView]; rfl)
  have aPtr : a.cpu.reg 7 = start.place.data + BitVec.ofNat 64 payload := by
    rw [aView, keepsRegister _ _ _ _ _ (by decide), ptr]
  obtain ⟨b, t1, bPC, bWord, bRegs, bMem⟩ :=
    checksumLaneReplay entry a 1 (by decide) payload (by omega) aPC aPtr
  have bPtr := (bRegs 7 (by decide) (by decide)).trans aPtr
  obtain ⟨c, t2, cPC, cWord, cRegs, cMem⟩ :=
    checksumLaneReplay entry b 2 (by decide) payload (by omega) bPC bPtr
  have cPtr := (cRegs 7 (by decide) (by decide)).trans bPtr
  obtain ⟨d, t3, dPC, dWord, dRegs, dMem⟩ :=
    checksumLaneReplay entry c 3 (by decide) payload (by omega) cPC cPtr
  have aWord : a.cpu.reg 29 = laneWord (start.place.bytes[payload]'(by omega)) := by rw [aView]; rfl
  refine ⟨d, ((Path.step t0 (.done _)).append t1).append t2 |>.append t3, dPC,
    ?_, ?_, dMem.trans (cMem.trans (bMem.trans aMem))⟩
  · rw [dWord, cWord, bWord, aWord]
    rfl
  · intro r h5 h29
    rw [dRegs r h5 h29, cRegs r h5 h29, bRegs r h5 h29, aView, keepsRegister _ _ _ _ _ h29]

end Snappy.FrameUncompress.RISCV64
