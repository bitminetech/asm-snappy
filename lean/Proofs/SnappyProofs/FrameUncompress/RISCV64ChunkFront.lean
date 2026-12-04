import SnappyProofs.FrameUncompress.RISCV64Dispatch
import SnappyProofs.FrameUncompress.RISCV64HeaderGate
import SnappyProofs.FrameUncompress.FramedLoop

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event)

def frontPC (p : Placement) (used produced : Nat) (tag : UInt8) (size : Nat) : Addr :=
  if produced = p.length then p.code + 428#64 else
  if p.bytes.size < used + 4 then p.code + 470#64 else
  if used = 0 ∧ tag.toNat ≠ 255 then p.code + 454#64 else
  if unsupportedTag tag then p.code + 458#64 else
  if p.bytes.size < used + 4 + size then p.code + 470#64 else
  dispatchPC p tag size

def frontTrace (p : Placement) (used produced : Nat) (tag : UInt8) (size : Nat) : List Event :=
  gateTrace p used produced ++
    if produced = p.length ∨ p.bytes.size < used + 4 then [] else
    headerEvents p used ++ firstTagEvents p used ++
      if used = 0 ∧ tag.toNat ≠ 255 then [] else
      typeEvents p ++
        if unsupportedTag tag then [] else
        envelopeEvents p used size ++
          if p.bytes.size < used + 4 + size then [] else dispatchEvents p tag

def FrontKeeps (a b : CPU) : Prop :=
  ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 24 → r ≠ 28 → b.reg r = a.reg r

theorem FrontKeeps.chain {a b c : CPU} (x : FrontKeeps a b) (y : FrontKeeps b c) : FrontKeeps a c :=
  fun r a5 a6 a7 a24 a28 => (y r a5 a6 a7 a24 a28).trans (x r a5 a6 a7 a24 a28)

structure FrontReady (start : Invocation) (before after : Cursor start)
    (used produced : Nat) (tag : UInt8) (size : Nat) : Prop where
  pc : after.cpu.pc = frontPC start.place used produced tag size
  registers : FrontKeeps before.cpu after.cpu
  memory : after.memory = before.memory
  body : produced < start.place.length → used + 4 + size ≤ start.place.bytes.size →
    ¬(used = 0 ∧ tag.toNat ≠ 255) → ¬unsupportedTag tag →
    after.cpu.reg 7 = start.place.data + BitVec.ofNat 64 (used + 4) ∧
    (after.cpu.reg 24).toNat = size ∧ after.cpu.reg 28 = laneWord tag

private theorem listedByte (bytes : ByteArray) {used i : Nat} {layout : List UInt8}
    (listed : remaining bytes used = layout) (small : i < layout.length) (inside : used + i < bytes.size) :
    bytes[used + i]'inside = layout[i]'small := by
  have bound : i < (remaining bytes used).length := by rwa [listed]
  have same : (remaining bytes used)[i]'bound = bytes[used + i]'inside := by
    simp only [remaining, EthLib.Base.toList_eq_data_toList, List.getElem_drop, Array.getElem_toList]
    rfl
  rw [← same]
  simp only [listed]

set_option maxRecDepth 4096 in
theorem chunkFront {start : Invocation} (entry : Entry start) (before : Cursor start)
    {used produced : Nat} (ready : HeaderLoop start before.cpu used produced)
    {tag low mid high : UInt8} {rest : List UInt8}
    (listed : remaining start.place.bytes used = tag :: low :: mid :: high :: rest) :
    let size := (widthWord low mid high).toNat
    ∃ after : Cursor start, Path start.place.code (frontTrace start.place used produced tag size) before.machine after.machine ∧
      FrontReady start before after used produced tag size := by
  let size := (widthWord low mid high).toNat
  change ∃ after : Cursor start, Path start.place.code (frontTrace start.place used produced tag size) before.machine after.machine ∧
    FrontReady start before after used produced tag size
  have length := remainingSize start.place.bytes used
  rw [listed] at length
  simp only [List.length_cons] at length
  have fits : used + 4 ≤ start.place.bytes.size := by omega
  obtain ⟨gated, gate, g, gateMem⟩ := gateReplay entry before ready
  have gateKeeps : FrontKeeps before.cpu gated.cpu := fun r h5 h6 h7 _ _ => g.preserved r h5 h6 h7
  by_cases done : produced = start.place.length
  · refine ⟨gated, ?_, ⟨?_, gateKeeps, gateMem, fun need _ _ _ => False.elim (by omega)⟩⟩
    · simpa [frontTrace, done] using gate
    · simpa [frontPC, gateTarget, done] using g.atTarget
  · have needs : produced < start.place.length := Nat.lt_of_le_of_ne ready.outputBound done
    have short : ¬start.place.bytes.size < used + 4 := by omega
    have atHeader : gated.cpu.pc = start.place.code + 80#64 := by simpa [gateTarget, done, short] using g.atTarget
    have tagAt : start.place.bytes[used]'(by omega) = tag := by
      have nth := listedByte _ listed (i := 0) (by simp) (by omega : used + 0 < start.place.bytes.size)
      exact nth
    have lowAt : start.place.bytes[used + 1]'(by omega) = low :=
      listedByte _ listed (i := 1) (by simp) (by omega)
    have midAt : start.place.bytes[used + 2]'(by omega) = mid :=
      listedByte _ listed (i := 2) (by simp) (by omega)
    have highAt : start.place.bytes[used + 3]'(by omega) = high :=
      listedByte _ listed (i := 3) (by simp) (by omega)
    obtain ⟨header, headers, h, headerMem⟩ := replayHeader entry gated
      ⟨atHeader, g.provided needs fits, fits⟩ tagAt lowAt midAt highAt
    have headerKeeps : FrontKeeps before.cpu header.cpu :=
      gateKeeps.chain (fun r h5 _ _ h24 h28 => h.preserved r h5 h24 h28)
    have usedRead : (header.cpu.reg 22).toNat = used := by
      rw [headerKeeps 22 (by decide) (by decide) (by decide) (by decide) (by decide), ready.usedValue]
    have hdrInput : header.cpu.reg 7 = start.place.data + BitVec.ofNat 64 used :=
      (h.preserved 7 (by decide) (by decide) (by decide)).trans (g.provided needs fits)
    obtain ⟨first, firstPath, firstPC, firstMem, firstRegs⟩ := firstTagReplay entry header h.pc usedRead h.tag
    have firstKeeps : FrontKeeps before.cpu first.cpu := headerKeeps.chain (fun r h5 _ _ _ _ => firstRegs r h5)
    have firstTrace := gate.append (headers.append firstPath)
    have memFirst := firstMem.trans (headerMem.trans gateMem)
    by_cases absent : used = 0 ∧ tag.toNat ≠ 255
    · refine ⟨first, ?_, ⟨?_, firstKeeps, memFirst, fun _ _ yes _ => False.elim (yes absent)⟩⟩
      · simpa only [frontTrace, done, short, or_self, ite_false, ite_eq_left absent, List.append_nil, List.append_assoc]
          using firstTrace
      · rw [frontPC, ite_eq_right done, ite_eq_right short, ite_eq_left absent]
        rwa [ite_eq_left absent] at firstPC
    · have fpc : first.cpu.pc = start.place.code + 120#64 := by simpa [absent] using firstPC
      have ftag := (firstRegs 28 (by decide)).trans h.tag
      obtain ⟨type, typePath, typePC, typeMem, typeRegs⟩ := reject_unskippable entry first fpc ftag
      have typeKeeps : FrontKeeps before.cpu type.cpu := firstKeeps.chain (fun r h5 h6 _ _ _ => typeRegs r h5 h6)
      have memType := typeMem.trans memFirst
      by_cases reserved : unsupportedTag tag
      · refine ⟨type, ?_, ⟨?_, typeKeeps, memType, fun _ _ _ yes => False.elim (yes reserved)⟩⟩
        · simpa only [frontTrace, done, short, or_self, ite_false, ite_eq_right absent, ite_eq_left reserved,
            List.append_nil, List.append_assoc] using firstTrace.append typePath
        · simpa [frontPC, done, short, absent, reserved] using typePC
      · have tpc : type.cpu.pc = start.place.code + 132#64 := by simpa [reserved] using typePC
        have tsize : (type.cpu.reg 24).toNat = size := by rw [typeRegs 24 (by decide) (by decide), firstRegs 24 (by decide), h.width]
        have tin : (type.cpu.reg 18).toNat = start.place.bytes.size := by
          rw [typeKeeps 18 (by decide) (by decide) (by decide) (by decide) (by decide), ready.size]
        have tused : (type.cpu.reg 22).toNat = used := by
          rw [typeKeeps 22 (by decide) (by decide) (by decide) (by decide) (by decide), ready.usedValue]
        obtain ⟨envelope, envPath, envPC, envMem, envRegs, envPointer⟩ := check_envelope entry type tpc tin tused tsize fits
        have envKeeps : FrontKeeps before.cpu envelope.cpu := typeKeeps.chain (fun r h5 _ h7 _ _ => envRegs r h5 h7)
        have memEnv := envMem.trans memType
        have extended := firstTrace.append (typePath.append envPath)
        by_cases crosses : start.place.bytes.size < used + 4 + size
        · refine ⟨envelope, ?_, ⟨?_, envKeeps, memEnv, fun _ enough _ _ => False.elim (by omega)⟩⟩
          · simpa only [frontTrace, done, short, or_self, ite_false, ite_eq_right absent, ite_eq_right reserved,
              ite_eq_left crosses, List.append_nil, List.append_assoc] using extended
          · rw [frontPC, ite_eq_right done, ite_eq_right short, ite_eq_right absent, ite_eq_right reserved, ite_eq_left crosses]
            rwa [ite_eq_left crosses] at envPC
        · have epc : envelope.cpu.pc = start.place.code + 144#64 := by simpa [crosses] using envPC
          have esize : (envelope.cpu.reg 24).toNat = size := by rw [envRegs 24 (by decide) (by decide), tsize]
          have etag := (envRegs 28 (by decide) (by decide)).trans ((typeRegs 28 (by decide) (by decide)).trans ftag)
          obtain ⟨after, dispatch, dpc, dMemory, dRegs⟩ := dispatch_chunk entry envelope epc etag esize
          refine ⟨after, ?_, ⟨?_, envKeeps.chain (fun r h5 _ _ _ _ => dRegs r h5), dMemory.trans memEnv, ?_⟩⟩
          · simpa only [frontTrace, done, short, or_self, ite_false, ite_eq_right absent, ite_eq_right reserved,
              ite_eq_right crosses, List.append_assoc] using extended.append dispatch
          · rw [frontPC, ite_eq_right done, ite_eq_right short, ite_eq_right absent, ite_eq_right reserved, ite_eq_right crosses]
            exact dpc
          · intro _ enough _ _
            refine ⟨?_, ?_, (dRegs 28 (by decide)).trans etag⟩
            · rw [dRegs 7 (by decide), envPointer enough, typeRegs 7 (by decide) (by decide), firstRegs 7 (by decide),
                hdrInput, BitVec.add_assoc, BitVec.ofNat_add]
            · rw [dRegs 24 (by decide), esize]

end Snappy.FrameUncompress.RISCV64
