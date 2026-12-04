import SnappyModels.ReadLengthX86Trace
import SnappyProofs.ReadLength.X86_64Functional

namespace Snappy.ReadLength.X86_64
open X86

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def exactSite (offset : Nat) : Site :=
  (siteAt offset).getD ⟨offset, [], ⟨.ret, 0⟩⟩

def exactInstruction (offset : Nat) (instr : Instr) : Prop :=
  siteAt offset = some (exactSite offset) ∧ (exactSite offset).offset = offset ∧
    (exactSite offset).instruction = instr

instance (offset : Nat) (instr : Instr) : Decidable (exactInstruction offset instr) :=
  inferInstanceAs (Decidable (siteAt offset = some (exactSite offset) ∧
    (exactSite offset).offset = offset ∧ (exactSite offset).instruction = instr))

private theorem effectAt0 (s : Cpu) :
    (exactSite 0).accesses s =
      instrAccesses expected[0]! 3 s := by
  have instr : (exactSite 0).instruction = expected[0]! := by decide +kernel
  have bytes : (exactSite 0).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt3 (s : Cpu) :
    (exactSite 3).accesses s =
      instrAccesses expected[1]! 4 s := by
  have instr : (exactSite 3).instruction = expected[1]! := by decide +kernel
  have bytes : (exactSite 3).bytes.length = 4 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt7 (s : Cpu) :
    (exactSite 7).accesses s =
      instrAccesses expected[2]! 3 s := by
  have instr : (exactSite 7).instruction = expected[2]! := by decide +kernel
  have bytes : (exactSite 7).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt10 (s : Cpu) :
    (exactSite 10).accesses s =
      instrAccesses expected[3]! 2 s := by
  have instr : (exactSite 10).instruction = expected[3]! := by decide +kernel
  have bytes : (exactSite 10).bytes.length = 2 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt12 (s : Cpu) :
    (exactSite 12).accesses s =
      instrAccesses expected[4]! 3 s := by
  have instr : (exactSite 12).instruction = expected[4]! := by decide +kernel
  have bytes : (exactSite 12).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt15 (s : Cpu) :
    (exactSite 15).accesses s =
      instrAccesses expected[5]! 3 s := by
  have instr : (exactSite 15).instruction = expected[5]! := by decide +kernel
  have bytes : (exactSite 15).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt18 (s : Cpu) :
    (exactSite 18).accesses s =
      instrAccesses expected[6]! 2 s := by
  have instr : (exactSite 18).instruction = expected[6]! := by decide +kernel
  have bytes : (exactSite 18).bytes.length = 2 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt20 (s : Cpu) :
    (exactSite 20).accesses s =
      instrAccesses expected[7]! 5 s := by
  have instr : (exactSite 20).instruction = expected[7]! := by decide +kernel
  have bytes : (exactSite 20).bytes.length = 5 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt25 (s : Cpu) :
    (exactSite 25).accesses s =
      instrAccesses expected[8]! 3 s := by
  have instr : (exactSite 25).instruction = expected[8]! := by decide +kernel
  have bytes : (exactSite 25).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt28 (s : Cpu) :
    (exactSite 28).accesses s =
      instrAccesses expected[9]! 3 s := by
  have instr : (exactSite 28).instruction = expected[9]! := by decide +kernel
  have bytes : (exactSite 28).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt31 (s : Cpu) :
    (exactSite 31).accesses s =
      instrAccesses expected[10]! 2 s := by
  have instr : (exactSite 31).instruction = expected[10]! := by decide +kernel
  have bytes : (exactSite 31).bytes.length = 2 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt33 (s : Cpu) :
    (exactSite 33).accesses s =
      instrAccesses expected[11]! 3 s := by
  have instr : (exactSite 33).instruction = expected[11]! := by decide +kernel
  have bytes : (exactSite 33).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt36 (s : Cpu) :
    (exactSite 36).accesses s =
      instrAccesses expected[12]! 2 s := by
  have instr : (exactSite 36).instruction = expected[12]! := by decide +kernel
  have bytes : (exactSite 36).bytes.length = 2 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt38 (s : Cpu) :
    (exactSite 38).accesses s =
      instrAccesses expected[13]! 3 s := by
  have instr : (exactSite 38).instruction = expected[13]! := by decide +kernel
  have bytes : (exactSite 38).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt41 (s : Cpu) :
    (exactSite 41).accesses s =
      instrAccesses expected[14]! 4 s := by
  have instr : (exactSite 41).instruction = expected[14]! := by decide +kernel
  have bytes : (exactSite 41).bytes.length = 4 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt45 (s : Cpu) :
    (exactSite 45).accesses s =
      instrAccesses expected[15]! 3 s := by
  have instr : (exactSite 45).instruction = expected[15]! := by decide +kernel
  have bytes : (exactSite 45).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt48 (s : Cpu) :
    (exactSite 48).accesses s =
      instrAccesses expected[16]! 3 s := by
  have instr : (exactSite 48).instruction = expected[16]! := by decide +kernel
  have bytes : (exactSite 48).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt51 (s : Cpu) :
    (exactSite 51).accesses s =
      instrAccesses expected[17]! 5 s := by
  have instr : (exactSite 51).instruction = expected[17]! := by decide +kernel
  have bytes : (exactSite 51).bytes.length = 5 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt56 (s : Cpu) :
    (exactSite 56).accesses s =
      instrAccesses expected[18]! 2 s := by
  have instr : (exactSite 56).instruction = expected[18]! := by decide +kernel
  have bytes : (exactSite 56).bytes.length = 2 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt58 (s : Cpu) :
    (exactSite 58).accesses s =
      instrAccesses expected[19]! 3 s := by
  have instr : (exactSite 58).instruction = expected[19]! := by decide +kernel
  have bytes : (exactSite 58).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt61 (s : Cpu) :
    (exactSite 61).accesses s =
      instrAccesses expected[20]! 2 s := by
  have instr : (exactSite 61).instruction = expected[20]! := by decide +kernel
  have bytes : (exactSite 61).bytes.length = 2 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt63 (s : Cpu) :
    (exactSite 63).accesses s =
      instrAccesses expected[21]! 3 s := by
  have instr : (exactSite 63).instruction = expected[21]! := by decide +kernel
  have bytes : (exactSite 63).bytes.length = 3 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt66 (s : Cpu) :
    (exactSite 66).accesses s =
      instrAccesses expected[22]! 4 s := by
  have instr : (exactSite 66).instruction = expected[22]! := by decide +kernel
  have bytes : (exactSite 66).bytes.length = 4 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt70 (s : Cpu) :
    (exactSite 70).accesses s =
      instrAccesses expected[23]! 2 s := by
  have instr : (exactSite 70).instruction = expected[23]! := by decide +kernel
  have bytes : (exactSite 70).bytes.length = 2 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt72 (s : Cpu) :
    (exactSite 72).accesses s =
      instrAccesses expected[24]! 1 s := by
  have instr : (exactSite 72).instruction = expected[24]! := by decide +kernel
  have bytes : (exactSite 72).bytes.length = 1 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt73 (s : Cpu) :
    (exactSite 73).accesses s =
      instrAccesses expected[25]! 5 s := by
  have instr : (exactSite 73).instruction = expected[25]! := by decide +kernel
  have bytes : (exactSite 73).bytes.length = 5 := by decide +kernel
  rw [Site.accesses, instr, bytes]

private theorem effectAt78 (s : Cpu) :
    (exactSite 78).accesses s =
      instrAccesses expected[26]! 1 s := by
  have instr : (exactSite 78).instruction = expected[26]! := by decide +kernel
  have bytes : (exactSite 78).bytes.length = 1 := by decide +kernel
  rw [Site.accesses, instr, bytes]

theorem fetched_offset {base : Val} {offset : Nat} {instr : Instr} {s t : Cpu}
    (known : exactInstruction offset instr) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (within : offset < 2 ^ 64)
    (live : s.ms = none) (live' : t.ms = none) (compute : step instr s = t) :
    Retirement base ((exactSite offset).accesses s) s t := by
  obtain ⟨placement, ofst, operation⟩ := known
  have fetched : fetch base s = some (exactSite offset) :=
    fetched_at (by rwa [ofst]) image (by rwa [ofst]) (by rwa [ofst])
  exact ⟨_, fetched, operation.symm ▸ compute, rfl, live, live'⟩

def fetchEvent (base : Val) (offset width : Nat) : List Access :=
  [⟨.fetch, base + BitVec.ofNat 64 offset, width⟩]

def entryEvents (base src : Val) : List (List Access) := [
  fetchEvent base 0 3 ++ [⟨.read, src, 8⟩],
  fetchEvent base 3 4 ++ [⟨.read, src + 8#64, 8⟩],
  fetchEvent base 7 3, fetchEvent base 10 2, fetchEvent base 12 3
]

private theorem mov_load (s : Cpu) (r : GPR) (displacement : Val) (size : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg r) (mem .rdi displacement), size⟩ s =
      (s.setReg .q r (s.mem.readSize .q (s.regs.rdi + displacement))).setRip
        (s.rip + BitVec.ofNat 64 size) := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, mem, Ea.addr, Ea.offset, Regs.get]

private theorem xor_zero_exec (s : Cpu) (r : GPR) (size : Nat) (live : s.ms = none) :
    step (zeroReg r size) s =
      (((s.undefBit.2).setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d r 0).setRip
        (s.rip + BitVec.ofNat 64 size) := by
  have z : Value.trunc .d 0#64 = 0#64 := by decide +kernel
  simp [zeroReg, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Value.writeView, z]

/-- Fetch the two descriptor loads and the three initializations. -/
theorem enter_fetched {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base) (live : s.ms = none) :
    Path base (entryEvents base s.regs.rdi) s (entered s) := by
  let a := step loadPointer s
  let b := step loadCount a
  let c := step (zeroReg .r8 3) b
  let d := step (zeroReg .rcx 2) c
  let e := step (zeroReg .r9 3) d
  have aExec : a = (s.setReg .q .rdx (s.mem.readSize .q s.regs.rdi)).setRip (s.rip + 3#64) := by
    change step loadPointer s = _
    have eval := mov_load s .rdx 0#64 3 live
    change step loadPointer s = _ at eval
    rw [BitVec.add_zero] at eval
    exact eval
  have aLive : a.ms = none := by rw [aExec]; exact live
  have bExec : b = (a.setReg .q .r10 (a.mem.readSize .q (a.regs.rdi + 8#64))).setRip (a.rip + 4#64) :=
    mov_load a .r10 8 4 aLive
  have bLive : b.ms = none := by rw [bExec]; exact aLive
  have cExec := xor_zero_exec b .r8 3 bLive
  have cLive : c.ms = none := by change (step (zeroReg .r8 3) b).ms = none; rw [cExec]; exact bLive
  have dExec := xor_zero_exec c .rcx 2 cLive
  have dLive : d.ms = none := by change (step (zeroReg .rcx 2) c).ms = none; rw [dExec]; exact cLive
  have eExec := xor_zero_exec d .r9 3 dLive
  have eLive : e.ms = none := by change (step (zeroReg .r9 3) d).ms = none; rw [eExec]; exact dLive
  have aPc : a.rip = base + 3#64 := by rw [aExec]; change s.rip + 3#64 = _; rw [pc]
  have bPc : b.rip = base + 7#64 := by
    rw [bExec]; change a.rip + 4#64 = _; rw [aPc, BitVec.add_assoc]; rfl
  have cPc : c.rip = base + 10#64 := by
    change (step (zeroReg .r8 3) b).rip = _; rw [cExec]
    change b.rip + 3#64 = _; rw [bPc, BitVec.add_assoc]; rfl
  have dPc : d.rip = base + 12#64 := by
    change (step (zeroReg .rcx 2) c).rip = _; rw [dExec]
    change c.rip + 2#64 = _; rw [cPc, BitVec.add_assoc]; rfl
  have aMem : a.mem = s.mem := by rw [aExec]; rfl
  have bMem : b.mem = s.mem := by rw [bExec]; exact aMem
  have cMem : c.mem = s.mem := by change (step (zeroReg .r8 3) b).mem = _; rw [cExec]; exact bMem
  have dMem : d.mem = s.mem := by change (step (zeroReg .rcx 2) c).mem = _; rw [dExec]; exact cMem
  have one : Retirement base ((exactSite 0).accesses s) s a :=
    fetched_offset (by decide +kernel : exactInstruction 0 loadPointer) image (by simpa using pc)
      (by decide) live aLive rfl
  have two : Retirement base ((exactSite 3).accesses a) a b :=
    fetched_offset (by decide +kernel : exactInstruction 3 loadCount) (aMem ▸ image) aPc
      (by decide) aLive bLive rfl
  have three : Retirement base ((exactSite 7).accesses b) b c :=
    fetched_offset (by decide +kernel : exactInstruction 7 (zeroReg .r8 3)) (bMem ▸ image) bPc
      (by decide) bLive cLive rfl
  have four : Retirement base ((exactSite 10).accesses c) c d :=
    fetched_offset (by decide +kernel : exactInstruction 10 (zeroReg .rcx 2)) (cMem ▸ image) cPc
      (by decide) cLive dLive rfl
  have five : Retirement base ((exactSite 12).accesses d) d e :=
    fetched_offset (by decide +kernel : exactInstruction 12 (zeroReg .r9 3)) (dMem ▸ image) dPc
      (by decide) dLive eLive rfl
  have descriptor : a.regs.rdi = s.regs.rdi := by rw [aExec]; rfl
  have event0 : (exactSite 0).accesses s = fetchEvent base 0 3 ++ [⟨.read, s.regs.rdi, 8⟩] := by
    rw [effectAt0]
    simp [instrAccesses, expected, loadPointer, mem, Ea.addr, Ea.offset, Regs.get, pc, fetchEvent]
  have event1 : (exactSite 3).accesses a = fetchEvent base 3 4 ++ [⟨.read, s.regs.rdi + 8#64, 8⟩] := by
    rw [effectAt3]
    simp [instrAccesses, expected, loadCount, mem, Ea.addr, Ea.offset, Regs.get, aPc, descriptor, fetchEvent]
  have event2 : (exactSite 7).accesses b = fetchEvent base 7 3 := by rw [effectAt7]; change ([⟨.fetch, b.rip, 3⟩] : List Access) = _; rw [bPc]; rfl
  have event3 : (exactSite 10).accesses c = fetchEvent base 10 2 := by rw [effectAt10]; change ([⟨.fetch, c.rip, 2⟩] : List Access) = _; rw [cPc]; rfl
  have event4 : (exactSite 12).accesses d = fetchEvent base 12 3 := by rw [effectAt12]; change ([⟨.fetch, d.rip, 3⟩] : List Access) = _; rw [dPc]; rfl
  rw [event0] at one
  rw [event1] at two
  rw [event2] at three
  rw [event3] at four
  rw [event4] at five
  exact .step one (.step two (.step three (.step four (.step five (.refl _)))))


/-- The compare and range branch fetch at the actual RIP and emit no data
access. This proof covers either unsigned branch outcome. -/
theorem bounds_fetched {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 15#64)
    (target : canonical (base + 73#64) = true) :
    Path base [fetchEvent base 15 3, fetchEvent base 18 2] s (checked s) := by
  let compared := step (cmpReg .q .r9 .r10 3) s
  have compareEval : compared = (s.setFlags (Flags.sub .q s.regs.r9 s.regs.r10 s.flags)).setRip
      (s.rip + 3#64) := by
    simp [compared, cmpReg, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get]
  have compareLive : compared.ms = none := by rw [compareEval]; exact live
  have compareMem : compared.mem = s.mem := by rw [compareEval]; rfl
  have comparePC : compared.rip = base + 18#64 := by
    rw [compareEval]
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have resultLive : (checked s).ms = none :=
    (bounds_effect s live (by rw [pc, BitVec.add_assoc]; exact target)).2.2.2
  have first := fetched_offset (by decide +kernel : exactInstruction 15 (cmpReg .q .r9 .r10 3))
    loaded pc (by decide) live compareLive (show step (cmpReg .q .r9 .r10 3) s = compared from rfl)
  have second := fetched_offset (by decide +kernel : exactInstruction 18 ⟨.jcc .ae 53, 2⟩)
    (compareMem ▸ loaded) comparePC (by decide) compareLive resultLive
    (show step ⟨.jcc .ae 53, 2⟩ compared = checked s from rfl)
  have site1 : (exactSite 15).accesses s = fetchEvent base 15 3 := by
    rw [effectAt15]; change ([⟨.fetch, s.rip, 3⟩] : List Access) = _
    rw [pc]
    rfl
  have site2 : (exactSite 18).accesses compared = fetchEvent base 18 2 := by
    rw [effectAt18]; change ([⟨.fetch, compared.rip, 2⟩] : List Access) = _
    rw [comparePC]
    rfl
  rw [site1] at first
  rw [site2] at second
  exact .step first (.step second (.refl _))

/-- The fetched MOVZX only reads the indexed byte. -/
theorem byte_fetched {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 20#64) :
    Path base [fetchEvent base 20 5 ++ [⟨.read, s.regs.rdx + s.regs.r9, 1⟩]]
      s (step loadByte s) := by
  have exec := fetched_offset (by decide +kernel : exactInstruction 20 loadByte) loaded pc
    (by decide) live (byte_effect s live).2.2.2 (show step loadByte s = step loadByte s from rfl)
  have observed : (exactSite 20).accesses s =
      fetchEvent base 20 5 ++ [⟨.read, s.regs.rdx + s.regs.r9, 1⟩] := by
    rw [effectAt20]
    change ([⟨.fetch, s.rip, 5⟩,
      ⟨.read, ({base := some .rdx, index := some .r9} : Ea).addr s (s.rip + 5#64), 1⟩] : List Access) = _
    simp [fetchEvent, pc, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  rw [observed] at exec
  exact .step exec (.refl _)



private theorem pure_fetched {base : Val} {s t : Cpu} {offset width : Nat} {ins : Instr}
    (known : exactInstruction offset ins) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (ms : s.ms = none) (ms' : t.ms = none) (evaluated : step ins s = t)
    (access : (exactSite offset).accesses s = [⟨.fetch, s.rip, width⟩]) :
    Retirement base (fetchEvent base offset width) s t := by
  have retired := fetched_offset known image pc fits ms ms' evaluated
  rw [access, pc] at retired
  exact retired

private theorem compare_imm (s : Cpu) (r : GPR) (imm : Val) (size : Nat)
    (live : s.ms = none) :
    step (cmpExpected r imm size) s =
      (s.setFlags (Flags.sub .d (s.getReg .d r) (Value.trunc .d imm) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 size) := by
  simp [cmpExpected, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setFlags, Cpu.setRip]

theorem increment_fetched {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 25#64) :
    Path base [fetchEvent base 25 3] s (bumped s) := by
  have retired := pure_fetched (by decide +kernel : exactInstruction 25 increment)
    loaded pc (by decide) live (increment_effect s live).2.2.2
    (show step increment s = bumped s from rfl) (by rw [effectAt25]; rfl)
  exact .step retired (.refl _)

theorem fifth_fetched {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 28#64)
    (bounded : s.regs.rcx.toNat < 2 ^ 32) (target : canonical (base + 38#64) = true) :
    Path base [fetchEvent base 28 3, fetchEvent base 31 2] s (checkFifth s) := by
  let a := step (cmpExpected .rcx 28 3) s
  have arithmetic := compare_imm s .rcx 28 3 live
  have aPC : a.rip = base + 31#64 := by
    change (step (cmpExpected .rcx 28 3) s).rip = _
    rw [arithmetic]
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have aMem : a.mem = s.mem := by change (step (cmpExpected .rcx 28 3) s).mem = _; rw [arithmetic]; rfl
  have aLive : a.ms = none := by
    change (step (cmpExpected .rcx 28 3) s).ms = none; rw [arithmetic]; exact live
  have endLive := (check_fifth s live bounded (by rw [pc, BitVec.add_assoc]; exact target)).2.2.2
  have first := pure_fetched (by decide +kernel : exactInstruction 28 (cmpExpected .rcx 28 3))
    loaded pc (by decide) live aLive (show step (cmpExpected .rcx 28 3) s = a from rfl) (by rw [effectAt28]; rfl)
  have second := pure_fetched (by decide +kernel : exactInstruction 31 ⟨.jcc .ne 5, 2⟩)
    (aMem ▸ loaded) aPC (by decide) aLive endLive (show step ⟨.jcc .ne 5, 2⟩ a = checkFifth s from rfl) (by rw [effectAt31]; rfl)
  exact .step first (.step second (.refl _))

theorem overflow_fetched {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 33#64)
    (bounded : s.regs.rax.toNat < 2 ^ 32) (target : canonical (base + 73#64) = true) :
    Path base [fetchEvent base 33 3, fetchEvent base 36 2] s (checkOverflow s) := by
  let a := step (cmpExpected .rax 16 3) s
  have arithmetic := compare_imm s .rax 16 3 live
  have aPC : a.rip = base + 36#64 := by
    change (step (cmpExpected .rax 16 3) s).rip = _
    rw [arithmetic]
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have aMem : a.mem = s.mem := by change (step (cmpExpected .rax 16 3) s).mem = _; rw [arithmetic]; rfl
  have aLive : a.ms = none := by
    change (step (cmpExpected .rax 16 3) s).ms = none; rw [arithmetic]; exact live
  have endLive := (check_overflow s live bounded (by rw [pc, BitVec.add_assoc]; exact target)).2.2.2
  have first := pure_fetched (by decide +kernel : exactInstruction 33 (cmpExpected .rax 16 3))
    loaded pc (by decide) live aLive (show step (cmpExpected .rax 16 3) s = a from rfl) (by rw [effectAt33]; rfl)
  have second := pure_fetched (by decide +kernel : exactInstruction 36 ⟨.jcc .ae 35, 2⟩)
    (aMem ▸ loaded) aPC (by decide) aLive endLive (show step ⟨.jcc .ae 35, 2⟩ a = checkOverflow s from rfl) (by rw [effectAt36]; rfl)
  exact .step first (.step second (.refl _))

theorem retry_fetched {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 51#64)
    (bounded : s.regs.rax.toNat < 2 ^ 32) (target : canonical (base + 63#64) = true) :
    Path base [fetchEvent base 51 5, fetchEvent base 56 2] s (checkContinue s) := by
  let a := step (cmpExpected .rax 128 5) s
  have arithmetic := compare_imm s .rax 128 5 live
  have aPC : a.rip = base + 56#64 := by
    change (step (cmpExpected .rax 128 5) s).rip = _
    rw [arithmetic]
    change s.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have aMem : a.mem = s.mem := by change (step (cmpExpected .rax 128 5) s).mem = _; rw [arithmetic]; rfl
  have aLive : a.ms = none := by
    change (step (cmpExpected .rax 128 5) s).ms = none; rw [arithmetic]; exact live
  have endLive := (check_continue s live bounded (by rw [pc, BitVec.add_assoc]; exact target)).2.2.2
  have first := pure_fetched (by decide +kernel : exactInstruction 51 (cmpExpected .rax 128 5))
    loaded pc (by decide) live aLive (show step (cmpExpected .rax 128 5) s = a from rfl) (by rw [effectAt51]; rfl)
  have second := pure_fetched (by decide +kernel : exactInstruction 56 ⟨.jcc .b 5, 2⟩)
    (aMem ▸ loaded) aPC (by decide) aLive endLive (show step ⟨.jcc .b 5, 2⟩ a = checkContinue s from rfl) (by rw [effectAt56]; rfl)
  exact .step first (.step second (.refl _))



theorem accumulate_fetched {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 38#64)
    (byte : s.regs.rax.toNat < 256) (small : s.regs.rcx.toNat < 64) :
    Path base [fetchEvent base 38 3, fetchEvent base 41 4, fetchEvent base 45 3,
      fetchEvent base 48 3] s (accumulate s) := by
  let copy := step copyPayload s
  have copied : copy = (s.setReg .d .r11 (s.getReg .d .rax)).setRip (s.rip + 3#64) := by
    simp [copy, copyPayload, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have copyPC : copy.rip = base + 41#64 := by
    rw [copied]; change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have copyLive : copy.ms = none := by rw [copied]; exact live
  have copyMem : copy.mem = s.mem := by rw [copied]; rfl
  let masked := maskPart s
  obtain ⟨_, _, sameShift, _, _, _, _, _, _, maskPC, maskMem, maskLive⟩ :=
    mask_effect s live byte
  have maskPc : masked.rip = base + 45#64 := by rw [maskPC, pc, BitVec.add_assoc]; rfl
  let shifted := step shiftPayload masked
  obtain ⟨_, _, _, _, _, _, _, _, _, shPC, shMem, shLive⟩ :=
    variable_shift masked maskLive (by rw [sameShift]; exact small)
  have shPc : shifted.rip = base + 48#64 := by rw [shPC, maskPc, BitVec.add_assoc]; rfl
  have merged := merge_effect shifted shLive
  have mergedLive : (accumulate s).ms = none :=
    merged.2.2.2.2.2.2.2.2.2.2
  have p1 := pure_fetched (by decide +kernel : exactInstruction 38 copyPayload)
    loaded pc (by decide) live copyLive (show step copyPayload s = copy from rfl) (by rw [effectAt38]; rfl)
  have p2 := pure_fetched (by decide +kernel : exactInstruction 41 maskPayload)
    (copyMem ▸ loaded) copyPC (by decide) copyLive maskLive
    (show step maskPayload copy = masked from rfl) (by rw [effectAt41]; rfl)
  have p3 := pure_fetched (by decide +kernel : exactInstruction 45 shiftPayload)
    (maskMem ▸ loaded) maskPc (by decide) maskLive shLive
    (show step shiftPayload masked = shifted from rfl) (by rw [effectAt45]; rfl)
  have p4 := pure_fetched (by decide +kernel : exactInstruction 48 mergePayload)
    ((shMem.trans maskMem) ▸ loaded) shPc (by decide) shLive mergedLive
    (show step mergePayload shifted = accumulate s from rfl) (by rw [effectAt48]; rfl)
  exact .step p1 (.step p2 (.step p3 (.step p4 (.refl _))))

theorem retry_back_fetched {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 58#64)
    (small : s.regs.rcx.toNat < 57) (target : canonical (base + 15#64) = true) :
    Path base [fetchEvent base 58 3, fetchEvent base 61 2] s (shiftMore s) := by
  let moved := step advanceShift s
  have added : moved =
      ((s.setFlags (Flags.add .d (s.getReg .d .rcx) 7 s.flags)).setReg .d .rcx
        (Flags.addResult .d (s.getReg .d .rcx) 7)).setRip (s.rip + 3#64) := by
    have seven : Value.trunc .d 7#64 = 7#64 := by decide +kernel
    simp [moved, advanceShift, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, seven]
  have aPC : moved.rip = base + 61#64 := by rw [added]; change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have aMem : moved.mem = s.mem := by rw [added]; rfl
  have aLive : moved.ms = none := by rw [added]; exact live
  have backCanon : canonical (s.rip + (-43#64)) = true := by
    rw [pc, BitVec.add_assoc]
    exact target
  have finalLive := (back_edge s live small backCanon).2.2.2
  have first := pure_fetched (by decide +kernel : exactInstruction 58 advanceShift)
    loaded pc (by decide) live aLive (show step advanceShift s = moved from rfl) (by rw [effectAt58]; rfl)
  have second := pure_fetched (by decide +kernel : exactInstruction 61 ⟨.jmp (.rel (-48)), 2⟩)
    (aMem ▸ loaded) aPC (by decide) aLive finalLive
    (show step ⟨.jmp (.rel (-48)), 2⟩ moved = shiftMore s from rfl) (by rw [effectAt61]; rfl)
  exact .step first (.step second (.refl _))



def pureEvents (base : Val) (ranges : List (Nat × Nat)) : List (List Access) :=
  ranges.map (fun (off, width) => fetchEvent base off width)

/-- The public event sequence of one candidate preamble group. -/
def groupEvents (base source : Val) (offset shift : Nat) (byte : Option UInt8) : List (List Access) :=
  pureEvents base [(15, 3), (18, 2)] ++
  match byte with
  | none => []
  | some byte =>
    [fetchEvent base 20 5 ++ [⟨.read, source + BitVec.ofNat 64 offset, 1⟩]] ++
    pureEvents base [(25, 3), (28, 3), (31, 2)] ++
    (if shift = 28 then pureEvents base [(33, 3), (36, 2)] else []) ++
    if shift = 28 ∧ 16 ≤ byte.toNat then [] else
      pureEvents base [(38, 3), (41, 4), (45, 3), (48, 3), (51, 5), (56, 2)] ++
      if byte.toNat < 128 then [] else pureEvents base [(58, 3), (61, 2)]

private theorem addrNat (v : Val) : BitVec.ofNat 64 v.toNat = v := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem neq_offset (base a b : Val) (different : a ≠ b) : base + a ≠ base + b :=
  fun eq => different ((BitVec.add_right_inj base).mp eq)

set_option maxHeartbeats 2500000 in
/-- Compose the real fetched range check, optional byte read, payload
arithmetic and control transfers for a decoder-group iteration. -/
theorem group_fetched {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = base + 15#64) (shift : s.regs.rcx.toNat ≤ 28)
    (loop : canonical (base + 15#64) = true)
    (group : canonical (base + 38#64) = true)
    (done : canonical (base + 63#64) = true)
    (corrupt : canonical (base + 73#64) = true) :
    Path base (groupEvents base s.regs.rdx s.regs.r9.toNat s.regs.rcx.toNat
      (if s.regs.r9.toNat < s.regs.r10.toNat then
        some (UInt8.ofBitVec (s.mem.read (s.regs.rdx + s.regs.r9))) else none)) s (executeGroup s) := by
  let g := checked s
  have first := bounds_fetched image live pc corrupt
  obtain ⟨gPC, gRegs, gMem, gLive⟩ := bounds_effect s live
    (by rw [pc, BitVec.add_assoc]; exact corrupt)
  by_cases within : s.regs.r9.toNat < s.regs.r10.toNat
  · rw [ite_eq_left within, pc, BitVec.add_assoc] at gPC
    have gSlot : g.rip = base + 20#64 := gPC
    have gPassed : g.rip ≠ s.rip + 58#64 := by rw [gSlot, pc, BitVec.add_assoc]; exact neq_offset _ _ _ (by decide)
    let r := step loadByte g
    have read := byte_fetched (gMem ▸ image) gLive gSlot
    rw [gRegs] at read
    obtain ⟨rRegs, rPC, rMem, rLive⟩ := byte_effect g gLive
    have rSlot : r.rip = base + 25#64 := by rw [rPC, gSlot, BitVec.add_assoc]; rfl
    let b := bumped r
    have bump := increment_fetched ((rMem.trans gMem) ▸ image) rLive rSlot
    obtain ⟨bPC, bRegs, bm, bLive⟩ := increment_effect r rLive
    have bSlot : b.rip = base + 28#64 := by rw [bPC, rSlot, BitVec.add_assoc]; rfl
    have bMem : b.mem = s.mem := bm.trans (rMem.trans gMem)
    let v := (s.mem.read (s.regs.rdx + s.regs.r9)).setWidth 64
    have bRegs' : b.regs = { s.regs with rax := v, r9 := s.regs.r9 + 1#64 } := by
      rw [bRegs, rRegs, gRegs, gMem]
    have vb : v.toNat < 256 := by
      have known := (s.mem.read (s.regs.rdx + s.regs.r9)).isLt
      simpa only [v, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] using known
    have bn : b.regs.rcx.toNat < 2 ^ 32 := by
      rw [bRegs']
      change s.regs.rcx.toNat < 2 ^ 32
      omega
    let f := checkFifth b
    have fifth := fifth_fetched (bMem ▸ image) bLive bSlot bn group
    obtain ⟨fPC, fRegs0, fm, fLive⟩ := check_fifth b bLive bn
      (by rw [bSlot, BitVec.add_assoc]; exact group)
    have fRegs : f.regs = b.regs := fRegs0
    have fMem : f.mem = s.mem := fm.trans bMem
    have fSlot : f.rip = (if s.regs.rcx = 28#64 then base + 33#64 else base + 38#64) := by
      rw [fPC, bRegs', bSlot, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have before := joinPath first (joinPath read (joinPath bump fifth))
    let a := if s.regs.rcx = 28#64 then checkOverflow f else f
    have bv16 : v.toNat < 16 ∨ 16 ≤ v.toNat := by omega
    have eligible : ∃ extra, Path base extra f a ∧
        extra = (if s.regs.rcx = 28#64 then pureEvents base [(33, 3), (36, 2)] else []) ∧
        a.regs = b.regs ∧ a.mem = s.mem ∧ a.ms = none ∧
        a.rip = (if s.regs.rcx = 28#64 ∧ 16 ≤ v.toNat then base + 73#64 else base + 38#64) := by
      by_cases lastGroup : s.regs.rcx = 28#64
      · have fHere : f.rip = base + 33#64 := by rw [fSlot, ite_eq_left lastGroup]
        have byteFits : f.regs.rax.toNat < 2 ^ 32 := by
          rw [fRegs, bRegs']; change v.toNat < 2 ^ 32; omega
        have ex := overflow_fetched (fMem ▸ image) fLive fHere byteFits corrupt
        obtain ⟨aPC, aRegs, am, al⟩ := check_overflow f fLive byteFits
          (by rw [fHere, BitVec.add_assoc]; exact corrupt)
        simp only [a, ite_eq_left lastGroup, lastGroup, true_and]
        refine ⟨_, ex, rfl, aRegs.trans fRegs, am.trans fMem, al, ?_⟩
        rw [aPC, fRegs, bRegs', fHere, BitVec.add_assoc, BitVec.add_assoc]
        rcases bv16 with good | bad
        · have notBad : ¬16 ≤ v.toNat := by omega
          simp [good, notBad]
        · have notGood : ¬v.toNat < 16 := by omega
          simp [bad, notGood]
      · simp only [a, ite_eq_right lastGroup, lastGroup, false_and, ite_false]
        exact ⟨[], .refl _, rfl, fRegs, fMem, fLive, by rw [fSlot, ite_eq_right lastGroup]⟩
    obtain ⟨extra, checkedExtra, extraShape, aRegs, aMem, aLive, aPC⟩ := eligible
    have headPath := joinPath before checkedExtra
    rw [extraShape] at headPath
    have select : executeGroup s =
        if a.rip = s.rip + 58#64 then a else
          let decision := checkContinue (accumulate a)
          if decision.rip = s.rip + 48#64 then decision else shiftMore decision := by
      unfold executeGroup
      simp only [ite_eq_right gPassed, show checked s = g from rfl]
      change (let chosen := if f.rip = s.rip + 18#64 then checkOverflow f else f
        if chosen.rip = s.rip + 58#64 then chosen else
          let decision := checkContinue (accumulate chosen)
          if decision.rip = s.rip + 48#64 then decision else shiftMore decision) = _
      have chosen : (if f.rip = s.rip + 18#64 then checkOverflow f else f) = a := by
        rw [pc, BitVec.add_assoc] at *
        rw [fSlot]
        by_cases fifth : s.regs.rcx = 28#64
        · simp [a, fifth]
        · have diff : base + 38#64 ≠ base + 33#64 := neq_offset _ _ _ (by decide)
          simp [a, fifth, diff]
      rw [chosen]
    have shiftNat : s.regs.rcx.toNat = 28 ↔ s.regs.rcx = 28#64 := by
      rw [BitVec.toNat_eq]
      rfl
    have readNat : (UInt8.ofBitVec (s.mem.read (s.regs.rdx + s.regs.r9))).toNat = v.toNat :=
      (BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)).symm
    by_cases overflow : s.regs.rcx = 28#64 ∧ 16 ≤ v.toNat
    · have fail : a.rip = s.rip + 58#64 := by rw [aPC, ite_eq_left overflow, pc, BitVec.add_assoc]; rfl
      rw [select, ite_eq_left fail]
      simp only [groupEvents, ite_eq_left within, shiftNat, readNat, addrNat,
        ite_eq_left overflow, List.append_nil]
      simpa only [List.append_assoc, pureEvents, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] using headPath
    · rw [ite_eq_right overflow] at aPC
      have notFail : a.rip ≠ s.rip + 58#64 := by rw [aPC, pc, BitVec.add_assoc]; exact neq_offset _ _ _ (by decide)
      rw [select, ite_eq_right notFail]
      have allowedByte : a.regs.rax.toNat < 256 := by rw [aRegs, bRegs']; exact vb
      have allowedShift : a.regs.rcx.toNat < 64 := by
        rw [aRegs, bRegs']; change s.regs.rcx.toNat < 64; omega
      let c := accumulate a
      have combined := accumulate_fetched (aMem ▸ image) aLive aPC allowedByte allowedShift
      obtain ⟨_, cShift, cByte, _, _, _, _, _, cPC, cm, cLive⟩ := accumulate_effect a aLive allowedByte allowedShift
      have cSlot : c.rip = base + 51#64 := by rw [cPC, aPC, BitVec.add_assoc]; rfl
      have cMem : c.mem = s.mem := cm.trans aMem
      have cBV : c.regs.rax.toNat < 2 ^ 32 := by rw [cByte, aRegs, bRegs']; change v.toNat < 2 ^ 32; omega
      let decision := checkContinue c
      have retry := retry_fetched (cMem ▸ image) cLive cSlot cBV done
      obtain ⟨dPC, dRegs, dm, dLive⟩ := check_continue c cLive cBV
        (by rw [cSlot, BitVec.add_assoc]; exact done)
      have dMem : decision.mem = s.mem := dm.trans cMem
      have dValue : c.regs.rax = v := by rw [cByte, aRegs, bRegs']
      have dSlot : decision.rip = (if v.toNat < 128 then base + 63#64 else base + 58#64) := by
        rw [dPC, dValue, cSlot, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      have body := joinPath headPath (joinPath combined retry)
      change Path base _ s (if decision.rip = s.rip + 48#64 then decision else shiftMore decision)
      by_cases last : v.toNat < 128
      · have final : decision.rip = s.rip + 48#64 := by rw [dSlot, ite_eq_left last, pc, BitVec.add_assoc]; rfl
        rw [ite_eq_left final]
        simp only [groupEvents, ite_eq_left within, shiftNat, readNat, addrNat, ite_eq_right overflow,
          ite_eq_left last, List.append_nil]
        by_cases fifth : s.regs.rcx = 28#64 <;>
          simpa only [fifth, ite_true, ite_false, pureEvents, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append] using body
      · have outside : decision.rip = base + 58#64 := by rw [dSlot, ite_eq_right last]
        have again : decision.rip ≠ s.rip + 48#64 := by
          rw [outside, pc, BitVec.add_assoc]; exact neq_offset _ _ _ (by decide)
        rw [ite_eq_right again]
        have cSmall : decision.regs.rcx.toNat < 57 := by
          rw [dRegs, cShift, aRegs, bRegs']; change s.regs.rcx.toNat < 57; omega
        have tail := retry_back_fetched (dMem ▸ image) dLive outside cSmall loop
        have allSteps := joinPath body tail
        simp only [groupEvents, ite_eq_left within, shiftNat, readNat, addrNat,
          ite_eq_right overflow, ite_eq_right last]
        by_cases fifth : s.regs.rcx = 28#64 <;>
          simpa only [fifth, ite_true, ite_false, pureEvents, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append] using allSteps
  · rw [ite_eq_right within, pc, BitVec.add_assoc] at gPC
    have noByte : g.rip = s.rip + 58#64 := by rw [gPC, pc, BitVec.add_assoc]
    simp only [executeGroup, show checked s = g from rfl, ite_eq_left noByte,
      groupEvents, ite_eq_right within, List.append_nil]
    exact first


/-- The existing code bytes are disjoint from every byte in the two-word
output region. The condition uses the actual decoded image sites. -/
def outputImageApart (base output : Val) : Prop :=
  ∀ site ∈ sites, ∀ i < site.bytes.length, ∀ j < 16,
    base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j

private theorem read_after_store (m : Mem) (dst value address : Val) (count : Nat)
    (apart : ∀ i < count, address ≠ dst + BitVec.ofNat 64 i) :
    (m.writeN dst value count).read address = m.read address := by
  induction count generalizing m dst value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN, ih]
    · apply Mem.read_write_ne
      simpa using apart 0 (by omega)
    · intro i bound
      change address ≠ dst + 1#64 + BitVec.ofNat 64 i
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using
        apart (i + 1) (by omega)

private theorem image_after_word {base dst value : Val} {m : Mem} (image : ImageLoaded base m)
    (apart : ∀ site ∈ sites, ∀ i < site.bytes.length, ∀ j < 8,
      base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    ImageLoaded base (m.writeSize .q dst value) := by
  intro site present
  refine Eq.trans ?_ (image site present)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i h
  have bound := List.mem_range.mp h
  change UInt8.ofBitVec ((m.writeN dst value 8).read _) = UInt8.ofBitVec (m.read _)
  rw [read_after_store]
  exact apart site present i bound

def returnEvent (base stack : Val) (offset : Nat) : List Access :=
  fetchEvent base offset 1 ++ [⟨.read, stack, 8⟩]

def epilogueEvents (base output stack : Val) (success : Bool) : List (List Access) :=
  if success then [
    fetchEvent base 63 3 ++ [⟨.write, output, 8⟩],
    fetchEvent base 66 4 ++ [⟨.write, output + 8#64, 8⟩],
    fetchEvent base 70 2, returnEvent base stack 72
  ] else [fetchEvent base 73 5, returnEvent base stack 78]

private theorem ret_fetched {base : Val} {offset : Nat} {s : Cpu}
    (known : exactInstruction offset ⟨.ret, 1⟩)
    (width : (exactSite offset).bytes.length = 1)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (fits : offset < 2 ^ 64) (live : s.ms = none) (target : plausibleReturn s = true) :
    Retirement base (returnEvent base s.regs.rsp offset) s (step ⟨.ret, 1⟩ s) := by
  have retired := fetched_offset known image pc fits live (return_effect s live target).2.2.2.2 rfl
  have access : (exactSite offset).accesses s = returnEvent base s.regs.rsp offset := by
    rw [Site.accesses, known.2.2, width]
    change ([⟨.fetch, s.rip, 1⟩, ⟨.read, s.regs.rsp, 8⟩] : List Access) = _
    rw [pc]
    rfl
  exact access ▸ retired

theorem corrupt_fetched {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 73#64)
    (live : s.ms = none) (target : plausibleReturn s = true) :
    Path base (epilogueEvents base s.regs.rsi s.regs.rsp false) s (finish base s) := by
  let a := step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s
  obtain ⟨_, sp, mem, alive⟩ := markCorrupt s live
  have ap : a.rip = base + 78#64 := by
    have two : Value.trunc .d 2#64 = 2#64 := by decide +kernel
    simp [a, step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.set, two,
      pc, BitVec.add_assoc]
  have first : Retirement base (fetchEvent base 73 5) s a :=
    pure_fetched (by decide +kernel : exactInstruction 73 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩)
      image pc (by decide) live alive rfl (by rw [effectAt73]; rfl)
  have target' : plausibleReturn a = true := by
    unfold plausibleReturn at *
    rw [show a.mem = s.mem from mem, show a.regs.rsp = s.regs.rsp from sp]
    exact target
  have second := ret_fetched (by decide +kernel : exactInstruction 78 ⟨.ret, 1⟩)
    (by decide +kernel) (mem ▸ image) ap (by decide) alive target'
  rw [sp] at second
  have refusal : s.rip ≠ base + 63#64 := by rw [pc]; exact neq_offset _ _ _ (by decide)
  simpa only [epilogueEvents, Bool.false_eq_true, ite_false, finish, ite_eq_right refusal] using
    (Path.step first (Path.step second (.refl _)))

private theorem store_effect (s : Cpu) (source : GPR) (disp : Val) (width : Nat)
    (live : s.ms = none) :
    step ⟨.mov .q (mem .rsi disp) (.reg source), width⟩ s =
      (s.writeMem .q (s.regs.rsi + disp) (s.getReg .q source)).setRip (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Ea.addr, Ea.offset, mem, Regs.get]

theorem success_fetched {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 63#64)
    (live : s.ms = none) (target : plausibleReturn s = true)
    (codeApart : outputImageApart base s.regs.rsi)
    (stackApart : returnWordApart s.regs.rsp s.regs.rsi) :
    Path base (epilogueEvents base s.regs.rsi s.regs.rsp true) s (finish base s) := by
  let a := step ⟨.mov .q (mem .rsi) (.reg .r8), 3⟩ s
  let b := writePair s
  let c := step (zeroReg .rax 2) b
  have aExec : a = (s.writeMem .q s.regs.rsi s.regs.r8).setRip (s.rip + 3#64) := by
    change step ⟨.mov .q (mem .rsi) (.reg .r8), 3⟩ s = _
    have h := store_effect s .r8 0#64 3 live
    rw [BitVec.add_zero] at h
    have same : mem .rsi 0#64 = mem .rsi := congrArg (fun d => mem .rsi d) (by decide +kernel : (0#64 : Val) = 0)
    rw [same] at h
    have qMask : Size.q.mask = BitVec.allOnes 64 := by decide +kernel
    simpa only [Cpu.getReg, Bool.false_eq_true, ite_false, Regs.get, Value.trunc,
      qMask, BitVec.and_allOnes] using h
  have aRegs : a.regs = s.regs := by rw [aExec]; rfl
  have aPC : a.rip = base + 66#64 := by
    rw [aExec]
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have aLive : a.ms = none := by rw [aExec]; exact live
  have aImage : ImageLoaded base a.mem := by
    rw [aExec]
    exact image_after_word image (fun site h i hi j hj => codeApart site h i hi j (by omega))
  obtain ⟨bMem, bRegs, bp, bLive⟩ := publish_effect s live
  have bPC : b.rip = base + 70#64 := by rw [bp, pc, BitVec.add_assoc]; rfl
  have bImage : ImageLoaded base b.mem := by
    rw [bMem]
    apply image_after_word (image_after_word image (fun site h i hi j hj => codeApart site h i hi j (by omega)))
    intro site h i hi j hj
    have apart := codeApart site h i hi (8 + j) (by omega)
    simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using apart
  have cExec := xor_zero_exec b .rax 2 bLive
  have cPC : c.rip = base + 72#64 := by
    change (step (zeroReg .rax 2) b).rip = _
    rw [cExec]
    change b.rip + 2#64 = _
    rw [bPC, BitVec.add_assoc]; rfl
  obtain ⟨_, cs, cm, cLive⟩ := markOK b bLive
  have frameSP : c.regs.rsp = s.regs.rsp := cs.trans (congrArg Regs.rsp bRegs)
  have preservedWord : c.mem.readSize .q c.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [cm, bMem, frameSP]
    exact returnWordAfterPublish _ _ _ _ _ stackApart
  have cTarget : plausibleReturn c = true := by
    unfold plausibleReturn at *
    rw [preservedWord]
    exact target
  have first := fetched_offset (by decide +kernel :
      exactInstruction 63 ⟨.mov .q (mem .rsi) (.reg .r8), 3⟩)
    image pc (by decide) live aLive (show _ = a from rfl)
  have next := fetched_offset (by decide +kernel :
      exactInstruction 66 ⟨.mov .q (mem .rsi 8) (.reg .r9), 4⟩)
    aImage aPC (by decide) aLive bLive (show _ = b from rfl)
  have firstEvent : (exactSite 63).accesses s =
      fetchEvent base 63 3 ++ [⟨.write, s.regs.rsi, 8⟩] := by
    rw [effectAt63]
    simp [instrAccesses, expected, mem, Ea.addr, Ea.offset, Regs.get, pc, fetchEvent]
  have nextEvent : (exactSite 66).accesses a =
      fetchEvent base 66 4 ++ [⟨.write, s.regs.rsi + 8#64, 8⟩] := by
    rw [effectAt66]
    simp [instrAccesses, expected, mem, Ea.addr, Ea.offset, Regs.get, aPC, aRegs, fetchEvent]
  rw [firstEvent] at first
  rw [nextEvent] at next
  have status : Retirement base (fetchEvent base 70 2) b c :=
    pure_fetched (by decide +kernel : exactInstruction 70 (zeroReg .rax 2))
      bImage bPC (by decide) bLive cLive rfl (by rw [effectAt70]; rfl)
  have ret := ret_fetched (by decide +kernel : exactInstruction 72 ⟨.ret, 1⟩)
    (by decide +kernel) (cm ▸ bImage) cPC (by decide) cLive cTarget
  rw [frameSP] at ret
  simpa only [epilogueEvents, ite_true, finish, ite_eq_left pc] using
    (Path.step first (Path.step next (Path.step status (Path.step ret (.refl _)))))

end Snappy.ReadLength.X86_64
