import SnappyProofs.CompressBlock.X86_64HashArithmetic

namespace Snappy.CompressBlock.X86_64

open X86

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem hash_pair_observed {s : Cpu} {base : Val} (mulSite shrSite : Site)
    (hasMul : siteAt mulSite.offset = some mulSite) (hasShr : siteAt shrSite.offset = some shrSite)
    (mulEncoding : mulSite.instruction = multiplyInstr) (shrEncoding : shrSite.instruction = shiftInstr)
    (overlap : shrSite.offset = mulSite.offset + 6)
    (mulFits : mulSite.offset < 2 ^ 64) (shrFits : shrSite.offset < 2 ^ 64)
    (pc : s.rip = base + BitVec.ofNat 64 mulSite.offset)
    (image : ImageLoaded base s.mem) (live : s.ms = none) (count : s.regs.rcx.toNat < 32) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.rip = base + BitVec.ofNat 64 (mulSite.offset + 8) ∧
      t.regs = hashRegisterOutput s.regs ∧
      DataTrace (fun _ => False) (fun _ => False) trace := by
  obtain ⟨a, firstTrace, product, aMem, aLive, aPC, aRegs, firstData⟩ :=
    retire_hash_multiply mulSite hasMul pc mulFits mulEncoding image live
  have aFetch : a.rip = base + BitVec.ofNat 64 shrSite.offset := by
    rw [aPC, pc, overlap, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 mulSite.offset + BitVec.ofNat 64 6) = _
    rw [BitVec.ofNat_add_ofNat]
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  let word := BitVec.ofNat 32 s.regs.rax.toNat * 0x1e35a7bd#32
  have aCount : a.regs.rcx = s.regs.rcx := (congrArg Regs.rcx aRegs).trans (hashProduct_registers s.regs word).1
  have aValue : a.regs.rax = word.zeroExtend 64 :=
    (congrArg Regs.rax aRegs).trans (hashProduct_registers s.regs word).2
  have shiftCount : a.regs.rcx.toNat < 32 := by rwa [aCount]
  obtain ⟨t, secondTrace, shifted, tMem, tLive, tPC, tRegs, secondData⟩ :=
    retire_hash_shift shrSite hasShr aFetch shrFits shrEncoding aImage aLive shiftCount word aValue
  refine ⟨t, firstTrace ++ secondTrace, product.append shifted, tLive, tMem.trans aMem, ?_, ?_, firstData.append secondData⟩
  · rw [tPC, aFetch, overlap, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (mulSite.offset + 6) + BitVec.ofNat 64 2) = _
    rw [BitVec.ofNat_add_ofNat]
  · refine tRegs.trans ?_
    rw [aCount, aRegs]
    exact hashOutput_registers s.regs word rfl

theorem hash_pair {s : Cpu} {base : Val} (mulSite shrSite : Site)
    (hasMul : siteAt mulSite.offset = some mulSite) (hasShr : siteAt shrSite.offset = some shrSite)
    (mulEncoding : mulSite.instruction = multiplyInstr) (shrEncoding : shrSite.instruction = shiftInstr)
    (overlap : shrSite.offset = mulSite.offset + 6)
    (mulFits : mulSite.offset < 2 ^ 64) (shrFits : shrSite.offset < 2 ^ 64)
    (pc : s.rip = base + BitVec.ofNat 64 mulSite.offset)
    (image : ImageLoaded base s.mem) (live : s.ms = none) (count : s.regs.rcx.toNat < 32) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.rip = base + BitVec.ofNat 64 (mulSite.offset + 8) ∧
      t.regs = hashRegisterOutput s.regs := by
  obtain ⟨t, trace, path, alive, memory, pc', regs, _⟩ :=
    hash_pair_observed mulSite shrSite hasMul hasShr mulEncoding shrEncoding overlap mulFits shrFits pc image live count
  exact ⟨t, trace, path, alive, memory, pc', regs⟩

set_option maxRecDepth 32768 in
theorem first_hash_pair {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (running : s.ms = none) (pc : s.rip = base + 110#64) (count : s.regs.rcx.toNat < 32) :
    ∃ t events, Prefix base s t 2 events ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.rip = base + 118#64 ∧
      t.regs = hashRegisterOutput s.regs := by
  let mulSite : Site := ⟨110, [0x69, 0xc0, 0xbd, 0xa7, 0x35, 0x1e], multiplyInstr⟩
  let shrSite : Site := ⟨116, [0xd3, 0xe8], shiftInstr⟩
  exact hash_pair mulSite shrSite (by decide +kernel) (by decide +kernel)
    rfl rfl rfl (by decide) (by decide) pc image running count
theorem first_hash_pair_observed {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (running : s.ms = none) (pc : s.rip = base + 110#64) (count : s.regs.rcx.toNat < 32) :
    ∃ t events, Prefix base s t 2 events ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.rip = base + 118#64 ∧
      t.regs = hashRegisterOutput s.regs ∧ DataTrace (fun _ => False) (fun _ => False) events := by
  let mulSite : Site := ⟨110, [0x69, 0xc0, 0xbd, 0xa7, 0x35, 0x1e], multiplyInstr⟩
  let shrSite : Site := ⟨116, [0xd3, 0xe8], shiftInstr⟩
  exact hash_pair_observed mulSite shrSite (by decide +kernel) (by decide +kernel)
    rfl rfl rfl (by decide) (by decide) pc image running count

end Snappy.CompressBlock.X86_64
