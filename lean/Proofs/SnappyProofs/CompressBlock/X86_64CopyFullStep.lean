import SnappyProofs.CompressBlock.X86_64CopyConstants
import SnappyProofs.CompressBlock.X86_64RegisterOps
import SnappyProofs.CompressBlock.X86_64EmitGuards

namespace Snappy.CompressBlock.X86_64

open X86

private theorem full_chunk_repeat {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 374#64) (live : s.ms = none)
    (canonicalLoop : canonical (base + 355#64) = true) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.rip = base + 355#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs = s.regs.set .rax (s.regs.rax - 64) ∧ DataTrace (fun _ => False) (fun _ => False) trace := by
  let subtract : Site := ⟨374, [0x48, 0x83, 0xe8, 0x40], ⟨.bin .sub .q (.reg .rax) (.imm 64), 4⟩⟩
  let back : Site := ⟨378, [0xeb, 0xe7], ⟨.jmp (.rel (-25)), 2⟩⟩
  let a := subtractRegister s .rax 64 4
  let t := tableAt a (base + 355#64)
  have i0 : siteAt subtract.offset = some subtract := by decide +kernel
  have i1 : siteAt back.offset = some back := by decide +kernel
  have aPC : a.rip = base + 378#64 := by
    change s.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have target : a.rip + BitVec.ofNat 64 2 + (-25 : Val) = base + 355#64 := by
    rw [aPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canonicalTarget : canonical (a.rip + BitVec.ofNat 64 2 + (-25 : Val)) = true := by
    rw [target]
    exact canonicalLoop
  have jump : step back.instruction a = t := by
    change step ⟨.jmp (.rel (-25)), 2⟩ a = _
    rw [directJump_eval a (-25) 2 live canonicalTarget, target]
  have p0 := prefix_endpoint (s := s) (m := a) (site := subtract) i0 image pc (by decide)
    live live (subtractImm_eval s .rax 64 4 live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := t) (site := back) i1 image aPC (by decide)
    live live jump (by intro bad; cases bad)
  exact ⟨t, _, p0.append p1, rfl, live, rfl, rfl, (DataTrace.observation (DataTrace.empty _ _)).append (DataTrace.observation (DataTrace.empty _ _))⟩

theorem image_after_copy2 {m : Mem} {base dest tag dist : Val} (image : ImageLoaded base m)
    (disjoint : ∀ i < 864, ¬ContainsByte dest 3 (base + BitVec.ofNat 64 i)) :
    ImageLoaded base (copyTwoMemory m dest tag dist) := by
  intro site found
  refine Eq.trans ?_ (image site found)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have within := List.mem_range.mp hi
  have fit := siteBound found
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg UInt8.ofBitVec (copyTwo_frame _ _ _ _ _ (disjoint _ (by omega)))

/-- The actual long-copy iteration emits one 64-byte copy tag and
returns to the split guard with the remaining length reduced by 64. -/
theorem emit_full_chunk {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 355#64) (live : s.ms = none) (enough : 68 ≤ s.regs.rax.toNat)
    (canonicalRemainder : canonical (base + 380#64) = true)
    (canonicalLoop : canonical (base + 355#64) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 7 trace ∧ t.rip = base + 355#64 ∧ t.ms = none ∧
      t.regs = (s.regs.set .r10 (s.regs.r10 + 3)).set .rax (s.regs.rax - 64) ∧
      t.mem = copyTwoMemory s.mem s.regs.r10 (-2) s.regs.r11 ∧ DataTrace (fun _ => False) (ContainsByte s.regs.r10 3) trace ∧ WrittenSpan trace s.regs.r10 3 := by
  obtain ⟨a, _, checked, aLive, aMem, aRegs, aPC, guardTrace⟩ := copy_full_chunk_guard image pc live canonicalRemainder
  have enoughChunk : ¬ s.regs.rax.toNat < 68 := by omega
  rw [ite_eq_right enoughChunk] at aPC
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have aDisjoint : ∀ i < 864, ¬ContainsByte a.regs.r10 3 (base + BitVec.ofNat 64 i) := by rwa [aRegs]
  obtain ⟨b, _, wrote, bPC, bLive, bRegs, bMem, writtenTrace, coverage⟩ := copy_64_store aImage aPC aLive aDisjoint
  rw [aMem, aRegs] at bMem
  rw [aRegs] at writtenTrace coverage
  have bImage : ImageLoaded base b.mem := by
    rw [bMem]
    exact image_after_copy2 image disjoint
  obtain ⟨t, _, rest, tPC, tLive, tMem, tRegs, loopTrace⟩ := full_chunk_repeat bImage bPC bLive canonicalLoop
  have registers : t.regs = (s.regs.set .r10 (s.regs.r10 + 3)).set .rax (s.regs.rax - 64) := by
    rw [tRegs, bRegs, aRegs]
    rfl
  exact ⟨t, _, checked.append (wrote.append rest), tPC, tLive, registers, tMem.trans bMem,
    (guardTrace.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append
      (writtenTrace.append (loopTrace.weaken (fun _ bad => bad) (fun _ bad => bad.elim))),
    coverage.followed.prepend⟩

end Snappy.CompressBlock.X86_64
