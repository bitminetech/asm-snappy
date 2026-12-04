import SnappyProofs.CompressBlock.X86_64LiteralGuard
import SnappyProofs.CompressBlock.X86_64LiteralShortTag
import SnappyProofs.CompressBlock.X86_64LiteralMediumTag
import SnappyProofs.CompressBlock.X86_64LiteralLongTag
import SnappyProofs.CompressBlock.X86_64TagEncoding

namespace Snappy.CompressBlock.X86_64

open X86 EthLib.Networking.Snappy

def literalHeaderSaved (r : Regs) : Regs := (r.set .rdx 0).set .r10 0

private theorem noCode_smaller {base addr : Val} {a b : Nat} (le : a ≤ b)
    (noCode : ∀ i < 864, ¬ContainsByte addr b (base + BitVec.ofNat 64 i)) :
    ∀ i < 864, ¬ContainsByte addr a (base + BitVec.ofNat 64 i) := by
  intro i hi
  rintro ⟨j, hj, hit⟩
  exact noCode i hi ⟨j, Nat.lt_of_lt_of_le hj le, hit⟩

theorem image_after_span {m n : Mem} {base dest : Val} {bytes : List UInt8}
    (image : ImageLoaded base m) (written : WriteSpan m n dest bytes)
    (disjoint : ∀ i < 864, ¬ContainsByte dest bytes.length (base + BitVec.ofNat 64 i)) :
    ImageLoaded base n := by
  intro site known
  refine Eq.trans ?_ (image site known)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro i hi
  have within := List.mem_range.mp hi
  have fit := siteBound known
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg UInt8.ofBitVec (written.outside _ (disjoint _ (by omega)))

/-- The selected linked literal header writes exactly the pinned
EthLib tag bytes and leaves all other memory cells untouched. -/
theorem emit_literal_header {s : Cpu} {base : Val} {offset : Nat}
    (known : literalGuardKnown offset) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (canon : ∀ i < 864, canonical (base + BitVec.ofNat 64 i) = true)
    (limit : s.regs.rax.toNat < 65536)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 3 (base + BitVec.ofNat 64 i)) :
    let header := literalHeader (s.regs.rax.toNat + 1)
    ∃ t trace, Prefix base s t (if s.regs.rax.toNat < 60 then 6 else if s.regs.rax.toNat < 256 then 8 else 7) trace ∧
      t.rip = base + BitVec.ofNat 64 (offset + 56) ∧ t.ms = none ∧
      literalHeaderSaved t.regs = literalHeaderSaved s.regs ∧
      t.regs.r10 = s.regs.r10 + BitVec.ofNat 64 header.length ∧ WriteSpan s.mem t.mem s.regs.r10 header ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 header.length) trace ∧
      WrittenSpan trace s.regs.r10 header.length := by
  dsimp only
  have room : offset + 56 < 864 := by rcases known with rfl | rfl | rfl <;> decide
  obtain ⟨a, checks, selected, aLive, aMem, aRegs, aPC, guardData⟩ :=
    literal_header_mode known image pc live (canon _ (by omega)) (canon _ (by omega))
  have aImage : ImageLoaded base a.mem := by rwa [aMem]
  have aNoCode : ∀ i < 864, ¬ContainsByte a.regs.r10 3 (base + BitVec.ofNat 64 i) := by rwa [aRegs]
  have shape := literal_header_three_forms s.regs.rax.toNat limit
  by_cases short : s.regs.rax.toNat < 60
  · simp only [ite_eq_left short] at selected aPC shape ⊢
    rw [shape]
    have sites : offset + 6 = 205 ∨ offset + 6 = 597 ∨ offset + 6 = 734 := by
      rcases known with rfl | rfl | rfl <;> decide
    obtain ⟨t, suffix, ran, tPC, tLive, tRegs, tMem, writtenTrace, coverage⟩ := write_short_literal_tag sites aImage aPC aLive
      (canon _ (by omega)) (noCode_smaller (by decide) aNoCode)
    rw [aRegs, aMem] at tMem
    have same : literalHeaderSaved t.regs = literalHeaderSaved s.regs := by
      rw [tRegs]
      change literalHeaderSaved a.regs = literalHeaderSaved s.regs
      rw [aRegs]
    have cursor : t.regs.r10 = s.regs.r10 + 1#64 := by
      rw [tRegs]
      change a.regs.r10 + 1#64 = _
      rw [aRegs]
    have stored := WriteSpan.byte s.mem s.regs.r10 (BitVec.ofNat 8 (4 * s.regs.rax.toNat))
    rw [← tMem] at stored
    have tag : UInt8.ofBitVec (BitVec.ofNat 8 (4 * s.regs.rax.toNat)) = UInt8.ofNat (s.regs.rax.toNat * 4) := by
      rw [Nat.mul_comm]
      rfl
    rw [tag] at stored
    rw [aRegs] at writtenTrace coverage
    exact ⟨t, checks ++ suffix, selected.append ran, tPC, tLive, same, cursor, stored,
      (guardData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append writtenTrace, coverage.prepend⟩
  · simp only [ite_eq_right short] at selected aPC shape ⊢
    by_cases medium : s.regs.rax.toNat < 256
    · simp only [ite_eq_left medium] at aPC shape ⊢
      rw [shape]
      have sites : offset + 29 = 228 ∨ offset + 29 = 620 ∨ offset + 29 = 757 := by
        rcases known with rfl | rfl | rfl <;> decide
      obtain ⟨t, suffix, ran, tPC, tLive, tRegs, tMem, writtenTrace, coverage⟩ := write_medium_literal_tag sites aImage aPC aLive
        (canon _ (by omega)) (noCode_smaller (by decide) aNoCode)
      rw [aRegs, aMem] at tMem
      have same : literalHeaderSaved t.regs = literalHeaderSaved s.regs := by
        rw [tRegs]
        change literalHeaderSaved a.regs = literalHeaderSaved s.regs
        rw [aRegs]
      have cursor : t.regs.r10 = s.regs.r10 + 2#64 := by rw [tRegs, aRegs]; rfl
      have stored := twoTagMemory_span s.mem s.regs.r10 (-16) s.regs.rax
      rw [← tMem] at stored
      rw [aRegs] at writtenTrace coverage
      exact ⟨t, checks ++ suffix, selected.append ran, tPC, tLive, same, cursor, stored,
        (guardData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append writtenTrace, coverage.prepend⟩
    · simp only [ite_eq_right medium] at aPC shape ⊢
      rw [shape]
      have sites : offset + 43 = 242 ∨ offset + 43 = 634 ∨ offset + 43 = 771 := by
        rcases known with rfl | rfl | rfl <;> decide
      obtain ⟨t, suffix, ran, tPC, tLive, tRegs, tMem, writtenTrace, coverage⟩ :=
        write_long_literal_tag sites aImage aPC aLive aNoCode
      rw [aRegs, aMem] at tMem
      have same : literalHeaderSaved t.regs = literalHeaderSaved s.regs := by
        rw [tRegs]
        change literalHeaderSaved a.regs = literalHeaderSaved s.regs
        rw [aRegs]
      have cursor : t.regs.r10 = s.regs.r10 + 3#64 := by rw [tRegs, aRegs]; rfl
      have stored := copyTwoMemory_span s.mem s.regs.r10 (-12) s.regs.rax
      rw [← tMem] at stored
      rw [aRegs] at writtenTrace coverage
      exact ⟨t, checks ++ suffix, selected.append ran, tPC, tLive, same, cursor, stored,
        (guardData.weaken (fun _ bad => bad) (fun _ bad => bad.elim)).append writtenTrace, coverage.prepend⟩

end Snappy.CompressBlock.X86_64
