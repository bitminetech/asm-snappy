import SnappyProofs.CompressBlock.X86_64LiteralShortOps
import SnappyProofs.CompressBlock.X86_64ReviewedSites

namespace Snappy.CompressBlock.X86_64

open X86

def shortTagSites (offset : Nat) : List Site :=
  [⟨offset, [0x8d, 0x14, 0x85, 0, 0, 0, 0], shortLiteralTag⟩,
   ⟨offset + 7, [0x41, 0x88, 0x12], outputStoreReg .b 0 .rdx 3⟩,
   ⟨offset + 10, [0x49, 0xff, 0xc2], nextDestTail⟩,
   ⟨offset + 13, [0xeb, 0x23], ⟨.jmp (.rel 35), 2⟩⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem shortTagSites_exact {offset : Nat}
    (known : offset = 205 ∨ offset = 597 ∨ offset = 734) :
    ∀ site ∈ shortTagSites offset, siteAt site.offset = some site := by
  have checked (n : Nat) (all : (shortTagSites n).all
      (fun site => decide (siteAt site.offset = some site)) = true) :
      ∀ site ∈ shortTagSites n, siteAt site.offset = some site :=
    fun site h => of_decide_eq_true (List.all_eq_true.mp all site h)
  rcases known with rfl | rfl | rfl
  · exact checked 205 (by decide +kernel)
  · exact checked 597 (by decide +kernel)
  · exact checked 734 (by decide +kernel)

private theorem addPC {base old : Val} {offset : Nat} (n : Nat)
    (pc : old = base + BitVec.ofNat 64 offset) :
    old + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (offset + n) := by
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- Each linked literal macro emits the single-byte tag for lengths
one through sixty and jumps over its longer tag forms. -/
theorem write_short_literal_tag {s : Cpu} {base : Val} {offset : Nat}
    (known : offset = 205 ∨ offset = 597 ∨ offset = 734) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (canon : canonical (base + BitVec.ofNat 64 (offset + 50)) = true)
    (disjoint : ∀ i < 864, ¬ContainsByte s.regs.r10 1 (base + BitVec.ofNat 64 i)) :
    ∃ t trace, Prefix base s t 4 trace ∧ t.rip = base + BitVec.ofNat 64 (offset + 50) ∧
      t.ms = none ∧ t.regs = (literalTagged s).regs.set .r10 (s.regs.r10 + 1) ∧
      t.mem = s.mem.write s.regs.r10 (BitVec.ofNat 8 (4 * s.regs.rax.toNat)) ∧
      DataTrace (fun _ => False) (ContainsByte s.regs.r10 1) trace ∧
      WrittenSpan trace s.regs.r10 1 := by
  let lea : Site := ⟨offset, [0x8d, 0x14, 0x85, 0, 0, 0, 0], shortLiteralTag⟩
  let store : Site := ⟨offset + 7, [0x41, 0x88, 0x12], outputStoreReg .b 0 .rdx 3⟩
  let bump : Site := ⟨offset + 10, [0x49, 0xff, 0xc2], nextDestTail⟩
  let jump : Site := ⟨offset + 13, [0xeb, 0x23], ⟨.jmp (.rel 35), 2⟩⟩
  let a := literalTagged s
  let b := outputStored a .b 0 a.regs.rdx 3
  let c := incrementRegister b .r10
  let t := tableAt c (base + BitVec.ofNat 64 (offset + 50))
  have i0 : siteAt lea.offset = some lea := shortTagSites_exact known lea (by simp [shortTagSites, lea])
  have i1 : siteAt store.offset = some store := shortTagSites_exact known store (by simp [shortTagSites, store])
  have i2 : siteAt bump.offset = some bump := shortTagSites_exact known bump (by simp [shortTagSites, bump])
  have i3 : siteAt jump.offset = some jump := shortTagSites_exact known jump (by simp [shortTagSites, jump])
  have aPC : a.rip = base + BitVec.ofNat 64 (offset + 7) := addPC 7 pc
  have bPC : b.rip = base + BitVec.ofNat 64 (offset + 10) := addPC 3 aPC
  have cPC : c.rip = base + BitVec.ofNat 64 (offset + 13) := addPC 3 bPC
  have target : c.rip + BitVec.ofNat 64 2 + (35 : Val) = base + BitVec.ofNat 64 (offset + 50) := by
    change c.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 35 = _
    rw [addPC 2 cPC, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have canonicalTarget : canonical (c.rip + BitVec.ofNat 64 2 + (35 : Val)) = true := by
    rw [target]
    exact canon
  have move : step jump.instruction c = t := by
    change step ⟨.jmp (.rel 35), 2⟩ c = _
    rw [directJump_eval c 35 2 live canonicalTarget, target]
  have atAddress : a.regs.r10 + 0#64 = s.regs.r10 := by exact BitVec.add_zero _
  have bImage : ImageLoaded base b.mem := by
    change ImageLoaded base (s.mem.writeSize .b (a.regs.r10 + 0#64) (Value.trunc .b a.regs.rdx))
    rw [atAddress]
    exact image_after_store image disjoint
  have room : offset + 13 < 2 ^ 64 := by rcases known with rfl | rfl | rfl <;> decide
  have p0 := prefix_endpoint (s := s) (m := a) (site := lea) i0 image pc
    (by change offset < 2 ^ 64; omega) live live (shortLiteralTag_eval s live) (by intro bad; cases bad)
  have p1 := prefix_endpoint (s := a) (m := b) (site := store) i1 image aPC
    (by change offset + 7 < 2 ^ 64; omega) live live (outputStoreReg_eval a .b 0 .rdx 3 live)
    (by intro bad; cases bad)
  have p2 := prefix_endpoint (s := b) (m := c) (site := bump) i2 bImage bPC
    (by change offset + 10 < 2 ^ 64; omega) live live (incRegister_eval b .r10 live) (by intro bad; cases bad)
  have p3 := prefix_endpoint (s := c) (m := t) (site := jump) i3 bImage cPC room live live move
    (by intro bad; cases bad)
  refine ⟨t, _, p0.append (p1.append (p2.append p3)), rfl, live, rfl, ?_, ?_, ?_⟩
  · change s.mem.writeSize .b (a.regs.r10 + 0#64) (Value.trunc .b a.regs.rdx) = _
    rw [atAddress, byteStore_raw, literalTagged_low s]

  · have wrote := outputStoreReg_observed (site := store) (s := a) (t := b)
      (size := .b) (offset := 0) (source := .rdx) (len := 3) rfl
    change DataTrace (fun _ => False) (ContainsByte (a.regs.r10 + 0#64) 1) _ at wrote
    rw [atAddress] at wrote
    exact (DataTrace.observation (DataTrace.empty _ _)).append
      (wrote.append ((DataTrace.observation (DataTrace.empty _ _)).append
        (DataTrace.observation (DataTrace.empty _ _))))
  · have covered := outputStoreReg_covered (site := store) (s := a) (t := b)
      (size := .b) (offset := 0) (source := .rdx) (len := 3) rfl
    change WrittenSpan _ (a.regs.r10 + 0#64) 1 at covered
    rw [atAddress] at covered
    exact covered.followed.prepend

end Snappy.CompressBlock.X86_64
