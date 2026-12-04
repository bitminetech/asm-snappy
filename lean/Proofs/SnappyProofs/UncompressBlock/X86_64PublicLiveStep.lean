import SnappyProofs.UncompressBlock.X86_64PublicLiveShift

namespace Snappy.UncompressBlock.X86_64

open X86

private theorem enabledSegment {ea : Ea} (ordinary : segmentFree (.mem ea) = true) : ea.seg = none := by
  have h := (Bool.and_eq_true_iff.mp ordinary).1
  cases someSegment : ea.seg <;> simp [someSegment] at h ⊢

set_option linter.unusedSimpArgs false in
theorem siteAccessesLive {site : Site} {left right : Cpu}
    (ips : left.rip = right.rip) (ordinary : scalarLiveSupported site.instruction = true)
    (used : ValuesAgree (staticUsed site.instruction) left right) :
    site.accesses left = site.accesses right := by
  obtain ⟨offset, bytes, ⟨op, len⟩⟩ := site
  have next : left.rip + BitVec.ofNat 64 len = right.rip + BitVec.ofNat 64 len := by rw [ips]
  cases op <;> try (change _ = _; simp only [Site.accesses, ips])
  case mov width dst src =>
    have supported : segmentFree dst = true ∧ segmentFree src = true := Bool.and_eq_true_iff.mp ordinary
    cases dst
    case mem ea =>
      have address := liveAddress
        (used.restrict (fun _ yes => List.mem_append_left _ yes)) next (enabledSegment supported.1)
      rw [next] at address
      simp only [Site.accesses, ips, address]
    all_goals cases src <;> simp only [Site.accesses, ips] <;> try rfl
    all_goals
      rename_i ea
      have address := liveAddress
        (used.restrict (fun _ yes => List.mem_append_right _ yes)) next (enabledSegment supported.2)
      rw [next] at address
      simp only [Site.accesses, ips, address]
  case movx kind destWidth srcWidth dest src =>
    cases src <;> try (simp only [Site.accesses, ips])
    rename_i ea
    have address := liveAddress
      (used.restrict (fun _ yes => List.mem_append_right _ yes)) next (enabledSegment ordinary)
    rw [next] at address
    simp only [Site.accesses, ips, address]
  case ret =>
    have stack := used.reg (r := .rsp) (by simp [staticUsed])
    change left.regs.rsp = right.regs.rsp at stack
    simp only [Site.accesses, ips, stack]

set_option linter.unusedSimpArgs false in
theorem staticTransfer {site : Site} {left right : Cpu}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (ordinary : scalarLiveSupported site.instruction = true)
    (shift : shiftedFlagsUnused site.instruction (neededAfter site) = true)
    (transfer : TransferAgreement site.instruction (neededAfter site) left right)
    (continues : (step site.instruction left).ms = none) :
    Synchronized (neededAfter site) (step site.instruction left) (step site.instruction right) := by
  obtain ⟨offset, bytes, ⟨op, len⟩⟩ := site
  cases op <;> try contradiction
  case mov => exact moveTransfer ips memory running₁ running₂ ordinary transfer continues
  case movx => exact moveExtendTransfer ips memory running₁ running₂ ordinary transfer continues
  case lea => exact leaTransfer ips memory running₁ running₂ transfer continues
  case bin kind width dest src =>
    cases dest <;> try contradiction
    exact binaryTransfer ips memory running₁ running₂ ordinary transfer
  case un kind width dest =>
    cases dest <;> try contradiction
    exact unaryTransfer ips memory running₁ running₂ ordinary transfer
  case shift kind width dest amount =>
    cases dest <;> try contradiction
    exact shiftTransfer ips memory running₁ running₂ shift transfer
  case jcc => exact conditionalTransfer ips memory running₁ running₂ ordinary transfer
  case jmp target =>
    cases target <;> try contradiction
    exact relativeTransfer ips memory running₁ running₂ transfer
  case ret => exact returnTransfer ips memory running₁ running₂ transfer

theorem rowTransfer {site : Site} (known : site ∈ sites) {left right : Cpu}
    (ips : left.rip = right.rip) (memory : left.mem = right.mem)
    (running₁ : left.ms = none) (running₂ : right.ms = none)
    (same : ValuesAgree (liveFields site.offset) left right)
    (continues : (step site.instruction left).ms = none) :
    site.accesses left = site.accesses right ∧
      Synchronized (neededAfter site) (step site.instruction left) (step site.instruction right) := by
  have row := List.all_eq_true.mp validLiveRows site known
  have allowed : scalarLiveSupported site.instruction = true ∧
      shiftedFlagsUnused site.instruction (neededAfter site) = true ∧
      (readBefore site (neededAfter site)).all (liveFields site.offset).contains = true := by
    have first := (Bool.and_eq_true_iff.mp row).1
    have basics := (Bool.and_eq_true_iff.mp first).1
    exact ⟨(Bool.and_eq_true_iff.mp basics).1, (Bool.and_eq_true_iff.mp basics).2,
      (Bool.and_eq_true_iff.mp first).2⟩
  have transfer := TransferAgreement.ofReadBefore (site := site) (wanted := neededAfter site)
    (same.restrict (fun field inRead => List.contains_iff_mem.mp (List.all_eq_true.mp allowed.2.2 field inRead)))
  exact ⟨siteAccessesLive ips allowed.1 transfer.1,
    staticTransfer ips memory running₁ running₂ allowed.1 allowed.2.1 transfer continues⟩

end Snappy.UncompressBlock.X86_64
