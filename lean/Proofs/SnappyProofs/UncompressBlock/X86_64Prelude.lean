import SnappyProofs.UncompressBlock.X86_64Tag

namespace Snappy.UncompressBlock.X86_64

open X86

def preludeSites : List Site :=
      [⟨0, [0x48, 0x8b, 0x17], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩⟩,
       ⟨3, [0x4c, 0x8b, 0x47, 0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 8}), 4⟩⟩,
       ⟨7, [0x49, 0x01, 0xd0], ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩⟩,
       ⟨10, [0x4c, 0x8b, 0x0e], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩⟩,
       ⟨13, [0x4c, 0x8b, 0x56, 0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩⟩,
       ⟨17, [0x4d, 0x01, 0xca], ⟨.bin .add .q (.reg .r10) (.reg .r9), 3⟩⟩,
       ⟨20, [0x4d, 0x89, 0xcb], ⟨.mov .q (.reg .r11) (.reg .r9), 3⟩⟩]

private def prefixOffset (index : Nat) : Nat :=
  [0, 3, 7, 10, 13, 17, 20, 23][index]!

private theorem prelude_site {index : Nat} (inside : index < 7) :
    let site := preludeSites[index]!
    siteAt site.offset = some site ∧ site.offset = prefixOffset index := by
  have all : ∀ i : Fin 7,
      siteAt preludeSites[i.val]!.offset = some preludeSites[i.val]! ∧
      preludeSites[i.val]!.offset = prefixOffset i.val := by
    decide +kernel
  exact all ⟨index, inside⟩

def evalPreludePrefix (initial : Cpu) (count : Nat) : Cpu :=
  (preludeSites.take count).foldl (fun current site => step site.instruction current) initial

def evalPrelude (initial : Cpu) : Cpu := evalPreludePrefix initial 7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
private theorem prefix_view {initial : Cpu} (running : initial.ms = none) (count : Nat) (inside : count ≤ 7) :
    let state := evalPreludePrefix initial count
    state.ms = none ∧ state.mem = initial.mem ∧ state.rip = initial.rip + BitVec.ofNat 64 (prefixOffset count) ∧
      state.regs.rdi = initial.regs.rdi ∧ state.regs.rsi = initial.regs.rsi := by
  have possibilities : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 ∨ count = 7 := by
    omega
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalPreludePrefix, preludeSites, prefixOffset, step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem,
      wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Regs.get, Regs.set, Flags.addResult, Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem prelude_data_owned (original current : Cpu) (count : Nat) (inside : count < 7)
    (source : current.regs.rdi = original.regs.rdi) (output : current.regs.rsi = original.regs.rsi)
    (pc : current.rip = original.rip + BitVec.ofNat 64 (prefixOffset count)) (fetchWidth : Nat) :
    ∀ prior, ScopedReads original prior
      [⟨.fetch, current.rip, fetchWidth⟩ :: (dataSite (prefixOffset count)).accesses current] := by
  have sourceOwned (offset : Nat) (fits : offset = 0 ∨ offset = 8) :
      ∀ lane < 8, SourceHeaderByte original ((current.regs.rdi + BitVec.ofNat 64 offset) + BitVec.ofNat 64 lane) := by
    intro lane inside
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨offset + lane, by omega, rfl⟩
  have outputOwned (offset : Nat) (fits : offset = 0 ∨ offset = 8) :
      ∀ lane < 8, OutputHeaderByte original ((current.regs.rsi + BitVec.ofNat 64 offset) + BitVec.ofNat 64 lane) := by
    intro lane inside
    rw [output, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨offset + lane, by omega, rfl⟩
  have possibilities : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 := by
    omega
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro prior
    apply externalReadGroup
    rw [event_site_at (show 0 < 385 by decide) pc]
    exact sourceOwned 0 (.inl rfl)
  · intro prior
    apply externalReadGroup
    rw [event_site_at (show 3 < 385 by decide) pc]
    exact sourceOwned 8 (.inr rfl)
  · exact (NoData.readFree current current.rip fetchWidth .none True.intro).scopedReads
  · intro prior
    apply externalReadGroup
    rw [event_site_at (show 10 < 385 by decide) pc]
    exact outputOwned 0 (.inl rfl)
  · intro prior
    apply externalReadGroup
    rw [event_site_at (show 13 < 385 by decide) pc]
    exact outputOwned 8 (.inr rfl)
  · exact (NoData.readFree current current.rip fetchWidth .none True.intro).scopedReads
  · exact (NoData.readFree current current.rip fetchWidth .none True.intro).scopedReads

private theorem replay_prefix {initial : CallState} (entry : CallEntry initial) (count : Nat) (inside : count ≤ 7) :
    ∃ trace, trace.length = count ∧ Traced initial.cpu.rip trace initial.cpu (evalPreludePrefix initial.cpu count) ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧ metadataTrace initial.cpu trace = [] := by
  induction count with
  | zero => exact ⟨[], rfl, .done _, .done, rfl⟩
  | succ count ih =>
    obtain ⟨trace, size, replay, prefixScope, prefixMetadata⟩ := ih (by omega)
    have insideSite : count < 7 := by omega
    let current := evalPreludePrefix initial.cpu count
    let site := preludeSites[count]!
    have location := prelude_site insideSite
    have currentView := prefix_view entry.running count (by omega)
    have loaded : ImageLoaded initial.cpu.rip current.mem := currentView.2.1.symm ▸ entry.code
    have currentPC : current.rip = initial.cpu.rip + BitVec.ofNat 64 site.offset := by
      have offset : site.offset = prefixOffset count := location.2
      rw [offset]
      exact currentView.2.2.1
    have next := prefix_view entry.running (count + 1) inside
    have successor : evalPreludePrefix initial.cpu (count + 1) = step site.instruction current := by
      have existsSite : count < preludeSites.length := by
        have cardinality : preludeSites.length = 7 := by decide +kernel
        omega
      unfold evalPreludePrefix
      rw [List.take_succ_eq_append_getElem existsSite, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      unfold site
      rw [getElem!_pos preludeSites count existsSite]
      rfl
    have nextLive : (step site.instruction current).ms = none := successor ▸ next.1
    have single := Retired.single location.1 loaded currentPC currentView.1 nextLive
    rw [← successor] at single
    have scope : ∀ prior, ScopedReads initial.cpu prior [site.accesses current] := by
      have member := List.mem_of_find?_eq_some location.1
      rw [site_accesses _ _ member, location.2]
      exact prelude_data_owned initial.cpu current count insideSite currentView.2.2.2.1 currentView.2.2.2.2 currentView.2.2.1 _
    have atSite : siteAt site.offset = some site := location.1
    have siteIsExact : exactSite site.offset = site := by
      unfold exactSite
      rw [atSite]
      rfl
    have encoded : AtEncoding site.offset site.instruction :=
      ⟨siteIsExact.symm ▸ location.1, by rw [siteIsExact], by rw [siteIsExact]⟩
    have insidePC : site.offset < 385 := by
      rw [location.2]
      have possible : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 := by omega
      rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have notMetadata : ∀ width, dataSite site.offset ≠ .metadata width := by
      rw [location.2]
      have possible : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 := by omega
      rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro width equality <;> cases equality
    have nextMetadata := no_metadata_at (initial := initial.cpu) encoded insidePC currentPC notMetadata
    rw [siteIsExact] at nextMetadata
    exact ⟨trace ++ _, by simp [size], replay.append single, ScopedReads.append_any prefixScope scope, by
      change metadataTrace initial.cpu (trace ++ [site.accesses current]) = _
      simp only [metadataTrace_append, prefixMetadata, nextMetadata, List.nil_append]⟩

set_option maxHeartbeats 3000000 in
theorem replay_prelude {initial : CallState} (entry : CallEntry initial) :
    ∃ trace, trace.length = 7 ∧ Traced initial.cpu.rip trace initial.cpu (evalPrelude initial.cpu) ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧ metadataTrace initial.cpu trace = [] :=
  replay_prefix entry 7 (by decide)

theorem prelude_view {initial : Cpu} (running : initial.ms = none) :
    (evalPrelude initial).ms = none ∧ (evalPrelude initial).mem = initial.mem ∧
      (evalPrelude initial).rip = initial.rip + 23 := by
  have view := prefix_view running 7 (by decide)
  exact ⟨view.1, view.2.1, view.2.2.1⟩


end Snappy.UncompressBlock.X86_64
