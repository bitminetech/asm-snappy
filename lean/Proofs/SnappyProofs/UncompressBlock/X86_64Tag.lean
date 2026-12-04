import SnappyProofs.UncompressBlock.X86_64Scalar
import SnappyProofs.UncompressBlock.X86_64AccessPolicy
import SnappyProofs.UncompressBlock.X86_64MetadataTrace

namespace Snappy.UncompressBlock.X86_64

open X86

def exactSite (offset : Nat) : Site := (siteAt offset).getD default

abbrev AtEncoding (offset : Nat) (instruction : Instr) : Prop :=
  siteAt offset = some (exactSite offset) ∧
    (exactSite offset).offset = offset ∧ (exactSite offset).instruction = instruction

theorem replay_exact_event {base : Val} {state : Cpu} {offset : Nat} {instruction : Instr}
    (encoding : AtEncoding offset instruction)
    (image : ImageLoaded base state.mem) (pc : state.rip = base + BitVec.ofNat 64 offset)
    (running : state.ms = none) (live : (step instruction state).ms = none) :
    Traced base [(exactSite offset).accesses state] state (step instruction state) := by
  have atSite : siteAt (exactSite offset).offset = some (exactSite offset) := encoding.2.1.symm ▸ encoding.1
  have path := Retired.single atSite image (encoding.2.1.symm ▸ pc) running (encoding.2.2.symm ▸ live)
  rwa [encoding.2.2] at path

theorem encoding_accesses {offset : Nat} {instruction : Instr}
    (encoding : AtEncoding offset instruction) (state : Cpu) :
    (exactSite offset).accesses state =
      ⟨.fetch, state.rip, (exactSite offset).bytes.length⟩ :: (dataSite offset).accesses state := by
  have siteMember := List.mem_of_find?_eq_some encoding.1
  rw [site_accesses _ _ siteMember, encoding.2.1]

theorem site_metadata_only {initial current : Cpu} {offset : Nat} {instruction : Instr} {width : Nat}
    (encoding : AtEncoding offset instruction) (classification : dataSite offset = .metadata width)
    (pc : current.rip = initial.rip + BitVec.ofNat 64 offset) (inside : offset < 385) :
    metadataTrace initial [(exactSite offset).accesses current] =
      [(initial.mem.readN current.regs.rdx width).toNat] := by
  rw [encoding_accesses encoding, classification]
  exact site_metadata _ classification pc inside


theorem no_metadata_at {initial current : Cpu} {offset : Nat} {instruction : Instr}
    (encoding : AtEncoding offset instruction) (inside : offset < 385)
    (pc : current.rip = initial.rip + BitVec.ofNat 64 offset)
    (notMetadata : ∀ width, dataSite offset ≠ .metadata width) :
    metadataTrace initial [(exactSite offset).accesses current] = [] := by
  rw [encoding_accesses encoding]
  have position := exact_trace_offset inside pc
  match h : dataSite offset with
  | .metadata width => exact (notMetadata width h).elim
  | .none => simp [metadataTrace, metadataEvent, DataSite.accesses]
  | .sourceHeader _ | .outputHeader _ | .literalPayload _ | .copyPayload _ | .output _ | .returnWord =>
    simp [metadataTrace, metadataEvent, position, h, DataSite.accesses]

theorem replay_readfree {base : Val} {state : Cpu} {offset : Nat} {instruction : Instr}
    (encoding : AtEncoding offset instruction)
    (image : ImageLoaded base state.mem) (pc : state.rip = base + BitVec.ofNat 64 offset)
    (running : state.ms = none) (live : (step instruction state).ms = none)
    (noRead : match dataSite offset with | .none | .output _ => True | _ => False := by exact True.intro) :
    ∃ trace, trace.length = 1 ∧ Traced base trace state (step instruction state) ∧ ReadFree trace := by
  have proof := replay_exact_event encoding image pc running live
  have read := NoData.readFree state state.rip (exactSite offset).bytes.length (dataSite offset) noRead
  exact ⟨_, rfl, proof, by rw [encoding_accesses encoding]; exact read⟩

theorem replay_encoding {base : Val} {state : Cpu} {offset : Nat} {instruction : Instr}
    (encoding : AtEncoding offset instruction)
    (image : ImageLoaded base state.mem) (pc : state.rip = base + BitVec.ofNat 64 offset)
    (running : state.ms = none) (live : (step instruction state).ms = none) :
    ∃ trace, trace.length = 1 ∧ Traced base trace state (step instruction state) := by
  have atSite : siteAt (exactSite offset).offset = some (exactSite offset) := encoding.2.1.symm ▸ encoding.1
  have path := Retired.single atSite image (encoding.2.1.symm ▸ pc) running (encoding.2.2.symm ▸ live)
  rw [encoding.2.2] at path
  exact ⟨_, rfl, path⟩

private def inputCompare : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩
private def endBranch : Instr := ⟨.jcc .ae 339, 6⟩
private def tagLoad : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rdx}), 3⟩
private def tagAdvance : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
private def tagTest : Instr := ⟨.bin .test .b (.reg .rax) (.imm 3), 2⟩
private def copyBranch : Instr := ⟨.jcc .ne 143, 6⟩

private theorem encodings :
    AtEncoding 23 inputCompare ∧ AtEncoding 26 endBranch ∧ AtEncoding 32 tagLoad ∧
    AtEncoding 35 tagAdvance ∧ AtEncoding 38 tagTest ∧ AtEncoding 40 copyBranch := by
  decide +kernel

theorem replay_next_tag {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial.cpu current consumed produced)
    (loaded : ImageLoaded initial.cpu.rip current.mem) (available : consumed < sourceSize initial.cpu) :
    ∃ final trace, trace.length = 6 ∧ Traced initial.cpu.rip trace current final ∧
      (∀ prior, ScopedReads initial.cpu prior trace) ∧
      metadataTrace initial.cpu trace =
        [(initial.cpu.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed)).toNat] ∧
      (let tag := initial.cpu.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed)
       final.rip = initial.cpu.rip + (if tag.toNat % 4 = 0 then 46#64 else 189#64) ∧
       final.regs.rax = tag.zeroExtend 64 ∧
       final.regs.rdx = sourceBase initial.cpu + BitVec.ofNat 64 (consumed + 1) ∧
       final.regs.r8 = current.regs.r8 ∧ final.regs.r9 = current.regs.r9 ∧
       final.regs.r10 = current.regs.r10 ∧ final.regs.r11 = current.regs.r11 ∧
       final.regs.rsp = current.regs.rsp ∧ final.mem = current.mem ∧ final.ms = none) := by
  let compared := step inputCompare current
  have comparedEffect : compared =
      { current with
        flags := Flags.sub .q current.regs.rdx current.regs.r8 current.flags
        rip := current.rip + 3 } :=
    compare_q current .rdx .r8 3 loop.running
  have comparedRunning : compared.ms = none := by rw [comparedEffect]; exact loop.running
  have comparedMem : compared.mem = current.mem := by rw [comparedEffect]
  have comparedPC : compared.rip = initial.cpu.rip + 26#64 := by
    rw [comparedEffect]
    change current.rip + 3#64 = _
    rw [loop.atTag, BitVec.add_assoc]
    rfl
  have less : current.regs.rdx.toNat < current.regs.r8.toNat := by
    rw [loop.sourceCursor, loop.sourceEnd, address_nat _ _ (by have := entry.sourceEnd; omega),
      address_nat _ _ entry.sourceEnd]
    omega
  have comparedCF : compared.flags.cf = true := by
    rw [comparedEffect]
    change (Flags.sub .q current.regs.rdx current.regs.r8 current.flags).cf = true
    rw [compare_q_borrow, decide_eq_true_eq]
    exact less
  let openInput := step endBranch compared
  have endCanonical : canonical (compared.rip + 6#64 + 339#64) = true := by
    rw [comparedPC, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 371 < 385 by decide)
  have continueEffect : openInput = { compared with rip := initial.cpu.rip + 32#64 } := by
    rw [show openInput = step ⟨.jcc .ae 339, 6⟩ compared from rfl,
      branch compared .ae 339 6 comparedRunning endCanonical]
    simp [Cc.eval, comparedCF, comparedPC, BitVec.add_assoc]
  have opened : openInput = { current with flags := compared.flags, rip := initial.cpu.rip + 32#64 } := by
    rw [continueEffect, comparedEffect]
  have inputRunning : openInput.ms = none := by rw [opened]; exact loop.running
  have inputMem : openInput.mem = current.mem := by rw [opened]
  have inputPC : openInput.rip = initial.cpu.rip + 32#64 := by rw [opened]
  let tag := initial.cpu.mem.read (sourceBase initial.cpu + BitVec.ofNat 64 consumed)
  have source : openInput.regs.rdx = sourceBase initial.cpu + BitVec.ofNat 64 consumed := by
    rw [opened]
    exact loop.sourceCursor
  have readTag : openInput.mem.read openInput.regs.rdx = tag := by
    rw [inputMem, source]
    exact loop.outside.read_eq _ (fun written => entry.outputSeparate _ written
      (.inr (.inr (.inr (.inl ⟨consumed, available, rfl⟩)))))
  let tagged := step tagLoad openInput
  have loadedTagEffect : tagged =
      { openInput with regs := openInput.regs.set .rax (tag.zeroExtend 64), rip := initial.cpu.rip + 35#64 } := by
    rw [show tagged = step ⟨.movx .zero .d .b .rax (.mem {base := some .rdx}), 3⟩ openInput from rfl,
      load_byte openInput .rax .rdx 3 inputRunning]
    change { openInput with
      regs := openInput.regs.set .rax ((openInput.mem.read openInput.regs.rdx).zeroExtend 64)
      rip := openInput.rip + 3#64 } = _
    rw [readTag, inputPC, BitVec.add_assoc]
    rfl
  let advanced := step tagAdvance tagged
  have advancedEffect : advanced =
      { tagged with
        regs := tagged.regs.set .rdx (tagged.regs.rdx + 1)
        flags := Flags.inc .q tagged.regs.rdx tagged.flags
        rip := initial.cpu.rip + 38#64 } := by
    rw [show advanced = step ⟨.un .inc .q (.reg .rdx), 3⟩ tagged from rfl,
      increment tagged .rdx 3 (by rw [loadedTagEffect]; exact inputRunning)]
    have p : tagged.rip = initial.cpu.rip + 35#64 := by rw [loadedTagEffect]
    rw [p, BitVec.add_assoc]
    rfl
  have advancedRunning : advanced.ms = none := by rw [advancedEffect, loadedTagEffect]; exact inputRunning
  have advancedValue : advanced.regs.rax = tag.zeroExtend 64 := by
    rw [advancedEffect, loadedTagEffect]
    rfl
  let tested := step tagTest advanced
  have testedState : tested.flags.zf = decide (tag.toNat % 4 = 0) ∧ tested.rip = initial.cpu.rip + 40#64 ∧
      tested.regs = advanced.regs ∧ tested.mem = advanced.mem ∧ tested.ms = none := by
    have result := test_tag advanced tag 2 advancedRunning advancedValue
    change tested.flags.zf = _ ∧ tested.rip = advanced.rip + 2#64 ∧ tested.regs = advanced.regs ∧
      tested.mem = advanced.mem ∧ tested.ms = none at result
    have advancePC : advanced.rip = initial.cpu.rip + 38#64 := by rw [advancedEffect]
    rw [advancePC, BitVec.add_assoc] at result
    exact result
  have copyCanonical : canonical (tested.rip + 6#64 + 143#64) = true := by
    rw [testedState.2.1, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 189 < 385 by decide)
  let final := step copyBranch tested
  have finalEffect := branch tested .ne 143 6 testedState.2.2.2.2 copyCanonical
  change final = _ at finalEffect
  have finalPC : final.rip = initial.cpu.rip + (if tag.toNat % 4 = 0 then 46#64 else 189#64) := by
    rw [finalEffect]
    by_cases literal : tag.toNat % 4 = 0 <;>
      simp [Cc.eval, testedState.1, testedState.2.1, literal, BitVec.add_assoc]
  have taggedMem : tagged.mem = current.mem := by rw [loadedTagEffect]; exact inputMem
  have taggedRun : tagged.ms = none := by rw [loadedTagEffect]; exact inputRunning
  have advancedMem : advanced.mem = current.mem := by rw [advancedEffect]; exact taggedMem
  have testedMem : tested.mem = current.mem := testedState.2.2.2.1.trans advancedMem
  have finalRun : final.ms = none := by rw [finalEffect]; exact testedState.2.2.2.2
  obtain ⟨first, firstSize, cmp, firstReadOnly⟩ := replay_readfree encodings.1 loaded loop.atTag loop.running comparedRunning
  obtain ⟨second, secondSize, openedTrace, secondReadOnly⟩ := replay_readfree encodings.2.1 (comparedMem.symm ▸ loaded)
    comparedPC comparedRunning inputRunning
  let third := [(exactSite 32).accesses openInput]
  have loadedTrace := replay_exact_event encodings.2.2.1 (inputMem.symm ▸ loaded) inputPC inputRunning taggedRun
  have thirdScope (prior : List Val) : ScopedReads initial.cpu prior third := by
    unfold third
    rw [encoding_accesses encodings.2.2.1]
    change ScopedReads initial.cpu prior
      [[⟨.fetch, openInput.rip, (exactSite 32).bytes.length⟩, ⟨.read, openInput.regs.rdx, 1⟩]]
    apply externalReadGroup
    rw [event_site_at (show 32 < 385 by decide) inputPC]
    intro lane fits
    obtain rfl : lane = 0 := by omega
    have owned : SourceByte initial.cpu openInput.regs.rdx := ⟨consumed, available, source⟩
    rw [BitVec.add_zero]
    exact owned
  obtain ⟨fourth, fourthSize, advanceTrace, fourthReadOnly⟩ := replay_readfree encodings.2.2.2.1 (taggedMem.symm ▸ loaded)
    (show tagged.rip = initial.cpu.rip + 35#64 by rw [loadedTagEffect]) taggedRun advancedRunning
  obtain ⟨fifth, fifthSize, testedTrace, fifthReadOnly⟩ := replay_readfree encodings.2.2.2.2.1 (advancedMem.symm ▸ loaded)
    (show advanced.rip = initial.cpu.rip + 38#64 by rw [advancedEffect]) advancedRunning testedState.2.2.2.2
  obtain ⟨sixth, sixthSize, branchTrace, sixthReadOnly⟩ := replay_readfree encodings.2.2.2.2.2 (testedMem.symm ▸ loaded)
    testedState.2.1 testedState.2.2.2.2 finalRun
  let executed := ((((cmp.append openedTrace).append loadedTrace).append advanceTrace).append testedTrace).append branchTrace
  refine ⟨final, _, ?_, executed, ?_, ?_, finalPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, finalRun⟩
  · simp [firstSize, secondSize, fourthSize, fifthSize, sixthSize]
  · have prefixScope := (firstReadOnly.append secondReadOnly).scopedReads (initial := initial.cpu)
    have combined := ScopedReads.append_any prefixScope thirdScope
    have fourthScope := ScopedReads.append_any combined fourthReadOnly.scopedReads
    have fifthScope := ScopedReads.append_any fourthScope fifthReadOnly.scopedReads
    exact ScopedReads.append_any fifthScope sixthReadOnly.scopedReads
  · have thirdMetadata := site_metadata_only (initial := initial.cpu) encodings.2.2.1
      (show dataSite 32 = .metadata 1 by decide) inputPC (by decide)
    change metadataTrace initial.cpu third = _ at thirdMetadata
    rw [source] at thirdMetadata
    change metadataTrace initial.cpu (first ++ second ++ third ++ fourth ++ fifth ++ sixth) = _
    simp only [metadataTrace_append, firstReadOnly.metadata_none, secondReadOnly.metadata_none,
      fourthReadOnly.metadata_none, fifthReadOnly.metadata_none, sixthReadOnly.metadata_none,
      thirdMetadata, List.nil_append, List.append_nil, readN_one_nat]
  · rw [finalEffect]
    change tested.regs.rax = _
    rw [testedState.2.2.1]
    exact advancedValue
  · rw [finalEffect]
    change tested.regs.rdx = _
    rw [testedState.2.2.1, advancedEffect, loadedTagEffect, opened]
    change current.regs.rdx + 1#64 = _
    rw [loop.sourceCursor, BitVec.ofNat_add, BitVec.add_assoc]
  all_goals
    first
    | (rw [finalEffect]; exact testedMem)
    | (rw [finalEffect]; dsimp only; rw [testedState.2.2.1, advancedEffect, loadedTagEffect, opened]; rfl)

theorem replay_end_of_input {initial : CallState} {current : Cpu} {consumed : Nat} {produced : ByteArray}
    (entry : CallEntry initial) (loop : LoopEntry initial.cpu current consumed produced)
    (loaded : ImageLoaded initial.cpu.rip current.mem) (exhausted : consumed = sourceSize initial.cpu) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧ ReadFree trace ∧
      final.rip = initial.cpu.rip + 371 ∧ final.regs = current.regs ∧
      final.mem = current.mem ∧ final.ms = none := by
  let compared := step inputCompare current
  have effect : compared =
      { current with
        flags := Flags.sub .q current.regs.rdx current.regs.r8 current.flags
        rip := current.rip + 3 } :=
    compare_q current .rdx .r8 3 loop.running
  have stillLive : compared.ms = none := by rw [effect]; exact loop.running
  have memory : compared.mem = current.mem := by rw [effect]
  have pc : compared.rip = initial.cpu.rip + 26#64 := by
    rw [effect]
    change current.rip + 3#64 = _
    rw [loop.atTag, BitVec.add_assoc]
    rfl
  have equal : current.regs.rdx = current.regs.r8 := by rw [loop.sourceCursor, loop.sourceEnd, exhausted]
  have notBelow : compared.flags.cf = false := by
    rw [effect]
    change (Flags.sub .q current.regs.rdx current.regs.r8 current.flags).cf = false
    simp [compare_q_borrow, equal]
  have target : canonical (compared.rip + 6#64 + 339#64) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact code_address entry (show 371 < 385 by decide)
  let final := step endBranch compared
  have branched : final = { compared with rip := initial.cpu.rip + 371 } := by
    rw [show final = step ⟨.jcc .ae 339, 6⟩ compared from rfl,
      branch compared .ae 339 6 stillLive target]
    simp [Cc.eval, notBelow, pc, BitVec.add_assoc]
  have finalLive : final.ms = none := by rw [branched]; exact stillLive
  obtain ⟨first, firstLen, checked, firstReadOnly⟩ := replay_readfree encodings.1 loaded loop.atTag loop.running stillLive
  obtain ⟨second, secondLen, finished, secondReadOnly⟩ := replay_readfree encodings.2.1 (memory.symm ▸ loaded) pc stillLive finalLive
  exact ⟨final, first ++ second, by simp [firstLen, secondLen], checked.append finished,
    firstReadOnly.append secondReadOnly, by rw [branched],
    by rw [branched, effect], by rw [branched, effect], finalLive⟩


end Snappy.UncompressBlock.X86_64
