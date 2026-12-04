import SnappyProofs.UncompressBlock.X86_64Memory
import SnappyProofs.UncompressBlock.X86_64Tag

namespace Snappy.UncompressBlock.X86_64

open X86

inductive PayloadMove where
  | literalByte | literalWord | copyByte | copyWord
  deriving DecidableEq

def PayloadMove.size : PayloadMove → Size
  | .literalByte | .copyByte => .b
  | .literalWord | .copyWord => .q

def PayloadMove.src : PayloadMove → GPR
  | .literalByte | .literalWord => .rdx
  | .copyByte | .copyWord => .rcx

def PayloadMove.readPC : PayloadMove → Nat
  | .literalWord => 142
  | .literalByte => 167
  | .copyWord => 325
  | .copyByte => 354

def PayloadMove.load (move : PayloadMove) : Instr :=
  if move.size = .q then ⟨.mov .q (.reg .rax) (.mem {base := some move.src}), 3⟩
  else ⟨.movx .zero .d .b .rax (.mem {base := some move.src}), 3⟩

def PayloadMove.store (move : PayloadMove) : Instr :=
  ⟨.mov move.size (.mem {base := some .r11}) (.reg .rax), 3⟩

private theorem payloadEncodings (move : PayloadMove) :
    AtEncoding move.readPC move.load ∧ AtEncoding (move.readPC + 3) move.store := by
  cases move <;> decide +kernel

set_option linter.unusedSimpArgs false in
private theorem fetch_word (state : Cpu) (source : GPR) (running : state.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some source}), 3⟩ state =
      { state with regs := state.regs.set .rax (state.mem.readSize .q (state.regs.get source))
                   rip := state.rip + 3 } := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, Value.writeView, Value.trunc_q]

set_option linter.unusedSimpArgs false in
private theorem load_effect (move : PayloadMove) (current : Cpu) (running : current.ms = none) :
    step move.load current =
      { current with regs := current.regs.set .rax (current.mem.readSize move.size (current.regs.get move.src))
                     rip := current.rip + 3 } := by
  cases move
  · simpa [PayloadMove.load, PayloadMove.size, PayloadMove.src, Mem.readSize, Mem.readN, Size.bytes] using
      load_byte current .rax .rdx 3 running
  · exact fetch_word current .rdx running
  · simpa [PayloadMove.load, PayloadMove.size, PayloadMove.src, Mem.readSize, Mem.readN, Size.bytes] using
      load_byte current .rax .rcx 3 running
  · exact fetch_word current .rcx running

set_option linter.unusedSimpArgs false in
private theorem store_effect (move : PayloadMove) (current : Cpu) (running : current.ms = none) :
    step move.store current =
      { current with mem := current.mem.writeSize move.size current.regs.r11 (Value.trunc move.size current.regs.rax)
                     rip := current.rip + 3 } := by
  simp [PayloadMove.store, step, Cpu.stopped, running, Op.lockIllegal, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Cpu.readMem, Cpu.writeMem,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get]

private theorem load_fits (move : PayloadMove) (current : Cpu) :
    Value.trunc move.size (current.mem.readSize move.size (current.regs.get move.src)) =
      current.mem.readSize move.size (current.regs.get move.src) := by
  cases move
  all_goals
    first
    | exact Value.trunc_q _
    | apply trunc_small
      simp [PayloadMove.size, Mem.readSize, Size.bytes, Mem.readN, Size.bits]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)

def PayloadMove.entrySource (move : PayloadMove) (initial : Cpu) (address : Val) : Prop :=
  match move with
  | .literalWord | .literalByte => SourceByte initial address
  | .copyWord | .copyByte => False

theorem replay_payload_move {initial : CallState} {current : Cpu} (move : PayloadMove)
    (loaded : ImageLoaded initial.cpu.rip current.mem) (running : current.ms = none)
    (atRead : current.rip = initial.cpu.rip + BitVec.ofNat 64 move.readPC) :
    ∃ final trace, trace.length = 2 ∧ Traced initial.cpu.rip trace current final ∧
      metadataTrace initial.cpu trace = [] ∧
      final.rip = initial.cpu.rip + BitVec.ofNat 64 (move.readPC + 6) ∧
      final.regs = current.regs.set .rax (current.mem.readSize move.size (current.regs.get move.src)) ∧
      final.mem = current.mem.writeSize move.size current.regs.r11
        (current.mem.readSize move.size (current.regs.get move.src)) ∧ final.ms = none ∧
      (∀ prior, (∀ lane < move.size.bytes,
        move.entrySource initial.cpu (current.regs.get move.src + BitVec.ofNat 64 lane) ∨
          current.regs.get move.src + BitVec.ofNat 64 lane ∈ prior) → ScopedReads initial.cpu prior trace) := by
  let source := current.regs.get move.src
  let loadedValue := current.mem.readSize move.size source
  let afterLoad := step move.load current
  have readEffect := load_effect move current running
  change afterLoad = _ at readEffect
  have loadLive : afterLoad.ms = none := by rw [readEffect]; exact running
  have loadMem : afterLoad.mem = current.mem := by rw [readEffect]
  have loadRip : afterLoad.rip = initial.cpu.rip + BitVec.ofNat 64 (move.readPC + 3) := by
    rw [readEffect]
    change current.rip + 3#64 = _
    rw [atRead, BitVec.add_assoc, ← BitVec.ofNat_add]
  let final := step move.store afterLoad
  have written := store_effect move afterLoad loadLive
  change final = _ at written
  have finalPC : final.rip = initial.cpu.rip + BitVec.ofNat 64 (move.readPC + 6) := by
    rw [written]
    change afterLoad.rip + 3#64 = _
    rw [loadRip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have finalMem : final.mem = current.mem.writeSize move.size current.regs.r11 loadedValue := by
    rw [written]
    change afterLoad.mem.writeSize move.size afterLoad.regs.r11 (Value.trunc move.size afterLoad.regs.rax) = _
    rw [readEffect]
    exact congrArg (current.mem.writeSize move.size current.regs.r11) (load_fits move current)
  have finalLive : final.ms = none := by rw [written]; exact loadLive
  have read := replay_exact_event (payloadEncodings move).1 loaded atRead running loadLive
  have write := replay_exact_event (payloadEncodings move).2 (loadMem.symm ▸ loaded) loadRip loadLive finalLive
  let a := (exactSite move.readPC).accesses current
  let b := (exactSite (move.readPC + 3)).accesses afterLoad
  refine ⟨final, [a] ++ [b], rfl, read.append write, ?_, finalPC,
    by rw [written, readEffect], finalMem, finalLive, ?_⟩
  · rw [metadataTrace_append]
    have loadNoMetadata : metadataTrace initial.cpu [a] = [] := by
      unfold a
      rw [encoding_accesses (payloadEncodings move).1]
      have offset := exact_trace_offset (show move.readPC < 385 by cases move <;> decide) atRead
      cases move <;> simp [metadataTrace, metadataEvent, DataSite.accesses, dataSite, offset,
        PayloadMove.readPC]
    have writeReadFree : ReadFree [b] := by
      unfold b
      rw [encoding_accesses (payloadEncodings move).2]
      apply NoData.readFree
      cases move <;> exact True.intro
    simp only [List.append_nil, loadNoMetadata, writeReadFree.metadata_none]
  · intro prior allowed
    have readScope : ScopedReads initial.cpu prior [a] := by
      unfold a
      rw [encoding_accesses (payloadEncodings move).1]
      have correct : (dataSite move.readPC).accesses current =
          [⟨.read, current.regs.get move.src, move.size.bytes⟩] := by cases move <;> rfl
      rw [correct]
      refine .next ?_ (.done _)
      intro access present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · intro impossible
        contradiction
      · intro _ lane inside
        rw [event_site_at (show move.readPC < 385 by cases move <;> decide) atRead]
        have entrySource : EntryRead initial.cpu (dataSite move.readPC) = move.entrySource initial.cpu := by
          cases move <;> rfl
        rw [entrySource]
        have isPayload : PayloadSite (dataSite move.readPC) := by
          cases move
          · exact Or.inl ⟨1, rfl⟩
          · exact Or.inl ⟨8, rfl⟩
          · exact Or.inr ⟨1, rfl⟩
          · exact Or.inr ⟨8, rfl⟩
        exact (allowed lane inside).imp_right (fun earlier => ⟨isPayload, earlier⟩)
    have writeScope : ReadFree [b] := by
      unfold b
      rw [encoding_accesses (payloadEncodings move).2]
      apply NoData.readFree
      cases move <;> exact True.intro
    exact readScope.append (writeScope.scopedReads _)

end Snappy.UncompressBlock.X86_64
