import SnappyProofs.FrameCompress.X86_64IterationStart
import SnappyProofs.FrameCompress.X86_64IterationCost
import SnappyProofs.FrameCompress.X86_64LoopBounds

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.ReadLength.X86_64 (Access)
open Snappy.CompressBlock.X86_64 (PreservesCaller)

theorem preserve_encoder_call {s : Invocation} {before ready finish : Cpu}
    {position count : Nat} {bytes : ByteArray} {trace : List Observation}
    (phase : EncodePhase s before ready finish position count bytes trace)
    (r : GPR) (callee : finish.regs.get r = ready.regs.get r)
    (a : r ≠ .rsp) (b : r ≠ .rdi) (c : r ≠ .rsi) (d : r ≠ .rdx) :
    finish.regs.get r = before.regs.get r :=
  callee.trans (phase.args.keep r a b c d)

theorem replay_iteration_core {s : Invocation} {cpu : Cpu} {position cursor : Nat}
    (entry : Entry s) (state : LoopReady s cpu position cursor) (more : position < s.place.input.size) :
    ∃ start readyC afterC headC pathC prep readyB afterB data pathB select finish,
      LocalPath s.place.code cpu start (chunkCheckTrace s.place.code ++ chunkLimitTrace s.place.code) ∧
      BeforeChecksum s start position (nextWidth s position) ∧
      start.mem = cpu.mem ∧ start.regs.r12 = cpu.regs.r12 ∧ start.regs.r14 = cpu.regs.r14 ∧
      start.regs.rbp = cpu.regs.rbp ∧
      LocalPath s.place.code start readyC headC ∧
      LinkedPath s.place.code readyC afterC pathC ∧
      ChecksumPhase s start afterC position (nextWidth s position) headC pathC ∧
      LocalPath s.place.code afterC prep
        (preambleEntryTrace s.place.code s.place.localBase ++
          varintTrace s.place.code (preambleAt s.place) (nextWidth s position) 3) ∧
      PreambleResult s afterC prep position (nextWidth s position) ∧
      LocalPath s.place.code prep readyB (encoderCallTrace s.place.code s.place.localBase) ∧
      LinkedPath s.place.code readyB afterB pathB ∧
      EncodePhase s prep readyB afterB position (nextWidth s position) data pathB ∧
      EmitReady s afterB (chunkBytes s position (nextWidth s position)) (encodedBody (nextWidth s position) data)
        position cursor ∧
      let source := (chunkBytes s position (nextWidth s position)).toList
      let block := encodedBody (nextWidth s position) data
      let k := chooseKind source.length block.length
      let selected := choosePayload k source block
      LocalPath s.place.code afterB finish (emitTrace s.place.code afterB select k selected.length) ∧
      Chosen s.place.code afterB select (chunkBytes s position (nextWidth s position)) block ∧
      PacketDone s.place.code select finish k source selected := by
  obtain ⟨start, first, checksumReady, stable, sourceCount, outputAddress, targetCursor⟩ := state.to_checksum entry more
  obtain ⟨readyC, afterC, headC, pathC, invokeC, callC, crc⟩ := replay_checksum_phase entry checksumReady
  obtain ⟨prep, preamblePath, preamble⟩ := replay_chunk_preamble entry crc.output
  obtain ⟨readyB, afterB, data, pathB, invokeB, callB, encoder⟩ := replay_encode_phase entry preamble
  have registry : SelectionRegisters s afterB position cursor := by
    constructor
    · have block : afterB.regs.rbx = prep.regs.rbx :=
        preserve_encoder_call encoder .rbx encoder.compressed.restores.rbx (by decide) (by decide) (by decide) (by decide)
      have setup : prep.regs.rbx = afterC.regs.rbx := preamble.kept .rbx (by decide) (by decide) (by decide)
      have old : afterC.regs.rbx = start.regs.rbx := crc.kept .rbx (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      exact block.trans (setup.trans (old.trans checksumReady.source))
    · have block : afterB.regs.r15 = prep.regs.r15 :=
        preserve_encoder_call encoder .r15 encoder.compressed.restores.r15 (by decide) (by decide) (by decide) (by decide)
      have setup : prep.regs.r15 = afterC.regs.r15 := preamble.kept .r15 (by decide) (by decide) (by decide)
      have old : afterC.regs.r15 = start.regs.r15 := crc.kept .r15 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      exact block.trans (setup.trans (old.trans checksumReady.position))
    · have block : afterB.regs.rbp = prep.regs.rbp :=
        preserve_encoder_call encoder .rbp encoder.compressed.restores.rbp (by decide) (by decide) (by decide) (by decide)
      have setup : prep.regs.rbp = afterC.regs.rbp := preamble.kept .rbp (by decide) (by decide) (by decide)
      have old : afterC.regs.rbp = start.regs.rbp := crc.kept .rbp (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      exact block.trans (setup.trans (old.trans (targetCursor.trans state.pointer)))
    · have block : afterB.regs.r13 = prep.regs.r13 :=
        preserve_encoder_call encoder .r13 encoder.compressed.restores.r13 (by decide) (by decide) (by decide) (by decide)
      exact block.trans preamble.ready.scratch
  have room := state.packetRoom more
  have emit := replay_choice_input entry crc preamble encoder registry room
  obtain ⟨select, finish, emitted, selection, packet⟩ := replay_emit_phase entry emit
  exact ⟨start, readyC, afterC, headC, pathC, prep, readyB, afterB, data, pathB, select, finish,
    first, checksumReady, stable, sourceCount, outputAddress, targetCursor, invokeC, callC, crc,
    preamblePath, preamble, invokeB, callB, encoder, emit, emitted, selection, packet⟩

end Snappy.FrameCompress.X86_64
