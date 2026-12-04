import SnappyProofs.Compress.RISCV64CalleeEntry

noncomputable section

set_option maxRecDepth 8000

namespace Snappy.Compress.RISCV64

open LeanRV64D SnappyProofs.RISCV64Scalar
open Snappy.ReadLength.RISCV64 (Event Region)
open Snappy.GetUncompressedLength.RISCV64 (containsSubregion)

def ChangedByEncoder (call : Encoder.Call) (bytes : ByteArray) (a : Addr) : Prop :=
  call.cursorRegion.contains a 1 ∨ call.scratchRegion.contains a 1 ∨ call.stackRegion.contains a 1 ∨
    (⟨call.target, bytes.size⟩ : Region).contains a 1

theorem actualPatchWithin {call : Encoder.Call} {bytes : ByteArray}
    (bound : bytes.size ≤ call.input.length + call.input.length / 15 + 1) :
    call.targetRegion.contains call.target bytes.size := by
  unfold Encoder.Call.targetRegion Region.contains
  have budgets : bytes.size ≤ 3 + call.input.length + call.input.length / 6 := by omega
  exact ⟨Nat.le_refl _, Nat.add_le_add_left budgets _⟩

theorem changedByEncoderGranted {start : Invocation} {call : Encoder.Call} (shape : Transfer start call)
    {bytes : ByteArray} (bound : bytes.size ≤ call.input.length + call.input.length / 15 + 1)
    {a : Addr} (changed : ChangedByEncoder call bytes a) : Writable start.place a 1 := by
  apply transferWrite shape
  rcases changed with cursor | scratch | stack | output
  · exact .inl cursor
  · exact .inr (.inl scratch)
  · exact .inr (.inr (.inr stack))
  · exact .inr (.inr (.inl (containsSubregion (actualPatchWithin bound) output)))

structure EncoderReturned (start : Invocation) (raw : Encoder.Image) (call : Encoder.Call)
    (finish : Cursor start) (bytes : ByteArray) (trace : List Event) : Prop where
  result : Encoder.Result raw call finish.machine finish.cpu finish.memory bytes trace
  pc : finish.cpu.pc = start.place.code + 166#64
  registers : ∀ r, Encoder.Preserved r → finish.cpu.reg r = call.view.reg r
  cursor : finish.memory.read64 call.cursor = call.target + BitVec.ofNat 64 bytes.size
  reference : SnappyReference.blockElementsEncoding call.input.toByteArray bytes
  bound : bytes.size ≤ call.input.length + call.input.length / 15 + 1
  written : ∀ i b, bytes.toList[i]? = some b → finish.memory.read8 (call.target + BitVec.ofNat 64 i) = b.toBitVec
  outside : ∀ addr, ¬ChangedByEncoder call bytes addr →
    finish.memory.cells addr = call.memory.cells addr ∧
      finish.machine.mem.get? addr.toNat = call.machine.mem.get? addr.toNat

theorem invokeEncoder {start : Invocation} {raw : Encoder.Image} (verified : Encoder.Verified raw)
    (cur : Cursor start) (processed written : Nat)
    (shape : Transfer start (encoderCall start cur processed written))
    (setup : EncoderArgs start.place cur.cpu)
    (entry : Encoder.Entry raw (encoderCall start cur processed written)) :
    ∃ finish : Cursor start, ∃ bytes trace,
      Path raw start.place trace cur.machine finish.machine ∧
      EncoderReturned start raw (encoderCall start cur processed written) finish bytes trace ∧
      trace.length ≤ Encoder.retirementBound (encoderCall start cur processed written).input.length := by
  let call := encoderCall start cur processed written
  obtain ⟨m, view, memory, bytes, trace, checked⟩ := verified.executes call entry
  have copy := checked
  obtain ⟨path, pc, regs, ram, system, perms, retained, _status, cursor, reference, bound, encoded,
    frame, steps, _scope, _owned⟩ := copy
  have frameOutside (addr : Addr) (away : ¬ChangedByEncoder call bytes addr) :
      memory.cells addr = cur.memory.cells addr ∧ m.mem.get? addr.toNat = cur.machine.mem.get? addr.toNat :=
    frame addr (fun h => away (.inl h)) (fun h => away (.inr (.inl h)))
      (fun h => away (.inr (.inr (.inl h)))) (fun h => away (.inr (.inr (.inr h))))
  let finish : Cursor start :=
    ⟨m, view, memory, regs, ram, cur.system.trans system, composePermissions cur.permissions perms,
      fun a out => (frameOutside a (fun changed => out (changedByEncoderGranted shape bound changed))).1.trans
        (cur.cells a out),
      fun a out => (frameOutside a (fun changed => out (changedByEncoderGranted shape bound changed))).2.trans
        (cur.raw a out)⟩
  exact ⟨finish, bytes, trace, .encoder path,
    ⟨checked, pc.trans setup.continuation, retained, cursor, reference, bound, encoded, frameOutside⟩, steps⟩

end Snappy.Compress.RISCV64
