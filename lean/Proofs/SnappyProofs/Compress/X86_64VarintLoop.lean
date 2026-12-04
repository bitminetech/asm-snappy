import SnappyProofs.Compress.X86_64VarintSteps
import SnappyProofs.FrameCompress.EthLibPreamble

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Site readOperandAccess)
open EthLib.Networking.Encoding.Varint

def varintTrace (base cursor : Val) (remaining : Nat) : Nat → List Access
  | 0 => []
  | fuel + 1 => varintCheck base remaining ++
    if remaining < 128 then varintLast base cursor
    else varintMore base cursor ++ varintTrace base (cursor + 1#64) (remaining / 128) fuel

def storeGroups (memory : Mem) (address : Val) : List UInt8 → Mem
  | [] => memory
  | byte :: tail => storeGroups (memory.write address byte.toBitVec) (address + 1#64) tail

structure VarintDone (base : Val) (fuel : Nat) (before after : Cpu) : Prop where
  pc : after.rip = base + 143#64
  live : after.ms = none
  pointer : after.regs.rdi = before.regs.rdi + BitVec.ofNat 64 (encodeAux before.regs.rax.toNat fuel).length
  output : after.mem = storeGroups before.mem before.regs.rdi (encodeAux before.regs.rax.toNat fuel)
  loaded : ImageLoaded base after.mem
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rdx → r ≠ .rdi → after.regs.get r = before.regs.get r

theorem replay_varint_loop {base : Val} {s : Cpu} (fuel : Nat)
    (fits : s.regs.rax.toNat < 128 ^ fuel) (nonzero : 0 < fuel)
    (image : ImageLoaded base s.mem) (pc : s.rip = base + 109#64) (live : s.ms = none)
    (headTarget : canonical (base + 109#64) = true) (lastTarget : canonical (base + 138#64) = true)
    (away : ∀ off < 263, ∀ i < fuel,
      base + BitVec.ofNat 64 off ≠ s.regs.rdi + BitVec.ofNat 64 i) :
    ∃ finish stepCount, Path base s finish stepCount (varintTrace base s.regs.rdi s.regs.rax.toNat fuel) ∧
      stepCount ≤ 8 * fuel ∧ VarintDone base fuel s finish := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨tested, checked, testedPC, testedLive, regs, memory⟩ := replay_varint_check image pc live lastTarget
    have value : tested.regs.rax = s.regs.rax := congrArg Regs.rax regs
    have cursor : tested.regs.rdi = s.regs.rdi := congrArg Regs.rdi regs
    have testedImage : ImageLoaded base tested.mem := memory.symm ▸ image
    have writes : ∀ off < 263, base + BitVec.ofNat 64 off ≠ tested.regs.rdi := by
      intro off hi
      rw [cursor]
      simpa using away off hi 0 (by omega)
    by_cases short : s.regs.rax.toNat < 128
    · have lastPC : tested.rip = base + 138#64 := by simpa only [short, ite_true] using testedPC
      obtain ⟨finish, done, endAt, doneLive, wrote, advanced, finalImage⟩ :=
        replay_varint_last testedImage lastPC testedLive writes
      have bits : (finish.regs.rdi) = tested.regs.rdi + 1#64 := by rw [advanced]; rfl
      have encoded : encodeAux s.regs.rax.toNat (fuel + 1) = [UInt8.ofNat s.regs.rax.toNat] := by
        simp [encodeAux, groupSize, payloadBits, short]
      refine ⟨finish, 4, ?_, by omega, ⟨endAt, doneLive, ?_, ?_, finalImage, ?_⟩⟩
      · rw [cursor] at done
        simpa only [varintTrace, short, ite_true] using checked.append done
      · rw [bits, cursor, encoded]; rfl
      · rw [wrote, memory, cursor, value, encoded]
        rfl
      · intro r _ _ other
        rw [advanced, regs]
        cases r <;> first | contradiction | rfl
    · have morePC : tested.rip = base + 117#64 := by simpa only [short, ite_false] using testedPC
      obtain ⟨next, executed, group⟩ := replay_varint_more testedImage morePC testedLive headTarget writes
      have nextCursor : next.regs.rdi = s.regs.rdi + 1#64 := group.cursor.trans (congrArg (· + 1#64) cursor)
      have divided : next.regs.rax.toNat = s.regs.rax.toNat / 128 := by
        rw [group.shifted, value, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have remaining : next.regs.rax.toNat < 128 ^ fuel := by
        rw [divided]
        rw [Nat.pow_succ] at fits
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr fits
      have positive : 0 < fuel := by
        cases fuel with
        | zero => change s.regs.rax.toNat < 128 at fits; omega
        | succ fuel => omega
      have restFits : ∀ off < 263, ∀ i < fuel,
          base + BitVec.ofNat 64 off ≠ next.regs.rdi + BitVec.ofNat 64 i := by
        intro off ho i hi
        rw [nextCursor, BitVec.add_assoc]
        change _ ≠ s.regs.rdi + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
        have later := away off ho (1 + i) (by omega)
        rw [BitVec.ofNat_add] at later
        exact later
      obtain ⟨finish, count, path, bounded, tail⟩ := ih remaining positive group.loaded group.pc group.live restFits
      have encoded : encodeAux s.regs.rax.toNat (fuel + 1) =
          varintGroup s.regs.rax :: encodeAux (s.regs.rax.toNat / 128) fuel := by
        simp [encodeAux, groupSize, payloadBits, continuation, short, varintGroup_natural]
      refine ⟨finish, 2 + (6 + count), ?_, by omega, ⟨tail.pc, tail.live, ?_, ?_, tail.loaded, ?_⟩⟩
      · rw [nextCursor, divided] at path
        rw [cursor] at executed
        simpa only [varintTrace, short, ite_false, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          checked.append (executed.append path)
      · rw [tail.pointer, divided, nextCursor, encoded, List.length_cons, BitVec.ofNat_add]
        bv_omega
      · rw [tail.output, divided, nextCursor, group.memory, memory, cursor, value, encoded, storeGroups]
        have groupValue : (varintGroup s.regs.rax).toBitVec =
            ((s.regs.rax ||| 128#64).setWidth 8) := by
          simp only [varintGroup, short, ite_false]
          rfl
        rw [groupValue]
      · intro r x y z
        exact (tail.kept r x y z).trans ((group.kept r x y z).trans (congrArg (fun regs => regs.get r) regs))

end Snappy.Compress.X86_64
