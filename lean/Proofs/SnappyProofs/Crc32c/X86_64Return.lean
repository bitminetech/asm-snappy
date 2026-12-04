import SnappyProofs.Crc32c.X86_64Finish
import SnappyProofs.Crc32c.X86_64Linear
import SnappyProofs.Crc32c.X86_64Memory

namespace Snappy.Crc32c.X86_64

open X86
open SnappyProofs.Crc32c (maskWord)

def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def suffixState (s : Cpu) : Cpu :=
  executeAt 20 (executeAt 19 (executeAt 18 (maskedState s)))

def suffixTrace (s : Cpu) : List Event :=
  let masked := maskedState s
  let stored := executeAt 18 masked
  let status := executeAt 19 stored
  linearTrace 15 3 s ++ [observed masked sites[18]!, observed stored sites[19]!,
    observed status sites[20]!]

def suffixEvents (base stack dest : Val) : List Event :=
  [siteEvent base stack 52 2, siteEvent base stack 54 3, siteEvent base stack 57 5,
    siteEvent base stack 62 3 [] [⟨dest, 8⟩], siteEvent base stack 65 2,
    siteEvent base stack 67 1 [⟨stack, 8⟩]]

structure Finish (base : Val) (s : Cpu) : Prop where
  path : Run base (suffixTrace s) s (suffixState s)
  schedule : suffixTrace s = suffixEvents base s.regs.rsp s.regs.rsi
  pc : (suffixState s).rip = returnAddress s
  live : (suffixState s).ms = none
  mem : (suffixState s).mem = s.mem.writeSize .q s.regs.rsi ((maskWord (s.regs.rax.setWidth 32)).setWidth 64)
  stack : (suffixState s).regs.rsp = s.regs.rsp + 8#64
  status : (suffixState s).regs.rax = 0
  frame : callerView (suffixState s) = callerView s
  oracleBits : (suffixState s).oracle.bits = s.oracle.bits
  oracleCount : (suffixState s).oracle.cursor = s.oracle.cursor + 2

theorem frame_output {s t : Cpu} (frame : callerView t = callerView s) :
    t.regs.rsi = s.regs.rsi := by
  have same := congrArg (fun state : Cpu => state.regs.rsi) frame
  exact same

set_option maxHeartbeats 1000000 in
theorem finish {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 52#64)
    (validRet : canonical (returnAddress s) = true)
    (codeApart : SeparateOutput s.regs.rsi base 68)
    (tableApart : SeparateOutput s.regs.rsi (base + BitVec.ofNat 64 tableOffset) 1024)
    (stackApart : SeparateOutput s.regs.rsi s.regs.rsp 8) : Finish base s := by
  let masked := maskedState s
  let stored := executeAt 18 masked
  let status := executeAt 19 stored
  have phase (n : Nat) (fits : n ≤ 3) : LinearResult base 15 n s :=
    linear_steps image live pc (by change 15 + n < 21; omega)
      (fun i low high => by
        obtain rfl | rfl | rfl : i = 15 ∨ i = 16 ∨ i = 17 := by omega
        all_goals decide)
  have masking := phase 3 (by decide)
  have maskedImage : ImageLoaded base masked.mem := masking.mem.symm ▸ image
  have sameOutput : masked.regs.rsi = s.regs.rsi := frame_output masking.frame
  have maskedRax : masked.regs.rax = (maskWord (s.regs.rax.setWidth 32)).setWidth 64 :=
    masked_rax s live
  have maskedMem : masked.mem = s.mem := masking.mem
  have maskedPC : masked.rip = base + 62#64 := masking.pc
  have maskedOracle : masked.oracle.cursor = s.oracle.cursor + 1 := masking.oracleCount
  have store := straight_shape (index := 18) (s := masked) (by decide) masking.live
  have memory : stored.mem = s.mem.writeSize .q s.regs.rsi ((maskWord (s.regs.rax.setWidth 32)).setWidth 64) := by
    have storedMem : stored.mem = masked.mem.writeSize .q masked.regs.rsi masked.regs.rax := store.mem
    rw [storedMem, maskedMem, sameOutput, maskedRax]
  have newImage : ImageLoaded base stored.mem := memory.symm ▸ image_after_store image codeApart tableApart
  have storedPC : stored.rip = base + 65#64 := by
    change stored.rip = _
    rw [store.pc]
    change masked.rip + 3#64 = _
    rw [maskedPC, BitVec.add_assoc]
    rfl
  have marked := straight_shape (index := 19) (s := stored) (by decide) store.live
  have markedPC : status.rip = base + 67#64 := by
    rw [marked.pc]
    change stored.rip + 2#64 = _
    rw [storedPC, BitVec.add_assoc]
    rfl
  have markedMem : status.mem = stored.mem := marked.mem
  have sameStack : status.regs.rsp = s.regs.rsp := marked.stack.trans (store.stack.trans masking.stack)
  have returnWord : returnAddress status = returnAddress s := by
    unfold returnAddress
    rw [markedMem, memory, sameStack]
    exact return_word_after_store stackApart
  have stepStore := retireAt (s := masked) ⟨18, by decide⟩ maskedImage masking.pc
  have stepMark := retireAt (s := stored) ⟨19, by decide⟩ newImage storedPC
  have stepRet := retireAt (s := status) ⟨20, by decide⟩ (markedMem.symm ▸ newImage) markedPC
  have validStatus : canonical (returnAddress status) = true := returnWord.symm ▸ validRet
  have returned := return_result status marked.live validStatus
  refine ⟨masking.path.complete (.next (by decide) stepStore
    (.next (by decide) stepMark (.last (by decide) stepRet))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have first := phase 1 (by decide)
    have second := phase 2 (by decide)
    have beforeStore : masked.regs.rsp = s.regs.rsp := masking.stack
    have beforeStatus : stored.regs.rsp = s.regs.rsp := store.stack.trans beforeStore
    change [observed s sites[15]!, observed (linearState 15 1 s) sites[16]!,
      observed (linearState 15 2 s) sites[17]!, observed masked sites[18]!,
      observed stored sites[19]!, observed status sites[20]!] = _
    simp [suffixEvents, siteEvent, observed, sites, pc, first.pc, second.pc, maskedPC, storedPC,
      markedPC, first.stack, second.stack, beforeStore, beforeStatus, sameStack, sameOutput,
      Ea.addr, Ea.offset, memArg, Regs.get, Size.bytes]
  · change (executeAt 20 status).rip = _
    rw [returned]
    exact returnWord
  · change (executeAt 20 status).ms = _
    rw [returned]
    exact marked.live
  · change (executeAt 20 status).mem = _
    rw [returned]
    exact markedMem.trans memory
  · change (executeAt 20 status).regs.rsp = _
    rw [returned]
    exact congrArg (· + 8#64) sameStack
  · change (executeAt 20 status).regs.rax = _
    rw [returned]
    exact success_result stored store.live
  · change callerView (executeAt 20 status) = _
    rw [returned]
    exact marked.abi.trans (store.abi.trans masking.frame)
  · change (executeAt 20 status).oracle.bits = _
    rw [returned]
    exact marked.oracleBits.trans (store.oracleBits.trans masking.oracleBits)
  · change (executeAt 20 status).oracle.cursor = _
    rw [returned]
    rw [marked.oracleCount, store.oracleCount, maskedOracle]
    rfl

end Snappy.Crc32c.X86_64
