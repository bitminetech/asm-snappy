import SnappyProofs.Crc32c.RISCV64Replay

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

inductive Arithmetic
  | left (dst src : Reg) (count : BitVec 6)
  | right (dst src : Reg) (count : BitVec 6)
  | compressedLeft (dst : Reg) (count : BitVec 6)
  | crcRightEight
  | compressedAdd (dst src : Reg)
  | immediate (dst src : Reg) (imm : BitVec 12)
  | compressedImmediate (dst : Reg) (imm : BitVec 6)
  | loadImmediate (dst : Reg) (imm : BitVec 6)
  | move (dst src : Reg)
  | andImmediate (dst src : Reg) (imm : BitVec 12)
  | xor (dst src other : Reg)
  | or (dst src other : Reg)
  | upper (dst : Reg) (imm : BitVec 20) (pcRelative : Bool)

def Arithmetic.bytes : Arithmetic → Nat
  | .compressedLeft .. | .crcRightEight | .compressedAdd .. | .compressedImmediate ..
  | .loadImmediate .. | .move .. => 2
  | _ => 4

def Arithmetic.ast : Arithmetic → instruction
  | .left d x n => .SHIFTIOP (n, .Regidx x, .Regidx d, .SLLI)
  | .right d x n => .SHIFTIOP (n, .Regidx x, .Regidx d, .SRLI)
  | .compressedLeft d n => .C_SLLI (n, .Regidx d)
  | .crcRightEight => .C_SRLI (8, .Cregidx 7)
  | .compressedAdd d x => .C_ADD (.Regidx d, .Regidx x)
  | .immediate d x i => .ITYPE (i, .Regidx x, .Regidx d, .ADDI)
  | .compressedImmediate d i => .C_ADDI (i, .Regidx d)
  | .loadImmediate d i => .C_LI (i, .Regidx d)
  | .move d x => .C_MV (.Regidx d, .Regidx x)
  | .andImmediate d x i => .ITYPE (i, .Regidx x, .Regidx d, .ANDI)
  | .xor d x y => .RTYPE (.Regidx y, .Regidx x, .Regidx d, .XOR)
  | .or d x y => .RTYPE (.Regidx y, .Regidx x, .Regidx d, .OR)
  | .upper d i relative => .UTYPE (i, .Regidx d, if relative then .AUIPC else .LUI)

def upperOffset (imm : BitVec 20) : Addr := (imm ++ 0#12).signExtend 64

def upperValue (s : CPU) (imm : BitVec 20) (op : uop) : Addr :=
  match op with
  | .LUI => upperOffset imm
  | .AUIPC => s.pc + upperOffset imm

def Arithmetic.result (s : CPU) : Arithmetic → CPU
  | .left d x n => (s.put d (s.reg x <<< n.toNat)).advance 4
  | .right d x n => (s.put d (s.reg x >>> n.toNat)).advance 4
  | .compressedLeft d n => (s.put d (s.reg d <<< n.toNat)).advance 2
  | .crcRightEight => (s.put 15 (s.reg 15 >>> 8)).advance 2
  | .compressedAdd d x => (s.put d (s.reg d + s.reg x)).advance 2
  | .immediate d x i => (s.put d (s.reg x + i.signExtend 64)).advance 4
  | .compressedImmediate d i => (s.put d (s.reg d + (i.signExtend 12).signExtend 64)).advance 2
  | .loadImmediate d i => (s.put d (s.reg 0 + (i.signExtend 12).signExtend 64)).advance 2
  | .move d x => (s.put d (s.reg 0 + s.reg x)).advance 2
  | .andImmediate d x i => (s.put d (s.reg x &&& i.signExtend 64)).advance 4
  | .xor d x y => (s.put d (s.reg x ^^^ s.reg y)).advance 4
  | .or d x y => (s.put d (s.reg x ||| s.reg y)).advance 4
  | .upper d i relative => (s.put d (upperValue s i (if relative then .AUIPC else .LUI))).advance 4

theorem run_upper (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (d : Reg) (i : BitVec 20) (op : uop) :
    (execute_UTYPE i (.Regidx d) op).run m =
      .ok (.Retire_Success ()) (writeGpr m d (upperValue s i op)) := by
  cases op <;> simp only [execute_UTYPE, upperValue, upperOffset, run_bind, run_pure, run_writeGpr,
    run_get_arch_pc m s view, RETIRE_SUCCESS] <;> rfl

private theorem Arithmetic.retired (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s)
    (action : Arithmetic) : RegisterRetires m action.bytes action.ast (action.result s) := by
  cases action with
  | left d x n =>
    apply retire_register_write m s view 4 _ d (s.reg x <<< n.toNat)
    exact run_SHIFTIOP _ s (view.next (s.advance 4).pc) d x n .SLLI
  | right d x n =>
    apply retire_register_write m s view 4 _ d (s.reg x >>> n.toNat)
    exact run_SHIFTIOP _ s (view.next (s.advance 4).pc) d x n .SRLI
  | compressedLeft d n =>
    apply retire_expanded_register_write m s view 2 _
      (.SHIFTIOP (n, .Regidx d, .Regidx d, .SLLI)) d (s.reg d <<< n.toNat)
    · rfl
    · exact run_SHIFTIOP _ s (view.next (s.advance 2).pc) d d n .SLLI
  | crcRightEight =>
    apply retire_expanded_register_write m s view 2 _
      (.SHIFTIOP (8, .Regidx 15, .Regidx 15, .SRLI)) 15 (s.reg 15 >>> 8)
    · rfl
    · exact run_SHIFTIOP _ s (view.next (s.advance 2).pc) 15 15 8 .SRLI
  | compressedAdd d x =>
    apply retire_expanded_register_write m s view 2 _
      (.RTYPE (.Regidx x, .Regidx d, .Regidx d, .ADD)) d (s.reg d + s.reg x)
    · rfl
    · exact run_RTYPE _ s (view.next (s.advance 2).pc) d d x .ADD
  | immediate d x i =>
    apply retire_register_write m s view 4 _ d (s.reg x + i.signExtend 64)
    exact run_ITYPE _ s (view.next (s.advance 4).pc) d x i .ADDI
  | compressedImmediate d i =>
    apply retire_expanded_register_write m s view 2 _
      (.ITYPE (i.signExtend 12, .Regidx d, .Regidx d, .ADDI)) d (s.reg d + (i.signExtend 12).signExtend 64)
    · rfl
    · exact run_ITYPE _ s (view.next (s.advance 2).pc) d d (i.signExtend 12) .ADDI
  | loadImmediate d i =>
    apply retire_expanded_register_write m s view 2 _
      (.ITYPE (i.signExtend 12, .Regidx 0, .Regidx d, .ADDI)) d (s.reg 0 + (i.signExtend 12).signExtend 64)
    · rfl
    · exact run_ITYPE _ s (view.next (s.advance 2).pc) d 0 (i.signExtend 12) .ADDI
  | move d x =>
    apply retire_expanded_register_write m s view 2 _
      (.RTYPE (.Regidx x, .Regidx 0, .Regidx d, .ADD)) d (s.reg 0 + s.reg x)
    · rfl
    · exact run_RTYPE _ s (view.next (s.advance 2).pc) d 0 x .ADD
  | andImmediate d x i =>
    apply retire_register_write m s view 4 _ d (s.reg x &&& i.signExtend 64)
    exact run_ITYPE _ s (view.next (s.advance 4).pc) d x i .ANDI
  | xor d x y =>
    apply retire_register_write m s view 4 _ d (s.reg x ^^^ s.reg y)
    exact run_RTYPE _ s (view.next (s.advance 4).pc) d x y .XOR
  | or d x y =>
    apply retire_register_write m s view 4 _ d (s.reg x ||| s.reg y)
    exact run_RTYPE _ s (view.next (s.advance 4).pc) d x y .OR
  | upper d i relative =>
    cases relative
    · apply retire_register_write m s view 4 _ d (upperValue s i .LUI)
      exact run_upper _ s (view.next (s.advance 4).pc) d i .LUI
    · apply retire_register_write m s view 4 _ d (upperValue s i .AUIPC)
      exact run_upper _ s (view.next (s.advance 4).pc) d i .AUIPC

def StartsAt (offset : Nat) : List Site → Prop
  | [] => True
  | site :: rest => site.offset = offset ∧ StartsAt (offset + site.encoding.bytes.length) rest

private theorem Arithmetic.result_pc (action : Arithmetic) (s : CPU) :
    (action.result s).pc = s.pc + BitVec.ofNat 64 action.bytes := by
  cases action <;> rfl

set_option maxHeartbeats 3000000 in
theorem fetch_arithmetic (entry : RegisterMachine) (memory : Memory) (base : Addr)
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (path : List Site) (actions : List Arithmetic) (offset : Nat)
    (positions : StartsAt offset path)
    (registered : ∀ site ∈ path, site ∈ sites)
    (decoded : path.map (fun site => (site.encoding.bytes.length, site.instruction)) =
      actions.map (fun action => (action.bytes, action.ast)))
    (m : RegisterMachine) (s : CPU) (view : RegistersAgree m s) (same : SystemRegistersAgree entry m)
    (wherePC : s.pc = base + BitVec.ofNat 64 offset) (ram : RAMAgrees memory m) :
    ∃ after, FetchedRun base m path after ∧ RegistersAgree after (actions.foldl Arithmetic.result s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after := by
  induction actions generalizing path offset m s with
  | nil =>
    cases path with
    | nil => exact ⟨m, FetchedRun.done base m, view, rfl, fun _ _ => rfl⟩
    | cons site rest => simp at decoded
  | cons action remaining ih =>
    cases path with
    | nil => simp at decoded
    | cons site rest =>
      obtain ⟨atSlot, remainingPositions⟩ := positions
      have shape := List.cons.inj decoded
      have width : site.encoding.bytes.length = action.bytes := congrArg Prod.fst shape.1
      have ast : site.instruction = action.ast := congrArg Prod.snd shape.1
      have pc : m.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
        rw [view.pc, wherePC, atSlot]
      obtain ⟨next, executes, nextView, memoryEq, sys⟩ := action.retired m s view
      have nextPC :
          (action.result s).pc = base + BitVec.ofNat 64 (offset + site.encoding.bytes.length) := by
        rw [Arithmetic.result_pc, wherePC, BitVec.ofNat_add, width, BitVec.add_assoc]
      have memoryNext : RAMAgrees memory next := by
        intro address mapped
        rw [memoryEq]
        exact ram address mapped
      obtain ⟨final, restRuns, finalView, endMemory, endSystem⟩ :=
        ih rest _ remainingPositions
          (fun row appears => registered row (List.mem_cons_of_mem _ appears))
          shape.2 next (action.result s) nextView (same.trans sys) nextPC memoryNext
      have headExecutes : (retireScalar site.encoding.bytes.length site.instruction).run m =
          .ok true next := by
        rw [width, ast]
        exact executes
      have fetched := fetch_step code profile bare same ram
        (registered site List.mem_cons_self) pc headExecutes
      exact ⟨final, FetchedRun.step pc fetched restRuns, finalView,
        endMemory.trans memoryEq, sys.trans endSystem⟩

end Snappy.Crc32c.RISCV64
