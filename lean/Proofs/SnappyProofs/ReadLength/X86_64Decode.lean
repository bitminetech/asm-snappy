import SnappyModels.ReadLengthX86
import Init.Data.BitVec.Bitblast

namespace Snappy.ReadLength.X86_64
open X86

def mem (base : GPR) (disp : Val := 0) : Operand :=
  .mem { base := some base, disp }

def loadPointer : Instr := ⟨.mov .q (.reg .rdx) (mem .rdi), 3⟩
def loadCount : Instr := ⟨.mov .q (.reg .r10) (mem .rdi 8), 4⟩
def zeroReg (r : GPR) (size : Nat) : Instr := ⟨.bin .xor .d (.reg r) (.reg r), size⟩
def cmpReg (width : Size) (a b : GPR) (size : Nat) : Instr :=
  ⟨.bin .cmp width (.reg a) (.reg b), size⟩
def cmpExpected (r : GPR) (imm : Val) (size : Nat) : Instr :=
  ⟨.bin .cmp .d (.reg r) (.imm imm), size⟩
def loadByte : Instr :=
  ⟨.movx .zero .d .b .rax (.mem { base := some .rdx, index := some .r9 }), 5⟩
def increment : Instr := ⟨.un .inc .q (.reg .r9), 3⟩
def copyPayload : Instr := ⟨.mov .d (.reg .r11) (.reg .rax), 3⟩
def maskPayload : Instr := ⟨.bin .and .d (.reg .r11) (.imm 127), 4⟩
def shiftPayload : Instr := ⟨.shift .shl .q (.reg .r11) .cl, 3⟩
def mergePayload : Instr := ⟨.bin .or .q (.reg .r8) (.reg .r11), 3⟩
def advanceShift : Instr := ⟨.bin .add .d (.reg .rcx) (.imm 7), 3⟩

def expected : List Instr := [
  loadPointer, loadCount, zeroReg .r8 3, zeroReg .rcx 2, zeroReg .r9 3,
  cmpReg .q .r9 .r10 3, ⟨.jcc .ae 53, 2⟩, loadByte, increment, cmpExpected .rcx 28 3,
  ⟨.jcc .ne 5, 2⟩, cmpExpected .rax 16 3, ⟨.jcc .ae 35, 2⟩, copyPayload, maskPayload,
  shiftPayload, mergePayload, cmpExpected .rax 128 5, ⟨.jcc .b 5, 2⟩, advanceShift,
  ⟨.jmp (.rel (-48)), 2⟩, ⟨.mov .q (mem .rsi) (.reg .r8), 3⟩,
  ⟨.mov .q (mem .rsi 8) (.reg .r9), 4⟩, zeroReg .rax 2, ⟨.ret, 1⟩,
  ⟨.mov .d (.reg .rax) (.imm 2), 5⟩, ⟨.ret, 1⟩
]

/-- Exact operands, branch displacements, and instruction widths decoded
from the emitted x86-64 machine image. -/
theorem decode_leaf : sites.map Site.instruction = expected := by
  decide +kernel

end Snappy.ReadLength.X86_64
