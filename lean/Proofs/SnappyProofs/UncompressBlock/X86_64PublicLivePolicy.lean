import SnappyProofs.UncompressBlock.X86_64Public

namespace Snappy.UncompressBlock.X86_64

open X86

inductive LiveField where
  | reg (r : GPR)
  | carry
  | zero
  deriving DecidableEq, Repr

instance : BEq LiveField := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq LiveField where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def LiveField.value (s : Cpu) : LiveField → Val
  | .reg r => s.regs.get r
  | .carry => if s.flags.cf then 1 else 0
  | .zero => if s.flags.zf then 1 else 0

def LiveAgreement (fields : List LiveField) (left right : Cpu) : Prop :=
  left.rip = right.rip ∧ left.ms = right.ms ∧
    ∀ field ∈ fields, field.value left = field.value right

def addressesUsed (ea : Ea) : List LiveField :=
  (ea.base.toList ++ ea.index.toList).map .reg

def operandUsed : Operand → List LiveField
  | .reg r _ => [.reg r]
  | .mem ea => addressesUsed ea
  | .imm _ => []

def wholeRegister (sz : Size) (high : Bool) : Bool := !high && (sz == .q || sz == .d)

def destinationUsed (sz : Size) : Operand → List LiveField
  | .reg r high => if wholeRegister sz high then [] else [.reg r]
  | .mem ea => addressesUsed ea
  | .imm _ => []

def destinationSet (sz : Size) : Operand → List LiveField
  | .reg r high => if wholeRegister sz high then [.reg r] else []
  | _ => []

def conditionUsed : Cc → List LiveField
  | .b | .ae => [.carry]
  | .e | .ne => [.zero]
  | .a => [.carry, .zero]
  | _ => [.carry, .zero]

def binZeroSelf (k : BinKind) (sz : Size) (dst src : Operand) : Bool :=
  decide (k = .xor) && (sz == .d || sz == .q) && decide (dst = src)

def staticUsed (i : Instr) : List LiveField :=
  match i.op with
  | .mov sz dst src => destinationUsed sz dst ++ operandUsed src
  | .movx _ sz _ dst src => destinationUsed sz (.reg dst) ++ operandUsed src
  | .lea sz dst ea => destinationUsed sz (.reg dst) ++ addressesUsed ea
  | .bin k sz dst src => if binZeroSelf k sz dst src then [] else operandUsed dst ++ operandUsed src
  | .un _ _ dst => operandUsed dst
  | .shift _ _ dst .cl => .reg .rcx :: operandUsed dst
  | .shift _ _ dst (.imm8 _) => operandUsed dst
  | .jcc c _ => conditionUsed c
  | .ret => [.reg .rsp]
  | _ => []

def staticSet (i : Instr) : List LiveField :=
  match i.op with
  | .mov sz dst _ => destinationSet sz dst
  | .movx _ sz _ dst _ | .lea sz dst _ => destinationSet sz (.reg dst)
  | .bin .cmp _ _ _ | .bin .test _ _ _ => [.carry, .zero]
  | .bin _ sz dst _ => .carry :: .zero :: destinationSet sz dst
  | .un _ sz dst => .zero :: destinationSet sz dst
  | .shift _ sz dst _ => destinationSet sz dst
  | .ret => [.reg .rsp]
  | _ => []

def segmentFree : Operand → Bool
  | .mem ea => ea.seg.isNone && !ea.lock
  | _ => true

def branchAllowed : Cc → Bool
  | .b | .ae | .e | .ne | .a => true
  | _ => false

def arithmeticLive : BinKind → Bool
  | .add | .sub | .and | .or | .xor | .cmp | .test => true
  | _ => false

def unaryLive : UnKind → Bool
  | .inc | .dec => true
  | _ => false

def shiftLive : ShiftKind → Bool
  | .shl | .shr => true
  | _ => false

def scalarLiveSupported (i : Instr) : Bool :=
  match i.op with
  | .mov _ dst src => segmentFree dst && segmentFree src
  | .movx _ _ _ _ src => segmentFree src
  | .lea .. => true
  | .bin k _ (.reg ..) (.reg ..) | .bin k _ (.reg ..) (.imm _) => arithmeticLive k
  | .un k _ (.reg ..) => unaryLive k
  | .shift k sz (.reg ..) _ => shiftLive k && (sz == .q || sz == .d)
  | .jcc c _ => branchAllowed c
  | .jmp (.rel _) | .ret => true
  | _ => false

def relativeOffset (offset : Nat) (delta : Val) : Nat :=
  (BitVec.ofNat 64 offset + delta).toNat

def staticSuccessors (site : Site) : List Nat :=
  let next := site.offset + site.instruction.len
  match site.instruction.op with
  | .ret => []
  | .jmp (.rel d) => [relativeOffset next d]
  | .jcc _ d => [next, relativeOffset next d]
  | _ => [next]

def readBefore (site : Site) (needed : List LiveField) : List LiveField :=
  (staticUsed site.instruction ++ needed.filter (fun f => !((staticSet site.instruction).contains f))).eraseDups

/-- Backward liveness for the decoded sites. Each row is validated below against
the incoming reads, writes and actual linked successor offsets. -/
def liveFields : Nat → List LiveField
  | 0 => [.reg .rdi, .reg .rsi, .reg .rsp]
  | 3 => [.reg .rdi, .reg .rdx, .reg .rsi, .reg .rsp]
  | 7 => [.reg .r8, .reg .rdx, .reg .rsi, .reg .rsp]
  | 10 => [.reg .rsi, .reg .rdx, .reg .r8, .reg .rsp]
  | 13 => [.reg .rsi, .reg .r9, .reg .rdx, .reg .r8, .reg .rsp]
  | 17 => [.reg .r10, .reg .r9, .reg .rdx, .reg .r8, .reg .rsp]
  | 20 => [.reg .r9, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp]
  | 23 => [.reg .rdx, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 26 => [.carry, .reg .rdx, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 32 => [.reg .rdx, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 35 => [.reg .rdx, .reg .rax, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 38 => [.reg .rax, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 40 => [.zero, .reg .rax, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 46 => [.reg .rax, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 49 => [.reg .rax, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 52 => [.carry, .reg .rax, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 54 => [.reg .rax, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 58 => [.reg .r8, .reg .rdx, .reg .rdi, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 60 => [.reg .rax, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 64 => [.reg .r8, .reg .rdx, .reg .rsi, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 67 => [.reg .rax, .reg .rdx, .reg .rsi, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 70 => [.reg .rax, .reg .rsi, .reg .rdx, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 73 => [.carry, .reg .rdx, .reg .rsi, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 79 => [.reg .rdx, .reg .rsi, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 81 => [.reg .rdx, .reg .rdi, .reg .rsi, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 83 => [.reg .rdx, .reg .rcx, .reg .rdi, .reg .rsi, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 86 => [.reg .rdx, .reg .rcx, .reg .rax, .reg .rdi, .reg .rsi, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 89 => [.reg .rcx, .reg .rax, .reg .rdi, .reg .rsi, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 92 => [.reg .rdi, .reg .rax, .reg .rcx, .reg .rsi, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 95 => [.reg .rcx, .reg .rsi, .reg .rdi, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 98 => [.reg .rsi, .reg .rdi, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9, .reg .rcx]
  | 101 => [.zero, .reg .rdi, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9, .reg .rcx, .reg .rsi]
  | 103 => [.reg .rdi, .reg .r8, .reg .rdx, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 106 => [.reg .r8, .reg .rdx, .reg .rdi, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 109 => [.reg .rax, .reg .rdx, .reg .rdi, .reg .r10, .reg .r11, .reg .r8, .reg .rsp, .reg .r9]
  | 112 => [.reg .rdi, .reg .rax, .reg .r10, .reg .r11, .reg .rdx, .reg .r8, .reg .rsp, .reg .r9]
  | 115 => [.carry, .zero, .reg .r10, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp, .reg .r9]
  | 121 => [.reg .r10, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp, .reg .r9]
  | 124 => [.reg .rax, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 127 => [.reg .rdi, .reg .rax, .reg .rdx, .reg .r11, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 130 => [.carry, .zero, .reg .rdi, .reg .rdx, .reg .r11, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 136 => [.reg .rdi, .reg .rdx, .reg .r11, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 140 => [.carry, .reg .rdx, .reg .r11, .reg .rdi, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 142 => [.reg .rdx, .reg .r11, .reg .rdi, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 145 => [.reg .r11, .reg .rax, .reg .rdx, .reg .rdi, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 148 => [.reg .rdx, .reg .r11, .reg .rdi, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 152 => [.reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 156 => [.reg .rdi, .reg .rdx, .reg .r11, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 160 => [.reg .rdi, .reg .rdx, .reg .r11, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 162 => [.reg .rdi, .reg .rdx, .reg .r11, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 165 => [.zero, .reg .rdx, .reg .r11, .reg .rdi, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 167 => [.reg .rdx, .reg .r11, .reg .rdi, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 170 => [.reg .r11, .reg .rax, .reg .rdx, .reg .rdi, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 173 => [.reg .rdx, .reg .r11, .reg .rdi, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 176 => [.reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 179 => [.reg .rdi, .reg .rdx, .reg .r11, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 182 => [.reg .rdi, .reg .rdx, .reg .r11, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 184 => [.reg .rdx, .reg .r8, .reg .r10, .reg .r11, .reg .rsp, .reg .r9]
  | 189 => [.reg .rax, .reg .rdx, .reg .r8, .reg .r11, .reg .r9, .reg .r10, .reg .rsp]
  | 191 => [.reg .rcx, .reg .rdx, .reg .r8, .reg .rax, .reg .r11, .reg .r9, .reg .r10, .reg .rsp]
  | 194 => [.reg .rcx, .reg .rdx, .reg .r8, .reg .rax, .reg .r11, .reg .r9, .reg .r10, .reg .rsp]
  | 197 => [.zero, .reg .rdx, .reg .r8, .reg .rax, .reg .r11, .reg .r9, .reg .r10, .reg .rsp, .reg .rcx]
  | 199 => [.reg .rdx, .reg .r8, .reg .rax, .reg .r11, .reg .r9, .reg .r10, .reg .rsp]
  | 202 => [.carry, .reg .rax, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .r8, .reg .rsp]
  | 208 => [.reg .rax, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .r8, .reg .rsp]
  | 210 => [.reg .rdi, .reg .rax, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .r8, .reg .rsp]
  | 213 => [.reg .rdi, .reg .rax, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .r8, .reg .rsp]
  | 216 => [.reg .rdi, .reg .rax, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .r8, .reg .rsp]
  | 219 => [.reg .rax, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 222 => [.reg .rax, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 225 => [.reg .rdx, .reg .rax, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 228 => [.reg .rsi, .reg .rax, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 230 => [.reg .rdx, .reg .rsi, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 233 => [.reg .rsi, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp]
  | 235 => [.reg .rax, .reg .r8, .reg .rdx, .reg .rcx, .reg .r11, .reg .r9, .reg .r10, .reg .rsp]
  | 237 => [.reg .rdi, .reg .r8, .reg .rdx, .reg .rcx, .reg .r11, .reg .r9, .reg .r10, .reg .rsp]
  | 240 => [.reg .rdi, .reg .r8, .reg .rdx, .reg .rcx, .reg .r11, .reg .r9, .reg .r10, .reg .rsp]
  | 242 => [.reg .r8, .reg .rdx, .reg .rcx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .rsp]
  | 245 => [.reg .rsi, .reg .rdx, .reg .rcx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 248 => [.reg .rcx, .reg .rsi, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 251 => [.zero, .reg .rsi, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 253 => [.reg .rsi, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 257 => [.carry, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 259 => [.reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 262 => [.reg .rdx, .reg .rsi, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 266 => [.reg .rsi, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp]
  | 268 => [.reg .rsi, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 272 => [.carry, .reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 274 => [.reg .rdx, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 276 => [.reg .rdx, .reg .rsi, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .r8, .reg .rsp]
  | 280 => [.reg .rsi, .reg .r11, .reg .r9, .reg .r10, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp]
  | 283 => [.zero, .reg .r11, .reg .r9, .reg .rsi, .reg .r10, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp]
  | 285 => [.reg .r11, .reg .r9, .reg .rsi, .reg .r10, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp]
  | 288 => [.reg .rax, .reg .r9, .reg .rsi, .reg .r10, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp]
  | 291 => [.reg .rsi, .reg .rax, .reg .r10, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .rsp, .reg .r9]
  | 294 => [.carry, .zero, .reg .r10, .reg .r11, .reg .rdi, .reg .rsi, .reg .rdx, .reg .r8, .reg .rsp, .reg .r9]
  | 296 => [.reg .r10, .reg .r11, .reg .rdi, .reg .rsi, .reg .rdx, .reg .r8, .reg .rsp, .reg .r9]
  | 299 => [.reg .rax, .reg .r11, .reg .rdi, .reg .rsi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 302 => [.reg .rdi, .reg .rax, .reg .r11, .reg .rsi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 305 => [.carry, .zero, .reg .r11, .reg .rsi, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 307 => [.reg .r11, .reg .rsi, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 310 => [.reg .rcx, .reg .rsi, .reg .rdi, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 313 => [.reg .rsi, .reg .rdi, .reg .rcx, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 317 => [.carry, .reg .rdi, .reg .rcx, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 319 => [.reg .rdi, .reg .rcx, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 323 => [.carry, .reg .rcx, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 325 => [.reg .rcx, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 328 => [.reg .r11, .reg .rax, .reg .rcx, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 331 => [.reg .rcx, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 335 => [.reg .r11, .reg .rdi, .reg .rcx, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 339 => [.reg .rdi, .reg .rcx, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 343 => [.reg .rdi, .reg .rcx, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 345 => [.reg .rdi, .reg .rcx, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 348 => [.zero, .reg .rcx, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 354 => [.reg .rcx, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 357 => [.reg .r11, .reg .rax, .reg .rcx, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 360 => [.reg .rcx, .reg .r11, .reg .rdi, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 363 => [.reg .r11, .reg .rdi, .reg .rcx, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 366 => [.reg .rdi, .reg .rcx, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 369 => [.reg .rdi, .reg .rcx, .reg .r11, .reg .rdx, .reg .r8, .reg .r10, .reg .rsp, .reg .r9]
  | 371 => [.reg .r11, .reg .r10, .reg .rsp]
  | 374 => [.zero, .reg .rsp]
  | 376 => [.reg .rsp]
  | 378 => [.reg .rsp]
  | 379 => [.reg .rsp]
  | 384 => [.reg .rsp]
  | _ => []

def neededAfter (site : Site) : List LiveField :=
  (staticSuccessors site).flatMap liveFields

def LiveField.isRegister : LiveField → Bool
  | .reg _ => true
  | _ => false

def shiftedFlagsUnused (i : Instr) (needed : List LiveField) : Bool :=
  match i.op with
  | .shift .. => needed.all LiveField.isRegister
  | _ => true

def LiveRowValid (site : Site) : Bool :=
  scalarLiveSupported site.instruction && shiftedFlagsUnused site.instruction (neededAfter site) &&
    (readBefore site (neededAfter site)).all (liveFields site.offset).contains &&
    (staticSuccessors site).all (fun offset => (siteAt offset).isSome)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 20000000 in
theorem validLiveRows : sites.all LiveRowValid = true := by decide +kernel

set_option maxRecDepth 70000 in
set_option maxHeartbeats 20000000 in
theorem entryLiveFields : (liveFields 0).all ([.reg .rdi, .reg .rsi, .reg .rsp] : List LiveField).contains = true := by
  decide +kernel

theorem liveStepUnlocked {instruction : Instr} {state : Cpu} (live : state.ms = none)
    (continues : (step instruction state).ms = none) : instruction.op.lockIllegal = false := by
  cases locked : instruction.op.lockIllegal
  · rfl
  · simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ite_false,
      locked, ite_true, Cpu.halt] at continues
    contradiction

end Snappy.UncompressBlock.X86_64
