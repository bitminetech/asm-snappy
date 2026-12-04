import SnappyModels.FrameCompressSize
import X86.Semantics
import SnappyProofs.FrameCompressSize.EthLib

namespace Snappy.FrameCompressSize.X86_64

open X86

set_option maxRecDepth 16384

private theorem add_cf (left right : Val) (flags : Flags) :
    (Flags.add .q left right flags).cf = carry left right := by
  simp [Flags.add, Flags.addCF, Value.uval, Size.bits, carry, BitVec.uaddOverflow]

private def memArg (base : GPR) (disp : Val) : Operand :=
  .mem { base := some base, disp }

private def loadCount : Instr := ⟨.mov .q (.reg .rax) (memArg .rdi 16), 4⟩
private def copyCount : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private def addRound : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 65535), 7⟩
private def branchRound : Instr := ⟨.jcc .b 23, 2⟩
private def shiftCount : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 16), 4⟩
private def overhead : Instr := ⟨.lea .q .rcx { index := some .rcx, scale := .s8, disp := 34 }, 8⟩
private def addOverhead : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
private def branchTotal : Instr := ⟨.jcc .b 6, 2⟩
private def storeSize : Instr := ⟨.mov .q (memArg .rsi 0) (.reg .rax), 3⟩
private def ok : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def refuse : Instr := ⟨.mov .d (.reg .rax) (.imm 3), 5⟩
private def ret : Instr := ⟨.ret, 1⟩

private def disp8 (byte : UInt8) : Val := byte.toBitVec.signExtend 64

private def word32 (a b c d : UInt8) : BitVec 32 :=
  d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec

/-- Decoder for the operand encodings used in this leaf. A fetched byte
selects the opcode and addressing form. Encoded immediate and displacement
bytes determine the actual operand values. -/
def decodeFrame : List UInt8 → Option Instr
  | [0x48, 0x8b, 0x47, d] => some ⟨.mov .q (.reg .rax) (memArg .rdi (disp8 d)), 4⟩
  | [0x48, 0x89, 0xc1] => some ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
  | [0x48, 0x81, 0xc1, a, b, c, d] =>
    some ⟨.bin .add .q (.reg .rcx) (.imm ((word32 a b c d).signExtend 64)), 7⟩
  | [0x72, d] => some ⟨.jcc .b (disp8 d), 2⟩
  | [0x48, 0xc1, 0xe9, n] => some ⟨.shift .shr .q (.reg .rcx) (.imm8 n.toBitVec), 4⟩
  | [0x48, 0x8d, 0x0c, 0xcd, a, b, c, d] =>
    some ⟨.lea .q .rcx { index := some .rcx, scale := .s8, disp := (word32 a b c d).signExtend 64 }, 8⟩
  | [0x48, 0x01, 0xc8] => some ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
  | [0x48, 0x89, 0x06] => some ⟨.mov .q (memArg .rsi 0) (.reg .rax), 3⟩
  | [0x31, 0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0xb8, a, b, c, d] => some ⟨.mov .d (.reg .rax) (.imm ((word32 a b c d).zeroExtend 64)), 5⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [loadCount, copyCount, addRound, branchRound, shiftCount, overhead, addOverhead, branchTotal,
   storeSize, ok, ret, refuse, ret]

theorem decode_image : Image.x86_64Instructions.map decodeFrame = instructions.map some := by
  decide +kernel

private def offsets : List Nat :=
  [0, 4, 7, 14, 16, 20, 28, 31, 33, 36, 38, 39, 44]

def countWord (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 16#64)

private def path (count : Val) : List Nat :=
  if carry count 65535 then [0, 1, 2, 3, 11, 12]
  else
    let extra := (((count + 65535) >>> 16) <<< 3) + 34
    if carry count extra then [0, 1, 2, 3, 4, 5, 6, 7, 11, 12]
    else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

private def executeRows (s : Cpu) (indices : List Nat) : Cpu :=
  indices.foldl (fun state index => step instructions[index]! state) s

private theorem byte_outside_write (memory : Mem) (base value address : Val) (length : Nat)
    (outside : ∀ i < length, address ≠ base + BitVec.ofNat 64 i) :
    (memory.writeN base value length).read address = memory.read address := by
  induction length generalizing memory base value with
  | zero => rfl
  | succ length ih =>
    rw [Mem.writeN, ih]
    · apply Mem.read_write_ne
      simpa using outside 0 (by omega)
    · intro i bound
      change address ≠ base + 1#64 + BitVec.ofNat 64 i
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using
        outside (i + 1) (by omega)

private theorem memory_after_store (s : Cpu) (value : Val)
    (separate : ∀ i < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    (s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr
  intro i inside
  exact byte_outside_write s.mem s.regs.rsi value _ 8 (separate i inside)

private theorem scaled_overhead (count : Val) :
    (((count + 65535#64) >>> 16) * 8#64) + 34#64 =
      (((count + 65535) >>> 16) <<< 3) + 34 := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem shift_count : Flags.shiftCount .q 16#8 = 16 := rfl

private theorem truncate_status : Value.trunc .d 3#64 = 3#64 := rfl

private theorem truncate_ok : Value.trunc .d 0#64 = 0#64 := rfl

private theorem add_preserves_direction (size : Size) (a b : Val) (flags : Flags) :
    (Flags.add size a b flags).df = flags.df := rfl

private theorem shift_preserves_direction (kind : ShiftKind) (size : Size)
    (a value : Val) (n : Nat) (cf of af : Bool) (flags : Flags) :
    (Flags.shiftFlags kind size a value n cf of af flags).df = flags.df := rfl

private theorem xor_preserves_direction (size : Size) (value : Val) (af : Bool) (flags : Flags) :
    (Flags.logic size value af flags).df = flags.df := rfl

private theorem rounded_shift (count : Val) :
    (count + 65535#64) >>> Flags.shiftCount .q 16#8 = (count + 65535) >>> 16 := rfl

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_result (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 39#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (separate : ∀ i < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    let count := countWord s
    let result := checkedWords carry count
    let out := executeRows s (path count)
    out.ms = none ∧ out.rip = s.mem.readSize .q s.regs.rsp ∧ out.regs.rsp = s.regs.rsp + 8 ∧
      out.regs.rax = (if result.isSome then 0 else 3) ∧
      out.mem = (match result with | some size => s.mem.writeSize .q s.regs.rsi size | none => s.mem) ∧
      out.regs.rdi = s.regs.rdi ∧ out.regs.rsi = s.regs.rsi ∧
      out.regs.rbx = s.regs.rbx ∧ out.regs.rbp = s.regs.rbp ∧ out.regs.r12 = s.regs.r12 ∧
      out.regs.r13 = s.regs.r13 ∧ out.regs.r14 = s.regs.r14 ∧ out.regs.r15 = s.regs.r15 ∧
      out.xmm = s.xmm ∧ out.fsBase = s.fsBase ∧ out.gsBase = s.gsBase ∧
      out.mxcsr = s.mxcsr ∧ out.mmx = s.mmx ∧ out.oracle.bits = s.oracle.bits ∧
      out.flags.df = s.flags.df := by
  dsimp only
  generalize heq : countWord s = count
  change s.mem.readSize .q (s.regs.rdi + 16#64) = count at heq
  by_cases round : carry count 65535 = true
  · have roundWord : carry count 65535#64 = true := round
    simp only [path, checkedWords, round, ite_true, executeRows, List.foldl_cons, List.foldl_nil]
    simp only [List.foldl_cons, List.foldl_nil, instructions, List.getElem!_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp [loadCount, copyCount, addRound, branchRound, refuse, ret, step,
      Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
      Cpu.setFlags, Regs.get, Regs.set, Flags.addResult, add_cf, Cc.eval, memArg, Ea.addr, Ea.offset,
      heq, roundWord, branchTarget, returnTarget, BitVec.add_assoc, Value.writeView, truncate_status,
      add_preserves_direction]
  · have roundWord : ¬ carry count 65535#64 = true := round
    by_cases total : carry count ((((count + 65535) >>> 16) <<< 3) + 34) = true <;>
      simp only [path, checkedWords, round, total, ite_true, ite_false, Bool.false_eq_true, executeRows,
        List.foldl_cons, List.foldl_nil]
    all_goals
      first | change carry count ((((count + 65535#64) >>> 16) <<< 3) + 34#64) = true at total |
        change ¬ carry count ((((count + 65535#64) >>> 16) <<< 3) + 34#64) = true at total
      simp only [List.foldl_cons, List.foldl_nil, instructions, List.getElem!_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp [loadCount, copyCount, addRound, branchRound, shiftCount, overhead,
        addOverhead, branchTotal, storeSize, ok, refuse, ret, step, Cpu.stopped, live, Op.lockIllegal,
        wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand,
        Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.undefBit,
        Regs.get, Regs.set, Flags.addResult, add_cf, Cc.eval, memArg, Ea.addr, Ea.offset,
        Scale.toVal, heq, roundWord, total, branchTarget, returnTarget, Value.writeView,
        BitVec.add_assoc, shift_count, rounded_shift, scaled_overhead, truncate_status, truncate_ok, Oracle.draw,
        memory_after_store s _ separate, add_preserves_direction, shift_preserves_direction,
        xor_preserves_direction]


structure Site where
  offset : Nat
  bytes : List UInt8
  deriving DecidableEq, Inhabited

def sites : List Site :=
  (offsets.zip Image.x86_64Instructions).map fun (offset, bytes) => ⟨offset, bytes⟩

private def siteAt (offset : Nat) : Option Site :=
  sites.find? fun site => site.offset == offset

private def bytesAt (memory : Mem) (address : Val) (width : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofBitVec (memory.read (address + BitVec.ofNat 64 i))

/-- Every instruction byte in the recorded image is present at its loaded
address. The external loader also supplies executable rights to that image. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site ∈ sites,
    bytesAt memory (base + BitVec.ofNat 64 site.offset) site.bytes.length = site.bytes

/-- Compute the boundary from the actual RIP and decode the bytes in live
memory there. The boundary table specifies widths and instruction alignment. -/
def fetch (base : Val) (s : Cpu) : Option (Instr × Nat) :=
  match siteAt (s.rip - base).toNat with
  | none => none
  | some site => (decodeFrame (bytesAt s.mem s.rip site.bytes.length)).map
      fun instruction => (instruction, site.bytes.length)

private theorem checked_sites :
    ∀ index : Fin 13,
      let site := sites[index.val]!
      site.offset = offsets[index.val]! ∧ site.offset < 2 ^ 64 ∧
      siteAt site.offset = some site ∧
      decodeFrame site.bytes = some instructions[index.val]! ∧
      site.bytes.length = instructions[index.val]!.len := by
  decide +kernel

private theorem fetch_at {base : Val} {s : Cpu} {index : Nat} (bound : index < 13)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 offsets[index]!) :
    fetch base s = some (instructions[index]!, instructions[index]!.len) := by
  obtain ⟨offset, inside, found, decoded, length⟩ := checked_sites ⟨index, bound⟩
  let site := sites[index]!
  change site.offset = offsets[index]! at offset
  have atSite : s.rip = base + BitVec.ofNat 64 site.offset := by rw [offset, pc]
  have relative : (s.rip - base).toNat = site.offset := by
    rw [atSite, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt inside]
  have member : site ∈ sites := List.mem_of_find?_eq_some found
  have bytes : bytesAt s.mem s.rip site.bytes.length = site.bytes := atSite.symm ▸ loaded site member
  change siteAt site.offset = some site at found
  change decodeFrame site.bytes = some instructions[index]! at decoded
  change site.bytes.length = instructions[index]!.len at length
  unfold fetch
  rw [relative, found]
  change (decodeFrame (bytesAt s.mem s.rip site.bytes.length)).map
      (fun instruction => (instruction, site.bytes.length)) = _
  rw [bytes, decoded]
  simp only [Option.map_some, length]

/-- Output writes cannot overwrite any byte of the executable image. -/
def CodeDisjoint (base output : Val) : Prop :=
  ∀ site ∈ sites, ∀ i < site.bytes.length, ∀ j < 8,
    base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j

private theorem image_after_store {base output value : Val} {memory : Mem}
    (loaded : ImageLoaded base memory) (apart : CodeDisjoint base output) :
    ImageLoaded base (memory.writeSize .q output value) := by
  intro site member
  refine Eq.trans ?_ (loaded site member)
  unfold bytesAt
  apply List.map_congr_left
  intro lane inside
  apply congrArg UInt8.ofBitVec
  exact byte_outside_write memory output value _ 8
    (apart site member lane (List.mem_range.mp inside))

inductive AccessKind where
  | fetch | read | write
  deriving DecidableEq

structure Access where
  kind : AccessKind
  address : Val
  width : Nat
  deriving DecidableEq

private def accesses (instruction : Instr) (fetchWidth : Nat) (s : Cpu) : List Access :=
  ⟨.fetch, s.rip, fetchWidth⟩ ::
    match instruction.op with
    | .mov size (.mem address) _ =>
      [⟨.write, address.addr s (s.rip + BitVec.ofNat 64 instruction.len), size.bytes⟩]
    | .mov size _ (.mem address) =>
      [⟨.read, address.addr s (s.rip + BitVec.ofNat 64 instruction.len), size.bytes⟩]
    | .ret => [⟨.read, s.regs.rsp, 8⟩]
    | _ => []

/-- Run exactly the stated number of model instructions, fetching and decoding
against live memory. The call certificate selects the path ending in the first
RET. -/
def runFetched (base : Val) : Nat → Cpu → Option (Cpu × List (List Access))
  | 0, s => some (s, [])
  | fuel + 1, s =>
    if s.stopped then none else
      match fetch base s with
      | none => none
      | some (instruction, width) =>
        (runFetched base fuel (step instruction s)).map
          fun (final, trace) => (final, accesses instruction width s :: trace)

private def traceRows (s : Cpu) : List Nat → List (List Access)
  | [] => []
  | i :: rest =>
    let instruction := instructions[i]!
    accesses instruction instruction.len s :: traceRows (step instruction s) rest

private def publicAccesses (initial : Cpu) (index : Nat) : List Access :=
  ⟨.fetch, initial.rip + BitVec.ofNat 64 offsets[index]!, instructions[index]!.len⟩ ::
  if index = 0 then [⟨.read, initial.regs.rdi + 16, 8⟩]
  else if index = 8 then [⟨.write, initial.regs.rsi, 8⟩]
  else if index = 10 ∨ index = 12 then [⟨.read, initial.regs.rsp, 8⟩]
  else []

def accessTrace (initial : Cpu) : List (List Access) :=
  (path (countWord initial)).map (publicAccesses initial)

private inductive Follows (initial : Cpu) : List Nat → Cpu → Prop
  | done (state : Cpu) : Follows initial [] state
  | next {index : Nat} {rest : List Nat} {state : Cpu}
      (bound : index < 13) (pc : state.rip = initial.rip + BitVec.ofNat 64 offsets[index]!)
      (live : state.ms = none) (input : state.regs.rdi = initial.regs.rdi)
      (output : state.regs.rsi = initial.regs.rsi) (stack : state.regs.rsp = initial.regs.rsp)
      (more : Follows initial rest (step instructions[index]! state)) :
      Follows initial (index :: rest) state

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
private theorem follows_path (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 39#64) = true) :
    Follows s (path (countWord s)) s := by
  by_cases round : carry (countWord s) 65535 = true
  · have roundWord : carry (countWord s) 65535#64 = true := round
    change carry (s.mem.readSize .q (s.regs.rdi + 16#64)) 65535#64 = true at roundWord
    simp only [path, round, ite_true]
    repeat' first | apply Follows.next | exact Follows.done _
    all_goals first | decide | rfl | (
      try simp only [instructions, offsets, List.getElem!_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp [loadCount, copyCount, addRound, branchRound, refuse, step, Cpu.stopped, live,
        Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.readOperand,
        Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags,
        Regs.get, Regs.set, Flags.addResult, add_cf, Cc.eval, memArg, Ea.addr, Ea.offset,
        countWord, roundWord, branchTarget, BitVec.add_assoc, Value.writeView])
  · have roundWord : ¬ carry (countWord s) 65535#64 = true := round
    by_cases total : carry (countWord s) (((((countWord s) + 65535) >>> 16) <<< 3) + 34) = true <;>
      simp only [path, round, total, ite_true, ite_false, Bool.false_eq_true]
    all_goals
      change ¬ carry (s.mem.readSize .q (s.regs.rdi + 16#64)) 65535#64 = true at roundWord
      first
      | change carry (countWord s) ((((countWord s + 65535#64) >>> 16) <<< 3) + 34#64) = true at total
      | change ¬ carry (countWord s) ((((countWord s + 65535#64) >>> 16) <<< 3) + 34#64) = true at total
      dsimp only [countWord] at total
    all_goals repeat' first | apply Follows.next | exact Follows.done _
    all_goals first | decide | rfl | (
      try simp only [instructions, offsets, List.getElem!_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp [loadCount, copyCount, addRound, branchRound, shiftCount, overhead, addOverhead,
        branchTotal, storeSize, ok, refuse, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
        Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
        Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set,
        Flags.addResult, add_cf, Cc.eval, memArg, Ea.addr, Ea.offset, Scale.toVal, countWord,
        roundWord, total, branchTarget, Value.writeView, BitVec.add_assoc, rounded_shift,
        scaled_overhead, shift_count])

private theorem access_at (initial state : Cpu) {index : Nat} (small : index < 13)
    (pc : state.rip = initial.rip + BitVec.ofNat 64 offsets[index]!)
    (input : state.regs.rdi = initial.regs.rdi) (output : state.regs.rsi = initial.regs.rsi)
    (stack : state.regs.rsp = initial.regs.rsp) :
    accesses instructions[index]! instructions[index]!.len state = publicAccesses initial index := by
  have forms : ∀ i : Fin 13, ∀ a b : Cpu,
      b.rip = a.rip + BitVec.ofNat 64 offsets[i.val]! →
      b.regs.rdi = a.regs.rdi → b.regs.rsi = a.regs.rsi → b.regs.rsp = a.regs.rsp →
      accesses instructions[i.val]! instructions[i.val]!.len b = publicAccesses a i.val := by
    intro ⟨i, hi⟩ a b pc input output stack
    have range : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [accesses, publicAccesses, instructions, offsets, loadCount, copyCount, addRound,
        branchRound, shiftCount, overhead, addOverhead, branchTotal, storeSize, ok, ret, refuse,
        pc, input, output, stack, memArg, Ea.addr, Ea.offset, Regs.get, Size.bytes]
  exact forms ⟨index, small⟩ initial state pc input output stack

private theorem path_trace {initial state : Cpu} {indices : List Nat}
    (follows : Follows initial indices state) :
    traceRows state indices = indices.map (publicAccesses initial) := by
  induction follows with
  | done => rfl
  | @next index rest state bound pc live input output stack more ih =>
    rw [traceRows, List.map_cons, access_at initial state bound pc input output stack, ih]

private theorem index_range (index : Nat) (small : index < 13) :
    index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨
    index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 := by
  omega

set_option linter.unusedSimpArgs false in
private theorem reads_preserve_memory (state : Cpu) (live : state.ms = none)
    (index : Nat) (small : index < 13) (noStore : index ≠ 8) :
    (step instructions[index]! state).mem = state.mem := by
  rcases index_range index small with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instructions, loadCount, copyCount, addRound, branchRound, shiftCount, overhead,
      addOverhead, branchTotal, ok, refuse, ret, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Cpu.setRipChecked, Cpu.setFlags, Cpu.undefBit, Cpu.halt, noStore]
  all_goals
    repeat' first | rfl | contradiction | split

private theorem row_preserves_image {initial state : Cpu} {index : Nat}
    (live : state.ms = none) (small : index < 13) (loaded : ImageLoaded initial.rip state.mem)
    (apart : CodeDisjoint initial.rip initial.regs.rsi) (output : state.regs.rsi = initial.regs.rsi) :
    ImageLoaded initial.rip (step instructions[index]! state).mem := by
  by_cases store : index = 8
  · subst index
    have memory : (step instructions[8]! state).mem =
        state.mem.writeSize .q state.regs.rsi state.regs.rax := by
      simp [instructions, storeSize, memArg, step, Cpu.stopped, live, Op.lockIllegal,
        wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
        Cpu.writeMem, Cpu.getReg, Regs.get, Cpu.setRip, Ea.addr, Ea.offset]
    rw [memory, output]
    exact image_after_store loaded apart
  · rw [reads_preserve_memory state live index small store]
    exact loaded

private theorem runs_path {initial state : Cpu} {indices : List Nat}
    (follows : Follows initial indices state) (loaded : ImageLoaded initial.rip state.mem)
    (apart : CodeDisjoint initial.rip initial.regs.rsi) :
    runFetched initial.rip indices.length state =
      some (executeRows state indices, traceRows state indices) := by
  induction follows with
  | done => rfl
  | @next index rest state bound pc live input output stack more ih =>
    have fetched := fetch_at bound loaded pc
    have image := row_preserves_image live bound loaded apart output
    have tail := ih image
    simp only [List.length_cons, runFetched, Cpu.stopped, live, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, fetched, tail, Option.map_some]
    rfl

def instructionCount (initial : Cpu) : Nat := (path (countWord initial)).length

theorem instruction_bound (initial : Cpu) : instructionCount initial ≤ 11 := by
  unfold instructionCount path
  split
  · decide
  · dsimp only
    split <;> decide

private def returnsAt (index : Nat) : Bool :=
  instructions[index]!.op == .ret

private def returnsAtEnd : List Nat → Bool
  | [] => false
  | [index] => returnsAt index
  | index :: next :: rest => !returnsAt index && returnsAtEnd (next :: rest)

theorem path_returns_at_end (initial : Cpu) : returnsAtEnd (path (countWord initial)) = true := by
  unfold path
  split
  · decide +kernel
  · dsimp only
    split <;> decide +kernel

private theorem runs_callee (initial : Cpu) (live : initial.ms = none)
    (target : canonical (initial.rip + 39#64) = true)
    (loaded : ImageLoaded initial.rip initial.mem)
    (apart : CodeDisjoint initial.rip initial.regs.rsi) :
    let path := path (countWord initial)
    runFetched initial.rip (instructionCount initial) initial =
      some (executeRows initial path, accessTrace initial) := by
  have follows := follows_path initial live target
  rw [instructionCount, runs_path follows loaded apart, path_trace follows]
  rfl

/-- Externally supplied loader and memory authority for the core call. The
upstream CPU state models memory bytes; platform permissions come from its
embedding. -/
structure CallMemory where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

structure CallState where
  cpu : Cpu
  memory : CallMemory

def Region (base : Val) (length : Nat) (address : Val) : Prop :=
  ∃ i < length, address = base + BitVec.ofNat 64 i

private def ValidRegion (base : Val) (length : Nat) : Prop :=
  base.toNat + length ≤ 2 ^ 64 ∧
    ∀ address, Region base length address → canonical address = true

def CodeByte (state : CallState) : Val → Prop := Region state.cpu.rip 45
def HeaderByte (state : CallState) : Val → Prop := Region state.cpu.regs.rdi SnappyReference.byteListHeaderSize
def OutputByte (state : CallState) : Val → Prop := Region state.cpu.regs.rsi 8
def ReturnByte (state : CallState) : Val → Prop := Region state.cpu.regs.rsp 8
def returnAddress (state : CallState) : Val := state.cpu.mem.readSize .q state.cpu.regs.rsp

structure CallEntry (state : CallState) : Prop where
  running : state.cpu.ms = none
  image : ImageLoaded state.cpu.rip state.cpu.mem
  validCode : ValidRegion state.cpu.rip 45
  validHeader : ValidRegion state.cpu.regs.rdi SnappyReference.byteListHeaderSize
  validOutput : ValidRegion state.cpu.regs.rsi 8
  validStack : ValidRegion state.cpu.regs.rsp 8
  codeExecutable : ∀ address, CodeByte state address → state.memory.executable address
  headerReadable : ∀ address, HeaderByte state address → state.memory.readable address
  outputWritable : ∀ address, OutputByte state address → state.memory.writable address
  returnReadable : ∀ address, ReturnByte state address → state.memory.readable address
  outputSeparate : ∀ address, OutputByte state address →
    ¬ (CodeByte state address ∨ HeaderByte state address ∨ ReturnByte state address)
  headerAligned : state.cpu.regs.rdi.toNat % 8 = 0
  outputAligned : state.cpu.regs.rsi.toNat % 8 = 0
  directionClear : state.cpu.flags.df = false
  stackAligned : state.cpu.regs.rsp.toNat % 16 = 8
  returnCanonical : canonical (returnAddress state) = true
  returnExecutable : state.memory.executable (returnAddress state)
  returnOutside : ¬ CodeByte state (returnAddress state)

structure CompletedRun (initial final : CallState) (steps : Nat) (trace : List (List Access)) : Prop where
  count : steps = instructionCount initial.cpu
  permissions : final.memory = initial.memory
  execution : runFetched initial.cpu.rip steps initial.cpu = some (final.cpu, trace)

def ReferencePostcondition (initial final : CallState) : Prop :=
  let reference := SnappyReference.frameCompressSize (countWord initial.cpu).toNat
  final.cpu.regs.rax = (match reference with | .ok _ => 0 | .error _ => 3) ∧
    final.cpu.mem = (match reference with
      | .ok size => initial.cpu.mem.writeSize .q initial.cpu.regs.rsi (BitVec.ofNat 64 size)
      | .error _ => initial.cpu.mem)

def ABIPostcondition (initial final : CallState) : Prop :=
  final.cpu.ms = none ∧ final.cpu.rip = returnAddress initial ∧
    final.cpu.regs.rsp = initial.cpu.regs.rsp + 8 ∧
    final.cpu.regs.rdi = initial.cpu.regs.rdi ∧ final.cpu.regs.rsi = initial.cpu.regs.rsi ∧
    final.cpu.regs.rbx = initial.cpu.regs.rbx ∧ final.cpu.regs.rbp = initial.cpu.regs.rbp ∧
    final.cpu.regs.r12 = initial.cpu.regs.r12 ∧ final.cpu.regs.r13 = initial.cpu.regs.r13 ∧
    final.cpu.regs.r14 = initial.cpu.regs.r14 ∧ final.cpu.regs.r15 = initial.cpu.regs.r15 ∧
    final.cpu.xmm = initial.cpu.xmm ∧ final.cpu.flags.df = false

def EffectsPostcondition (initial final : CallState) : Prop :=
  final.memory = initial.memory ∧
    final.cpu.fsBase = initial.cpu.fsBase ∧ final.cpu.gsBase = initial.cpu.gsBase ∧
    final.cpu.mxcsr = initial.cpu.mxcsr ∧ final.cpu.mmx = initial.cpu.mmx ∧
    final.cpu.oracle.bits = initial.cpu.oracle.bits

def WithinGrant (initial : CallState) (access : Access) : Prop :=
  ∀ address, Region access.address access.width address →
    match access.kind with
    | .fetch => CodeByte initial address ∧ initial.memory.executable address
    | .read => (HeaderByte initial address ∨ ReturnByte initial address) ∧
        initial.memory.readable address
    | .write => OutputByte initial address ∧ initial.memory.writable address

def PermittedConcurrentAccess (initial : CallState) (other : Access) : Prop :=
  ∀ address, Region other.address other.width address →
    ¬ OutputByte initial address ∧
    (other.kind = .write → ¬ (CodeByte initial address ∨ HeaderByte initial address ∨ ReturnByte initial address))

def Conflicts (access other : Access) : Prop :=
  ∃ address, Region access.address access.width address ∧ Region other.address other.width address ∧
    (access.kind = .write ∨ other.kind = .write)

theorem within_grant_no_conflict {initial : CallState} {access other : Access}
    (owned : WithinGrant initial access) (allowed : PermittedConcurrentAccess initial other) :
    ¬ Conflicts access other := by
  rintro ⟨address, here, there, write⟩
  have ourAccess := owned address here
  have otherAccess := allowed address there
  rcases access with ⟨kind, base, length⟩
  cases kind <;> simp at write
  · exact (otherAccess.2 write) (.inl ourAccess.1)
  · exact (otherAccess.2 write) (ourAccess.1.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)))
  · exact otherAccess.1 ourAccess.1

def FramePostcondition (initial final : CallState) (trace : List (List Access)) : Prop :=
  (∀ address, ¬ OutputByte initial address → final.cpu.mem.read address = initial.cpu.mem.read address) ∧
  (∀ access ∈ trace.flatten, WithinGrant initial access) ∧
  (∀ access ∈ trace.flatten, ∀ other, PermittedConcurrentAccess initial other → ¬ Conflicts access other)

def PublicEq (left right : CallState) : Prop :=
  left.cpu.rip = right.cpu.rip ∧ left.cpu.regs.rdi = right.cpu.regs.rdi ∧
    left.cpu.regs.rsi = right.cpu.regs.rsi ∧ left.cpu.regs.rsp = right.cpu.regs.rsp ∧
    countWord left.cpu = countWord right.cpu

structure ProtectedEq (left right : CallState) : Prop where
  cpu : { left.cpu with mem := {} } = { right.cpu with mem := {} }
  memory : left.memory = right.memory
  bytes : ∀ address, CodeByte left address ∨ HeaderByte left address ∨
    OutputByte left address ∨ ReturnByte left address →
    left.cpu.mem.read address = right.cpu.mem.read address

def OutcomeEq (left right : CallState) : Prop :=
  left.cpu.regs.rax = right.cpu.regs.rax ∧ left.cpu.rip = right.cpu.rip ∧
    left.cpu.ms = right.cpu.ms ∧ left.cpu.regs.rsi = right.cpu.regs.rsi ∧
    ∀ i < 8, left.cpu.mem.read (left.cpu.regs.rsi + BitVec.ofNat 64 i) =
      right.cpu.mem.read (right.cpu.regs.rsi + BitVec.ofNat 64 i)

private theorem path_index {count : Val} {index : Nat} (member : index ∈ path count) :
    index < 13 := by
  unfold path at member
  split at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  · dsimp only at member
    split at member <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;> omega

private theorem site_inside : ∀ index : Fin 13,
    offsets[index.val]! + instructions[index.val]!.len ≤ 45 ∧
      sites[index.val]!.offset + sites[index.val]!.bytes.length ≤ 45 := by
  decide +kernel

private theorem site_in_image (site : Site) (member : site ∈ sites) :
    site.offset + site.bytes.length ≤ 45 := by
  have concrete : ∀ row ∈ sites, row.offset + row.bytes.length ≤ 45 := by decide +kernel
  exact concrete site member

private theorem code_separate {s : CallState} (entry : CallEntry s) :
    CodeDisjoint s.cpu.rip s.cpu.regs.rsi := by
  intro site member i inside j small coincide
  have within := site_in_image site member
  have addressEq : s.cpu.rip + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 i =
      s.cpu.rip + BitVec.ofNat 64 (site.offset + i) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  exact entry.outputSeparate _ ⟨j, small, coincide⟩
    (.inl ⟨site.offset + i, by omega, addressEq⟩)

private theorem stack_separate {s : CallState} (entry : CallEntry s) :
    ∀ i < 8, ∀ j < 8, s.cpu.regs.rsp + BitVec.ofNat 64 i ≠ s.cpu.regs.rsi + BitVec.ofNat 64 j := by
  intro i inside j small collide
  exact entry.outputSeparate _ ⟨j, small, collide⟩ (.inr (.inr ⟨i, inside, rfl⟩))

private theorem branch_target {s : CallState} (entry : CallEntry s) :
    canonical (s.cpu.rip + 39#64) = true :=
  entry.validCode.2 _ ⟨39, by decide, rfl⟩

private theorem within_fetch {initial : CallState} (entry : CallEntry initial)
    {index : Nat} (valid : index < 13) :
    WithinGrant initial ⟨.fetch, initial.cpu.rip + BitVec.ofNat 64 offsets[index]!, instructions[index]!.len⟩ := by
  intro address inside
  obtain ⟨lane, hlane, heq⟩ := inside
  change lane < instructions[index]!.len at hlane
  have h := (site_inside ⟨index, valid⟩).1
  change offsets[index]! + instructions[index]!.len ≤ 45 at h
  have code : CodeByte initial address :=
    ⟨offsets[index]! + lane, by omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using heq⟩
  exact ⟨code, entry.codeExecutable _ code⟩

private theorem within_count {initial : CallState} (entry : CallEntry initial) :
    WithinGrant initial ⟨.read, initial.cpu.regs.rdi + 16, 8⟩ := by
  intro address inside
  obtain ⟨lane, hlane, eq⟩ := inside
  change lane < 8 at hlane
  change address = initial.cpu.regs.rdi + 16#64 + BitVec.ofNat 64 lane at eq
  have header : HeaderByte initial address :=
    ⟨16 + lane, by change 16 + lane < 24; omega, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩
  exact ⟨.inl header, entry.headerReadable _ header⟩

private theorem within_output {initial : CallState} (entry : CallEntry initial) :
    WithinGrant initial ⟨.write, initial.cpu.regs.rsi, 8⟩ := by
  intro address inside
  exact ⟨inside, entry.outputWritable _ inside⟩

private theorem within_return {initial : CallState} (entry : CallEntry initial) :
    WithinGrant initial ⟨.read, initial.cpu.regs.rsp, 8⟩ := by
  intro address inside
  exact ⟨.inr inside, entry.returnReadable _ inside⟩

set_option maxRecDepth 10000 in
private theorem access_granted {initial : CallState} (entry : CallEntry initial)
    {access : Access} (emitted : access ∈ (accessTrace initial.cpu).flatten) :
    WithinGrant initial access := by
  unfold accessTrace at emitted
  obtain ⟨group, groups, member⟩ := List.mem_flatten.mp emitted
  obtain ⟨index, inPath, eq⟩ := List.mem_map.mp groups
  subst group
  simp only [publicAccesses, List.mem_cons] at member
  rcases member with first | tail
  · subst access
    exact within_fetch entry (path_index inPath)
  · by_cases load : index = 0
    · simp only [load, ↓reduceIte, List.mem_singleton] at tail
      rw [tail]
      exact within_count entry
    · simp only [load, ↓reduceIte] at tail
      by_cases store : index = 8
      · simp only [store, ↓reduceIte, List.mem_singleton] at tail
        rw [tail]
        exact within_output entry
      · by_cases returning : index = 10 ∨ index = 12
        · simp only [store, returning, ↓reduceIte, List.mem_singleton] at tail
          rw [tail]
          exact within_return entry
        · simp only [store, returning, ↓reduceIte, List.not_mem_nil] at tail

-- Keep the symbolic execution closed during elaboration of the call
-- propositions. The earlier lemmas expose each relevant observation.
attribute [irreducible] instructionCount accessTrace executeRows path runFetched

private def finalState (initial : CallState) : CallState :=
  ⟨executeRows initial.cpu (path (countWord initial.cpu)), initial.memory⟩

set_option maxHeartbeats 1000000 in
theorem call_replay {initial : CallState} (entry : CallEntry initial) :
    CompletedRun initial (finalState initial) (instructionCount initial.cpu) (accessTrace initial.cpu) := by
  refine ⟨rfl, rfl, ?_⟩
  change runFetched initial.cpu.rip (instructionCount initial.cpu) initial.cpu =
    some (executeRows initial.cpu (path (countWord initial.cpu)), accessTrace initial.cpu)
  exact runs_callee initial.cpu entry.running (branch_target entry) entry.image (code_separate entry)

theorem call_deterministic {initial final : CallState} {steps : Nat} {trace : List (List Access)}
    (entry : CallEntry initial) (run : CompletedRun initial final steps trace) :
    final = finalState initial ∧ steps = instructionCount initial.cpu ∧ trace = accessTrace initial.cpu := by
  obtain ⟨hlen, hperm, hrun⟩ := run
  have expected := (call_replay entry).execution
  have actual : runFetched initial.cpu.rip (instructionCount initial.cpu) initial.cpu =
      some (final.cpu, trace) := by rw [← hlen]; exact hrun
  have outputs : (final.cpu, trace) =
      ((finalState initial).cpu, accessTrace initial.cpu) :=
    Option.some.inj (actual.symm.trans expected)
  have cpu : final.cpu = (finalState initial).cpu := congrArg Prod.fst outputs
  have traceEq : trace = accessTrace initial.cpu := congrArg Prod.snd outputs
  refine ⟨?_, hlen, traceEq⟩
  have permission : final.memory = (finalState initial).memory := hperm
  cases final
  generalize finalEq : finalState initial = modeled at cpu permission ⊢
  cases modeled
  simp only [CallState.mk.injEq]
  exact ⟨cpu, permission⟩

set_option maxHeartbeats 1000000 in
theorem call_correct {initial : CallState} (entry : CallEntry initial) :
    ReferencePostcondition initial (finalState initial) ∧
    FramePostcondition initial (finalState initial) (accessTrace initial.cpu) ∧
    ABIPostcondition initial (finalState initial) ∧ EffectsPostcondition initial (finalState initial) := by
  have execution := decoded_result initial.cpu entry.running (branch_target entry)
    entry.returnCanonical (stack_separate entry)
  dsimp only at execution
  obtain ⟨live, rip, rsp, rax, mem, rdi, rsi, rbx, rbp, r12, r13, r14, r15, xmm, fs, gs, mxcsr, mmx, bits, direction⟩ := execution
  have abi : ABIPostcondition initial (finalState initial) := by
    unfold ABIPostcondition
    exact ⟨live, rip, rsp, rdi, rsi, rbx, rbp, r12, r13, r14, r15, xmm,
      direction.trans entry.directionClear⟩
  have effects : EffectsPostcondition initial (finalState initial) := ⟨rfl, fs, gs, mxcsr, mmx, bits⟩
  have grants : ∀ access ∈ (accessTrace initial.cpu).flatten, WithinGrant initial access :=
    fun _ member => access_granted entry member
  have conflictFree : ∀ access ∈ (accessTrace initial.cpu).flatten,
      ∀ other, PermittedConcurrentAccess initial other → ¬ Conflicts access other :=
    fun _ member _ allowed => within_grant_no_conflict (grants _ member) allowed
  refine ⟨?_, ⟨?_, grants, conflictFree⟩, abi, effects⟩
  · unfold ReferencePostcondition
    have correspondence := checkedWords_agrees_with_reference (countWord initial.cpu)
    rw [← correspondence]
    cases words : checkedWords carry (countWord initial.cpu) with
    | none =>
      rw [words] at rax mem
      exact ⟨rax, mem⟩
    | some size =>
      rw [words] at rax mem
      exact ⟨rax, by simpa only [finalState, Option.map_some, BitVec.ofNat_toNat, BitVec.setWidth_eq] using mem⟩
  · intro address outside
    cases words : checkedWords carry (countWord initial.cpu) with
    | none =>
      rw [words] at mem
      exact congrArg (·.read address) mem
    | some size =>
      rw [words] at mem
      change (executeRows initial.cpu (path (countWord initial.cpu))).mem.read address = _
      rw [mem]
      exact byte_outside_write _ _ size address 8 (fun lane bound eq => outside ⟨lane, bound, eq⟩)

theorem public_replay {left right : CallState} (equal : PublicEq left right) :
    instructionCount left.cpu = instructionCount right.cpu ∧ accessTrace left.cpu = accessTrace right.cpu := by
  obtain ⟨rip, rdi, rsi, rsp, count⟩ := equal
  refine ⟨by rw [instructionCount, instructionCount, count], ?_⟩
  unfold accessTrace
  rw [count]
  apply List.map_congr_left
  intro index _
  simp only [publicAccesses, rip, rdi, rsi, rsp]

private theorem header_lane (state : CallState) (lane : Nat) (small : lane < 8) :
    HeaderByte state (state.cpu.regs.rdi + 16#64 + BitVec.ofNat 64 lane) :=
  ⟨16 + lane, by change 16 + lane < 24; omega, by simp only [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem ProtectedEq.public_view {left right : CallState} (eq : ProtectedEq left right) :
    PublicEq left right := by
  have regs : left.cpu.regs = right.cpu.regs := by simpa only using congrArg Cpu.regs eq.cpu
  have rip : left.cpu.rip = right.cpu.rip := by simpa only using congrArg Cpu.rip eq.cpu
  refine ⟨rip, congrArg Regs.rdi regs, congrArg Regs.rsi regs, congrArg Regs.rsp regs, ?_⟩
  unfold countWord
  rw [← regs]
  apply Mem.readN_congr
  intro lane small
  exact eq.bytes _ (.inr (.inl (header_lane left lane small)))

theorem ProtectedEq.return_view {left right : CallState} (eq : ProtectedEq left right) :
    returnAddress left = returnAddress right := by
  have regs : left.cpu.regs = right.cpu.regs := by simpa only using congrArg Cpu.regs eq.cpu
  unfold returnAddress
  rw [← regs]
  apply Mem.readN_congr
  intro lane small
  exact eq.bytes _ (.inr (.inr (.inr ⟨lane, small, rfl⟩)))

private theorem byte_written (memory : Mem) : ∀ (n : Nat) (base value : Val) (lane : Nat),
    lane < n → n ≤ 8 →
    (memory.writeN base value n).read (base + BitVec.ofNat 64 lane) =
      (value >>> (8 * lane)).setWidth 8 := by
  intro n
  induction n generalizing memory with
  | zero => omega
  | succ n ih =>
    intro base value lane inside max
    change ((memory.write base (value.setWidth 8)).writeN (base + 1) (value >>> 8) n).read
      (base + BitVec.ofNat 64 lane) = _
    cases lane with
    | zero =>
      rw [byte_outside_write _ _ _ _ _ (fun j hj eq => by bv_omega)]
      simp
    | succ lane =>
      rw [show base + BitVec.ofNat 64 (lane + 1) = base + 1 + BitVec.ofNat 64 lane by bv_omega,
        ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

set_option maxHeartbeats 1000000 in
theorem isolated_outcome {left right : CallState} (leftEntry : CallEntry left)
    (rightEntry : CallEntry right) (hProtected : ProtectedEq left right) :
    OutcomeEq (finalState left) (finalState right) := by
  obtain ⟨_, _, outputEq, _, countEq⟩ := hProtected.public_view
  obtain ⟨leftRef, _, leftAbi, _⟩ := call_correct leftEntry
  obtain ⟨rightRef, _, rightAbi, _⟩ := call_correct rightEntry
  obtain ⟨leftLive, leftPC, _, _, leftOutput, _⟩ := leftAbi
  obtain ⟨rightLive, rightPC, _, _, rightOutput, _⟩ := rightAbi
  unfold ReferencePostcondition at leftRef rightRef
  dsimp only at leftRef rightRef
  rw [← countEq] at rightRef
  generalize h : SnappyReference.frameCompressSize (countWord left.cpu).toNat = result at leftRef rightRef
  have statuses := leftRef.1.trans rightRef.1.symm
  refine ⟨statuses, leftPC.trans (hProtected.return_view.trans rightPC.symm),
    leftLive.trans rightLive.symm, leftOutput.trans (outputEq.trans rightOutput.symm), ?_⟩
  intro lane small
  rw [leftOutput, rightOutput, ← outputEq, leftRef.2, rightRef.2, ← outputEq]
  cases result with
  | error =>
    exact hProtected.bytes _ (.inr (.inr (.inl ⟨lane, small, rfl⟩)))
  | ok size =>
    let value := BitVec.ofNat 64 size
    change (left.cpu.mem.writeN left.cpu.regs.rsi value 8).read
      (left.cpu.regs.rsi + BitVec.ofNat 64 lane) =
      (right.cpu.mem.writeN left.cpu.regs.rsi value 8).read
        (left.cpu.regs.rsi + BitVec.ofNat 64 lane)
    rw [byte_written left.cpu.mem 8 _ _ lane small (by decide),
      byte_written right.cpu.mem 8 _ _ lane small (by decide)]

end Snappy.FrameCompressSize.X86_64
