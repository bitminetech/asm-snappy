import X86.Semantics
import SnappyModels.CompressSize
import SnappyProofs.CompressSize.Arithmetic
import Init.Data.BitVec.Bitblast

namespace Snappy.CompressSize.X86_64

open X86

private theorem trunc64 (v : Val) : Value.trunc .q v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

/-- The x86 count path uses the shared proved unsigned reciprocal. -/
theorem divSixShiftAdd_correct (count : BitVec 64) (bound : count.toNat < 2 ^ 32) :
    divSixShiftAdd count = count / 6 :=
  Snappy.CompressSize.divSixShiftAdd_correct count bound

private def memArg (base : GPR) (disp : Val) : Operand :=
  .mem { base := some base, disp }

def countWord (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 16#64)
private def loadCount : Instr := ⟨.mov .q (.reg .rax) (memArg .rdi 16), 4⟩
private def loadLimit : Instr := ⟨.mov .d (.reg .rcx) (.imm 0xffffffff), 5⟩
private def compareLimit : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private def refuseLarge : Instr := ⟨.jcc .a 58, 2⟩
private def saveCount : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private def pairLEA : Instr :=
  ⟨.lea .q .rax { base := some .rax, index := some .rax, scale := .s4 }, 4⟩
private def copyFactor : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private def shiftFactor (bits : BitVec 8) : Instr :=
  ⟨.shift .shl .q (.reg .rcx) (.imm8 bits), 4⟩
private def addFactor : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
private def productLEA : Instr :=
  ⟨.lea .q .rax { base := some .r8, index := some .rax, scale := .s2 }, 4⟩
private def shiftQuotient : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 34), 4⟩

private def stretch (bits : BitVec 8) (s : Cpu) : Cpu :=
  step addFactor (step (shiftFactor bits) (step copyFactor s))

private def divide (s : Cpu) : Cpu :=
  step shiftQuotient (step productLEA
    (stretch 16 (stretch 8 (stretch 4 (step pairLEA (step saveCount s))))))

private def addCount : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
private def addOverhead : Instr := ⟨.bin .add .q (.reg .rax) (.imm 56), 4⟩
private def storeSize : Instr := ⟨.mov .q (memArg .rsi 0) (.reg .rax), 3⟩
private def successStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def refusalStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 3), 5⟩
private def ret : Instr := ⟨.ret, 1⟩

/-- Execute the decoded Linux leaf. The actual JA selects the next
instruction, with RIP serving as the dispatch key. -/
def execute (s : Cpu) : Cpu :=
  let beforeBranch := step compareLimit (step loadLimit (step loadCount s))
  let branched := step refuseLarge beforeBranch
  if branched.rip = s.rip + 14#64 then
    let calculated := step addOverhead (step addCount (divide branched))
    step ret (step successStatus (step storeSize calculated))
  else step ret (step refusalStatus branched)

private theorem sub_zero_iff (x y : Val) : x - y = 0#64 ↔ x = y := by
  constructor
  · intro h
    have moved := congrArg (fun a => a + y) h
    simpa only [BitVec.zero_add, BitVec.sub_add_cancel] using moved
  · rintro rfl
    simp

private theorem branch_condition (count : Val) (flags : Flags) :
    Cc.a.eval (Flags.sub .q count 0xffffffff#64 flags) =
      decide (2 ^ 32 ≤ count.toNat) := by
  have equal : count = 0xffffffff#64 ↔ count.toNat = 4294967295 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      exact BitVec.eq_of_toNat_eq h
  have unsignedLimit : (0xffffffff#64).toNat = 4294967295 := rfl
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, trunc64,
    Flags.subResult, Value.isZero, unsignedLimit]
  by_cases small : count.toNat < 4294967295
  · have fits : ¬2 ^ 32 ≤ count.toNat := by omega
    simp [small, fits]
  · by_cases boundary : count.toNat = 4294967295
    · have same := equal.mpr boundary
      simp [same]
    · have large : 2 ^ 32 ≤ count.toNat := by omega
      have gap : count - 0xffffffff#64 ≠ 0#64 :=
        fun z => boundary (equal.mp ((sub_zero_iff count _).mp z))
      simp [small, large, gap]

/-- The first three operations only write volatile registers and flags. -/
private theorem comparePrefix (s : Cpu) (live : s.ms = none) :
    step compareLimit (step loadLimit (step loadCount s)) =
      { s with
        regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
        rip := s.rip + 12#64
        flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags } := by
  have limit : Value.trunc .d 0xffffffff#64 = 0xffffffff#64 := by decide +kernel
  simp [limit, loadCount, loadLimit, compareLimit, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.setRip, Cpu.setFlags, Value.writeView, Regs.get, Regs.set, memArg, Ea.addr, Ea.offset,
    countWord, BitVec.add_assoc]

private theorem selected (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 72#64) = true) :
    step refuseLarge (step compareLimit (step loadLimit (step loadCount s))) =
      { s with
        regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
        rip := if 2 ^ 32 ≤ (countWord s).toNat then s.rip + 72#64 else s.rip + 14#64
        flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags } := by
  rw [comparePrefix s live]
  simp [refuseLarge, step, Cpu.stopped, live, branch_condition, Cpu.setRipChecked,
    Cpu.setRip, BitVec.add_assoc, target]
  split <;> rfl

/-- A little-endian output word cannot overwrite a disjoint caller return word. -/
def WordsDisjoint (left right : Val) : Prop :=
  ∀ i < 8, ∀ j < 8, left + BitVec.ofNat 64 i ≠ right + BitVec.ofNat 64 j

private theorem otherByte (m : Mem) (base value addr : Val) (count : Nat)
    (apart : ∀ i < count, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value count).read addr = m.read addr := by
  induction count generalizing m base value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN, ih]
    · apply Mem.read_write_ne
      simpa using apart 0 (by omega)
    · intro i bound
      change addr ≠ base + 1#64 + BitVec.ofNat 64 i
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using
        apart (i + 1) (by omega)

private theorem returnWord_after_store (s : Cpu) (value : Val)
    (apart : WordsDisjoint s.regs.rsp s.regs.rsi) :
    (s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp =
      s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr
  intro i inside
  exact otherByte s.mem _ _ _ 8 (apart i inside)

private theorem execute_ret (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ret s =
      { s with regs := { s.regs with rsp := s.regs.rsp + 8#64 }
               rip := s.mem.readSize .q s.regs.rsp } := by
  simp [ret, step, Cpu.stopped, live, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
    Value.writeView, target]

set_option maxHeartbeats 2000000 in
/-- Result of the actual decoded leaf for both the accepted and oversized
inputs, with full memory effect and the integer nonvolatile register frame.
Instruction fetching and native adapter obligations are separate. -/
theorem execute_result (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 72#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (apart : WordsDisjoint s.regs.rsp s.regs.rsi) :
    let n := countWord s
    let out := execute s
    out.ms = none ∧ out.rip = s.mem.readSize .q s.regs.rsp ∧
      out.regs.rsp = s.regs.rsp + 8#64 ∧
      out.regs.rax = (if 2 ^ 32 ≤ n.toNat then 3#64 else 0#64) ∧
      out.mem = (if 2 ^ 32 ≤ n.toNat then s.mem
        else s.mem.writeSize .q s.regs.rsi (n / 6#64 + n + 56#64)) ∧
      out.regs.rbx = s.regs.rbx ∧ out.regs.rbp = s.regs.rbp ∧
      out.regs.r12 = s.regs.r12 ∧ out.regs.r13 = s.regs.r13 ∧
      out.regs.r14 = s.regs.r14 ∧ out.regs.r15 = s.regs.r15 ∧ out.xmm = s.xmm := by
  dsimp only
  have branch := selected s live branchTarget
  have different : s.rip + 72#64 ≠ s.rip + 14#64 := by
    intro e
    have sub := congrArg (fun addr => addr - s.rip) e
    exact (by decide : 72#64 ≠ 14#64)
      (by simpa only [BitVec.add_comm s.rip, BitVec.add_sub_cancel] using sub)
  by_cases large : 2 ^ 32 ≤ (countWord s).toNat
  · dsimp only [execute]
    rw [branch, ite_eq_left large]
    dsimp only
    rw [ite_eq_right different]
    let branched := { s with
      regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
      rip := s.rip + 72#64
      flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags }
    let refused := { branched with
      regs := { branched.regs with rax := 3#64 }
      rip := s.rip + 77#64 }
    have status : step refusalStatus branched = refused := by
      have imm : Value.trunc .d 3#64 = 3#64 := by decide +kernel
      simp [imm, branched, refused, refusalStatus, step, Cpu.stopped, live, wellFormed2,
        Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView,
        Regs.set, Cpu.setRip, BitVec.add_assoc]
    change let out := step ret (step refusalStatus branched); _
    dsimp only
    rw [status, execute_ret refused live returnTarget, ite_eq_left large, ite_eq_left large]
    exact ⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [execute]
    rw [branch, ite_eq_right large]
    dsimp only
    rw [ite_eq_left rfl]
    let branched := { s with
      regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
      rip := s.rip + 14#64
      flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags }
    let value := countWord s / 6#64 + countWord s + 56#64
    let status := step successStatus (step storeSize (step addOverhead (step addCount
      (divide branched))))
    have fit : (countWord s).toNat < 2 ^ 32 := by omega
    have computed := divSixShiftAdd_correct (countWord s) fit
    have timesTwo (x : Val) : x * 2#64 = x <<< 1 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have timesFour (x : Val) : x * 4#64 = x <<< 2 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have result : status.ms = none ∧ status.regs.rax = 0#64 ∧
        status.regs.rsp = s.regs.rsp ∧ status.regs.rbx = s.regs.rbx ∧
        status.regs.rbp = s.regs.rbp ∧ status.regs.r12 = s.regs.r12 ∧
        status.regs.r13 = s.regs.r13 ∧ status.regs.r14 = s.regs.r14 ∧
        status.regs.r15 = s.regs.r15 ∧ status.mem = s.mem.writeSize .q s.regs.rsi value ∧
        status.xmm = s.xmm := by
      have zero : Value.trunc .d 0#64 = 0#64 := by decide +kernel
      simp [status, divide, stretch, branched, saveCount, pairLEA, copyFactor, shiftFactor,
        addFactor, productLEA, shiftQuotient, addCount, addOverhead, storeSize, successStatus,
        step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.writeMem, Value.writeView,
        Flags.addResult, Flags.shiftCount, Regs.get, Regs.set, memArg, Ea.addr, Ea.offset,
        Scale.toVal, timesTwo, timesFour, zero, value, BitVec.add_assoc]
      have write := congrArg
        (fun quotient => s.mem.writeSize .q s.regs.rsi (quotient + (countWord s + 56#64)))
        computed
      simpa [divSixShiftAdd, BitVec.add_assoc] using write
    obtain ⟨ok, code, rsp, rbx, rbp, r12, r13, r14, r15, memory, xmm⟩ := result
    have retWord : status.mem.readSize .q status.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [rsp, memory]
      exact returnWord_after_store s value apart
    have returns : canonical (status.mem.readSize .q status.regs.rsp) = true :=
      retWord.symm ▸ returnTarget
    change let out := step ret status; _
    dsimp only
    rw [execute_ret status ok returns, retWord, ite_eq_right large, ite_eq_right large]
    exact ⟨ok, rfl, congrArg (fun word => word + 8#64) rsp, code, memory,
      rbx, rbp, r12, r13, r14, r15, xmm⟩


/-- A decoded instruction boundary and its byte encoding. -/
structure Site where
  offset : Nat
  bytes : List UInt8
  instruction : Instr
  deriving DecidableEq, Inhabited

/-- The fixed opcode forms recorded from the same linked Linux function used
for the byte image. The local decode table is checked against that image. -/
def sites : List Site :=
  [⟨0, [0x48, 0x8b, 0x47, 0x10], loadCount⟩,
   ⟨4, [0xb9, 0xff, 0xff, 0xff, 0xff], loadLimit⟩,
   ⟨9, [0x48, 0x39, 0xc8], compareLimit⟩,
   ⟨12, [0x77, 0x3a], refuseLarge⟩,
   ⟨14, [0x49, 0x89, 0xc0], saveCount⟩,
   ⟨17, [0x48, 0x8d, 0x04, 0x80], pairLEA⟩,
   ⟨21, [0x48, 0x89, 0xc1], copyFactor⟩,
   ⟨24, [0x48, 0xc1, 0xe1, 0x04], shiftFactor 4⟩,
   ⟨28, [0x48, 0x01, 0xc8], addFactor⟩,
   ⟨31, [0x48, 0x89, 0xc1], copyFactor⟩,
   ⟨34, [0x48, 0xc1, 0xe1, 0x08], shiftFactor 8⟩,
   ⟨38, [0x48, 0x01, 0xc8], addFactor⟩,
   ⟨41, [0x48, 0x89, 0xc1], copyFactor⟩,
   ⟨44, [0x48, 0xc1, 0xe1, 0x10], shiftFactor 16⟩,
   ⟨48, [0x48, 0x01, 0xc8], addFactor⟩,
   ⟨51, [0x49, 0x8d, 0x04, 0x40], productLEA⟩,
   ⟨55, [0x48, 0xc1, 0xe8, 0x22], shiftQuotient⟩,
   ⟨59, [0x4c, 0x01, 0xc0], addCount⟩,
   ⟨62, [0x48, 0x83, 0xc0, 0x38], addOverhead⟩,
   ⟨66, [0x48, 0x89, 0x06], storeSize⟩,
   ⟨69, [0x31, 0xc0], successStatus⟩,
   ⟨71, [0xc3], ret⟩,
   ⟨72, [0xb8, 0x03, 0x00, 0x00, 0x00], refusalStatus⟩,
   ⟨77, [0xc3], ret⟩]

theorem sites_image : sites.map Site.bytes = Image.x86_64Instructions := rfl

def Site.bytesAt (memory : Mem) (pc : Val) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofBitVec (memory.read (pc + BitVec.ofNat 64 i))

/-- Loading supplies the actual instruction bytes at each recorded address. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site ∈ sites, Site.bytesAt memory (base + BitVec.ofNat 64 site.offset) site.bytes.length =
    site.bytes

def siteAt (offset : Nat) : Option Site :=
  sites.find? fun site => site.offset == offset

/-- The actual PC selects the instruction boundary, then the executable
memory bytes must select its checked opcode form. -/
def fetch (base : Val) (state : Cpu) : Option Site := do
  let site ← siteAt (state.rip - base).toNat
  guard (Site.bytesAt state.mem state.rip site.bytes.length == site.bytes)
  return site

theorem fetched_at {site : Site} {base : Val} {state : Cpu}
    (located : siteAt site.offset = some site)
    (image : ImageLoaded base state.mem)
    (pc : state.rip = base + BitVec.ofNat 64 site.offset)
    (within : site.offset < 2 ^ 64) :
    fetch base state = some site := by
  have member : site ∈ sites := List.mem_of_find?_eq_some located
  have actual : Site.bytesAt state.mem state.rip site.bytes.length = site.bytes :=
    pc.symm ▸ image site member
  have relative : (state.rip - base).toNat = site.offset := by
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt within]
  simp [fetch, relative, located, actual, guard]

inductive AccessKind where
  | fetch | read | write
  deriving DecidableEq, Repr

structure Access where
  kind : AccessKind
  address : Val
  width : Nat
  deriving DecidableEq, Repr

/-- The only data-memory instructions are MOV and RET. The two LEAs calculate
effective addresses without reading memory. -/
def dataAccesses (site : Site) (s : Cpu) : List Access :=
  match site.instruction.op with
  | .mov size (.mem address) _ =>
    [⟨.write, address.addr s (s.rip + BitVec.ofNat 64 site.instruction.len), size.bytes⟩]
  | .mov size _ (.mem address) =>
    [⟨.read, address.addr s (s.rip + BitVec.ofNat 64 site.instruction.len), size.bytes⟩]
  | .ret => [⟨.read, s.regs.rsp, 8⟩]
  | _ => []

def accesses (site : Site) (s : Cpu) : List Access :=
  ⟨.fetch, s.rip, site.bytes.length⟩ :: dataAccesses site s

/-- Bounded execution that fetches each instruction, stops at the first RET,
and retains the address and width of all fetches and data accesses. -/
def runFetched (base : Val) : Nat → Cpu → Option (Cpu × List (List Access))
  | 0, _ => none
  | fuel + 1, s => do
    guard (!s.stopped)
    let site ← fetch base s
    let next := X86.step site.instruction s
    guard (!next.stopped)
    if site.instruction.op = .ret then
      return (next, [accesses site s])
    else
      let (final, rest) ← runFetched base fuel next
      return (final, accesses site s :: rest)

theorem runFetched_more {base : Val} {s next final : Cpu} {site : Site}
    {fuel : Nat} {trace : List (List Access)}
    (fetched : fetch base s = some site) (executes : X86.step site.instruction s = next)
    (running : s.ms = none) (retired : next.ms = none) (continues : site.instruction.op ≠ .ret)
    (tail : runFetched base fuel next = some (final, trace)) :
    runFetched base (fuel + 1) s = some (final, accesses site s :: trace) := by
  simp [runFetched, running, retired, Cpu.stopped, guard, fetched, executes, continues, tail]

theorem runFetched_ret {base : Val} {s final : Cpu} {site : Site} {fuel : Nat}
    (fetched : fetch base s = some site) (executes : X86.step site.instruction s = final)
    (running : s.ms = none) (retired : final.ms = none) (returns : site.instruction.op = .ret) :
    runFetched base (fuel + 1) s = some (final, [accesses site s]) := by
  simp [runFetched, running, retired, Cpu.stopped, guard, fetched, executes, returns]


structure Stable (s next : Cpu) : Prop where
  live : next.ms = none
  memory : next.mem = s.mem
  input : next.regs.rdi = s.regs.rdi
  output : next.regs.rsi = s.regs.rsi
  stack : next.regs.rsp = s.regs.rsp

private theorem stable_iff (s next : Cpu) :
    Stable s next ↔ next.ms = none ∧ next.mem = s.mem ∧ next.regs.rdi = s.regs.rdi ∧
      next.regs.rsi = s.regs.rsi ∧ next.regs.rsp = s.regs.rsp := by
  constructor
  · intro stable
    exact ⟨stable.live, stable.memory, stable.input, stable.output, stable.stack⟩
  · rintro ⟨live, memory, input, output, stack⟩
    exact ⟨live, memory, input, output, stack⟩

def fallthrough (site : Site) : Prop :=
  ∀ s : Cpu, s.ms = none →
    let next := step site.instruction s
    Stable s next ∧ next.rip = s.rip + BitVec.ofNat 64 site.instruction.len

structure Straight (site : Site) : Prop where
  located : siteAt site.offset = some site
  within : site.offset < 2 ^ 64
  length : site.instruction.len = site.bytes.length
  continues : site.instruction.op ≠ .ret
  effect : fallthrough site

/-- Straight-line instructions feed their exact byte-level fetch and
observations into any verified suffix. -/
inductive Chain : Nat → List Site → Nat → Prop where
  | done (offset : Nat) : Chain offset [] offset
  | cons {site : Site} {tail : List Site} {stop : Nat}
      (head : Straight site) (rest : Chain (site.offset + site.bytes.length) tail stop) :
      Chain site.offset (site :: tail) stop

def steps (instructions : List Site) (s : Cpu) : Cpu :=
  instructions.foldl (fun before site => step site.instruction before) s

def prefixTrace (instructions : List Site) (s : Cpu) : List (List Access) :=
  match instructions with
  | [] => []
  | site :: tail => accesses site s :: prefixTrace tail (step site.instruction s)

theorem Chain.frame {begin stop : Nat} {instructions : List Site} (chain : Chain begin instructions stop)
    {base : Val} {s : Cpu} (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 begin) :
    Stable s (steps instructions s) ∧
      (steps instructions s).rip = base + BitVec.ofNat 64 stop := by
  induction chain generalizing s with
  | done offset => exact ⟨⟨live, rfl, rfl, rfl, rfl⟩, pc⟩
  | @cons site _ _ head _ ih =>
    obtain ⟨keep, advance⟩ := head.effect s live
    have nextPC : (step site.instruction s).rip =
        base + BitVec.ofNat 64 (site.offset + site.bytes.length) := by
      rw [advance, head.length, pc, BitVec.ofNat_add, BitVec.add_assoc]
    obtain ⟨rest, next⟩ := ih keep.live nextPC
    exact ⟨⟨rest.live, rest.memory.trans keep.memory, rest.input.trans keep.input,
      rest.output.trans keep.output, rest.stack.trans keep.stack⟩, next⟩

theorem Chain.prepend {begin stop : Nat} {instructions : List Site} (chain : Chain begin instructions stop)
    {base : Val} {s final : Cpu} {fuel : Nat} {trace : List (List Access)}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 begin)
    (tail : runFetched base fuel (steps instructions s) = some (final, trace)) :
    runFetched base (fuel + instructions.length) s =
       some (final, prefixTrace instructions s ++ trace) := by
  induction chain generalizing s with
  | done offset => exact tail
  | @cons site remaining _ head _ ih =>
    obtain ⟨keep, advance⟩ := head.effect s live
    have nextPC : (step site.instruction s).rip =
        base + BitVec.ofNat 64 (site.offset + site.bytes.length) := by
      rw [advance, head.length, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have fetchHead := fetched_at head.located loaded pc head.within
    have nextLoaded : ImageLoaded base (step site.instruction s).mem := keep.memory.symm ▸ loaded
    have continued := ih nextLoaded keep.live nextPC tail
    change runFetched base ((fuel + remaining.length) + 1) s = some _
    exact runFetched_more fetchHead rfl live keep.live head.continues continued


def setupSites : List Site := sites.take 3
def arithmeticSites : List Site := (sites.drop 4).take 15

set_option linter.unusedSimpArgs false in
private theorem site0_straight : Straight (sites[0]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step loadCount s) ∧ (step loadCount s).rip = s.rip + 4#64
  simp [stable_iff, step, loadCount,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site1_straight : Straight (sites[1]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step loadLimit s) ∧ (step loadLimit s).rip = s.rip + 5#64
  simp [stable_iff, step, loadLimit,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site2_straight : Straight (sites[2]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step compareLimit s) ∧ (step compareLimit s).rip = s.rip + 3#64
  simp [stable_iff, step, compareLimit,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site4_straight : Straight (sites[4]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step saveCount s) ∧ (step saveCount s).rip = s.rip + 3#64
  simp [stable_iff, step, saveCount,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site5_straight : Straight (sites[5]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step pairLEA s) ∧ (step pairLEA s).rip = s.rip + 4#64
  simp [stable_iff, step, pairLEA,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site6_straight : Straight (sites[6]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step copyFactor s) ∧ (step copyFactor s).rip = s.rip + 3#64
  simp [stable_iff, step, copyFactor,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site7_straight : Straight (sites[7]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step (shiftFactor 4) s) ∧ (step (shiftFactor 4) s).rip = s.rip + 4#64
  simp [stable_iff, step, shiftFactor,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site8_straight : Straight (sites[8]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step addFactor s) ∧ (step addFactor s).rip = s.rip + 3#64
  simp [stable_iff, step, addFactor,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site10_straight : Straight (sites[10]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step (shiftFactor 8) s) ∧ (step (shiftFactor 8) s).rip = s.rip + 4#64
  simp [stable_iff, step, shiftFactor,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site13_straight : Straight (sites[13]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step (shiftFactor 16) s) ∧ (step (shiftFactor 16) s).rip = s.rip + 4#64
  simp [stable_iff, step, shiftFactor,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site15_straight : Straight (sites[15]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step productLEA s) ∧ (step productLEA s).rip = s.rip + 4#64
  simp [stable_iff, step, productLEA,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site16_straight : Straight (sites[16]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step shiftQuotient s) ∧ (step shiftQuotient s).rip = s.rip + 4#64
  simp [stable_iff, step, shiftQuotient,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site17_straight : Straight (sites[17]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step addCount s) ∧ (step addCount s).rip = s.rip + 3#64
  simp [stable_iff, step, addCount,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem site18_straight : Straight (sites[18]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  intro s live
  change Stable s (step addOverhead s) ∧ (step addOverhead s).rip = s.rip + 4#64
  simp [stable_iff, step, addOverhead,
    Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, wellFormed2, Operand.isMem,
    Flags.shiftCount, memArg, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView]

private theorem site9_straight : Straight (sites[9]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  exact site6_straight.effect

private theorem site11_straight : Straight (sites[11]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  exact site8_straight.effect

private theorem site12_straight : Straight (sites[12]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  exact site6_straight.effect

private theorem site14_straight : Straight (sites[14]!) := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  exact site8_straight.effect

theorem setupChain : Chain 0 setupSites 12 :=
  Chain.cons site0_straight
    (Chain.cons site1_straight
    (Chain.cons site2_straight
    (Chain.done 12)))

theorem arithmeticChain : Chain 14 arithmeticSites 66 :=
  Chain.cons site4_straight
    (Chain.cons site5_straight
    (Chain.cons site6_straight
    (Chain.cons site7_straight
    (Chain.cons site8_straight
    (Chain.cons site9_straight
    (Chain.cons site10_straight
    (Chain.cons site11_straight
    (Chain.cons site12_straight
    (Chain.cons site13_straight
    (Chain.cons site14_straight
    (Chain.cons site15_straight
    (Chain.cons site16_straight
    (Chain.cons site17_straight
    (Chain.cons site18_straight
    (Chain.done 66)))))))))))))))

/-- Expected access events contain the current instruction and only its
data operand, if any. This projection has no dependency on flags, the
oracle, spare register contents or the previous contents of output. -/
def expectedAccesses (caller : Cpu) (site : Site) : List Access :=
  ⟨.fetch, caller.rip + BitVec.ofNat 64 site.offset, site.bytes.length⟩ ::
    if site.offset = 0 then [⟨.read, caller.regs.rdi + 16#64, 8⟩]
    else if site.offset = 66 then [⟨.write, caller.regs.rsi, 8⟩]
    else if site.offset = 71 ∨ site.offset = 77 then [⟨.read, caller.regs.rsp, 8⟩]
    else []

set_option linter.unusedSimpArgs false in
theorem accesses_eq {site : Site} (member : site ∈ sites) {caller s : Cpu}
    (pc : s.rip = caller.rip + BitVec.ofNat 64 site.offset)
    (input : s.regs.rdi = caller.regs.rdi) (output : s.regs.rsi = caller.regs.rsi)
    (stack : s.regs.rsp = caller.regs.rsp) :
    accesses site s = expectedAccesses caller site := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [accesses, dataAccesses, expectedAccesses, pc, input, output, stack,
      loadCount, loadLimit, compareLimit, refuseLarge, saveCount, pairLEA, copyFactor,
      shiftFactor, addFactor, productLEA, shiftQuotient, addCount, addOverhead,
      storeSize, successStatus, ret, refusalStatus, Ea.addr, Ea.offset, memArg, Regs.get,
      Size.bytes]

private theorem Stable.trans {a b c : Cpu} (right : Stable b c) (left : Stable a b) :
    Stable a c := ⟨right.live, right.memory.trans left.memory, right.input.trans left.input,
      right.output.trans left.output, right.stack.trans left.stack⟩

theorem Chain.observed {begin stop : Nat} {instructions : List Site} (chain : Chain begin instructions stop)
    {caller s : Cpu} (live : s.ms = none) (pc : s.rip = caller.rip + BitVec.ofNat 64 begin)
    (input : s.regs.rdi = caller.regs.rdi) (output : s.regs.rsi = caller.regs.rsi)
    (stack : s.regs.rsp = caller.regs.rsp) :
    prefixTrace instructions s = instructions.map (expectedAccesses caller) := by
  induction chain generalizing s with
  | done offset => rfl
  | @cons site rest _ head _ ih =>
    obtain ⟨keep, advance⟩ := head.effect s live
    have nextPC : (step site.instruction s).rip =
        caller.rip + BitVec.ofNat 64 (site.offset + site.bytes.length) := by
      rw [advance, head.length, pc, BitVec.ofNat_add, BitVec.add_assoc]
    change accesses site s :: prefixTrace rest (step site.instruction s) = _
    rw [accesses_eq (List.mem_of_find?_eq_some head.located) pc input output stack]
    rw [ih keep.live nextPC (keep.input.trans input) (keep.output.trans output)
      (keep.stack.trans stack)] <;> rfl

/-- The caller's output permission has no authority over executable bytes. -/
def CodeDisjoint (base output : Val) : Prop :=
  ∀ site ∈ sites, ∀ i < site.bytes.length, ∀ j < 8,
    (base + BitVec.ofNat 64 site.offset) + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j

theorem imageAfterWrite {base output value : Val} {memory : Mem}
    (loaded : ImageLoaded base memory) (separated : CodeDisjoint base output) :
    ImageLoaded base (memory.writeSize .q output value) := by
  intro site member
  refine Eq.trans ?_ (loaded site member)
  unfold Site.bytesAt
  apply List.map_congr_left
  intro lane inside
  apply congrArg UInt8.ofBitVec
  exact otherByte memory output value _ 8 (separated site member lane (List.mem_range.mp inside))

private def branchSite : Site := sites[3]!
private def storeSite : Site := sites[19]!
private def okSite : Site := sites[20]!
private def returnOKSite : Site := sites[21]!
private def largeSite : Site := sites[22]!
private def returnLargeSite : Site := sites[23]!

def selectedSites (s : Cpu) : List Site :=
  setupSites ++ [branchSite] ++
    if 2 ^ 32 ≤ (countWord s).toNat then [largeSite, returnLargeSite]
    else arithmeticSites ++ [storeSite, okSite, returnOKSite]

def callTrace (s : Cpu) : List (List Access) := (selectedSites s).map (expectedAccesses s)

theorem callTrace_length (s : Cpu) :
    (callTrace s).length = (if 2 ^ 32 ≤ (countWord s).toNat then 6 else 22) := by
  by_cases large : 2 ^ 32 ≤ (countWord s).toNat <;>
    simp [callTrace, selectedSites, large, setupSites, arithmeticSites, sites]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step storeSize s =
      { s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax, rip := s.rip + 3#64 } := by
  simp [storeSize, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setRip, Cpu.writeMem, memArg, Ea.addr, Ea.offset, Regs.get]

set_option linter.unusedSimpArgs false in
private theorem status_effects (s : Cpu) (live : s.ms = none) :
    Stable s (step successStatus s) ∧ (step successStatus s).rip = s.rip + 2#64 ∧
      Stable s (step refusalStatus s) ∧ (step refusalStatus s).rip = s.rip + 5#64 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [successStatus, refusalStatus, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.undefBit, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set]

set_option maxHeartbeats 1000000 in
/-- The real byte-fetch evaluator agrees with the decoded execution and
counts exactly 22 or 6 retired instructions. -/
theorem runFetched_result (s : Cpu) (live : s.ms = none)
    (loaded : ImageLoaded s.rip s.mem)
    (branchTarget : canonical (s.rip + 72#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (apart : WordsDisjoint s.regs.rsp s.regs.rsi)
    (separated : CodeDisjoint s.rip s.regs.rsi) :
    ∃ trace, runFetched s.rip 22 s = some (execute s, trace) ∧
      trace = callTrace s := by
  let setup := steps setupSites s
  let branched := step branchSite.instruction setup
  have ⟨setupStable, setupPC⟩ := setupChain.frame (base := s.rip) live (by simp)
  have setupObserved := setupChain.observed (caller := s) live (by simp) rfl rfl rfl
  have setupLoaded : ImageLoaded s.rip setup.mem := setupStable.memory.symm ▸ loaded
  have branchFetch : fetch s.rip setup = some branchSite :=
    fetched_at rfl setupLoaded setupPC (by decide +kernel)
  have branchObserved : accesses branchSite setup = expectedAccesses s branchSite :=
    accesses_eq (by decide +kernel) setupPC setupStable.input setupStable.output setupStable.stack
  have branch : branched =
      { s with
        regs := { s.regs with rax := countWord s, rcx := 0xffffffff#64 }
        rip := if 2 ^ 32 ≤ (countWord s).toNat then s.rip + 72#64 else s.rip + 14#64
        flags := Flags.sub .q (countWord s) 0xffffffff#64 s.flags } :=
    selected s live branchTarget
  have branchStable : Stable s branched := by
    rw [branch]
    exact ⟨live, rfl, rfl, rfl, rfl⟩
  have branchLoaded : ImageLoaded s.rip branched.mem := branchStable.memory.symm ▸ loaded
  have finished := execute_result s live branchTarget returnTarget apart
  have finishedLive : (execute s).ms = none := finished.1
  by_cases large : 2 ^ 32 ≤ (countWord s).toNat
  · let refused := step largeSite.instruction branched
    have branchPC : branched.rip = s.rip + 72#64 := by rw [branch, ite_eq_left large]
    have refusedStable : Stable branched refused := (status_effects branched branchStable.live).2.2.1
    have refusedPC : refused.rip = s.rip + 77#64 := by
      have advance := (status_effects branched branchStable.live).2.2.2
      change refused.rip = branched.rip + 5#64 at advance
      rw [advance, branchPC, BitVec.add_assoc] <;> rfl
    have refusedLoaded : ImageLoaded s.rip refused.mem := refusedStable.memory.symm ▸ branchLoaded
    have fetchRefused : fetch s.rip branched = some largeSite :=
      fetched_at rfl branchLoaded branchPC (by decide +kernel)
    have fetchRet : fetch s.rip refused = some returnLargeSite :=
      fetched_at rfl refusedLoaded refusedPC (by decide +kernel)
    have jumps : branched.rip ≠ s.rip + 14#64 := by
      rw [branchPC]
      intro e
      have sub := congrArg (fun addr => addr - s.rip) e
      exact (by decide : 72#64 ≠ 14#64)
        (by simpa only [BitVec.add_comm s.rip, BitVec.add_sub_cancel] using sub)
    have exits : execute s = step returnLargeSite.instruction refused := by
      change (if branched.rip = s.rip + 14#64 then _ else _) = _
      rw [ite_eq_right jumps] <;> rfl
    have retRun := runFetched_ret (fuel := 16) fetchRet exits.symm refusedStable.live finishedLive
      (by decide +kernel)
    have refusedRun := runFetched_more fetchRefused rfl branchStable.live refusedStable.live
      (by decide +kernel) retRun
    have branchRun := runFetched_more branchFetch rfl setupStable.live branchStable.live
      (by decide +kernel) refusedRun
    refine ⟨_, setupChain.prepend loaded live (by simp) branchRun, ?_⟩
    have refusedObserved := accesses_eq (site := largeSite) (by decide +kernel)
      branchPC branchStable.input branchStable.output branchStable.stack
    have returnObserved := accesses_eq (site := returnLargeSite) (by decide +kernel)
      refusedPC (refusedStable.input.trans branchStable.input)
      (refusedStable.output.trans branchStable.output) (refusedStable.stack.trans branchStable.stack)
    rw [setupObserved, branchObserved, refusedObserved, returnObserved]
    simp [callTrace, selectedSites, large]
  · let calculated := steps arithmeticSites branched
    let stored := step storeSite.instruction calculated
    let ready := step okSite.instruction stored
    have branchPC : branched.rip = s.rip + 14#64 := by rw [branch, ite_eq_right large]
    have ⟨arithStable, arithPC⟩ := arithmeticChain.frame (base := s.rip) branchStable.live branchPC
    have arithLoaded : ImageLoaded s.rip calculated.mem := arithStable.memory.symm ▸ branchLoaded
    have fetchStore : fetch s.rip calculated = some storeSite :=
      fetched_at rfl arithLoaded arithPC (by decide +kernel)
    have storedLive : stored.ms = none := by
      change (step storeSize calculated).ms = none
      rw [store_effect calculated arithStable.live]
      exact arithStable.live
    have storedPC : stored.rip = s.rip + 69#64 := by
      change (step storeSize calculated).rip = _
      rw [store_effect calculated arithStable.live]
      change calculated.rip + 3#64 = _
      rw [arithPC, BitVec.add_assoc] <;> rfl
    have storedLoaded : ImageLoaded s.rip stored.mem := by
      change ImageLoaded s.rip (step storeSize calculated).mem
      rw [store_effect calculated arithStable.live]
      change ImageLoaded s.rip (calculated.mem.writeSize .q calculated.regs.rsi calculated.regs.rax)
      rw [arithStable.output.trans branchStable.output]
      exact imageAfterWrite arithLoaded separated
    have readyStable : Stable stored ready := (status_effects stored storedLive).1
    have readyPC : ready.rip = s.rip + 71#64 := by
      have advance := (status_effects stored storedLive).2.1
      change ready.rip = stored.rip + 2#64 at advance
      rw [advance, storedPC, BitVec.add_assoc] <;> rfl
    have readyLoaded : ImageLoaded s.rip ready.mem := readyStable.memory.symm ▸ storedLoaded
    have fetchOK : fetch s.rip stored = some okSite :=
      fetched_at rfl storedLoaded storedPC (by decide +kernel)
    have fetchRet : fetch s.rip ready = some returnOKSite :=
      fetched_at rfl readyLoaded readyPC (by decide +kernel)
    have exits : execute s = step returnOKSite.instruction ready := by
      change (if branched.rip = s.rip + 14#64 then _ else _) = _
      rw [ite_eq_left branchPC] <;> rfl
    have retRun := runFetched_ret (fuel := 0) fetchRet exits.symm readyStable.live finishedLive
      (by decide +kernel)
    have okRun := runFetched_more fetchOK rfl storedLive readyStable.live (by decide +kernel) retRun
    have storeRun := runFetched_more fetchStore rfl arithStable.live storedLive (by decide +kernel) okRun
    have arithRun := arithmeticChain.prepend branchLoaded branchStable.live branchPC storeRun
    have branchRun := runFetched_more branchFetch rfl setupStable.live branchStable.live
      (by decide +kernel) arithRun
    refine ⟨_, setupChain.prepend loaded live (by simp) branchRun, ?_⟩
    have arithObserved := arithmeticChain.observed (caller := s) branchStable.live branchPC
      branchStable.input branchStable.output branchStable.stack
    have input := arithStable.input.trans branchStable.input
    have output := arithStable.output.trans branchStable.output
    have stack := arithStable.stack.trans branchStable.stack
    have storedRegisters : stored.regs = calculated.regs := by
      change (step storeSize calculated).regs = _
      rw [store_effect calculated arithStable.live]
    have storeObserved := accesses_eq (site := storeSite) (by decide +kernel)
      arithPC input output stack
    have storedInput : stored.regs.rdi = s.regs.rdi := by rwa [storedRegisters]
    have storedOutput : stored.regs.rsi = s.regs.rsi := by rwa [storedRegisters]
    have storedStack : stored.regs.rsp = s.regs.rsp := by rwa [storedRegisters]
    have okObserved := accesses_eq (site := okSite) (by decide +kernel)
      storedPC storedInput storedOutput storedStack
    have returnObserved := accesses_eq (site := returnOKSite) (by decide +kernel)
      readyPC (readyStable.input.trans storedInput)
      (readyStable.output.trans storedOutput) (readyStable.stack.trans storedStack)
    rw [setupObserved, branchObserved, arithObserved, storeObserved, okObserved, returnObserved]
    simp [callTrace, selectedSites, large]


theorem selectedSite_member {s : Cpu} {site : Site} (member : site ∈ selectedSites s) :
    site ∈ sites := by
  have setupSubset : setupSites ⊆ sites := List.take_subset _ _
  have arithmeticSubset : arithmeticSites ⊆ sites := fun _ h =>
    List.mem_of_mem_drop (List.mem_of_mem_take h)
  by_cases large : 2 ^ 32 ≤ (countWord s).toNat
  · simp only [selectedSites, ite_eq_left large, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with (h | rfl) | rfl | rfl
    · exact setupSubset h
    all_goals simp [sites, branchSite, largeSite, returnLargeSite]
  · simp only [selectedSites, ite_eq_right large, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with (h | rfl) | h | rfl | rfl | rfl
    · exact setupSubset h
    · decide +kernel
    · exact arithmeticSubset h
    all_goals decide +kernel

theorem writeSize_outside (m : Mem) (base value addr : Val)
    (separate : ∀ i < 8, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeSize .q base value).read addr = m.read addr :=
  otherByte m base value addr 8 separate

private theorem writeN_agree (left right : Mem) (base value : Val)
    {count lane : Nat} (countBound : count ≤ 8) (within : lane < count) :
    (left.writeN base value count).read (base + BitVec.ofNat 64 lane) =
      (right.writeN base value count).read (base + BitVec.ofNat 64 lane) := by
  induction count generalizing left right base value lane with
  | zero => omega
  | succ count ih =>
    cases lane with
    | zero =>
      have later : ∀ i < count, base ≠ base + 1#64 + BitVec.ofNat 64 i := by
        intro i small hit
        have cancelled := congrArg (fun a => a - base) hit
        rw [BitVec.sub_self, BitVec.add_assoc base,
          BitVec.add_comm base (1#64 + BitVec.ofNat 64 i), BitVec.add_sub_cancel] at cancelled
        have countFound := congrArg BitVec.toNat cancelled
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at countFound
        change 0 = (1 + (i % 2 ^ 64)) % 2 ^ 64 at countFound
        rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at countFound
        omega
      change (left.writeN base value (count + 1)).read (base + 0#64) =
        (right.writeN base value (count + 1)).read (base + 0#64)
      rw [BitVec.add_zero]
      change ((left.write base (value.setWidth 8)).writeN (base + 1#64)
          (value >>> 8) count).read base =
        ((right.write base (value.setWidth 8)).writeN (base + 1#64)
          (value >>> 8) count).read base
      rw [otherByte _ _ _ _ _ later, otherByte _ _ _ _ _ later]
      simp
    | succ lane =>
      have addr : base + BitVec.ofNat 64 (lane + 1) = base + 1#64 + BitVec.ofNat 64 lane := by
        rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [addr, Mem.writeN, Mem.writeN]
      exact ih _ _ _ _ (by omega) (by omega)

theorem writeSize_agree (left right : Mem) (base value : Val) {lane : Nat}
    (within : lane < 8) :
    (left.writeSize .q base value).read (base + BitVec.ofNat 64 lane) =
      (right.writeSize .q base value).read (base + BitVec.ofNat 64 lane) :=
  writeN_agree left right base value (by decide : 8 ≤ 8) within

theorem callTrace_public {left right : Cpu}
    (pc : left.rip = right.rip) (input : left.regs.rdi = right.regs.rdi)
    (output : left.regs.rsi = right.regs.rsi) (stack : left.regs.rsp = right.regs.rsp)
    (count : countWord left = countWord right) : callTrace left = callTrace right := by
  have chosen : selectedSites left = selectedSites right := by simp [selectedSites, count]
  unfold callTrace
  rw [chosen]
  apply List.map_congr_left
  intro site _
  simp [expectedAccesses, pc, input, output, stack]


private theorem shiftDirection (kind : ShiftKind) (sz : Size) (a result : Val)
    (n : Nat) (cf ofl af : Bool) (flags : Flags) :
    (Flags.shiftFlags kind sz a result n cf ofl af flags).df = flags.df := rfl

set_option linter.unusedSimpArgs false in
/-- The core performs no direction-changing instructions and preserves MXCSR. -/
theorem execute_control_state (s : Cpu) (live : s.ms = none)
    (branchTarget : canonical (s.rip + 72#64) = true) :
    (execute s).flags.df = s.flags.df ∧ (execute s).mxcsr = s.mxcsr := by
  have branch := selected s live branchTarget
  have different : s.rip + 72#64 ≠ s.rip + 14#64 := by
    intro e
    have sub := congrArg (fun addr => addr - s.rip) e
    exact (by decide : 72#64 ≠ 14#64)
      (by simpa only [BitVec.add_comm s.rip, BitVec.add_sub_cancel] using sub)
  by_cases large : 2 ^ 32 ≤ (countWord s).toNat
  · dsimp only [execute]
    rw [branch, ite_eq_left large]
    dsimp only
    rw [ite_eq_right different]
    simp [refusalStatus, ret, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.readMem, Cpu.halt, Regs.get, Regs.set, Flags.sub, Flags.fromResult]
    split <;> simp
  · dsimp only [execute]
    rw [branch, ite_eq_right large]
    dsimp only
    rw [ite_eq_left rfl]
    simp [divide, stretch, saveCount, pairLEA, copyFactor, shiftFactor,
      addFactor, productLEA, shiftQuotient, addCount, addOverhead, storeSize, successStatus,
      ret, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Cpu.readMem, Cpu.halt, Flags.logic, Flags.add, Flags.sub, Flags.fromResult,
      Flags.shiftCount, shiftDirection, Regs.get, Regs.set, memArg, Ea.addr, Ea.offset]
    split <;> simp

end Snappy.CompressSize.X86_64
