import SnappyProofs.UncompressBlock.X86_64Footprint

namespace Snappy.UncompressBlock.X86_64

open X86

def eraseMemory (state : Cpu) : Cpu := { state with mem := Mem.empty }

def SameReadBytes (site : Site) (state : Cpu) (memory : Mem) : Prop :=
  ∀ access ∈ site.accesses state, access.kind = .read → ∀ lane < access.width,
    state.mem.read (access.address + BitVec.ofNat 64 lane) =
      memory.read (access.address + BitVec.ofNat 64 lane)

private def writeLog (address value : Val) : Nat → List (Val × BitVec 8)
  | 0 => []
  | count + 1 => writeLog (address + 1) (value >>> 8) count ++ [(address, value.setWidth 8)]

private theorem writeLog_eq (memory : Mem) (address value : Val) (count : Nat) :
    (memory.writeN address value count).bytes = writeLog address value count ++ memory.bytes := by
  induction count generalizing memory address value with
  | zero => rfl
  | succ count ih =>
    rw [Mem.writeN, writeLog, ih, List.append_assoc]
    rfl

private theorem same_read_value (site : Site) (state : Cpu) (memory : Mem)
    (reads : SameReadBytes site state memory) (width : Size) (address : Val)
    (access : ⟨.read, address, width.bytes⟩ ∈ site.accesses state) :
    state.mem.readSize width address = memory.readSize width address := by
  apply Mem.readN_congr
  exact fun lane inside => reads _ access rfl lane inside

private def readSelection (instruction : Instr) (state : Cpu) : Option (Size × Val) :=
  let next := state.rip + BitVec.ofNat 64 instruction.len
  match instruction.op with
  | .mov width (.reg _ _) (.mem address)
  | .movx _ _ width _ (.mem address) => some (width, address.addr state next)
  | .ret => some (.q, state.regs.rsp)
  | _ => none

private theorem read_selection_present (site : Site) (state : Cpu) (width : Size) (address : Val)
    (selected : readSelection site.instruction state = some (width, address)) :
    ⟨.read, address, width.bytes⟩ ∈ site.accesses state := by
  unfold readSelection at selected
  split at selected <;> simp_all [Site.accesses, Size.bytes]
  obtain ⟨rfl, _⟩ := selected
  rfl

set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
/-- When actual read bytes agree, the pinned model performs the same scalar
transition after erasing memory and writes the same byte values to both memories. -/
theorem step_equiv_memory (instruction : Instr) (current : Cpu) (memory : Mem)
    (allowed : admitted instruction = true) (running : current.ms = none)
    (selected : ∀ width address, readSelection instruction current = some (width, address) →
      current.mem.readSize width address = memory.readSize width address) :
    let left := step instruction current
    let right := step instruction {current with mem := memory}
    eraseMemory left = eraseMemory right ∧
      ∃ written : List (Val × BitVec 8), left.mem.bytes = written ++ current.mem.bytes ∧
        right.mem.bytes = written ++ memory.bytes := by
  obtain ⟨op, len⟩ := instruction
  cases op <;> try exact False.elim (Bool.noConfusion allowed)
  case' mov width dst src =>
    cases dst
    case' reg register high =>
      cases src
      case' mem address =>
        let ea := address.addr current (current.rip + BitVec.ofNat 64 len)
        have same := selected width ea rfl
        have sameAddr : address.addr { current with mem := memory } (current.rip + BitVec.ofNat 64 len) = ea := rfl
        simp only [running] at sameAddr
        by_cases locked : (Op.mov width (.reg register high) (.mem address)).lockIllegal = true
        · simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false,
            locked, ite_true, Cpu.halt, eraseMemory]
          exact ⟨True.intro, [], rfl, rfl⟩
        · simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false, locked,
            wellFormed2, Operand.isMem, Bool.false_and, Bool.not_true, Bool.not_false, Cpu.readOperand,
            Cpu.readMem, sameAddr, ea, ← same, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, eraseMemory, running]
          constructor
          · first | rfl | exact True.intro
          · exact ⟨[], rfl, rfl⟩
    case' mem address =>
      cases src <;> try exact False.elim (Bool.noConfusion allowed)
    case' imm =>
      try exact False.elim (Bool.noConfusion allowed)
  case' bin kind width dst src =>
    cases dst <;> try exact False.elim (Bool.noConfusion allowed)
    case' reg r high =>
      cases src <;> try exact False.elim (Bool.noConfusion allowed)
      case' mem =>
        cases high <;> cases r <;> exact False.elim (Bool.noConfusion allowed)
      all_goals cases kind
  case' un kind width dst =>
    cases dst <;> try exact False.elim (Bool.noConfusion allowed)
    case' reg r high =>
      cases kind
  case' shift kind width dst amount =>
    cases dst <;> try exact False.elim (Bool.noConfusion allowed)
  case' jmp target =>
    cases target <;> try exact False.elim (Bool.noConfusion allowed)
  case' movx kind dstWidth srcWidth dst src =>
    cases src
    case' mem address =>
      let ea := address.addr current (current.rip + BitVec.ofNat 64 len)
      have same := selected srcWidth ea rfl
      have sameAddr : address.addr { current with mem := memory } (current.rip + BitVec.ofNat 64 len) = ea := rfl
      simp only [running] at sameAddr
      by_cases locked : (Op.movx kind dstWidth srcWidth dst (.mem address)).lockIllegal = true
      · simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false,
          locked, ite_true, Cpu.halt, eraseMemory]
        exact ⟨True.intro, [], rfl, rfl⟩
      · simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false, locked,
          Cpu.readOperand, Cpu.readMem, sameAddr, ea, ← same, Cpu.setRip, Cpu.setReg, eraseMemory]
        constructor
        · first | rfl | exact True.intro
        · exact ⟨[], rfl, rfl⟩
  case' ret =>
    have same := selected .q current.regs.rsp rfl
    change current.mem.readSize .q current.regs.rsp = memory.readSize .q current.regs.rsp at same
    simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false,
      Cpu.getReg, Cpu.setReg, Cpu.readMem, Regs.get, ← same, eraseMemory]
  all_goals
    try simp only [step, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, ite_false]
    repeat' first
    | solve | exact ⟨rfl, [], rfl, rfl⟩ | exact ⟨True.intro, [], rfl, rfl⟩
    | simp only [eraseMemory, running, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.readOperand,
        Cpu.writeOperand, Cpu.writeMem, Cpu.setRipChecked, Cpu.undefBit, Cpu.getReg, Cpu.readMem,
        Mem.writeSize]
    | rw [writeLog_eq, writeLog_eq]
    | split
    | solve | exact ⟨rfl, _, rfl, rfl⟩ | exact ⟨True.intro, _, rfl, rfl⟩
  all_goals try contradiction

theorem erase_mem_eq {left right : Cpu} (same : eraseMemory left = eraseMemory right) :
    right = { left with mem := right.mem } := by
  have eq := congrArg (fun state : Cpu => { state with mem := right.mem }) same
  exact eq.symm

theorem access_mem_eq (site : Site) (state : Cpu) (memory : Mem) :
    site.accesses { state with mem := memory } = site.accesses state := by
  obtain ⟨offset, bytes, ⟨op, len⟩⟩ := site
  cases op <;> try rfl


def SameReadWords (site : Site) (state : Cpu) (memory : Mem) : Prop :=
  ∀ access ∈ site.accesses state, access.kind = .read →
    state.mem.readN access.address access.width = memory.readN access.address access.width

theorem step_same_words (site : Site) (state : Cpu) (memory : Mem) (known : site ∈ sites)
    (running : state.ms = none) (same : SameReadWords site state memory) :
    eraseMemory (step site.instruction state) =
      eraseMemory (step site.instruction {state with mem := memory}) := by
  apply (step_equiv_memory site.instruction state memory (List.all_eq_true.mp image_admitted site known) running ?_).1
  intro width address selection
  exact same ⟨.read, address, width.bytes⟩ (read_selection_present _ _ _ _ selection) rfl

theorem step_same_reads_admitted (site : Site) (state : Cpu) (memory : Mem) (allowed : admitted site.instruction = true)
    (running : state.ms = none) (same : SameReadBytes site state memory) :
    let left := step site.instruction state
    let right := step site.instruction {state with mem := memory}
    eraseMemory left = eraseMemory right ∧
      ∃ written : List (Val × BitVec 8), left.mem.bytes = written ++ state.mem.bytes ∧
        right.mem.bytes = written ++ memory.bytes := by
  apply step_equiv_memory site.instruction state memory allowed running
  intro width address selection
  exact same_read_value _ _ _ same _ _ (read_selection_present _ _ _ _ selection)

theorem step_same_reads (site : Site) (state : Cpu) (memory : Mem) (known : site ∈ sites)
    (running : state.ms = none) (same : SameReadBytes site state memory) :
    let left := step site.instruction state
    let right := step site.instruction {state with mem := memory}
    eraseMemory left = eraseMemory right ∧
      ∃ written : List (Val × BitVec 8), left.mem.bytes = written ++ state.mem.bytes ∧
        right.mem.bytes = written ++ memory.bytes :=
  step_same_reads_admitted site state memory (List.all_eq_true.mp image_admitted site known) running same


end Snappy.UncompressBlock.X86_64
