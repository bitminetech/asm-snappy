import SnappyProofs.FrameUncompress.X86_64Rows

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access containsOffset)

def allocate (s : Cpu) : Cpu :=
  move (s.setFlags (Flags.sub .q s.regs.rsp 56#64 s.flags)) 4 .q .rsp (s.regs.rsp - 56#64)

def framedOffset (s : Cpu) : Cpu := move s 4 .q .rax (s.mem.readSize .q (s.regs.rdi + 8#64))
def framedPointer (s : Cpu) : Cpu := move s 4 .q .rbx (s.regs.rdi + s.regs.rax)
def framedCount (s : Cpu) : Cpu := move s 4 .q .r12 (s.mem.readSize .q (s.regs.rdi + 16#64))
def wantedCount (s : Cpu) : Cpu := move s 3 .q .r13 (s.mem.readSize .q s.regs.rsi)
def outputPointer (s : Cpu) : Cpu := move s 3 .q .r14 s.regs.rdx
def saveConsumed (s : Cpu) : Cpu := store s 5 .q (s.regs.rsp + 40#64) s.regs.rcx
def loadCapacity (s : Cpu) : Cpu := move s 3 .q .rax (s.mem.readSize .q s.regs.r14)

def argumentsFrom (bank : Cpu) : Cpu :=
  loadCapacity (saveConsumed (outputPointer (wantedCount (framedCount (framedPointer (framedOffset (allocate bank)))))))

def beforeCapacity (s : Cpu) : Cpu := argumentsFrom (savedBank s)

def argumentTrace (start : Invocation) : List (List Access) :=
  let a := start.place.code
  let p := start.place
  [[⟨.fetch, a + 10#64, 4⟩],
   [⟨.fetch, a + 14#64, 4⟩, ⟨.read, p.input + 8#64, 8⟩],
   [⟨.fetch, a + 18#64, 4⟩],
   [⟨.fetch, a + 22#64, 4⟩, ⟨.read, p.input + 16#64, 8⟩],
   [⟨.fetch, a + 26#64, 3⟩, ⟨.read, p.wanted, 8⟩],
   [⟨.fetch, a + 29#64, 3⟩],
   [⟨.fetch, a + 32#64, 5⟩, ⟨.write, p.frameStart + 48#64, 8⟩],
   [⟨.fetch, a + 37#64, 3⟩, ⟨.read, p.output, 8⟩]]

theorem stackAllocated {start : Invocation} (entry : Entry start) :
    (allocate (savedBank start.cpu)).regs.rsp = start.place.frameStart + 8#64 := by
  have sp := (saveRegisters entry).2.2.2
  change (savedBank start.cpu).regs.rsp - 56#64 = _
  rw [sp, entry.stackArg]
  change start.place.frameStart + 112#64 - 48#64 - 56#64 = _
  bv_omega

theorem saveConsumedFrame {start : Invocation} (entry : Entry start) {current : Cpu}
    (memory : StackFrame start current.mem) (stack : current.regs.rsp = start.place.frameStart + 8#64) :
    StackFrame start (saveConsumed current).mem := by
  have scratch : start.place.scratch ∈ start.place.mutable := by simp [Placement.mutable]
  have inside := containsOffset (entry.mutableValid scratch) (offset := 48) (width := 8)
    (by change 48 + 8 ≤ 112; decide) (by decide)
  have atSlot : start.place.scratch.contains (current.regs.rsp + 40#64) 8 := by
    rw [stack, BitVec.add_assoc]
    exact inside
  exact memory.store (size := .q) entry atSlot current.regs.rcx

set_option maxRecDepth 25000 in
set_option maxHeartbeats 15000000 in
theorem checkedArguments :
    CheckedRow 10 ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ ∧
    CheckedRow 14 ⟨.mov .q (.reg .rax) (.mem (direct .rdi 8)), 4⟩ ∧
    CheckedRow 18 ⟨.lea .q .rbx (indexed .rdi .rax), 4⟩ ∧
    CheckedRow 22 ⟨.mov .q (.reg .r12) (.mem (direct .rdi 16)), 4⟩ ∧
    CheckedRow 26 ⟨.mov .q (.reg .r13) (.mem (direct .rsi)), 3⟩ ∧
    CheckedRow 29 ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩ ∧
    CheckedRow 32 ⟨.mov .q (.mem (direct .rsp 40)) (.reg .rcx), 5⟩ ∧
    CheckedRow 37 ⟨.mov .q (.reg .rax) (.mem (direct .r14)), 3⟩ := by
  decide +kernel

theorem afterOffset {base : Val} {before next : Cpu} {offset length : Nat}
    (pc : before.rip = base + BitVec.ofNat 64 offset) (advance : next.rip = before.rip + BitVec.ofNat 64 length) :
    next.rip = base + BitVec.ofNat 64 (offset + length) := by
  rw [advance, pc, BitVec.add_assoc, BitVec.ofNat_add]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
private theorem replayArguments {start : Invocation} (entry : Entry start) (bank : Cpu)
    (memory : StackFrame start bank.mem) (bankPC : bank.rip = start.place.code + 10#64) (live : bank.ms = none)
    (sp : bank.regs.rsp = start.place.frameStart + 64#64) (input : bank.regs.rdi = start.place.input)
    (wanted : bank.regs.rsi = start.place.wanted) (output : bank.regs.rdx = start.place.output) :
    Path start.place.code (argumentTrace start) bank (argumentsFrom bank) ∧
      StackFrame start (argumentsFrom bank).mem ∧ (argumentsFrom bank).rip = start.place.code + 40#64 := by
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7⟩ := checkedArguments
  let s0 := allocate bank
  let s1 := framedOffset s0
  let s2 := framedPointer s1
  let s3 := framedCount s2
  let s4 := wantedCount s3
  let s5 := outputPointer s4
  let s6 := saveConsumed s5
  let s7 := loadCapacity s6
  have pc0 : s0.rip = start.place.code + 14#64 := afterOffset (offset := 10) (length := 4) bankPC rfl
  have pc1 : s1.rip = start.place.code + 18#64 := afterOffset (offset := 14) (length := 4) pc0 rfl
  have pc2 : s2.rip = start.place.code + 22#64 := afterOffset (offset := 18) (length := 4) pc1 rfl
  have pc3 : s3.rip = start.place.code + 26#64 := afterOffset (offset := 22) (length := 4) pc2 rfl
  have pc4 : s4.rip = start.place.code + 29#64 := afterOffset (offset := 26) (length := 3) pc3 rfl
  have pc5 : s5.rip = start.place.code + 32#64 := afterOffset (offset := 29) (length := 3) pc4 rfl
  have pc6 : s6.rip = start.place.code + 37#64 := afterOffset (offset := 32) (length := 5) pc5 rfl
  have pc7 : s7.rip = start.place.code + 40#64 := afterOffset (offset := 37) (length := 3) pc6 rfl
  have stack : s5.regs.rsp = start.place.frameStart + 8#64 := by
    change bank.regs.rsp - 56#64 = _
    rw [sp]
    bv_omega
  have changed : StackFrame start s6.mem := saveConsumedFrame entry memory stack
  have p0 := singleRow (before := bank) (after := s0) entry c0 memory.cells bankPC live live
    (subtractConstant bank live .rsp 56 4)
  have p1 := singleRow (before := s0) (after := s1) entry c1 memory.cells pc0 live live
    (loadDirect s0 live .q .rax .rdi 8 4)
  have effect2 : step ⟨.lea .q .rbx (indexed .rdi .rax), 4⟩ s1 = s2 := by
    have h := addressIndexed s1 live .rbx .rdi .rax 0 4
    change step ⟨.lea .q .rbx (indexed .rdi .rax), 4⟩ s1 =
      move s1 4 .q .rbx (s1.regs.rdi + s1.regs.rax + 0#64) at h
    rw [BitVec.add_zero] at h
    exact h
  have effect4 : step ⟨.mov .q (.reg .r13) (.mem (direct .rsi)), 3⟩ s3 = s4 := by
    have h := loadDirect s3 live .q .r13 .rsi 0 3
    change step ⟨.mov .q (.reg .r13) (.mem (direct .rsi)), 3⟩ s3 =
      move s3 3 .q .r13 (s3.mem.readSize .q (s3.regs.rsi + 0#64)) at h
    rw [BitVec.add_zero] at h
    exact h
  have effect7 : step ⟨.mov .q (.reg .rax) (.mem (direct .r14)), 3⟩ s6 = s7 := by
    have h := loadDirect s6 live .q .rax .r14 0 3
    change step ⟨.mov .q (.reg .rax) (.mem (direct .r14)), 3⟩ s6 =
      move s6 3 .q .rax (s6.mem.readSize .q (s6.regs.r14 + 0#64)) at h
    rw [BitVec.add_zero] at h
    exact h
  have p2 := singleRow (before := s1) (after := s2) entry c2 memory.cells pc1 live live
    effect2
  have p3 := singleRow (before := s2) (after := s3) entry c3 memory.cells pc2 live live
    (loadDirect s2 live .q .r12 .rdi 16 4)
  have p4 := singleRow (before := s3) (after := s4) entry c4 memory.cells pc3 live live
    effect4
  have p5 := singleRow (before := s4) (after := s5) entry c5 memory.cells pc4 live live
    (moveWord s4 live .r14 .rdx 3)
  have p6 := singleRow (before := s5) (after := s6) entry c6 memory.cells pc5 live live
    (storeWord s5 live .rsp .rcx 40 5)
  have p7 := singleRow (before := s6) (after := s7) entry c7 changed.cells pc6 live live
    effect7
  have all := p0.append (p1.append (p2.append (p3.append (p4.append (p5.append (p6.append p7))))))
  refine ⟨?_, changed, pc7⟩
  have q0 : instructionAccesses ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ 4 bank =
      [⟨.fetch, start.place.code + 10#64, 4⟩] := by
    change ([⟨.fetch, bank.rip, 4⟩] : List Access) = _
    rw [bankPC]
  have q1 : instructionAccesses ⟨.mov .q (.reg .rax) (.mem (direct .rdi 8)), 4⟩ 4 s0 =
      [⟨.fetch, start.place.code + 14#64, 4⟩, ⟨.read, start.place.input + 8#64, 8⟩] := by
    simp only [instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, s0.rip, 4⟩, ⟨.read, bank.regs.rdi + 8#64, 8⟩] : List Access) = _
    rw [pc0, input]
  have q2 : instructionAccesses ⟨.lea .q .rbx (indexed .rdi .rax), 4⟩ 4 s1 =
      [⟨.fetch, start.place.code + 18#64, 4⟩] := by
    change ([⟨.fetch, s1.rip, 4⟩] : List Access) = _
    rw [pc1]
  have q3 : instructionAccesses ⟨.mov .q (.reg .r12) (.mem (direct .rdi 16)), 4⟩ 4 s2 =
      [⟨.fetch, start.place.code + 22#64, 4⟩, ⟨.read, start.place.input + 16#64, 8⟩] := by
    simp only [instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, s2.rip, 4⟩, ⟨.read, bank.regs.rdi + 16#64, 8⟩] : List Access) = _
    rw [pc2, input]
  have q4 : instructionAccesses ⟨.mov .q (.reg .r13) (.mem (direct .rsi)), 3⟩ 3 s3 =
      [⟨.fetch, start.place.code + 26#64, 3⟩, ⟨.read, start.place.wanted, 8⟩] := by
    simp only [instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, s3.rip, 3⟩, ⟨.read, bank.regs.rsi + 0#64, 8⟩] : List Access) = _
    rw [pc3, wanted, BitVec.add_zero]
  have q5 : instructionAccesses ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩ 3 s4 =
      [⟨.fetch, start.place.code + 29#64, 3⟩] := by
    change ([⟨.fetch, s4.rip, 3⟩] : List Access) = _
    rw [pc4]
  have q6 : instructionAccesses ⟨.mov .q (.mem (direct .rsp 40)) (.reg .rcx), 5⟩ 5 s5 =
      [⟨.fetch, start.place.code + 32#64, 5⟩, ⟨.write, start.place.frameStart + 48#64, 8⟩] := by
    simp only [instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, s5.rip, 5⟩, ⟨.write, s5.regs.rsp + 40#64, 8⟩] : List Access) = _
    rw [pc5, stack, BitVec.add_assoc] <;> rfl
  have q7 : instructionAccesses ⟨.mov .q (.reg .rax) (.mem (direct .r14)), 3⟩ 3 s6 =
      [⟨.fetch, start.place.code + 37#64, 3⟩, ⟨.read, start.place.output, 8⟩] := by
    simp only [instructionAccesses, Snappy.ReadLength.X86_64.instrAccesses, List.append_nil, directAddress, Regs.get]
    change ([⟨.fetch, s6.rip, 3⟩, ⟨.read, bank.regs.rdx + 0#64, 8⟩] : List Access) = _
    rw [pc6, output, BitVec.add_zero]
  change Path start.place.code (argumentTrace start) bank s7
  rw [q0, q1, q2, q3, q4, q5, q6, q7] at all
  exact all

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
theorem argumentReplay {start : Invocation} (entry : Entry start) :
    Path start.place.code (saveTrace start.place.code start.cpu.regs.rsp ++ argumentTrace start)
      start.cpu (beforeCapacity start.cpu) ∧ StackFrame start (beforeCapacity start.cpu).mem ∧
      (beforeCapacity start.cpu).rip = start.place.code + 40#64 := by
  obtain ⟨saved, memory, pc, stack⟩ := saveRegisters entry
  have sp : (savedBank start.cpu).regs.rsp = start.place.frameStart + 64#64 := by
    rw [stack, entry.stackArg]
    change start.place.frameStart + 112#64 - 48#64 = _
    bv_omega
  have live : (savedBank start.cpu).ms = none := entry.running
  have input : (savedBank start.cpu).regs.rdi = start.place.input := entry.inputArg
  have wanted : (savedBank start.cpu).regs.rsi = start.place.wanted := entry.wantedArg
  have output : (savedBank start.cpu).regs.rdx = start.place.output := entry.outputArg
  obtain ⟨rest, frame, lastPC⟩ := replayArguments entry (savedBank start.cpu) memory pc live sp input wanted output
  exact ⟨saved.append rest, frame, lastPC⟩

end Snappy.FrameUncompress.X86_64
