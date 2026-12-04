import SnappyProofs.UncompressBlock.X86_64Live

namespace Snappy.UncompressBlock.X86_64

open X86

/-- Classify memory operands at the actual decoded sites. Metadata comprises
only tags and their encoded length/offset fields. Literal and match payload
loads are classified separately. -/
inductive DataSite where
  | none
  | sourceHeader (displacement : Nat)
  | outputHeader (displacement : Nat)
  | metadata (width : Nat)
  | literalPayload (width : Nat)
  | copyPayload (width : Nat)
  | output (width : Nat)
  | returnWord
  deriving DecidableEq

def dataSite : Nat → DataSite
  | 0 => .sourceHeader 0
  | 3 => .sourceHeader 8
  | 10 => .outputHeader 0
  | 13 => .outputHeader 8
  | 32 | 83 | 225 => .metadata 1
  | 259 => .metadata 2
  | 274 => .metadata 4
  | 142 => .literalPayload 8
  | 167 => .literalPayload 1
  | 325 => .copyPayload 8
  | 354 => .copyPayload 1
  | 145 | 328 => .output 8
  | 170 | 357 => .output 1
  | 378 | 384 => .returnWord
  | _ => .none

def DataSite.accesses (state : Cpu) : DataSite → List Access
  | .none => []
  | .sourceHeader displacement => [⟨.read, state.regs.rdi + BitVec.ofNat 64 displacement, 8⟩]
  | .outputHeader displacement => [⟨.read, state.regs.rsi + BitVec.ofNat 64 displacement, 8⟩]
  | .metadata width | .literalPayload width => [⟨.read, state.regs.rdx, width⟩]
  | .copyPayload width => [⟨.read, state.regs.rcx, width⟩]
  | .output width => [⟨.write, state.regs.r11, width⟩]
  | .returnWord => [⟨.read, state.regs.rsp, 8⟩]

private def instructionData (offset : Nat) (instruction : Instr) : Option DataSite :=
  match instruction.op with
  | .mov size (.mem address) _ =>
    if address = ({base := some .r11} : Ea) then some (.output size.bytes) else none
  | .mov size _ (.mem address) =>
    if address = ({base := some .rdi} : Ea) then if size = .q then some (.sourceHeader 0) else none
    else if address = ({base := some .rdi, disp := 8} : Ea) then if size = .q then some (.sourceHeader 8) else none
    else if address = ({base := some .rsi} : Ea) then if size = .q then some (.outputHeader 0) else none
    else if address = ({base := some .rsi, disp := 8} : Ea) then if size = .q then some (.outputHeader 8) else none
    else if address = ({base := some .rdx} : Ea) then
      if offset = 142 then some (.literalPayload size.bytes) else some (.metadata size.bytes)
    else if address = ({base := some .rcx} : Ea) then some (.copyPayload size.bytes)
    else none
  | .movx _ _ size _ (.mem address) =>
    if address = ({base := some .rdx} : Ea) then
      if offset = 167 then some (.literalPayload size.bytes) else some (.metadata size.bytes)
    else if address = ({base := some .rcx} : Ea) then some (.copyPayload size.bytes)
    else none
  | .ret => some .returnWord
  | _ => some .none

private theorem dataSites : sites.all (fun site =>
    instructionData site.offset site.instruction == some (dataSite site.offset)) = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem matching_accesses (site : Site) (state : Cpu)
    (allowed : admitted site.instruction = true)
    (matched : instructionData site.offset site.instruction = some (dataSite site.offset)) :
    site.accesses state = ⟨.fetch, state.rip, site.bytes.length⟩ :: (dataSite site.offset).accesses state := by
  obtain ⟨offset, bytes, instruction⟩ := site
  obtain ⟨op, length⟩ := instruction
  cases op <;> try exact False.elim (Bool.noConfusion allowed)
  all_goals
    try (change some DataSite.none = some (dataSite offset) at matched
         have eq := Option.some.inj matched
         simp [Site.accesses, ← eq, DataSite.accesses])
  case mov size target operand =>
    cases target <;> cases operand <;>
      simp only [instructionData] at matched
    all_goals repeat' split at matched
    all_goals
      first
      | contradiction
      | have eq := Option.some.inj matched
        subst_vars
        simp [Site.accesses, ← eq, DataSite.accesses, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  case movx kind dstSize srcSize dest operand =>
    cases operand <;> simp only [instructionData] at matched
    all_goals repeat' split at matched
    all_goals
      first
      | contradiction
      | have eq := Option.some.inj matched
        subst_vars
        simp [Site.accesses, ← eq, DataSite.accesses, Ea.addr, Ea.offset, Regs.get, Scale.toVal]
  case ret =>
    change some DataSite.returnWord = some (dataSite offset) at matched
    simp [Site.accesses, ← Option.some.inj matched, DataSite.accesses]

theorem site_accesses (site : Site) (state : Cpu) (member : site ∈ sites) :
    site.accesses state = ⟨.fetch, state.rip, site.bytes.length⟩ :: (dataSite site.offset).accesses state :=
  matching_accesses site state (List.all_eq_true.mp image_admitted site member)
    (beq_iff_eq.mp (List.all_eq_true.mp dataSites site member))


theorem Retired.accessClass {base : Val} {before after : Cpu} {accesses : List Access}
    (retired : Retired base accesses before after) :
    ∃ site ∈ sites, before.rip = base + BitVec.ofNat 64 site.offset ∧
      accesses = ⟨.fetch, before.rip, site.bytes.length⟩ :: (dataSite site.offset).accesses before := by
  obtain ⟨site, member, pc, trace, _⟩ := retired.selected
  exact ⟨site, member, pc, trace.trans (matching_accesses site before
    (List.all_eq_true.mp image_admitted site member) (beq_iff_eq.mp (List.all_eq_true.mp dataSites site member)))⟩

end Snappy.UncompressBlock.X86_64
