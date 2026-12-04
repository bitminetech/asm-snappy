import SnappyProofs.UncompressBlock.X86_64Control
import SnappyProofs.UncompressBlock.X86_64Footprint
import SnappyProofs.UncompressBlock.X86_64PublicPolicy

namespace Snappy.UncompressBlock.X86_64

open X86

theorem public_site_lookup (site : Site) (member : site ∈ sites) :
    siteAt site.offset = some site := by
  have checked : sites.all (fun site => decide (siteAt site.offset = some site)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked site member)

theorem public_offset_fits {site : Site} (member : site ∈ sites) : site.offset < 385 := by
  have checked : sites.all (fun site => decide (site.offset < 385)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked site member)

theorem outside_entry_read {initial : CallState} {current : Cpu}
    (entry : CallEntry initial) (outside : CellsUnchangedOutsideOutput initial.cpu current)
    {site : DataSite} {address : Val} (owns : EntryRead initial.cpu site address) :
    current.mem.read address = initial.cpu.mem.read address :=
  outside.read_eq _ (fun writable => entry.outputSeparate _ writable (.inr owns.public))

theorem after_retired_preserves {initial : Cpu} {base : Val} {before after : Cpu} {event : List Access}
    (outside : CellsUnchangedOutsideOutput initial before) (retired : Retired base event before after)
    (owned : ∀ address ∈ writeAddresses event, OutputByte initial address) :
    CellsUnchangedOutsideOutput initial after := by
  obtain ⟨prior, previous, beforeOwned⟩ := outside
  obtain ⟨updates, writes, lanes⟩ := retired.write_history
  refine ⟨updates ++ prior, by rw [writes, previous, List.append_assoc], ?_⟩
  intro pair occurs
  rcases List.mem_append.mp occurs with new | old
  · exact owned pair.1 ((lanes pair.1).mpr (List.mem_map.mpr ⟨pair, new, rfl⟩))
  · exact beforeOwned pair old

theorem event_role (site : Site) (known : site ∈ sites) {initial current : Cpu}
    (pc : current.rip = initial.rip + BitVec.ofNat 64 site.offset) :
    eventSite initial (site.accesses current) = dataSite site.offset := by
  rw [site_accesses _ _ known]
  exact event_site_at (public_offset_fits known) pc

theorem payload_role (site : Site) (known : site ∈ sites)
    (notPayload : payloadAt site.offset = false) : ¬ PayloadSite (dataSite site.offset) := by
  have points : sites.all (fun site =>
      (match dataSite site.offset with | .copyPayload _ | .literalPayload _ => true | _ => false) ==
        payloadAt site.offset) = true := by decide +kernel
  have equal := beq_iff_eq.mp (List.all_eq_true.mp points site known)
  intro payload
  rcases payload with ⟨width, role⟩ | ⟨width, role⟩ <;> simp [role, notPayload] at equal

theorem packet (initial current : Cpu) (site : Site) (known : site ∈ sites)
    (pc : current.rip = initial.rip + BitVec.ofNat 64 site.offset) :
    metadataEvent initial (site.accesses current) =
      match dataSite site.offset with
      | .metadata width => [(initial.mem.readN current.regs.rdx width).toNat]
      | _ => [] := by
  rw [site_accesses _ _ known]
  have relative := exact_trace_offset (public_offset_fits known) pc
  cases role : dataSite site.offset <;> simp [DataSite.accesses, metadataEvent, relative, role]

theorem read_values {left right : CallState} {a b : Cpu} {site : Site} {event : List Access}
    (entryA : CallEntry left) (entryB : CallEntry right)
    (agreement : PublicEquivalent left right)
    (leftOutside : CellsUnchangedOutsideOutput left.cpu a) (rightOutside : CellsUnchangedOutsideOutput right.cpu b)
    (known : site ∈ sites) (aPC : a.rip = left.cpu.rip + BitVec.ofNat 64 site.offset)
    (bPC : b.rip = right.cpu.rip + BitVec.ofNat 64 site.offset)
    (aEvent : event = site.accesses a) (bEvent : event = site.accesses b)
    {priorA priorB : List Val}
    (aScope : ∀ access ∈ event, ReadAllowed left.cpu priorA event access)
    (bScope : ∀ access ∈ event, ReadAllowed right.cpu priorB event access)
    (words : metadataEvent left.cpu event = metadataEvent right.cpu event)
    (notPayload : payloadAt site.offset = false) :
    SameReadWords site a b.mem := by
  have aRole := event_role site known aPC
  have bRole := event_role site known bPC
  rw [← aEvent] at aRole
  rw [← bEvent] at bRole
  have forbidden := payload_role site known notPayload
  intro access listed reads
  have inEvent : access ∈ event := aEvent.symm ▸ listed
  have permittedA := aScope access inEvent reads
  have permittedB := bScope access inEvent reads
  rw [aRole] at permittedA
  rw [bRole] at permittedB
  have ownershipA (lane : Nat) (inside : lane < access.width) :=
    (permittedA lane inside).resolve_right (fun h => forbidden h.1)
  have ownershipB (lane : Nat) (inside : lane < access.width) :=
    (permittedB lane inside).resolve_right (fun h => forbidden h.1)
  have originalA : a.mem.readN access.address access.width = left.cpu.mem.readN access.address access.width := by
    apply Mem.readN_congr
    intro lane inside
    exact outside_entry_read entryA leftOutside (ownershipA lane inside)
  have originalB : b.mem.readN access.address access.width = right.cpu.mem.readN access.address access.width := by
    apply Mem.readN_congr
    intro lane inside
    exact outside_entry_read entryB rightOutside (ownershipB lane inside)
  rw [originalA, originalB]
  have onlyAccess := site_accesses site a known
  rw [onlyAccess] at listed
  cases role : dataSite site.offset with
  | metadata width =>
    have aSample := packet left.cpu a site known aPC
    have bSample := packet right.cpu b site known bPC
    rw [role, ← aEvent] at aSample
    rw [role, ← bEvent] at bSample
    rw [aSample, bSample] at words
    have sameValue := BitVec.eq_of_toNat_eq (List.cons.inj words).1
    rw [role] at listed
    simp only [DataSite.accesses, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · cases reads
    · have address : a.regs.rdx = b.regs.rdx := by
        have events := aEvent.symm.trans bEvent
        rw [onlyAccess, site_accesses _ _ known, role] at events
        exact congrArg Access.address (List.cons.inj (List.cons.inj events).2).1
      rw [← address] at sameValue
      exact sameValue
  | sourceHeader displacement | outputHeader displacement | returnWord =>
    apply Mem.readN_congr
    intro lane inside
    apply agreement.header
    have location := ownershipA lane inside
    rw [role] at location
    first
    | exact Or.inl location
    | exact Or.inr (Or.inl location)
    | exact Or.inr (Or.inr location)
  | none =>
    rw [role] at listed
    simp [DataSite.accesses] at listed
    subst access
    cases reads
  | output width =>
    rw [role] at listed
    simp [DataSite.accesses] at listed
    rcases listed with rfl | rfl <;> cases reads
  | literalPayload width => exact (forbidden (Or.inl ⟨width, role⟩)).elim
  | copyPayload width => exact (forbidden (Or.inr ⟨width, role⟩)).elim


theorem PublicEquivalent.link {left right : CallState} (equiv : PublicEquivalent left right) :
    callerLink left.cpu = callerLink right.cpu := by
  unfold callerLink
  have stack : left.cpu.regs.rsp = right.cpu.regs.rsp := by
    have read := congrArg (fun cpu : Cpu => cpu.regs.rsp) equiv.environment
    exact read
  rw [← stack]
  apply Mem.readN_congr
  intro lane inside
  exact equiv.header _ (.inr (.inr ⟨lane, inside, rfl⟩))

theorem cannot_resume_at_link {initial : CallState} (entry : CallEntry initial)
    {current next : Cpu} {event : List Access} (returned : current.rip = callerLink initial.cpu)
    (retired : Retired initial.cpu.rip event current next) : False := by
  obtain ⟨site, known, position, _, _⟩ := retired.selected
  exact entry.stackReturnOutside ⟨site.offset, public_offset_fits known, returned.symm.trans position⟩


end Snappy.UncompressBlock.X86_64
