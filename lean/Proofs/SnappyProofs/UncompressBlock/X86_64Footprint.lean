import SnappyProofs.UncompressBlock.X86_64WriteHistory

namespace Snappy.UncompressBlock.X86_64

open X86

def ProtectedMemory (initial : Cpu) (address : Val) : Prop :=
  CodeByte initial address ∨ PublicRead initial address ∨ OutputByte initial address

theorem ScopedReads.owned {initial : Cpu} {trace : List (List Access)} {prior : List Val}
    (scope : ScopedReads initial prior trace)
    (previous : ∀ address ∈ prior, OutputByte initial address)
    (writes : ∀ address ∈ allWrites trace, OutputByte initial address) :
    ∀ event ∈ trace, ∀ access ∈ event, access.kind = .read →
      ∀ lane < access.width, PublicRead initial (access.address + BitVec.ofNat 64 lane) ∨
        OutputByte initial (access.address + BitVec.ofNat 64 lane) := by
  induction scope with
  | done =>
    simp
  | @next prior event rest allowed _ ih =>
    intro group occurs access inEvent isRead lane inside
    simp only [List.mem_cons] at occurs
    rcases occurs with rfl | later
    · exact (allowed access inEvent isRead lane inside).imp EntryRead.public (fun entry => previous _ entry.2)
    · apply ih _ _ group later access inEvent isRead lane inside
      · intro address inPrefix
        rcases List.mem_append.mp inPrefix with old | new
        · exact previous address old
        · apply writes
          exact List.mem_append_left _ new
      · intro address included
        apply writes
        exact List.mem_append_right _ included

private theorem access_writes_mem {access : Access} {event : List Access} {trace : List (List Access)}
    (inEvent : access ∈ event) (inTrace : event ∈ trace) (write : access.kind = .write)
    (lane : Nat) (inside : lane < access.width) :
    access.address + BitVec.ofNat 64 lane ∈ allWrites trace := by
  apply List.mem_flatMap.mpr
  refine ⟨event, inTrace, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨access, inEvent, ?_⟩
  simp only [Access.writeAddresses, write, ite_true, List.mem_map]
  exact ⟨lane, List.mem_range.mpr inside, rfl⟩

theorem completed_accesses {initial : CallState} {final : Cpu} {trace : List (List Access)}
    (entry : CallEntry initial) (execution : Completed initial final trace) :
    ∀ event ∈ trace, ∀ access ∈ event, ∀ lane < access.width,
      match access.kind with
      | .fetch => CodeByte initial.cpu (access.address + BitVec.ofNat 64 lane)
      | .read => PublicRead initial.cpu (access.address + BitVec.ofNat 64 lane) ∨
          OutputByte initial.cpu (access.address + BitVec.ofNat 64 lane)
      | .write => OutputByte initial.cpu (access.address + BitVec.ofNat 64 lane) := by
  have result := completed_correct entry execution
  have writes := completed_writes_owned entry execution
  have reads := result.reads.owned (by simp) writes
  intro event inTrace access inEvent lane inside
  cases kind : access.kind
  · obtain ⟨offset, code, fits⟩ := execution.1.fetchWithin event inTrace access inEvent kind
    exact ⟨offset + lane, by omega, by rw [code, BitVec.ofNat_add, BitVec.add_assoc]⟩
  · exact reads event inTrace access inEvent kind lane inside
  · exact writes _ (access_writes_mem inEvent inTrace kind lane inside)

theorem completed_granted {initial : CallState} {final : Cpu} {trace : List (List Access)}
    (entry : CallEntry initial) (execution : Completed initial final trace) :
    ∀ event ∈ trace, ∀ access ∈ event, ∀ lane < access.width,
      match access.kind with
      | .fetch => initial.grants.executable (access.address + BitVec.ofNat 64 lane)
      | .read => initial.grants.readable (access.address + BitVec.ofNat 64 lane)
      | .write => initial.grants.writable (access.address + BitVec.ofNat 64 lane) := by
  intro event inTrace access inEvent lane inside
  have owned := completed_accesses entry execution event inTrace access inEvent lane inside
  cases kind : access.kind <;> rw [kind] at owned
  · exact entry.execute _ owned
  · exact owned.elim (entry.read _) (entry.readOutput _)
  · exact entry.write _ owned

/-- A concurrent access to bytes outside the caller's borrowed regions cannot
overlap any byte of a successful or refusing decoder execution. -/
theorem completed_no_overlap {initial : CallState} {final : Cpu} {trace : List (List Access)}
    (entry : CallEntry initial) (execution : Completed initial final trace)
    (unrelated : Val) (outside : ¬ ProtectedMemory initial.cpu unrelated) :
    ∀ event ∈ trace, ∀ access ∈ event, ∀ lane < access.width,
      access.address + BitVec.ofNat 64 lane ≠ unrelated := by
  intro event inTrace access inEvent lane inside same
  have owned := completed_accesses entry execution event inTrace access inEvent lane inside
  apply outside
  cases kind : access.kind <;> rw [kind, same] at owned
  · exact .inl owned
  · exact .inr owned
  · exact .inr (.inr owned)

end Snappy.UncompressBlock.X86_64
