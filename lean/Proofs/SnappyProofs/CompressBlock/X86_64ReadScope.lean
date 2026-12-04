import SnappyProofs.CompressBlock.X86_64PublicStep
import SnappyProofs.CompressBlock.X86_64DataTrace

namespace Snappy.CompressBlock.X86_64

open X86

def publicStore (site : Site) (state : Cpu) (address : Val) : Prop :=
  match site.instruction.op with
  | .mov size (.mem dst) _ =>
    ContainsByte (dst.addr state (state.rip + BitVec.ofNat 64 site.instruction.len)) size.bytes address
  | _ => False

def privateStore (site : Site) (state : Cpu) (address : Val) : Prop :=
  match site.instruction.op with
  | .push size _ => ContainsByte (state.regs.rsp - BitVec.ofNat 64 size.bytes) size.bytes address
  | _ => False

def readsPrivate : Op → Bool
  | .pop _ _ => true
  | _ => false

def AvailableAfter (known : Val → Prop) (site : Site) (state : Cpu) (address : Val) : Prop :=
  known address ∨ publicStore site state address

def ReadablePublic (known : Val → Prop) (site : Site) (state : Cpu) : Prop :=
  readsPrivate site.instruction.op = false →
    ∀ start width, .read start width ∈ site.dataAccesses state →
      ∀ i < width, known (start + BitVec.ofNat 64 i)

def KeepsPrivate (known : Val → Prop) (site : Site) (state : Cpu) : Prop :=
  ∀ addr, known addr → ¬privateStore site state addr

theorem publicStore_of_encoded {site : Site} {op : ScalarOp}
    (encoded : site.instruction.op = op.encode) {s : Cpu} {addr : Val} :
    publicStore site s addr ↔ PublicWrite op site.instruction.len s addr := by
  unfold publicStore
  rw [encoded]
  cases op <;> rfl

theorem privateStore_of_encoded {site : Site} {op : ScalarOp}
    (encoded : site.instruction.op = op.encode) {s : Cpu} {addr : Val} :
    privateStore site s addr ↔ PrivateSaveSlot op s addr := by
  unfold privateStore
  rw [encoded]
  cases op <;> rfl

theorem readsPrivate_of_encoded {site : Site} {op : ScalarOp}
    (encoded : site.instruction.op = op.encode) :
    readsPrivate site.instruction.op = false ↔ op.readsPublic := by
  rw [encoded]
  cases op <;> simp [ScalarOp.encode, readsPrivate, ScalarOp.readsPublic]

theorem scope_to_words {known : Val → Prop} {site : Site} {s t : Cpu}
    (before : AgreeCells known s.mem t.mem)
    (scope : ReadablePublic known site s)
    (looks : readsPrivate site.instruction.op = false) :
    EqualReadWords site s t := by
  intro address size used
  apply readN_of_equal_lanes
  intro i hi
  exact before _ (scope looks address size.bytes used i hi)

theorem full_scope_from_bounds {known r w : Val → Prop} {site : Site} {s t : Cpu}
    (grant : DataTrace r w (site.observation s t))
    (contained : ∀ address, r address → known address) :
    ReadablePublic known site s := by
  intro _ start width event i hi
  have included : .read start width ∈ site.observation s t :=
    List.mem_cons_of_mem _ (List.mem_append_left _ event)
  exact contained _ (grant _ included i hi)

theorem private_scope_from_bounds {known r w : Val → Prop} {site : Site} {s t : Cpu}
    (grant : DataTrace r w (site.observation s t))
    (apart : ∀ addr, w addr → ¬known addr) :
    KeepsPrivate known site s := by
  intro addr knownAddr
  unfold privateStore
  split
  · rename_i size src decoded
    rintro ⟨i, hi, rfl⟩
    have event : Access.write (s.regs.rsp - BitVec.ofNat 64 size.bytes) size.bytes ∈ site.observation s t := by
      unfold Site.observation Site.dataAccesses
      simp [decoded]
    exact apart _ (grant _ event i hi) knownAddr
  · exact id

theorem keeps_private_without_push {known : Val → Prop} {site : Site} {s : Cpu}
    (noPush : ∀ size src, site.instruction.op ≠ .push size src) :
    KeepsPrivate known site s := by
  intro addr knownAddr
  unfold privateStore
  split
  · rename_i size src atPush
    exact (noPush size src atPush).elim
  · exact id

end Snappy.CompressBlock.X86_64
