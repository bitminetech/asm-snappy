import SnappyProofs.ReadLength.RISCV64Fetched

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

private theorem offsetsDistinct : (encodingSites.map Prod.fst).Nodup := by decide +kernel

private theorem uniqueOffset {l : List (Nat × Encoding)} {a b : Nat × Encoding}
    (distinct : (l.map Prod.fst).Nodup) (ma : a ∈ l) (mb : b ∈ l) (same : a.1 = b.1) : a = b := by
  induction l with
  | nil => cases ma
  | cons c rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨fresh, distinct⟩ := distinct
    rcases List.mem_cons.mp ma with rfl | inA
    · rcases List.mem_cons.mp mb with rfl | inB
      · rfl
      · exact (fresh (List.mem_map.mpr ⟨b, inB, same.symm⟩)).elim
    · rcases List.mem_cons.mp mb with rfl | inB
      · exact (fresh (List.mem_map.mpr ⟨a, inA, same⟩)).elim
      · exact ih distinct inA inB

theorem Retirement.deterministic {p : Addr} {a b : Event} {m t u : RegisterMachine}
    (left : Retirement p a m t) (right : Retirement p b m u) : t = u ∧ a = b := by
  obtain ⟨s, l, ls, sr, sp, lRun, lObserve⟩ := left
  obtain ⟨v, r, rs, vr, vp, rRun, rObserve⟩ := right
  have packet := EStateM.Result.ok.inj (lRun.symm.trans rRun)
  have ins := Option.some.inj packet.1
  have pc := Option.some.inj (sr.pc.symm.trans vr.pc)
  have regs (reg : Reg) : s.reg reg = v.reg reg :=
    Option.some.inj ((sr.gprs reg).symm.trans (vr.gprs reg))
  have key := (BitVec.add_right_inj p).mp (sp.symm.trans (pc.trans vp))
  have leftFits := siteFits _ (reviewedEncoding ls)
  have rightFits := siteFits _ (reviewedEncoding rs)
  have offsets : l.1 = r.1 := by
    have toNat := congrArg BitVec.toNat key
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : r.1 < 2 ^ 64)] using toNat
  have same := uniqueOffset offsetsDistinct (reviewedEncoding ls) (reviewedEncoding rs) offsets
  have encoding : l.2.1 = r.2.1 := congrArg Prod.snd same
  refine ⟨packet.2, ?_⟩
  rw [lObserve, rObserve, pc, encoding, ins, dataAccesses_agree _ _ regs]

/-- No selected instruction exists at the invocation's external return PC. -/
def Outside (base pc : Addr) : Prop :=
  ∀ site ∈ reviewedSites, pc ≠ base + BitVec.ofNat 64 site.1

private theorem noRetirement {base pc : Addr} {m t : RegisterMachine} {event : Event}
    (actual : m.regs.get? .PC = some pc) (outside : Outside base pc) :
    ¬Retirement base event m t := by
  rintro ⟨s, slot, selected, regs, address, _⟩
  exact outside slot selected ((Option.some.inj (actual.symm.trans regs.pc)).trans address)

theorem FetchedPath.unique {base finalPC : Addr} {a b : List Event} {m t u : RegisterMachine}
    (left : FetchedPath base a m t) (right : FetchedPath base b m u)
    (endL : t.regs.get? .PC = some finalPC) (endR : u.regs.get? .PC = some finalPC)
    (outside : Outside base finalPC) : t = u ∧ a = b := by
  induction a generalizing m b with
  | nil =>
    have same : m = t := left
    cases same
    cases b with
    | nil => exact ⟨right, rfl⟩
    | cons event tail =>
      obtain ⟨_, first, _⟩ := right
      exact (noRetirement endL outside first).elim
  | cons e tail ih =>
    cases b with
    | nil =>
      have same : m = u := right
      cases same
      obtain ⟨_, first, _⟩ := left
      exact (noRetirement endR outside first).elim
    | cons f tail' =>
      obtain ⟨x, one, remaining⟩ := left
      obtain ⟨y, two, remaining'⟩ := right
      obtain ⟨middle, event⟩ := one.deterministic two
      cases middle
      obtain ⟨final, traces⟩ := ih remaining remaining'
      exact ⟨final, by rw [event, traces]⟩

end Snappy.ReadLength.RISCV64
