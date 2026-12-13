import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @rautej1

namespace OrderCount

/-- At most φ(d) elements in any finite subset of a domain have order d.
This includes subsets containing zero. No bound on the size of the domain
and no divisibility assumption on d are needed. -/
theorem filter_card {R : Type*} [CommRing R] [IsDomain R]
    (s : Finset R) {d : ℕ} (hd : 0 < d) :
    (s.filter (fun a => orderOf a = d)).card ≤ Nat.totient d := by
  by_cases h : ∃ a : R, IsPrimitiveRoot a d
  · obtain ⟨a, ha⟩ := h
    rw [← ha.card_primitiveRoots]
    apply Finset.card_le_card
    intro x hx
    exact (mem_primitiveRoots hd).2
      (IsPrimitiveRoot.iff_orderOf.mpr (Finset.mem_filter.mp hx).2)
  have he : s.filter (fun a => orderOf a = d) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    exact h ⟨x, IsPrimitiveRoot.iff_orderOf.mpr (Finset.mem_filter.mp hx).2⟩
  rw [he, Finset.card_empty]
  exact Nat.zero_le _

end OrderCount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hp d hd s
  let : Fact p.Prime := ⟨hp⟩
  exact (OrderCount.filter_card s hd).trans (Nat.totient_le d)

