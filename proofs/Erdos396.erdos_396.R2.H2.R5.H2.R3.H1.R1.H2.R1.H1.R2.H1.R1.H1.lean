import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1

-- Credit: @rautej1

namespace ExceptionalIndices

open Finset
open scoped Classical

/-- Two hits in one block of p consecutive indices have the same quotient
and the same remainder, since multiplication by M is invertible modulo p. -/
theorem hits {M c p : ℕ} (T : ℕ) (hc : c ≤ M) (hcop : p.Coprime M) :
    ((range T).filter (fun t => p ∣ M * (t + 1) - c)).card ≤ T / p + 1 := by
  have congr (t : ℕ) (h : p ∣ M * (t+1) - c) : c ≡ M * (t+1) [MOD p] :=
    (Nat.modEq_iff_dvd' (hc.trans (Nat.le_mul_of_pos_right M (by omega)))).mpr h
  rw [← card_range (T / p + 1)]
  refine card_le_card_of_injOn (fun t => t / p) ?_ ?_
  · intro t ht
    have h := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
  · intro a ha b hb he
    have h := (congr a (mem_filter.mp ha).2).symm.trans (congr b (mem_filter.mp hb).2)
    have hmod : a % p = b % p :=
      Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime hcop h)
    change a / p = b / p at he
    exact (Nat.mod_add_div a p).symm.trans (by rw [hmod, he, Nat.mod_add_div])

/-- An explicit cutoff suffices. The small-index allowance absorbs the
difference between the individual lower thresholds and the common one. -/
theorem bound (k M : ℕ) (hM : k + 2 < M) (T : ℕ) (hT : 100 * M ≤ T) :
    let x := M * T
    let P := (range (x+1)).filter (fun p => Nat.Prime p ∧ x < 100 * p ^ 2 ∧ p ^ 4 ≤ x ^ 3)
    let n := fun t : ℕ => M * (t+1) - 1
    let E := fun t : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ n t - (k+1) ∧
      2 * n t < p * p ∧ p ^ 4 ≤ (n t) ^ 3
    ((range T).filter E).card ≤ T / 100 + ∑ p ∈ P, (T / p + 1) := by
  intro x P n E
  let F := fun p : ℕ => (range T).filter (fun t => p ∣ M * (t+1) - (k+2))
  have sub : (range T).filter E ⊆ range (T / 100) ∪ P.biUnion F := by
    intro t ht
    obtain ⟨ht, p, hp, hd, hl, hu⟩ := mem_filter.mp ht
    have ht' := mem_range.mp ht
    apply mem_union.mpr
    by_cases h : t < T / 100
    · exact Or.inl (mem_range.mpr h)
    have htM : M ≤ M * (t+1) := Nat.le_mul_of_pos_right _ (by omega)
    have htx : M * (t+1) ≤ x := Nat.mul_le_mul_left M ht'
    have hnx : n t ≤ x := (Nat.sub_le _ _).trans htx
    have hn : k + 1 < n t := by dsimp [n]; omega
    have hpx : p ≤ x := (Nat.le_of_dvd (by omega : 0 < n t - (k+1)) hd).trans
      ((Nat.sub_le _ _).trans hnx)
    have hs : x < 100 * p ^ 2 := by
      calc
        x < M * (100 * (t+1)) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = 100 * (M * (t+1)) := mul_left_comm _ _ _
        _ ≤ 100 * p ^ 2 := by
          rw [pow_two]
          dsimp [n] at hl
          omega
    have hpP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hs,
      hu.trans (Nat.pow_le_pow_left hnx 3)⟩
    refine Or.inr (mem_biUnion.mpr ⟨p,hpP,mem_filter.mpr ⟨ht,?_⟩⟩)
    rwa [show M * (t+1) - (k+2) = n t - (k+1) by dsimp [n]; omega]
  have hcard : ∀ p ∈ P, (F p).card ≤ T / p + 1 := by
    intro p hp
    obtain ⟨-,hprime,hbound,-⟩ := mem_filter.mp hp
    have hpm : M < p := by
      by_contra! h
      apply hbound.not_ge
      calc
        100 * p ^ 2 ≤ 100 * M ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
        _ = M * (100 * M) := by rw [pow_two, mul_left_comm M 100 M]
        _ ≤ x := Nat.mul_le_mul_left M hT
    exact hits T hM.le (hprime.coprime_iff_not_dvd.mpr
      (fun h => hpm.not_ge (Nat.le_of_dvd (by omega) h)))
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ (range (T / 100)).card + (P.biUnion F).card := card_union_le _ _
    _ ≤ _ := by
      rw [card_range]
      exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum hcard)) _

end ExceptionalIndices

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro k M hM
  exact ⟨100 * M, ExceptionalIndices.bound k M hM⟩

