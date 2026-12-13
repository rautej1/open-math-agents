import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2_H3_R1

-- Credit: @rautej1

namespace FactorScan
open Finset

/-- A scan of distinct integers that either skips a value or applies
the two multipliers once records a set of selected values. The choice
may depend on both running products. -/
theorem record (P : ℕ → Prop) (step : ℕ × ℕ → ℕ → ℕ × ℕ)
    (action : ∀ s p, step s p = s ∨ (P p ∧ step s p = (s.1*p, s.2*(p+1))))
    (l : List ℕ) (hl : l.Nodup) (N D : ℕ) :
    ∃ V : Finset ℕ, (∀ p ∈ V, p ∈ l ∧ P p) ∧
      l.foldl step (N,D) = (N * (∏ p ∈ V, p), D * ∏ p ∈ V, (p+1)) := by
  induction l generalizing N D with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    rw [List.foldl_cons]
    rcases action (N,D) p with h | ⟨hP,h⟩
    · obtain ⟨V,hV,e⟩ := ih hl N D
      refine ⟨V,fun q hq => ⟨List.mem_cons_of_mem _ (hV q hq).1, (hV q hq).2⟩, ?_⟩
      rw [h,e]
    · obtain ⟨V,hV,e⟩ := ih hl (N*p) (D*(p+1))
      have hpV : p ∉ V := fun hv => hp (hV p hv).1
      refine ⟨insert p V, ?_, ?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hv
        · exact ⟨List.mem_cons_self,hP⟩
        exact ⟨List.mem_cons_of_mem _ (hV q hv).1, (hV q hv).2⟩
      · rw [h, prod_insert hpV, prod_insert hpV]
        simpa only [mul_assoc] using e

end FactorScan

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R2_H3_R1.H1 := by
  intro N D B F r h
  let step := fun (s : ℕ × ℕ) (p : ℕ) =>
    if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then
      (s.1*p,s.2*(p+1)) else s
  have action (s : ℕ × ℕ) (p : ℕ) : step s p = s ∨
      ((p.Prime ∧ p ∉ F) ∧ step s p = (s.1*p,s.2*(p+1))) := by
    unfold step
    split
    · next hp => exact Or.inr ⟨⟨hp.1,hp.2.1⟩,rfl⟩
    · exact Or.inl rfl
  obtain ⟨V,hV,e⟩ := FactorScan.record (fun p => p.Prime ∧ p ∉ F) step action
    (List.range (B+1)).reverse (List.nodup_reverse.mpr List.nodup_range) N D
  change r = _ at e
  rw [e] at h
  exact ⟨V,fun p hp => (hV p hp).2,h⟩

