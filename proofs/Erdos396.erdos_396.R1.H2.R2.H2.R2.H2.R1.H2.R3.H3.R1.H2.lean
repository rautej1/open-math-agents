import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3_H3_R1

-- Credit: @rautej1

namespace CutoffLoss

/-- An explicit cutoff. The constant term and the scaled square root
are each strictly below one quarter of T. -/
theorem effective {A B M T : ℕ} (hB : 2*A ≤ B)
    (hT : max ((4*A)^2*M) (4*A) < T) :
    A * (T/B + Nat.sqrt (M*T) + 1) < T := by
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hT
  have ht : 0 < T := by omega
  have hdiv : 2*A*(T/B) ≤ T :=
    (Nat.mul_le_mul_right _ hB).trans (Nat.mul_div_le T B)
  have hroot : 4*A*Nat.sqrt (M*T) < T := by
    have hs : (4*A*Nat.sqrt (M*T))^2 < T^2 := by
      calc
        _ = (4*A)^2 * (Nat.sqrt (M*T) * Nat.sqrt (M*T)) := by ring
        _ ≤ (4*A)^2 * (M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
        _ = (4*A)^2*M*T := by ring
        _ < T*T := Nat.mul_lt_mul_of_pos_right hl ht
        _ = T^2 := (sq _).symm
    exact lt_of_not_ge (fun h => hs.not_ge (Nat.pow_le_pow_left h 2))
  linarith

theorem eventual (D k B M : ℕ) (hB : 2*D*(k+1) ≤ B) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T := by
  let A := D*(k+1)
  refine ⟨max ((4*A)^2*M) (4*A) + 1, fun T hT => ?_⟩
  rw [← mul_assoc]
  exact effective (by rw [← mul_assoc]; exact hB) hT

end CutoffLoss

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R3_H3_R1.H2 := by
  exact fun D k B M _ => CutoffLoss.eventual D k B M

