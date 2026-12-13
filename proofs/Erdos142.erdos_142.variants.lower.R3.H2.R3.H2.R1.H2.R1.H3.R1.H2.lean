import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1

-- Credit: @rautej1

namespace ExpAbsorption

open Filter Real

/-- Absorb any positive constant by decreasing the exponential rate.
The growth function is arbitrary and can be indexed by any filter. -/
theorem absorb {α : Type*} {l : Filter α} {F : α → ℝ}
    (hF : Tendsto F l atTop) {C c d : ℝ} (hC : 0 < C) (hcd : d < c) :
    ∀ᶠ n in l, C * exp (-c * F n) ≤ exp (-d * F n) := by
  filter_upwards [hF.eventually (eventually_ge_atTop (log C / (c-d)))] with n hn
  have ht := (div_le_iff₀ (sub_pos.mpr hcd)).mp hn
  rw [← exp_log hC, ← exp_add, exp_le_exp]
  linarith

end ExpAbsorption

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro C c η hC hc hη
  have ht : Filter.Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ (1+η))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (show 0 < 1+η by linarith)).comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  exact ExpAbsorption.absorb ht hC (half_lt_self hc)

