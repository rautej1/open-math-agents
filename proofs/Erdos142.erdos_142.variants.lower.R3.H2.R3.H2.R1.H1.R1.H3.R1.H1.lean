import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H3_R1

-- Credit: @rautej1

namespace FourierEnvelope

open Finset

/-- A real weight of magnitude at most one, with arbitrary imaginary
phase, contributes at most one in norm at each point. -/
theorem sum_le {G : Type*} [Fintype G] (w : G → ℝ) (z : G → ℂ)
    (hw : ∀ x, |w x| ≤ 1) (hz : ∀ x, (z x).re = 0) :
    ‖∑ x, (w x : ℂ) * Complex.exp (z x)‖ ≤ (Fintype.card G : ℝ) := by
  calc
    _ ≤ ∑ x, ‖(w x : ℂ) * Complex.exp (z x)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : G, (1 : ℝ) := sum_le_sum fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hz,
        Real.exp_zero, mul_one]
      exact hw x
    _ = _ := by simp

/-- The four translated factors need only share a unit bound. -/
theorem four {G : Type*} [Fintype G] [Add G] (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (u v : G) (z : G → ℂ) (hz : ∀ x, (z x).re = 0) :
    ‖∑ x, ((f x * f (x+u) * f (x+v) * f (x+u+v) : ℝ) : ℂ) * Complex.exp (z x)‖ ^ 2
      ≤ (Fintype.card G : ℝ) ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply sum_le (fun x => f x * f (x+u) * f (x+v) * f (x+u+v)) z _ hz
  intro x
  simp only [abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hf _) (abs_nonneg _) (hf _))
    (abs_nonneg _) (hf _)) (abs_nonneg _) (hf _)

end FourierEnvelope

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1_H3_R1.H1 := by
  intro q hq E ξ α f u v
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq.out.pos
  have hc : (E.card : ℝ) ≤ q := by
    exact_mod_cast E.card_le_univ.trans_eq (ZMod.card q)
  have hlo : 0 ≤ α := div_nonneg (by positivity) hp.le
  have hhi : α ≤ 1 := (div_le_one hp).mpr hc
  have hf (x : ZMod q) : |f x| ≤ 1 := by
    dsimp only [f]
    rw [abs_le]
    split <;> constructor <;> linarith
  let z := fun x : ZMod q =>
    2 * Real.pi * Complex.I * ((x * ξ u v).val : ℂ) / (q : ℂ)
  have hz (x : ZMod q) : (z x).re = 0 := by
    dsimp only [z]
    generalize (x * ξ u v).val = j
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  simpa only [ZMod.card] using FourierEnvelope.four f hf u v z hz

