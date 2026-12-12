import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R3.H1.R1
-- Credit: @rautej1

/-! # Weighted square integrals via a single Laplace series

The only arithmetic inputs concern the elementary series with kernel exp(-n x).
H1 is the absolute majorant obtained from convergence at three. H2 asks for
cancellation at small positive x. Neither involves multidimensional integration.

After x = exp t, integrating out each extra gamma factor preserves both power
bounds. A dominated sum-integral interchange recovers the original kernel and
proves continuity. The two exponents straddle one, giving exponential decay in
both tails after multiplication by exp t. This also controls the first moment.
The two elementary gamma integral lemmas below are by @csjune.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3_H1_R1

/-- Absolute convergence and a global majorant for the single exponential kernel.
The bound n³ exp(-n x) ≤ 27 x⁻³ gives this from absolute summability at three. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
      let f := fun n : ℕ => ‖(E.LFunction n : ℂ)‖ * Real.exp (-(n * Real.exp t))
      Summable f ∧ ∑' n, f n ≤ B * Real.exp (-3 * t)

/-- Power saving for the signed exponential sum at 0 < x = exp t < 1.
The exponent may depend on the field and the curve. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ b C : ℝ, 0 < b ∧ b < 1 ∧ 0 ≤ C ∧ ∀ t : ℝ, t < 0 →
      ‖∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n * Real.exp t)) : ℂ)‖ ≤
        C * Real.exp (-b*t)

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1521 (via LTS Wiki)
lemma integral_rexp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    ∫ u : ℝ, Real.exp (σ * u) * Real.exp (-Real.exp u) = Real.Gamma σ := by
  rw [Real.Gamma_eq_integral hσ]
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ => Real.exp (-y) * y ^ (σ - 1))
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  congr 1; funext u
  rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, ← Real.exp_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1535 (via LTS Wiki)
lemma integrable_rexp_mul_exp_neg_exp {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : ℝ => Real.exp (σ * u) * Real.exp (-Real.exp u)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rexp_mul_exp_neg_exp hσ]
  exact (Real.Gamma_pos_of_pos hσ).ne'


lemma exp_density (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : Fin d → ℝ =>
      Real.exp (b * ∑ i, u i) * Real.exp (-(∑ i, Real.exp (u i)))) := by
  have hp := Integrable.fintype_prod (f := fun (_ : Fin d) (u : ℝ) =>
    Real.exp (b*u) * Real.exp (-Real.exp u))
    (fun _ => integrable_rexp_mul_exp_neg_exp hb)
  simpa only [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
    Finset.sum_neg_distrib] using! hp

lemma exp_weighted {s : Set ℝ} (hs : MeasurableSet s) {α C : ℝ} (ha : α ≠ 0)
    (ht : ∀ t ∈ s, α * t ≤ 0) (hi : IntegrableOn (fun t => Real.exp (α * t)) s)
    {F : ℝ → ℂ} (hF : Continuous F)
    (hf : ∀ t : ℝ, ‖F t‖ ≤ C * Real.exp (α * t)) :
    IntegrableOn (fun t => ‖F t‖^2) s ∧ IntegrableOn (fun t => t * ‖F t‖^2) s := by
  have bound (t : ℝ) : ‖F t‖^2 ≤ C^2 * Real.exp (α*t) * Real.exp (α*t) := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (hf t) 2).trans_eq (by ring)
  constructor
  · refine (hi.integrable.const_mul (C^2)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hs] with t h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖F t‖)]
    exact (bound t).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (ht t h)))
  · refine (hi.integrable.const_mul (C^2 / |α|)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hs] with t h
    have hu : |t| * Real.exp (α*t) ≤ 1 / |α| := by
      apply (le_div_iff₀ (abs_pos.mpr ha)).mpr
      rw [mul_right_comm, mul_comm |t|, ← abs_mul, abs_of_nonpos (ht t h)]
      rw [show (1:ℝ) = Real.exp (-(α*t)) * Real.exp (α*t) by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(α*t))])
        (Real.exp_pos _).le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖F t‖)]
    refine (mul_le_mul_of_nonneg_left (bound t) (abs_nonneg t)).trans ?_
    convert mul_le_mul_of_nonneg_left hu (show 0 ≤ C^2 * Real.exp (α*t) by positivity) using 1 <;> ring


/-- Uniform power bounds for a Laplace series survive each gamma integral. -/
lemma integrate_power (d : ℕ) {b C : ℝ} (hb : 0 < b) (G : ℝ → ℂ)
    (hG : ∀ t, ‖G t‖ ≤ C * Real.exp (-b*t)) :
    ∃ B, ∀ t : ℝ, ‖(Real.exp t : ℂ) * ∫ u : Fin d → ℝ,
      G (t - ∑ i, u i) * (Real.exp (-(∑ i, Real.exp (u i))) : ℂ)‖ ≤
        B * Real.exp ((1-b)*t) := by
  let g (u : Fin d → ℝ) :=
    Real.exp (b * ∑ i, u i) * Real.exp (-(∑ i, Real.exp (u i)))
  have hi : Integrable g := exp_density d hb
  refine ⟨C * ∫ u, g u, fun t => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (hi.const_mul (C * Real.exp (-b*t))) ?_) (Real.exp_pos _).le).trans ?_
  · refine ae_of_all _ fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right (hG _) (Real.exp_pos _).le).trans_eq ?_
    dsimp [g]
    rw [show -b * (t - ∑ i, u i) = -b*t + b * ∑ i, u i by ring, Real.exp_add]
    ring


  · rw [integral_const_mul, sub_mul, one_mul, sub_eq_add_neg, Real.exp_add, neg_mul]
    exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
/-- A scalar Laplace bound at small arguments gives every gamma-smoothed
weighted square integral, with no restriction on the dimension. -/
theorem transfer (a : ℕ → ℂ) (d : ℕ)
    (habs : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
      let f := fun n : ℕ => ‖a n‖ * Real.exp (-(n * Real.exp t))
      Summable f ∧ ∑' n, f n ≤ B * Real.exp (-3 * t))
    (hsmall : ∃ b C : ℝ, 0 < b ∧ b < 1 ∧ 0 ≤ C ∧ ∀ t : ℝ, t < 0 →
      ‖∑' n : ℕ, a n * (Real.exp (-(n * Real.exp t)) : ℂ)‖ ≤ C * Real.exp (-b*t)) :
    let W := fun x : ℝ => ∫ u : Fin d → ℝ, Real.exp (-(x * Real.exp (-(∑ i, u i)) +
      ∑ i, Real.exp (u i)))
    let F := fun t : ℝ => (Real.exp t : ℂ) * ∑' n : ℕ, a n * (W (n * Real.exp t) : ℂ)
    Continuous F ∧ Integrable (fun t : ℝ => ‖F t‖^2) ∧
      Integrable (fun t : ℝ => t * ‖F t‖^2) := by
  intro W F
  obtain ⟨B,hB,ha⟩ := habs
  obtain ⟨b,C,hb,hb',hC,hs⟩ := hsmall
  let f (n : ℕ) (t : ℝ) := a n * (Real.exp (-(n*Real.exp t)) : ℂ)
  let G (t : ℝ) := ∑' n : ℕ, f n t
  have hn (n : ℕ) (t : ℝ) : ‖f n t‖ = ‖a n‖ * Real.exp (-(n*Real.exp t)) := by
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hns (t : ℝ) : Summable fun n => ‖f n t‖ := by
    simp_rw [hn]
    exact (ha t).1
  have hnb (t : ℝ) : ∑' n, ‖f n t‖ ≤ B * Real.exp (-3*t) := by
    simp_rw [hn]
    exact (ha t).2
  have hg (t : ℝ) : ‖G t‖ ≤ B * Real.exp (-3*t) :=
    (norm_tsum_le_tsum_norm (hns t)).trans (hnb t)
  have hg' (t : ℝ) : ‖G t‖ ≤ (C+B) * Real.exp (-b*t) := by
    rcases lt_or_ge t 0 with ht|ht
    · exact (hs t ht).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hB) (Real.exp_pos _).le)
    · exact (hg t).trans (mul_le_mul (le_add_of_nonneg_left hC)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht))
        (Real.exp_pos _).le (add_nonneg hC hB))
  have hct : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    apply ContinuousOn.continuousAt (s := Ioi (t-1)) _ (Ioi_mem_nhds (by linarith))
    refine continuousOn_tsum (f := f) (fun n => by unfold f; fun_prop) (hns (t-1)) ?_
    intro n x hx
    rw [hn, hn]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hx)) (by positivity))))
      (norm_nonneg _)
  let H (u : Fin d → ℝ) := Real.exp (-(∑ i, Real.exp (u i)))
  let J (u : Fin d → ℝ) := Real.exp (3 * ∑ i, u i) * H u
  let L (t : ℝ) (u : Fin d → ℝ) := G (t - ∑ i, u i) * (H u : ℂ)
  have hcL (t : ℝ) : Continuous (L t) := by unfold L H; fun_prop
  have hj : Integrable J := exp_density d (by norm_num)
  have hj0 (u) : 0 ≤ J u := by unfold J H; positivity
  have hH (u) : ‖(H u : ℂ)‖ = H u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have fac (u : Fin d → ℝ) (t : ℝ) :
      B * Real.exp (-3*(t - ∑ i, u i)) * H u = (B * Real.exp (-3*t)) * J u := by
    dsimp [J]
    rw [show -3 * (t - ∑ i, u i) = -3*t + 3 * ∑ i, u i by ring, Real.exp_add]
    ring
  have hF (t : ℝ) : F t = (Real.exp t : ℂ) * ∫ u, L t u := by
    let P (n : ℕ) (u : Fin d → ℝ) := f n (t - ∑ i, u i) * (H u : ℂ)
    have hP (n : ℕ) : Continuous (P n) := by unfold P f H; fun_prop
    have hpn (u : Fin d → ℝ) (n : ℕ) :
        ‖P n u‖ = ‖f n (t - ∑ i, u i)‖ * H u := by
      unfold P
      rw [norm_mul, hH]
    have hps (u : Fin d → ℝ) : Summable (fun n => ‖P n u‖) := by
      simp_rw [hpn]
      exact (hns _).mul_right _
    have hpi : Integrable (fun u => ∑' n, ‖P n u‖) := by
      refine (hj.const_mul (B * Real.exp (-3*t))).mono'
        (Measurable.tsum (fun n => (hP n).norm.measurable)).aestronglyMeasurable ?_
      refine ae_of_all _ fun u => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
      simp_rw [hpn, tsum_mul_right]
      exact (mul_le_mul_of_nonneg_right (hnb _) (Real.exp_pos _).le).trans_eq (fac u t)
    have hsum : HasSum (fun n => ∫ u, P n u) (∫ u, L t u) := by
      refine hasSum_integral_of_dominated_convergence (fun n u => ‖P n u‖)
        (fun n => (hP n).aestronglyMeasurable) (fun n => ae_of_all _ fun u => le_rfl)
        (ae_of_all _ hps) hpi (ae_of_all _ fun u => ?_)
      exact (hns (t - ∑ i, u i)).of_norm.hasSum.mul_right (H u : ℂ)
    have hpw (n : ℕ) : ∫ u, P n u = a n * (W (n * Real.exp t) : ℂ) := by
      unfold W
      rw [← integral_complex_ofReal, ← integral_const_mul]
      congr 1
      funext u
      dsimp [P, f, H]
      rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc (n : ℝ), neg_add, Real.exp_add,
        Complex.ofReal_mul, mul_assoc]
    simp_rw [hpw] at hsum
    exact congrArg ((Real.exp t : ℂ) * ·) hsum.tsum_eq
  have hcF : Continuous F := by
    simp_rw [funext hF]
    refine (Complex.continuous_ofReal.comp Real.continuous_exp).mul
      (continuous_iff_continuousAt.mpr (fun x => ?_))
    refine continuousAt_of_dominated (F := L) (Eventually.of_forall
      (fun t => (hcL t).aestronglyMeasurable)) ?_
      (hj.const_mul (B * Real.exp (-3*(x-1)))) ?_
    · filter_upwards [Ioi_mem_nhds (show x-1<x by linarith)] with t ht
      refine ae_of_all _ fun u => ?_
      unfold L
      rw [norm_mul, hH]
      refine (mul_le_mul_of_nonneg_right (hg _) (Real.exp_pos _).le).trans ?_
      rw [fac]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_lt ht) (by norm_num))) hB) (hj0 u)
    · apply ae_of_all
      intro u
      unfold L
      fun_prop
  obtain ⟨A,hA⟩ := integrate_power d (b := 3) (by norm_num) G hg
  obtain ⟨D,hD⟩ := integrate_power d hb G hg'
  have hu : ∀ t, ‖F t‖ ≤ A * Real.exp ((1-3)*t) := fun t => by rw [hF]; exact hA t
  have hl : ∀ t, ‖F t‖ ≤ D * Real.exp ((1-b)*t) := fun t => by rw [hF]; exact hD t
  have hpos : 0 < 1-b := by linarith
  have hneg : (1:ℝ)-3 < 0 := by norm_num
  have hleft := exp_weighted measurableSet_Iic hpos.ne'
    (fun _ h => mul_nonpos_of_nonneg_of_nonpos hpos.le h)
    (integrableOn_exp_mul_Iic hpos 0) hcF hl
  have hright := exp_weighted measurableSet_Ioi hneg.ne
    (fun _ h => mul_nonpos_of_nonpos_of_nonneg hneg.le (le_of_lt h))
    (integrableOn_exp_mul_Ioi hneg 0) hcF hu
  exact ⟨hcF, integrableOn_univ.mp (Iic_union_Ioi (a := (0:ℝ)) ▸
    hleft.1.union hright.1), integrableOn_univ.mp (Iic_union_Ioi (a := (0:ℝ)) ▸
    hleft.2.union hright.2)⟩

end

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3.H1 := by
  intro h₁ h₂ K _ _ _ E _
  exact transfer (fun n => (E.LFunction n : ℂ)) (Module.finrank ℚ K - 1) (h₁ K E) (h₂ K E)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3_H1_R1
