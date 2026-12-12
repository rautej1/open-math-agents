import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1
import Mathlib

/-!
# A one-sided fractional estimate for the endpoint velocity norm

Only a drop in speed is measured. For each centre x we take the square
of the positive part of the drop to y, integrate on B(x,r), and divide
by r⁴. H2 asks for one integrable majorant in x for all these scales,
with bounded integral up to T. It is enough to bound the homogeneous
half-derivative energy of the speed, since the kernel |x-y|⁻⁴ dominates
r⁻⁴ throughout the ball except on the diagonal, where the drop is zero.

Write g = min (norm of v) n and I = ∫ g³. At a positive value g(x),
average on the ball of radius R/g(x). If 16 I ≤ κ R³ with κ the unit
ball volume then κ g(x)³ ≤ 8 R D(x). When I > M³ choose R = K I / M².
Integration gives a contradiction as soon as κ K³ ≥ 16 and
κ M² > 8 K ∫ D. The scale of M is the square root of the energy.

H1 is the final monotone convergence step. A standalone proof is at
https://lefttoask.com/contribute/9a01c9f033171a50fe3d .
The PDE estimate H2 remains open. Only order zero of the local Sobolev
assumptions is needed for the passage from capped integrals to L³.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H1_R1
open NavierStokes MeasureTheory Set InnerProductSpace ContDiff EuclideanGeometry Metric
open scoped ENNReal Laplacian

def H1 : Prop :=
  ∀ (f : ℝ³ → ℝ³), Continuous f → MemLp f 2 volume →
    ∀ B : ℝ, 0 ≤ B →
    (∀ n : ℕ, Integrable (fun x => min ‖f x‖ (n:ℝ) ^ 3) volume →
      (∫ x, min ‖f x‖ (n:ℝ) ^ 3) ≤ B) →
    eLpNorm f 3 volume ≤ ENNReal.ofReal (B ^ (1 / (3 : ℝ)))

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), T ≤ 1 → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ E : ℝ, 0 ≤ E ∧ ∀ t ∈ Ico 0 T, ∃ D : ℝ³ → ℝ,
        Integrable D volume ∧ (∫ x, D x) ≤ E ∧
        ∀ᵐ x ∂volume, 0 ≤ D x ∧ ∀ r : ℝ, 0 < r →
          (∫ y in ball x r, max (‖v x t‖ - ‖v y t‖) 0 ^ 2) ≤ r^4 * D x

theorem drop_bound (a b L : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) :
    min a L ^ 3 ≤ 8 * min b L ^ 3 + 4 * min a L * max (a - b) 0 ^ 2 := by
  have hm := le_min ha hL
  by_cases h : min a L ≤ 2 * min b L
  · have hc := pow_le_pow_left₀ hm h 3
    have hs := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) hm) (sq_nonneg (max (a-b) 0))
    linarith
  · have hd : min a L ≤ 2 * max (a-b) 0 := by
      have hbl : b ≤ L := by
        by_contra! hbt
        rw [min_eq_right hbt.le] at h
        linarith [min_le_right a L]
      rw [min_eq_left hbl] at h
      linarith [min_le_left a L, le_max_left (a-b) 0]
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hd 2) hm
    have hp := pow_nonneg (le_min hb hL) 3
    linarith

theorem ball_absorb (a r κ I D : ℝ) (hr : 0 < r)
    (hsmall : 16 * I ≤ κ * (r*a)^3)
    (hrow : (r^3 * κ) * a^3 ≤ 8 * I + 4 * a * (r^4 * D)) :
    κ * a^3 ≤ 8 * (r*a) * D := by
  apply le_of_mul_le_mul_left _ (pow_pos hr 3)
  linarith

theorem row_estimate (f : ℝ³ → ℝ³)
    (hf : Continuous f) (n : ℕ)
    (hi : Integrable (fun x => min ‖f x‖ (n:ℝ) ^ 3) volume)
    (x : ℝ³) (D R : ℝ) (hD : 0 ≤ D) (hR : 0 < R)
    (hrow : ∀ r : ℝ, 0 < r → (∫ y in ball x r, max (‖f x‖ - ‖f y‖) 0 ^ 2) ≤ r^4 * D)
    (hsmall : 16 * (∫ y, min ‖f y‖ (n:ℝ) ^ 3) ≤ volume.real (ball (0 : ℝ³) 1) * R^3) :
    volume.real (ball (0 : ℝ³) 1) * min ‖f x‖ (n:ℝ) ^ 3 ≤ 8 * R * D := by
  let a := min ‖f x‖ (n:ℝ)
  have ha : 0 ≤ a := le_min (norm_nonneg _) (by positivity)
  rcases ha.eq_or_lt with hz | hp
  · change _ * a ^ 3 ≤ _
    rw [← hz, zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero]
    positivity
  let r := R / a
  have hr : 0 < r := div_pos hR hp
  have hra : r*a = R := div_mul_cancel₀ _ hp.ne'
  rw [← hra] at hsmall ⊢
  refine ball_absorb a r _ _ _ hr hsmall ?_
  let g := fun y => max (‖f x‖ - ‖f y‖) 0 ^ 2
  have hg : IntegrableOn g (ball x r) volume := by
    have hc : Continuous g := ((continuous_const.sub hf.norm).max continuous_const).pow 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hs : (∫ _y in ball x r, a ^ 3) =
      (r ^ 3 * volume.real (ball (0 : ℝ³) 1)) * a ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.addHaar_ball volume _ hr.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  have hb : (∫ y in ball x r, min ‖f y‖ (n:ℝ) ^ 3) ≤ ∫ y, min ‖f y‖ (n:ℝ) ^ 3 :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => pow_nonneg (le_min (norm_nonneg _) (by positivity)) 3)
  rw [← hs]
  calc
    _ ≤ ∫ y in ball x r, (8 * min ‖f y‖ (n:ℝ) ^ 3 + 4 * a * g y) := by
      refine setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
        ((hi.integrableOn.const_mul _).add (hg.const_mul _)) measurableSet_ball ?_
      intro y _
      exact drop_bound _ _ _ (norm_nonneg _) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [integral_add (hi.integrableOn.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
        (mul_le_mul_of_nonneg_left (hrow r hr) (by positivity))

/- Choosing R = K I / M² turns the cubic inequality into a strict contraction
   as soon as I exceeds M³. No root extraction is needed. -/
theorem cap_bound (f : ℝ³ → ℝ³)
    (hf : Continuous f) (n : ℕ)
    (hi : Integrable (fun x => min ‖f x‖ (n:ℝ) ^ 3) volume)
    (D : ℝ³ → ℝ) (hd : Integrable D volume)
    (hrow : ∀ᵐ x ∂volume, 0 ≤ D x ∧ ∀ r : ℝ, 0 < r →
      (∫ y in ball x r, max (‖f x‖ - ‖f y‖) 0 ^ 2) ≤ r^4 * D x)
    (K M : ℝ) (hK : 0 < K) (hM : 0 < M)
    (hscale : 16 ≤ volume.real (ball (0 : ℝ³) 1) * K^3)
    (hbudget : 8 * (∫ x, D x) * K < volume.real (ball (0 : ℝ³) 1) * M^2) :
    (∫ x, min ‖f x‖ (n:ℝ) ^ 3) ≤ M^3 := by
  let I := ∫ x, min ‖f x‖ (n:ℝ) ^ 3
  let κ := volume.real (ball (0 : ℝ³) 1)
  have hk : 0 ≤ κ := ENNReal.toReal_nonneg
  change I ≤ M^3
  by_contra! hbig
  have hp : 0 < I := lt_trans (pow_pos hM 3) hbig
  let R := K * I / M^2
  have he : R * M^2 = K * I := div_mul_cancel₀ _ (by positivity)
  have hrp : 0 < R := by unfold R; positivity
  have hlarge : K * M ≤ R := by
    apply (le_div_iff₀ (by positivity : 0 < M^2)).mpr
    rw [mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left hbig.le hK.le
  have hsmall : 16 * I ≤ κ * R^3 := by
    calc
      _ ≤ κ * K^3 * I := mul_le_mul_of_nonneg_right hscale hp.le
      _ = κ * ((K*M)^2 * R) := by
        calc
          _ = κ * (K^2 * (K*I)) := by ring
          _ = _ := by rw [← he]; ring
      _ ≤ κ * (R^2 * R) := by gcongr
      _ = κ * R^3 := by ring
  have hg : κ * I ≤ 8 * R * (∫ x, D x) := by
    dsimp only [I]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae (hi.const_mul κ) (hd.const_mul _) ?_
    filter_upwards [hrow] with x hx
    exact row_estimate f hf n hi x (D x) R hx.1 hrp hx.2 hsmall
  have hl := mul_le_mul_of_nonneg_right hg (sq_nonneg M)
  apply (not_lt_of_ge hl)
  calc
    _ = 8 * (∫ x, D x) * (R * M^2) := by ring
    _ = 8 * (∫ x, D x) * K * I := by rw [he]; ring
    _ < κ * M^2 * I := mul_lt_mul_of_pos_right hbudget hp
    _ = κ * I * M^2 := by ring

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u₀ hu T hT hshort v p hsol
  obtain ⟨E, hE, hD⟩ := h2 u₀ hu T hT hshort v p hsol
  let κ := volume.real (ball (0 : ℝ³) 1)
  have hk : 0 < κ := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  let K := 1 + 16 / κ
  have hK : 0 < K := by unfold K; positivity
  have hlarge : 16 ≤ κ * K^3 := by
    have hu : 1 ≤ K := le_add_of_nonneg_right (by positivity)
    have hpow : K ≤ K^3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hu (by decide : 1 ≤ 3))
    calc
      _ = κ * (16 / κ) := by field_simp
      _ ≤ κ * K^3 := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left zero_le_one) hpow) hk.le
  let M := Real.sqrt (8 * E * K / κ) + 1
  have hM : 0 < M := by unfold M; positivity
  have hbudget : 8 * E * K < κ * M^2 := by
    rw [mul_comm κ, ← div_lt_iff₀ hk]
    unfold M
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 8 * E * K / κ),
      Real.sqrt_nonneg (8 * E * K / κ)]
  refine ⟨(M^3) ^ (1 / (3 : ℝ)), fun t ht => ?_⟩
  have hf : Continuous (v · t) := by
    have h : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x,t)) univ :=
      hsol.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ => ⟨mem_univ _, ht⟩)
    exact (contDiffOn_univ.mp h).continuous
  have hl : MemLp (v · t) 2 volume := by
    obtain ⟨C,hC⟩ := hsol.2.2.2.2.2 0 t ht.2
    have he : eLpNorm (v · t) 2 volume =
        eLpNorm (iteratedFDeriv ℝ 0 (v · t)) 2 volume :=
      eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x =>
        (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := (v · t)) (x := x)).symm)
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [he]
    exact (hC t ⟨ht.1, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨D,hd,hint,hrow⟩ := hD t ht
  apply h1 (v · t) hf hl (M^3) (by positivity)
  intro n hi
  refine cap_bound _ hf n hi D hd hrow K M hK hM hlarge ?_
  exact lt_of_le_of_lt (by gcongr) hbudget

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H1_R1
