import OMAReductions.R_burdzy_brownian_trace_arcs_finite_intersection_R1_H2_R1
import Mathlib

-- Step burdzy-brownian-trace-arcs-finite-intersection.R1.H2.R1.H1
-- Credit: @rautej1

/-!
The planar null family theorem. A complementary component with a
macroscopic span cannot be uniformly thin. To see this, project onto
the trace near the transverse line and use short subpaths of the
trace to bypass the component. This would give transverse crossings
which miss one another.

The angle and rectangle-crossing arguments below are adapted from
@longvvy’s sibling proof. We use only the opposite-coordinate
bounds along each path, as the four edge estimates suffice.
-/

namespace OMA.PlanarNullFamily
open Set Topology Metric Filter
open scoped unitInterval NNReal
open OMA.S_burdzy_brownian_trace_arcs_finite_intersection

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/burdzy-brownian-trace-arcs-finite-intersection.R1.H1.lean#L48-L68 (via LTS Wiki)
private lemma exp_mul_I_eq_iff (a b : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) ↔
      ∃ k : ℤ, a - b = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h1 : ((a - b : ℝ) : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    have h2 : ((a - b : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := mul_right_cancel₀ hI h1
    exact_mod_cast h2
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : ((a - b : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by exact_mod_cast hk
    have h2 : ((a : ℂ) - (b : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have := congrArg (· * Complex.I) h1
      push_cast at this
      linear_combination this
    linear_combination h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/burdzy-brownian-trace-arcs-finite-intersection.R1.H1.lean#L70-L77 (via LTS Wiki)
private lemma mem_slitPlane_of_nonneg_re {z : ℂ} (hz : z ≠ 0) (hre : 0 ≤ z.re) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hre.eq_or_lt with h0 | hpos
  · right
    intro him
    exact hz (Complex.ext h0.symm him)
  · exact Or.inl hpos

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/burdzy-brownian-trace-arcs-finite-intersection.R1.H1.lean#L93-L149 (via LTS Wiki)
private lemma arg_mul_neg_I_of_quadrant1 {w : ℂ} (hw : w ≠ 0)
    (hre : 0 ≤ w.re) (him : 0 ≤ w.im) :
    Complex.arg w = Real.pi / 2 + Complex.arg (-Complex.I * w) := by
  have h1 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him
  have h2 : Complex.arg w ≤ Real.pi / 2 := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)).2
  have hnw_re : 0 ≤ (-Complex.I * w).re := by simp [him]
  have hnw_im : (-Complex.I * w).im ≤ 0 := by simp [hre]
  have h3 : -(Real.pi / 2) ≤ Complex.arg (-Complex.I * w) :=
    (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hnw_re)).1
  have h4 : Complex.arg (-Complex.I * w) ≤ 0 := by
    rcases hnw_im.eq_or_lt with h0 | hlt
    · have hpos_re : 0 < (-Complex.I * w).re := by
        apply lt_of_le_of_ne hnw_re
        intro hre0
        have : -Complex.I * w = 0 := Complex.ext hre0.symm h0
        exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw this
      have heq_real : -Complex.I * w = ((-Complex.I * w).re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0)
      rw [heq_real, Complex.arg_ofReal_of_nonneg hpos_re.le]
    · exact (Complex.arg_neg_iff.mpr hlt).le
  have hexp :
      Complex.exp ((Complex.arg w : ℂ) * Complex.I) =
        Complex.exp (((Real.pi / 2 + Complex.arg (-Complex.I * w) : ℝ) : ℂ) * Complex.I) := by
    have hnorm : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    have hnorm_nw : ‖-Complex.I * w‖ = ‖w‖ := by simp
    have ha := Complex.norm_mul_exp_arg_mul_I w
    have hb := Complex.norm_mul_exp_arg_mul_I (-Complex.I * w)
    rw [hnorm_nw] at hb
    have hpi : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
    apply mul_left_cancel₀ hnorm
    rw [ha]
    push_cast
    rw [add_mul, Complex.exp_add, hpi]
    calc
      w = Complex.I * (-Complex.I * w) := by
            rw [← mul_assoc]
            simp
      _ = Complex.I * ((‖w‖ : ℂ) * Complex.exp ((Complex.arg (-Complex.I * w) : ℂ) * Complex.I)) := by
            rw [hb]
      _ = (‖w‖ : ℂ) * (Complex.I * Complex.exp ((Complex.arg (-Complex.I * w) : ℂ) * Complex.I)) := by
            ring
  obtain ⟨k, hk⟩ := (exp_mul_I_eq_iff _ _).mp hexp
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_lt : |(k : ℝ)| < 1 := by
    have habs : |Complex.arg w - (Real.pi / 2 + Complex.arg (-Complex.I * w))| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith
    rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
    nlinarith
  have hk0 : k = 0 := by
    have hk1 : |k| < 1 := by exact_mod_cast hk_lt
    rcases abs_lt.mp hk1 with ⟨hlo, hhi⟩
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, neg_mul] at hk
  rw [neg_mul]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/burdzy-brownian-trace-arcs-finite-intersection.R1.H1.lean#L151-L212 (via LTS Wiki)
private lemma lift_diff_const {c : I → ℂ} (hne : ∀ t, c t ≠ 0)
    {θ₁ θ₂ : I → ℝ} (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (h1 : ∀ t, (‖c t‖ : ℂ) * Complex.exp ((θ₁ t : ℂ) * Complex.I) = c t)
    (h2 : ∀ t, (‖c t‖ : ℂ) * Complex.exp ((θ₂ t : ℂ) * Complex.I) = c t) :
    ∃ k : ℤ, ∀ t, θ₁ t - θ₂ t = (k : ℝ) * (2 * Real.pi) := by
  have hex : ∀ t : I, ∃ k : ℤ, θ₁ t - θ₂ t = (k : ℝ) * (2 * Real.pi) := by
    intro t
    rw [← exp_mul_I_eq_iff]
    have hnorm : (‖c t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hne t)
    exact mul_left_cancel₀ hnorm ((h1 t).trans (h2 t).symm)
  let f : I → ℝ := fun t => (θ₁ t - θ₂ t) / (2 * Real.pi)
  have hf_cont : Continuous f := (hθ₁.sub hθ₂).div_const _
  obtain ⟨k₀, hk₀⟩ := hex 0
  have hf0 : f 0 = (k₀ : ℝ) := by
    dsimp only [f]
    rw [hk₀, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  refine ⟨k₀, fun t => ?_⟩
  have hft : f t = (k₀ : ℝ) := by
    by_contra hne_t
    have hconn : IsPreconnected (range f) := by
      rw [← image_univ]
      exact isPreconnected_univ.image f hf_cont.continuousOn
    have hmem0 : (k₀ : ℝ) ∈ range f := ⟨0, hf0⟩
    have hmemt : f t ∈ range f := ⟨t, rfl⟩
    obtain ⟨k₁, hk₁⟩ := hex t
    have hft_int : f t = (k₁ : ℝ) := by
      dsimp only [f]
      rw [hk₁, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    have hkk : k₀ ≠ k₁ := fun h => hne_t (hft_int.trans (by exact_mod_cast h.symm))
    have hmid : ∃ x : ℝ, (¬ ∃ m : ℤ, x = (m : ℝ)) ∧
        ((k₀ : ℝ) < x ∧ x < (k₁ : ℝ) ∨ (k₁ : ℝ) < x ∧ x < (k₀ : ℝ)) := by
      rcases lt_or_gt_of_ne hkk with hlt | hgt
      · refine ⟨(k₀ : ℝ) + 1 / 2, ?_, Or.inl ⟨by linarith, by
          have : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
          linarith⟩⟩
        rintro ⟨m, hm⟩
        have h2 : (2 * k₀ + 1 : ℤ) = 2 * m := by
          have : ((2 * k₀ + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · refine ⟨(k₁ : ℝ) + 1 / 2, ?_, Or.inr ⟨by linarith, by
          have : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hgt
          linarith⟩⟩
        rintro ⟨m, hm⟩
        have h2 : (2 * k₁ + 1 : ℤ) = 2 * m := by
          have : ((2 * k₁ + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    obtain ⟨x, hx_nint, hx_btwn⟩ := hmid
    have hx_in : x ∈ range f := by
      rcases hx_btwn with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact hconn.ordConnected.out hmem0 (hft_int ▸ hmemt) ⟨hlo.le, hhi.le⟩
      · exact hconn.ordConnected.out (hft_int ▸ hmemt) hmem0 ⟨hlo.le, hhi.le⟩
    obtain ⟨s, hs⟩ := hx_in
    obtain ⟨m, hm⟩ := hex s
    apply hx_nint
    refine ⟨m, ?_⟩
    rw [← hs]
    dsimp only [f]
    rw [hm, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  dsimp only [f] at hft
  exact (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hft

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/burdzy-brownian-trace-arcs-finite-intersection.R1.H1.lean#L336-L437 (via LTS Wiki)
-- Same statement, using the exponential covering map on the contractible square.
private lemma angle_lift_square {H : I × I → ℂ} (hH : Continuous H) (hne : ∀ p, H p ≠ 0) :
    ∃ θ : I × I → ℝ, Continuous θ ∧
      ∀ p, (‖H p‖ : ℂ) * Complex.exp ((θ p : ℂ) * Complex.I) = H p := by
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨H, hH⟩ (a₀ := (0,0)) (Complex.exp_log (hne (0,0))) hne
  refine ⟨fun p => (g p).im, Complex.continuous_im.comp g.continuous, fun p => ?_⟩
  have h : Complex.exp (g p) = H p := congrFun hg p
  rw [← h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/burdzy-brownian-trace-arcs-finite-intersection.R1.H1.lean#L439-L612 (via LTS Wiki)
private lemma strip_crossing {a b c d : ℝ} (_hab : a < b) (_hcd : c < d)
    {f g : I → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_in : ∀ s, a ≤ (f s).1 ∧ (f s).1 ≤ b)
    (hg_in : ∀ t, c ≤ (g t).2 ∧ (g t).2 ≤ d)
    (hf0 : (f 0).2 = c) (hf1 : (f 1).2 = d)
    (hg0 : (g 0).1 = a) (hg1 : (g 1).1 = b) :
    ∃ s t : I, f s = g t := by
  by_contra hdisj
  push Not at hdisj
  let H : I × I → ℂ := fun p => ⟨(f p.1).1 - (g p.2).1, (f p.1).2 - (g p.2).2⟩
  have hH_cont : Continuous H := by
    have hHeq : H = fun p => (((f p.1).1 - (g p.2).1 : ℝ) : ℂ) + (((f p.1).2 - (g p.2).2 : ℝ) : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp [H]
    rw [hHeq]
    fun_prop
  have hH_ne : ∀ p, H p ≠ 0 := by
    rintro ⟨s, t⟩ h0
    apply hdisj s t
    apply Prod.ext
    · have := congrArg Complex.re h0; simp [H] at this; linarith
    · have := congrArg Complex.im h0; simp [H] at this; linarith
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := angle_lift_square hH_cont hH_ne
  -- Compare θ along the 4 edges with explicit closed-half-plane lifts.
  -- Edge 1 (t = 0): Re H(s, 0) ≥ 0
  have he1 : θ (1, 0) - θ (0, 0) = Complex.arg (H (1, 0)) - Complex.arg (H (0, 0)) := by
    have hcont_r : Continuous (fun s : I => Complex.arg (H (s, 0))) := by
      rw [continuous_iff_continuousAt]
      intro s
      have hslit : H (s, 0) ∈ Complex.slitPlane :=
        mem_slitPlane_of_nonneg_re (hH_ne (s, 0)) (by simp [H, hg0]; exact (hf_in s).1)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => H (u, 0))
        (hH_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨k, hk⟩ := lift_diff_const (fun s => hH_ne (s, 0))
      (hθ_cont.comp (continuous_id.prodMk continuous_const)) hcont_r
      (fun s => hθ_eq (s, 0)) (fun s => Complex.norm_mul_exp_arg_mul_I (H (s, 0)))
    have h1 := hk 1
    have h0 := hk 0
    dsimp only [Function.comp_apply, id_eq] at h1 h0
    linarith
  -- Edge 2 (s = 1): Im H(1, t) ≥ 0
  have he2 : θ (1, 1) - θ (1, 0) =
      (Real.pi / 2 + Complex.arg (-Complex.I * H (1, 1))) -
      (Real.pi / 2 + Complex.arg (-Complex.I * H (1, 0))) := by
    let ψ : I → ℝ := fun t => Real.pi / 2 + Complex.arg (-Complex.I * H (1, t))
    have hψ_cont : Continuous ψ := by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro t
      have hslit : -Complex.I * H (1, t) ∈ Complex.slitPlane :=
        mem_slitPlane_of_nonneg_re (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hH_ne (1, t)))
          (by simp [H, hf1]; exact (hg_in t).2)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => -Complex.I * H (1, u))
        (continuous_const.mul (hH_cont.comp (continuous_const.prodMk continuous_id))).continuousAt
    have hψ_eq : ∀ t, (‖H (1, t)‖ : ℂ) * Complex.exp ((ψ t : ℂ) * Complex.I) = H (1, t) := by
      intro t
      have hb := Complex.norm_mul_exp_arg_mul_I (-Complex.I * H (1, t))
      have hnorm : ‖-Complex.I * H (1, t)‖ = ‖H (1, t)‖ := by simp
      rw [hnorm] at hb
      dsimp only [ψ]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      calc
        (‖H (1, t)‖ : ℂ) * (Complex.I * Complex.exp ((Complex.arg (-Complex.I * H (1, t)) : ℂ) * Complex.I))
            = Complex.I * ((‖H (1, t)‖ : ℂ) * Complex.exp ((Complex.arg (-Complex.I * H (1, t)) : ℂ) * Complex.I)) := by
              ring
        _ = Complex.I * (-Complex.I * H (1, t)) := by rw [hb]
        _ = H (1, t) := by rw [← mul_assoc]; simp
    obtain ⟨k, hk⟩ := lift_diff_const (fun t => hH_ne (1, t))
      (hθ_cont.comp (continuous_const.prodMk continuous_id)) hψ_cont
      (fun t => hθ_eq (1, t)) hψ_eq
    have h1 := hk 1
    have h0 := hk 0
    dsimp only [Function.comp_apply, id_eq, ψ] at h1 h0
    linarith
  -- Edge 3 (t = 1): Re H(s, 1) ≤ 0
  have he3 : θ (1, 1) - θ (0, 1) =
      (Real.pi + Complex.arg (-H (1, 1))) - (Real.pi + Complex.arg (-H (0, 1))) := by
    let ψ : I → ℝ := fun s => Real.pi + Complex.arg (-H (s, 1))
    have hψ_cont : Continuous ψ := by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro s
      have hslit : -H (s, 1) ∈ Complex.slitPlane :=
        mem_slitPlane_of_nonneg_re (neg_ne_zero.mpr (hH_ne (s, 1)))
          (by simp [H, hg1]; exact (hf_in s).2)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => -H (u, 1))
        (hH_cont.comp (continuous_id.prodMk continuous_const)).neg.continuousAt
    have hψ_eq : ∀ s, (‖H (s, 1)‖ : ℂ) * Complex.exp ((ψ s : ℂ) * Complex.I) = H (s, 1) := by
      intro s
      have hb := Complex.norm_mul_exp_arg_mul_I (-H (s, 1))
      rw [norm_neg] at hb
      dsimp only [ψ]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      calc
        (‖H (s, 1)‖ : ℂ) * (-1 * Complex.exp ((Complex.arg (-H (s, 1)) : ℂ) * Complex.I))
            = -((‖H (s, 1)‖ : ℂ) * Complex.exp ((Complex.arg (-H (s, 1)) : ℂ) * Complex.I)) := by ring
        _ = -(-H (s, 1)) := by rw [hb]
        _ = H (s, 1) := neg_neg _
    obtain ⟨k, hk⟩ := lift_diff_const (fun s => hH_ne (s, 1))
      (hθ_cont.comp (continuous_id.prodMk continuous_const)) hψ_cont
      (fun s => hθ_eq (s, 1)) hψ_eq
    have h1 := hk 1
    have h0 := hk 0
    dsimp only [Function.comp_apply, id_eq, ψ] at h1 h0
    linarith
  -- Edge 4 (s = 0): Im H(0, t) ≤ 0
  have he4 : θ (0, 1) - θ (0, 0) =
      (3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, 1))) -
      (3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, 0))) := by
    let ψ : I → ℝ := fun t => 3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, t))
    have hψ_cont : Continuous ψ := by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro t
      have hslit : Complex.I * H (0, t) ∈ Complex.slitPlane :=
        mem_slitPlane_of_nonneg_re (mul_ne_zero Complex.I_ne_zero (hH_ne (0, t)))
          (by simp [H, hf0]; exact (hg_in t).1)
      exact (Complex.continuousAt_arg hslit).comp (f := fun u : I => Complex.I * H (0, u))
        (continuous_const.mul (hH_cont.comp (continuous_const.prodMk continuous_id))).continuousAt
    have hψ_eq : ∀ t, (‖H (0, t)‖ : ℂ) * Complex.exp ((ψ t : ℂ) * Complex.I) = H (0, t) := by
      intro t
      have hb := Complex.norm_mul_exp_arg_mul_I (Complex.I * H (0, t))
      have hnorm : ‖Complex.I * H (0, t)‖ = ‖H (0, t)‖ := by simp
      rw [hnorm] at hb
      dsimp only [ψ]
      push_cast
      have h3pi : Complex.exp ((3 * (Real.pi : ℂ) / 2) * Complex.I) = -Complex.I := by
        have hsplit : (3 * (Real.pi : ℂ) / 2) * Complex.I =
            (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by ring
        rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
        ring
      rw [add_mul, Complex.exp_add, h3pi]
      calc
        (‖H (0, t)‖ : ℂ) * (-Complex.I * Complex.exp ((Complex.arg (Complex.I * H (0, t)) : ℂ) * Complex.I))
            = -Complex.I * ((‖H (0, t)‖ : ℂ) * Complex.exp ((Complex.arg (Complex.I * H (0, t)) : ℂ) * Complex.I)) := by
              ring
        _ = -Complex.I * (Complex.I * H (0, t)) := by rw [hb]
        _ = H (0, t) := by rw [← mul_assoc]; simp
    obtain ⟨k, hk⟩ := lift_diff_const (fun t => hH_ne (0, t))
      (hθ_cont.comp (continuous_const.prodMk continuous_id)) hψ_cont
      (fun t => hθ_eq (0, t)) hψ_eq
    have h1 := hk 1
    have h0 := hk 0
    dsimp only [Function.comp_apply, id_eq, ψ] at h1 h0
    linarith
  -- Four corner identities via `arg_mul_neg_I_of_quadrant1`
  have hc10 : Complex.arg (H (1, 0)) = Real.pi / 2 + Complex.arg (-Complex.I * H (1, 0)) :=
    arg_mul_neg_I_of_quadrant1 (hH_ne (1, 0))
      (by simp [H, hg0]; exact (hf_in 1).1) (by simp [H, hf1]; exact (hg_in 0).2)
  have hc11 : Real.pi / 2 + Complex.arg (-Complex.I * H (1, 1)) = Real.pi + Complex.arg (-H (1, 1)) := by
    have h := arg_mul_neg_I_of_quadrant1 (w := -Complex.I * H (1, 1))
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hH_ne (1, 1)))
      (by simp [H, hf1]; exact (hg_in 1).2) (by simp [H, hg1]; exact (hf_in 1).2)
    have hsimp : -Complex.I * (-Complex.I * H (1, 1)) = -H (1, 1) := by
      rw [← mul_assoc]; simp
    rw [hsimp] at h
    linarith
  have hc01 : Real.pi + Complex.arg (-H (0, 1)) = 3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, 1)) := by
    have h := arg_mul_neg_I_of_quadrant1 (w := -H (0, 1))
      (neg_ne_zero.mpr (hH_ne (0, 1)))
      (by simp [H, hg1]; exact (hf_in 0).2) (by simp [H, hf0]; exact (hg_in 1).1)
    have hsimp : -Complex.I * -H (0, 1) = Complex.I * H (0, 1) := by ring
    rw [hsimp] at h
    linarith
  have hc00 : 3 * Real.pi / 2 + Complex.arg (Complex.I * H (0, 0)) = 2 * Real.pi + Complex.arg (H (0, 0)) := by
    have h := arg_mul_neg_I_of_quadrant1 (w := Complex.I * H (0, 0))
      (mul_ne_zero Complex.I_ne_zero (hH_ne (0, 0)))
      (by simp [H, hf0]; exact (hg_in 0).1) (by simp [H, hg0]; exact (hf_in 0).1)
    have hsimp : -Complex.I * (Complex.I * H (0, 0)) = H (0, 0) := by
      rw [← mul_assoc]; simp
    rw [hsimp] at h
    linarith
  linarith [Real.pi_pos]

/-- A compact locally path connected subset admits uniformly small
connecting paths. The Lebesgue number is taken in the subspace. -/
private theorem short_paths {K : Set Plane} (hc : IsCompact K)
    [LocallyPathConnectedSpace K] {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, δ < a ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y < 5 * δ →
      JoinedIn (K ∩ ball x a) x y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let V (z : K) := pathComponentIn (ball z (a / 2)) z
  have ho : ∀ z, IsOpen (V z) := fun z => isOpen_ball.pathComponentIn z
  have hcov : (univ : Set K) ⊆ ⋃ z, V z := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_pathComponentIn_self (mem_ball_self (half_pos ha))⟩
  obtain ⟨r, hr, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hcov
  refine ⟨min (a / 2) (r / 5), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  intro x hx y hy hxy
  let p : K := ⟨x, hx⟩
  let q : K := ⟨y, hy⟩
  obtain ⟨z, hz⟩ := h p (mem_univ _)
  have hp := hz (mem_ball_self hr)
  have hq : q ∈ V z := hz (mem_ball'.mpr (show dist x y < r by
    linarith [min_le_right (a / 2) (r / 5)]))
  have hpath : JoinedIn (ball z (a / 2)) p q := JoinedIn.trans (JoinedIn.symm hp) hq
  apply (hpath.map continuous_subtype_val).mono
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v.property, mem_ball.mpr ?_⟩
  change dist v p < a
  have hpz := mem_ball.mp (pathComponentIn_subset hp)
  linarith [dist_triangle_right v p z, mem_ball.mp hv]

/-- Every point short of a nearest point of K on the segment from x
lies in the same complementary component as x. -/
private theorem radial {K : Set Plane} {x q z : Plane}
    (hnear : infDist x K = dist x q)
    (hz : z ∈ segment ℝ x q) (hne : z ≠ q) :
    JoinedIn Kᶜ x z := by
  have hl : dist x z < infDist x K := by
    linarith [dist_add_dist_of_mem_segment hz, dist_pos.mpr hne]
  have h0 := lt_of_le_of_lt dist_nonneg hl
  have hball : ball x (infDist x K) ⊆ Kᶜ :=
    fun _ hy => notMem_of_dist_lt_infDist (mem_ball'.mp hy)
  exact ((convex_ball x (infDist x K)).isPathConnected ⟨x, mem_ball_self h0⟩
    |>.joinedIn x (mem_ball_self h0) z (mem_ball'.mpr hl)).mono hball

/-- All components reaching distance δ from K meet the same compact
level set, hence only finitely many of them do. -/
private theorem thick_components {K : Set Plane} (hc : IsCompact K) (hn : K.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    {C : Set Plane | (∃ x ∈ Kᶜ, C = pathComponentIn Kᶜ x) ∧
      ∃ z ∈ C, δ ≤ infDist z K}.Finite := by
  let S := {z : Plane | infDist z K = δ}
  have hs : IsCompact S := by
    apply (hc.cthickening (r := δ)).of_isClosed_subset
      (isClosed_eq (continuous_infDist_pt K) continuous_const)
    intro z hz
    obtain ⟨q, hq, eq⟩ := hc.exists_infDist_eq_dist hn z
    exact mem_cthickening_of_dist_le z q δ K hq (eq.symm.trans hz).le
  have cov : S ⊆ ⋃ x : Plane, pathComponentIn Kᶜ x := by
    intro z hz
    refine mem_iUnion.mpr ⟨z, mem_pathComponentIn_self ?_⟩
    intro h
    exact hδ.ne ((infDist_zero_of_mem h).symm.trans hz)
  obtain ⟨T, ht⟩ := hs.elim_finite_subcover (pathComponentIn Kᶜ)
    hc.isClosed.isOpen_compl.pathComponentIn cov
  apply (T.finite_toSet.image (pathComponentIn Kᶜ)).subset
  rintro C ⟨⟨x, hx, rfl⟩, z, hz, hd⟩
  obtain ⟨q, hq, he⟩ := hc.exists_infDist_eq_dist hn z
  obtain ⟨v, hv, hvd⟩ := (convex_segment (𝕜 := ℝ) z q).isPreconnected.intermediate_value
    (right_mem_segment ℝ z q) (left_mem_segment ℝ z q)
    (continuous_infDist_pt K).continuousOn (show δ ∈ Icc (infDist q K) (infDist z K) from
      ⟨by rw [infDist_zero_of_mem hq]; exact hδ.le, hd⟩)
  have hvq : v ≠ q := by
    intro h
    subst v
    exact hδ.ne ((infDist_zero_of_mem hq).symm.trans hvd)
  have hvC : v ∈ pathComponentIn Kᶜ x := JoinedIn.trans hz (radial he hv hvq)
  obtain ⟨u, hu, huv⟩ := mem_iUnion₂.mp (ht (show v ∈ S from hvd))
  exact ⟨u, hu, (pathComponentIn_congr huv).symm.trans (pathComponentIn_congr hvC)⟩

/-- Bypass a uniformly thin complementary component along any test line.
Near the trace, replace a point of the line by a nearest trace point.
The replacement need not be continuous. It suffices that nearby choices
lie in the same path component of the strip with the obstacle removed. -/
private theorem detour {K : Set Plane} (hc : IsCompact K) (hn : K.Nonempty)
    {a δ : ℝ} (hδ : 0 < δ) (hsmall : δ < a)
    (hjoin : ∀ x ∈ K, ∀ y ∈ K, dist x y < 5 * δ →
      JoinedIn (K ∩ ball x a) x y)
    {x : Plane} (hthin : ∀ p ∈ pathComponentIn Kᶜ x, infDist p K < δ)
    (L : ℝ → Plane) (hL : ∀ s t, dist (L s) (L t) = dist s t)
    (D : Set Plane) (hD : ∀ t, ball (L t) (3*a) ⊆ D) :
    ∃ r : ℝ → Plane, (∀ t, dist (L t) (r t) ≤ δ) ∧
      ∀ s t, JoinedIn (D \ pathComponentIn Kᶜ x) (r s) (r t) := by
  classical
  let C := pathComponentIn Kᶜ x
  let d := fun t => infDist (L t) K
  choose q hq hdist using fun t => hc.exists_infDist_eq_dist hn (L t)
  let r := fun t => if d t < δ then q t else L t
  have hoff (t) : dist (L t) (r t) ≤ δ := by
    dsimp only [r]
    split_ifs with h
    · exact (hdist t).symm.le.trans h.le
    · simpa using hδ.le
  have hk (z : Plane) (hz : z ∈ K) : z ∉ C := fun h => pathComponentIn_subset h hz
  have hrad (t : ℝ) (ht : d t < 2*δ) : JoinedIn (D \ C) (r t) (q t) := by
    have hball : q t ∈ ball (L t) (3*a) := by
      rw [mem_ball', ← hdist]
      exact ht.trans (by linarith)
    by_cases h : d t < δ
    · rw [show r t = q t from if_pos h]
      exact JoinedIn.refl ⟨hD t hball, hk _ (hq t)⟩
    rw [show r t = L t from if_neg h]
    have hseg := (convex_segment (𝕜 := ℝ) (L t) (q t)).isPathConnected
      ⟨_, left_mem_segment ℝ (L t) (q t)⟩
    apply (hseg.joinedIn _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)).mono
    intro z hz
    refine ⟨hD t ((convex_ball (L t) (3*a)).segment_subset
      (mem_ball_self (by linarith)) hball hz), ?_⟩
    intro hC
    have hne : z ≠ q t := fun e => hk _ (hq t) (e ▸ hC)
    exact h (hthin (L t) (JoinedIn.trans hC (radial (hdist t) hz hne).symm))
  have far (s t : ℝ) (hst : dist s t < δ) (hs : 2*δ ≤ d s) :
      JoinedIn (D \ C) (r s) (r t) := by
    have hfar : ∀ z ∈ ball (L s) δ, δ ≤ infDist z K := by
      intro z hz
      have hh : d s ≤ infDist z K + dist (L s) z := infDist_le_infDist_add_dist
      linarith [mem_ball'.mp hz]
    have hs' := mem_ball_self (x := L s) hδ
    have ht' : L t ∈ ball (L s) δ := mem_ball'.mpr ((hL s t).trans_lt hst)
    rw [show r s = L s from if_neg (hfar _ hs').not_gt,
        show r t = L t from if_neg (hfar _ ht').not_gt]
    apply (((convex_ball (L s) δ).isPathConnected ⟨_, hs'⟩).joinedIn _ hs' _ ht').mono
    exact fun z hz => ⟨hD s (ball_subset_ball (by linarith) hz),
      fun h => (hfar z hz).not_gt (hthin z h)⟩
  have close (s t : ℝ) (hst : dist s t < δ) : JoinedIn (D \ C) (r s) (r t) := by
    by_cases hs : 2*δ ≤ d s
    · exact far s t hst hs
    by_cases ht : 2*δ ≤ d t
    · exact (far t s ((dist_comm t s).trans_lt hst) ht).symm
    have h1 : dist (L s) (q s) < 2*δ := (hdist s).symm.trans_lt (lt_of_not_ge hs)
    have h2 : dist (L t) (q t) < 2*δ := (hdist t).symm.trans_lt (lt_of_not_ge ht)
    have h3 : dist (q s) (q t) < 5*δ := by
      linarith [dist_triangle_left (q s) (q t) (L s), dist_triangle (L s) (L t) (q t),
        hL s t]
    apply (hrad s (lt_of_not_ge hs)).trans
    refine JoinedIn.trans ?_ (hrad t (lt_of_not_ge ht)).symm
    apply (hjoin _ (hq s) _ (hq t) h3).mono
    intro z hz
    refine ⟨hD s (mem_ball'.mpr ?_), hk _ hz.1⟩
    linarith [dist_triangle_right (L s) z (q s), mem_ball.mp hz.2]
  refine ⟨r, hoff, ?_⟩
  apply PreconnectedSpace.induction₂' (fun s t => JoinedIn (D \ C) (r s) (r t))
  · intro s
    filter_upwards [ball_mem_nhds s hδ] with t ht
    have h := close s t (mem_ball'.mp ht)
    exact ⟨h, h.symm⟩
  · exact ⟨fun _ _ _ h g => h.trans g⟩

/-- If the component is δ-thin, it cannot cross a strip of width 6a.
The orientation is free, so this applies to both coordinates. -/
private theorem no_span {K : Set Plane} (hc : IsCompact K) (hn : K.Nonempty)
    {a δ : ℝ} (hδ : 0 < δ) (hsmall : δ < a)
    (hjoin : ∀ x ∈ K, ∀ y ∈ K, dist x y < 5 * δ →
      JoinedIn (K ∩ ball x a) x y)
    {x : Plane} (hx : x ∈ Kᶜ)
    (hthin : ∀ p ∈ pathComponentIn Kᶜ x, infDist p K < δ)
    (e : Plane ≃ₗᵢ[ℝ] Plane) {u v : Plane}
    (hu : u ∈ pathComponentIn Kᶜ x) (hv : v ∈ pathComponentIn Kᶜ x) :
    (e v).1 - (e u).1 < 6*a := by
  by_contra! hspan
  let m := ((e u).1 + (e v).1) / 2
  let L : ℝ → Plane := fun t => e.symm (m,t)
  let D := {z : Plane | (e u).1 ≤ (e z).1 ∧ (e z).1 ≤ (e v).1}
  have hL (s t : ℝ) : dist (L s) (L t) = dist s t := by
    simp [L, Prod.dist_eq, dist_nonneg]
  have hD (t) : ball (L t) (3*a) ⊆ D := by
    intro z hz
    have h : dist (e z) (e (L t)) < 3*a := (e.dist_map z (L t)).trans_lt (mem_ball.mp hz)
    rw [Prod.dist_eq, max_lt_iff] at h
    have h' : |(e z).1 - m| < 3*a := by simpa [L, Real.dist_eq] using h.1
    rw [abs_lt] at h'
    dsimp [D, m] at *
    constructor <;> linarith
  obtain ⟨r, hr, hpath⟩ := detour hc hn hδ hsmall hjoin hthin L hL D hD
  obtain ⟨g, hg⟩ := (isPathConnected_pathComponentIn hx).joinedIn _ hu _ hv
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun t : I => (e (g t)).2) (e.continuous.comp g.continuous).snd.continuousOn
  have bound (t : I) : |(e (g t)).2| ≤ R := hR _ (mem_univ t)
  have hR0 := (abs_nonneg _).trans (bound 0)
  have he (t : ℝ) : |t - (e (r t)).2| ≤ δ := by
    have h := (e.dist_map (L t) (r t)).le.trans (hr t)
    rw [Prod.dist_eq, max_le_iff] at h
    simpa [L, Real.dist_eq] using h.2
  let l := -R - δ - 1
  let b := R + δ + 1
  have hl : (e (r l)).2 < -R := by
    have h := (abs_le.mp (he l)).1
    dsimp [l] at *
    linarith
  have hb : R < (e (r b)).2 := by
    have h := (abs_le.mp (he b)).2
    dsimp [b] at *
    linarith
  obtain ⟨f, hf⟩ := hpath l b
  have hfg := strip_crossing (a := (e u).1) (b := (e v).1)
    (c := (e (r l)).2) (d := (e (r b)).2) (by linarith) (by linarith)
    (e.continuous.comp f.continuous) (e.continuous.comp g.continuous)
    (fun s => (hf s).1) (fun t =>
      ⟨hl.le.trans (abs_le.mp (bound t)).1, (abs_le.mp (bound t)).2.trans hb.le⟩)
    (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s, t, hst⟩ := hfg
  have eq : f s = g t := e.injective hst
  exact (hf s).2 (eq.symm ▸ hg t)

private theorem null_family {K : Set Plane} (hc : IsCompact K) (hn : K.Nonempty)
    [LocallyPathConnectedSpace K] (a : ℝ) (ha : 0 < a) :
    {C : Set Plane | (∃ x ∈ Kᶜ, C = pathComponentIn Kᶜ x) ∧
      ∃ u ∈ C, ∃ v ∈ C, a ≤ dist u v}.Finite := by
  obtain ⟨δ, hδ, hsmall, hjoin⟩ := short_paths hc (show 0 < a / 6 by positivity)
  apply (thick_components hc hn hδ).subset
  rintro C ⟨⟨x, hx, rfl⟩, u, hu, v, hv, hdist⟩
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  by_contra! hthin
  have hnospan := no_span hc hn hδ hsmall hjoin hx hthin
  have hcoord (e : Plane ≃ₗᵢ[ℝ] Plane) : |(e u).1 - (e v).1| < a := by
    rw [abs_lt]
    constructor <;> linarith [hnospan e hu hv, hnospan e hv hu]
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  exact hdist.not_gt (max_lt (hcoord (LinearIsometryEquiv.refl ℝ Plane))
    (hcoord (LinearIsometryEquiv.prodComm ℝ ℝ ℝ)))

end OMA.PlanarNullFamily

open Set Topology
open scoped unitInterval NNReal
open OMA.S_burdzy_brownian_trace_arcs_finite_intersection

theorem OMA.solution : OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1_H2_R1.H1 := by
  intro γ hγ a ha
  let f : I → Plane := fun t => γ ⟨t, t.property.1⟩
  have hf : Continuous f := hγ.comp (continuous_subtype_val.subtype_mk _)
  have he : γ '' Icc 0 1 = range f := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, t.property, ht.2⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t, t.property.1⟩, ⟨t.property.1, t.property.2⟩, rfl⟩
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (range f) :=
    (hf.rangeFactorization.isClosedMap.isQuotientMap hf.rangeFactorization
      rangeFactorization_surjective).locallyPathConnectedSpace
  rw [he]
  exact OMA.PlanarNullFamily.null_family (isCompact_range hf) (range_nonempty f) a ha
