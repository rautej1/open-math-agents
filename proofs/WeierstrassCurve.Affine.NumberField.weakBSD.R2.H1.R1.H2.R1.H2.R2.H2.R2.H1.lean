import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H2.R2
-- Credit: @rautej1

/-! # Taylor expansion for logarithmically rescaled hyper-Bessel kernels

The analytic argument works with any complex arithmetic sequence a, vanishing at zero,
such that ∑ ‖a n‖ / n³ converges. Integrate over counting measure times real volume.
For Re(exp t) > 0, each differentiated kernel contains the Stirling polynomial of its
scaled argument. Its norm times the cube of the unscaled argument is locally bounded
uniformly in that argument. This leaves an integrable product of gamma densities
times the given summable sequence. Differentiation under the integral then gives all
the Taylor coefficients. No lower bound on the number of integration variables is
needed. The elliptic-curve case uses @csjune's absolute convergence estimate at three.
-/

namespace GammaMoments

section
open MeasureTheory Finset Set Filter Asymptotics Complex ArithmeticFunction WeierstrassCurve
  NumberField IsDedekindDomain Polynomial
open scoped MatrixGroups ModularForm Topology

-- Auxiliary estimates by @csjune, including the coarse Euler product bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L869 (via LTS Wiki)
lemma equationFiber_natCard_le_two {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) (x : F) :
    Nat.card {y : F // W.Equation x y} ≤ 2 := by
  let p : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree <;> norm_num
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  rw [show Nat.card {y : F // W.Equation x y} = Set.ncard {y : F | W.Equation x y} from rfl]
  have hset : {y : F | W.Equation x y} = p.rootSet F := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hp0, aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id, Set.mem_setOf_eq, WeierstrassCurve.Affine.equation_iff]
    dsimp [p]
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    constructor <;> intro h <;> linear_combination h
  rw [hset]
  exact (Polynomial.ncard_rootSet_le p F).trans hdeg.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L891 (via LTS Wiki)
lemma natCard_point_bounds {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  letI : Fintype F := Fintype.ofFinite F
  let encode : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hinj : Function.Injective encode := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [encode]
  letI : Finite W.Point := Finite.of_injective encode hinj
  let eqv : {xy : F × F // W.Equation xy.1 xy.2} ≃ Σ x : F, {y : F // W.Equation x y} :=
    { toFun := fun xy ↦ ⟨xy.1.1, xy.1.2, xy.2⟩
      invFun := fun xy ↦ ⟨(xy.1, xy.2.1), xy.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨@Nat.card_pos W.Point ⟨.zero⟩ _, ?_⟩
  calc
    Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {xy : F × F // W.Equation xy.1 xy.2} + 1 := Finite.card_option
    _ = (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
      rw [Nat.card_congr eqv, Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
      gcongr with x
      exact equationFiber_natCard_le_two W x
    _ = 2 * Nat.card F + 1 := by simp [Nat.card_eq_fintype_card, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L919 (via LTS Wiki)
lemma powerSeries_inv_quad_bound {a b q : ℤ} (hq : 1 ≤ q) (ha : |a| ≤ q) (hb : |b| ≤ q)
    (F : PowerSeries ℤ)
    (hF : F * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1) :
    ∀ m : ℕ, |F.coeff m| ≤ (2 * q) ^ m := by
  have hpoly : ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) =
      1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]
  rw [hpoly] at hF
  have h0 : F.coeff 0 = 1 := by
    have hc := congrArg (PowerSeries.coeff 0) hF
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [mul_add, mul_sub, mul_one, map_add, map_sub, map_mul] using hc
  have hmul1 : ∀ k : ℕ, (F * (PowerSeries.C a * PowerSeries.X)).coeff (k + 1) = a * F.coeff k := by
    intro k
    have : F * (PowerSeries.C a * PowerSeries.X) = (PowerSeries.C a * F) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  have hmul2_one : (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff 1 = 0 := by
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hmul2 : ∀ k : ℕ, (F * (PowerSeries.C b * PowerSeries.X ^ 2)).coeff (k + 2) = b * F.coeff k := by
    intro k
    have : F * (PowerSeries.C b * PowerSeries.X ^ 2) =
        ((PowerSeries.C b * F) * PowerSeries.X) * PowerSeries.X := by ring
    rw [this, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | n
    · rw [h0]; simp
    · have h1 := congrArg (PowerSeries.coeff 1) hF
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 0, hmul2_one, add_zero, h0, mul_one,
        PowerSeries.coeff_one, if_neg one_ne_zero] at h1
      have hF1 : F.coeff 1 = a := sub_eq_zero.mp h1
      rw [hF1, pow_one]; linarith
    · have hn := congrArg (PowerSeries.coeff (n + 2)) hF
      rw [mul_add, mul_sub, mul_one, map_add, map_sub, hmul1 (n + 1), hmul2 n,
        PowerSeries.coeff_one, if_neg (by omega)] at hn
      have hrec : F.coeff (n + 2) = a * F.coeff (n + 1) + (-b) * F.coeff n := by linarith
      have ih1 : |F.coeff (n + 1)| ≤ (2 * q) ^ (n + 1) := ih (n + 1) (by omega)
      have ih0 : |F.coeff n| ≤ (2 * q) ^ n := ih n (by omega)
      have hpow0 : 0 ≤ (2 * q) ^ n := pow_nonneg (by linarith) n
      have hpow1 : 0 ≤ (2 * q) ^ (n + 1) := pow_nonneg (by linarith) (n + 1)
      rw [hrec]
      calc
        |a * F.coeff (n + 1) + (-b) * F.coeff n|
            ≤ |a * F.coeff (n + 1)| + |(-b) * F.coeff n| := abs_add_le _ _
        _ = |a| * |F.coeff (n + 1)| + |b| * |F.coeff n| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ q * (2 * q) ^ (n + 1) + q * (2 * q) ^ n :=
          add_le_add (mul_le_mul ha ih1 (abs_nonneg _) (by linarith))
            (mul_le_mul hb ih0 (abs_nonneg _) (by linarith))
        _ = (2 * q ^ 2 + q) * (2 * q) ^ n := by rw [pow_succ]; ring
        _ ≤ (4 * q ^ 2) * (2 * q) ^ n := mul_le_mul_of_nonneg_right (by nlinarith) hpow0
        _ = (2 * q) ^ (n + 2) := by rw [pow_add]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L976 (via LTS Wiki)
lemma localPowerSeries_coeff_bound {R V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field V] [Algebra R V] [IsFractionRing R V]
    [Finite (IsLocalRing.ResidueField R)] (W : WeierstrassCurve V) (m : ℕ) :
    |(((W.localPowerSeries R).coeff m : ℤ) : ℝ)| ≤
      (2 * (Nat.card (IsLocalRing.ResidueField R) : ℝ)) ^ m := by
  classical
  let q : ℤ := Nat.card (IsLocalRing.ResidueField R)
  have hq_pos : 0 < Nat.card (IsLocalRing.ResidueField R) :=
    Nat.card_pos (α := IsLocalRing.ResidueField R)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hFp : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 := by
    have hc : PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
      unfold localPolynomial
      split_ifs <;> simp
    exact PowerSeries.invOfUnit_mul _ _ hc
  suffices hint : |(W.localPowerSeries R).coeff m| ≤ (2 * q) ^ m by
    exact_mod_cast hint
  obtain ⟨a, b, ha, hb, hp⟩ : ∃ a b : ℤ, |a| ≤ q ∧ |b| ≤ q ∧
      W.localPolynomial R = 1 - C a * X + C b * X ^ 2 := by
    unfold localPolynomial
    split_ifs with hg hm hm'
    · let C' := ((W.minimal R).reduction R).toAffine
      obtain ⟨hlo, hhi⟩ := natCard_point_bounds C'
      refine ⟨q + 1 - (Nat.card C'.Point : ℤ), q, ?_, ?_, rfl⟩
      · rw [abs_le]
        dsimp [q] at *
        constructor <;> omega
      · rw [abs_of_nonneg (by linarith)]
    · refine ⟨1, 0, by rw [abs_one]; exact hq, by simp; linarith, by simp⟩
    · refine ⟨-1, 0, by simp [hq], by simp; linarith, ?_⟩
      ext k; rcases k with _ | _ | k <;> simp
    · refine ⟨0, 0, by simp; linarith, by simp; linarith, by simp⟩
  rw [hp] at hFp
  exact powerSeries_inv_quad_bound hq ha hb _ hFp m

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1011 (via LTS Wiki)
lemma comap_maximalIdeal_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap (𝓞 K) K x : K) : v.adicCompletion K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1023 (via LTS Wiki)
lemma adicCompletionIntegers_residueField_equiv {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) := by
  refine ⟨RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v).symm)) ⟨?_, ?_⟩⟩
  · exact Ideal.quotientMap_injective' (le_of_eq (comap_maximalIdeal_adicCompletionIntegers v))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hball : {z : v.adicCompletion K | Valued.v (z - (x : v.adicCompletion K)) < 1} ∈
        nhds (x : v.adicCompletion K) := by
      rw [Valued.mem_nhds]
      exact ⟨1, fun z hz ↦ by simpa using hz⟩
    obtain ⟨w, hwball, z, rfl⟩ :=
      mem_closure_iff_nhds.mp ((v.denseRange_algebraMap K) (x : v.adicCompletion K)) _ hball
    rw [Set.mem_setOf_eq] at hwball
    have hz1 : v.valuation K z ≤ 1 := by
      rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
        (v.valuedAdicCompletion_eq_valuation' z).symm]
      calc Valued.v (algebraMap K (v.adicCompletion K) z)
          = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
              + (x : v.adicCompletion K)) := by ring_nf
        _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
              (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
        _ ≤ 1 := max_le hwball.le x.2
    obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ))))).mpr ?_
    have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
        algebraMap (𝓞 K) (v.adicCompletion K) a) < 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K), ← map_sub,
        show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap (𝓞 K) K a)) =
          v.valuation K (z - algebraMap (𝓞 K) K a) from v.valuedAdicCompletion_eq_valuation' _,
        Valuation.map_sub_swap]
      simpa using ha
    rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    calc Valued.v ((x : v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) a)
        = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
            + (algebraMap K (v.adicCompletion K) z - algebraMap (𝓞 K) (v.adicCompletion K) a)) := by
          ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1072 (via LTS Wiki)
lemma local_card_eq_norm {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
  exact Nat.card_congr e.symm.toEquiv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1077 (via LTS Wiki)
lemma prime_norm_sq_summable (K : Type*) [Field K] [NumberField K] :
    Summable (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.asIdeal.absNorm : ℝ) ^ 2)⁻¹) := by
  classical
  let A : ℕ → ℂ := fun n ↦ Nat.card {I : Ideal (𝓞 K) | I.absNorm = n}
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, ((x : ℂ) - 1) * dedekindZeta K x ≠ 0 :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  obtain ⟨x, hx, hx2⟩ :=
    (hn.and ((eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds)).exists
  have hxS : LSeriesSummable A x := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (LSeries.eq_zero_of_not_LSeriesSummable A x h))
  have htS : LSeriesSummable A (2 : ℝ) := hxS.of_re_le_re hx2.le
  have hnorm := summable_norm_iff.mpr htS
  let F : Ideal (𝓞 K) → ℝ := fun I ↦ ((I.absNorm : ℝ) ^ 2)⁻¹
  have hId : Summable F := by
    apply (summable_partition (f := F) (s := fun n : ℕ ↦ {I | I.absNorm = n})
      (fun I ↦ by dsimp [F]; positivity)
      (fun I ↦ ⟨I.absNorm, rfl, fun _ h ↦ h.symm⟩)).mpr
    have hfin (n : ℕ) : Finite {I : Ideal (𝓞 K) | I.absNorm = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    constructor
    · intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      exact (hasSum_fintype _).summable
    · apply hnorm.congr
      intro n
      letI : Fintype {I : Ideal (𝓞 K) | I.absNorm = n} := @Fintype.ofFinite _ (hfin n)
      change ‖LSeries.term A ((2 : ℝ) : ℂ) n‖ = ∑' (i : {I : Ideal (𝓞 K) | I.absNorm = n}), F i.val
      rw [LSeries.norm_term_eq]
      have he (i : {I : Ideal (𝓞 K) | I.absNorm = n}) : F i.val = ((n : ℝ) ^ 2)⁻¹ :=
        congrArg (fun a : ℕ ↦ ((a : ℝ) ^ 2)⁻¹) i.property
      simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Complex.ofReal_re, Real.rpow_two]
      by_cases h : n = 0
      · simp [h]
      · simp [h, A, div_eq_mul_inv, Nat.card_eq_fintype_card]
  exact hId.comp_injective (fun _ _ h ↦ HeightOneSpectrum.ext h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1116 (via LTS Wiki)
lemma boundedSums_mul_three {B D : ℝ} {f g : ArithmeticFunction ℤ}
    (hf : ∀ S : Finset ℕ, ∑ n ∈ S, |((f n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ B)
    (hg : ∀ S : Finset ℕ, ∑ n ∈ S, |((g n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ D) :
    ∀ S : Finset ℕ, ∑ n ∈ S, |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ B * D := by
  classical
  intro S
  let wf : ℕ → ℝ := fun n ↦ |((f n : ℤ) : ℝ)| / (n : ℝ) ^ 3
  let wg : ℕ → ℝ := fun n ↦ |((g n : ℤ) : ℝ)| / (n : ℝ) ^ 3
  let H : ℕ × ℕ → ℝ := fun p ↦ wf p.1 * wg p.2
  have hterm (n : ℕ) : |(((f * g) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ ∑ p ∈ n.divisorsAntidiagonal, H p := by
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc
      _ ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
      _ = _ := by
        rw [sum_div]
        apply sum_congr rfl
        intro p hp
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [← he, Nat.cast_mul, mul_pow, Int.cast_mul, abs_mul]
        dsimp [H, wf, wg]
        ring
  let pairs := S.biUnion Nat.divisorsAntidiagonal
  have hdis : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj ↦ h
      ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : pairs ⊆ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd) :=
    fun p hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ hterm n
    _ = ∑ p ∈ pairs, H p := (sum_biUnion hdis).symm
    _ ≤ ∑ p ∈ (pairs.image Prod.fst) ×ˢ (pairs.image Prod.snd), H p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by dsimp [H, wf, wg]; positivity
    _ = (∑ i ∈ pairs.image Prod.fst, wf i) * ∑ j ∈ pairs.image Prod.snd, wg j := by
      rw [sum_product, sum_mul_sum]
    _ ≤ B * D := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ by dsimp [wg]; positivity)
      (by simpa using hf ∅)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1155 (via LTS Wiki)
lemma lFunction_summable_three (K : Type*) [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    Summable (fun n : ℕ ↦ ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3) := by
  classical
  let q : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ v.asIdeal.absNorm
  let G : HeightOneSpectrum (𝓞 K) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let F : HeightOneSpectrum (𝓞 K) → ArithmeticFunction ℤ := fun v ↦ ofPowerSeries (q v) (G v)
  letI : Northcott q := ⟨fun n ↦ (Ideal.finite_setOfPred_absNorm_le n).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)⟩
  have hfin_res : ∀ v : HeightOneSpectrum (𝓞 K),
      Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
    intro v
    obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
    haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) e.toEquiv
  have hq2 : ∀ v, 1 < q v := by
    intro v
    letI : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      @Fintype.ofFinite _ (hfin_res v)
    letI : Field (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := inferInstance
    dsimp [q]
    rw [← local_card_eq_norm v, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have h0 : ∀ v, (G v).constantCoeff = 1 := fun v ↦ by simp [G, localPowerSeries]
  have hloc : ∀ v, ∀ S : Finset ℕ, ∑ n ∈ S, |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤
      1 + 4 * ((q v : ℝ) ^ 2)⁻¹ := by
    intro v S
    let w : ℕ → ℝ := fun n ↦ |((F v n : ℤ) : ℝ)| / (n : ℝ) ^ 3
    let r : ℝ := 2 * ((q v : ℝ) ^ 2)⁻¹
    have hqv2 : (2 : ℝ) ≤ q v := by exact_mod_cast hq2 v
    have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
    have hr_half : r ≤ 1 / 2 := by
      dsimp [r]
      have hsq : (4 : ℝ) ≤ (q v : ℝ) ^ 2 := by nlinarith
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hgeom := hasSum_geometric_of_lt_one hr_nonneg (hr_half.trans_lt (by norm_num))
    have hcoeff (m : ℕ) : w (q v ^ m) ≤ r ^ m := by
      letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := hfin_res v
      have hb := localPowerSeries_coeff_bound (R := v.adicCompletionIntegers K)
        (W.baseChange (v.adicCompletion K)) m
      rw [local_card_eq_norm v] at hb
      dsimp [w, F, q]
      rw [ofPowerSeries_apply_pow (hq2 v), Nat.cast_pow, ← pow_mul, mul_comm m 3, pow_mul]
      calc
        |(((G v).coeff m : ℤ) : ℝ)| / ((v.asIdeal.absNorm : ℝ) ^ 3) ^ m
            ≤ (2 * (v.asIdeal.absNorm : ℝ)) ^ m / ((v.asIdeal.absNorm : ℝ) ^ 3) ^ m :=
          div_le_div_of_nonneg_right hb (by positivity)
        _ = r ^ m := by
          rw [← div_pow]
          congr 1
          dsimp [r, q]
          field_simp
    have hoff (n : ℕ) (hn : n ∉ Set.range (q v ^ ·)) : w n = 0 := by
      simp [w, F, ofPowerSeries_apply (hq2 v), Function.extend_apply' _ _ _ hn]
    have hinj := Nat.pow_right_injective (hq2 v)
    have hsub : Function.support w ⊆ Set.range (q v ^ ·) := fun n hn ↦ by
      by_contra he; exact hn (hoff n he)
    have hcomp : Summable (w ∘ (q v ^ ·)) :=
      hgeom.summable.of_nonneg_of_le (fun _ ↦ by dsimp [w]; positivity) hcoeff
    have hw := (hinj.summable_iff hoff).mp hcomp
    calc
      ∑ n ∈ S, w n ≤ ∑' n, w n := hw.sum_le_tsum S (fun _ _ ↦ by dsimp [w]; positivity)
      _ = ∑' m : ℕ, w (q v ^ m) := (hinj.tsum_eq hsub).symm
      _ ≤ ∑' m : ℕ, r ^ m := hcomp.tsum_le_tsum hcoeff hgeom.summable
      _ = (1 - r)⁻¹ := hgeom.tsum_eq
      _ ≤ 1 + 4 * ((q v : ℝ) ^ 2)⁻¹ := by
        have h1mr : 1 / 2 ≤ 1 - r := by linarith
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        dsimp [r] at h1mr ⊢
        nlinarith [show 0 ≤ ((q v : ℝ) ^ 2)⁻¹ by positivity]
  let b : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ 4 * ((q v : ℝ) ^ 2)⁻¹
  have hb0 : ∀ v, 0 ≤ b v := fun v ↦ by dsimp [b]; positivity
  have hbsu : Summable b := (prime_norm_sq_summable K).mul_left 4
  have hprod (T : Finset (HeightOneSpectrum (𝓞 K))) :
      ∀ S : Finset ℕ, ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 ≤ ∏ v ∈ T, (1 + b v) := by
    induction T using Finset.induction_on with
    | empty =>
      intro S
      have he (n : ℕ) : |(((1 : ArithmeticFunction ℤ) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 =
          if n = 1 then 1 else 0 := by
        by_cases h : n = 1 <;> simp [h]
      simp_rw [Finset.prod_empty, he]
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    | insert v T hv ih =>
      intro S
      rw [prod_insert hv, prod_insert hv]
      exact boundedSums_mul_three (hloc v) ih S
  have hstab := tendsTo_eulerProduct_ofPowerSeries q G h0
  have heqF : W.LFunction = eulerProduct F := by
    unfold WeierstrassCurve.LFunction localEulerFactor
    simp only [F, q, G, local_card_eq_norm]
  have hB : ∀ S : Finset ℕ, ∑ n ∈ S, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ 3 ≤
      Real.exp (∑' v, b v) := by
    intro S
    rw [heqF]
    obtain ⟨T, hT⟩ := (S.eventually_all.mpr fun n _ ↦ hstab n).exists
    calc
      ∑ n ∈ S, ‖((eulerProduct F n : ℤ) : ℂ)‖ / (n : ℝ) ^ 3
          = ∑ n ∈ S, |(((∏ v ∈ T, F v) n : ℤ) : ℝ)| / (n : ℝ) ^ 3 := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [Complex.norm_intCast, ← hT n hn]
      _ ≤ ∏ v ∈ T, (1 + b v) := hprod T S
      _ ≤ Real.exp (∑ v ∈ T, b v) := Real.prod_one_add_le_exp_sum T hb0
      _ ≤ Real.exp (∑' v, b v) := Real.exp_le_exp.mpr (hbsu.sum_le_tsum T (fun v _ ↦ hb0 v))
  exact summable_of_sum_le (fun n ↦ by positivity) hB

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1475 (via LTS Wiki)
lemma pow_mul_exp_neg_le (k : ℕ) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
    z ^ k * Real.exp (-(b * z)) ≤ ((k : ℝ) / b) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.exp_le_one_iff, mul_nonneg hb.le hz]
  · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hy : 0 ≤ b * z / (k : ℝ) := by positivity
    have hle : b * z / (k : ℝ) ≤ Real.exp (b * z / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (b * z / (k : ℝ))]
    have hp : (b / (k : ℝ)) ^ k * z ^ k ≤ Real.exp (b * z) := by
      calc
        (b / (k : ℝ)) ^ k * z ^ k = (b * z / (k : ℝ)) ^ k := by rw [← mul_pow]; ring_nf
        _ ≤ Real.exp (b * z / (k : ℝ)) ^ k := pow_le_pow_left₀ hy hle k
        _ = Real.exp (b * z) := by
          rw [← Real.exp_nat_mul]
          congr 1; field_simp [hkR.ne']
    have hc : ((k : ℝ) / b) ^ k * (b / (k : ℝ)) ^ k = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hb.ne', div_self hkR.ne', one_pow]
    apply le_of_mul_le_mul_right _ (show 0 < (b / (k : ℝ)) ^ k by positivity)
    rw [hc]
    calc
      z ^ k * Real.exp (-(b * z)) * (b / (k : ℝ)) ^ k
          = ((b / (k : ℝ)) ^ k * z ^ k) * Real.exp (-(b * z)) := by ring
      _ ≤ Real.exp (b * z) * Real.exp (-(b * z)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]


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


end
end GammaMoments

namespace GammaMoments
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

noncomputable def bst (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp z * ∑ j ∈ Finset.range (m+1), (Nat.stirlingSecond (m+1) (j+1) : ℂ) * z^j

lemma bst_chain (m : ℕ) (y z : ℂ) :
    HasDerivAt (fun t => Complex.exp t * bst m (y * Complex.exp t))
      (Complex.exp z * bst (m+1) (y * Complex.exp z)) z := by
  let c (r : ℕ) : ℂ := Nat.stirlingSecond (m+1) r
  have step (x : ℂ) :
      (∑ j ∈ Finset.range (m+1+1), (Nat.stirlingSecond (m+1+1) (j+1) : ℂ) * x^j) =
        (1+x) * (∑ j ∈ Finset.range (m+1), c (j+1) * x^j) +
        ∑ j ∈ Finset.range (m+1), c (j+1) * (j * x^j) := by
    have recu (j : ℕ) : (Nat.stirlingSecond (m+1+1) (j+1) : ℂ) * x^j =
        ((j:ℂ)+1) * c (j+1) * x^j + c j * x^j := by
      rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul]
      simp only [c, Nat.cast_add, Nat.cast_one]
    have drop : (∑ j ∈ Finset.range (m+1+1), ((j:ℂ)+1) * c (j+1) * x^j) =
        ∑ j ∈ Finset.range (m+1), ((j:ℂ)+1) * c (j+1) * x^j := by
      rw [Finset.sum_range_succ]
      simp [c, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (m+1))]
    have shift : (∑ j ∈ Finset.range (m+1+1), c j * x^j) =
        ∑ j ∈ Finset.range (m+1), c (j+1) * x^(j+1) := by
      rw [Finset.sum_range_succ']
      simp [c]
    simp_rw [recu]
    rw [Finset.sum_add_distrib, drop, shift, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let g (t : ℂ) := y * Complex.exp t
  have hg : HasDerivAt g (g z) z := (Complex.hasDerivAt_exp z).const_mul y
  have term (j : ℕ) : HasDerivAt (fun t => c (j+1) * g t ^ j)
      (c (j+1) * (j * g z ^ j)) z := by
    apply HasDerivAt.const_mul
    apply (hg.fun_pow j).congr_deriv
    cases j with
    | zero => simp
    | succ i => simp [pow_succ, mul_assoc]
  have poly := HasDerivAt.fun_sum (u := Finset.range (m+1)) (fun j _ => term j)
  apply ((Complex.hasDerivAt_exp z).fun_mul (hg.cexp.fun_mul poly)).congr_deriv
  unfold bst
  rw [step]
  change Complex.exp z * (Complex.exp (g z) * _) +
    Complex.exp z * (Complex.exp (g z) * g z * _ + Complex.exp (g z) * _) =
    Complex.exp z * (Complex.exp (g z) * ((1+g z) * _ + _))
  ring

/-- On a neighborhood of any point with Re(exp t) > 0, each differentiated kernel
has a uniform inverse-cubic bound in the frequency parameter. -/
lemma moment_bound (m : ℕ) {z : ℂ} (hz : 0 < (Complex.exp z).re) :
    ∃ B : ℝ, ∀ᶠ t : ℂ in 𝓝 z, ∀ y : ℝ, 0 ≤ y →
      ‖Complex.exp t * bst m (-(y : ℂ) * Complex.exp t)‖ * y^3 ≤ B := by
  let b := (Complex.exp z).re / 2
  let L := ‖Complex.exp z‖ + 1
  have hb : 0 < b := half_pos hz
  have hl : 0 < L := by unfold L; positivity
  let c (j : ℕ) : ℝ := Nat.stirlingSecond (m+1) (j+1)
  refine ⟨∑ j ∈ Finset.range (m+1), L * c j * L^j * (((j+3 : ℕ) : ℝ) / b)^(j+3), ?_⟩
  have he : ContinuousAt (fun t => (Complex.exp t).re) z := by fun_prop
  have hn : ContinuousAt (fun t => ‖Complex.exp t‖) z := by fun_prop
  filter_upwards [he.eventually (Ioi_mem_nhds (show b < (Complex.exp z).re by
      unfold b; linarith)), hn.eventually (Iio_mem_nhds (show ‖Complex.exp z‖ < L by
      unfold L; linarith))] with t ht ht'
  change b < (Complex.exp t).re at ht
  change ‖Complex.exp t‖ < L at ht'
  intro y hy
  rw [bst, ← mul_assoc, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ y^3)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hy, Complex.norm_natCast, Complex.norm_exp
    (-(y : ℂ) * Complex.exp t), neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ = ‖Complex.exp t‖ * c j * ‖Complex.exp t‖^j *
        (y^(j+3) * Real.exp (-(y * (Complex.exp t).re))) := by
      unfold c
      rw [mul_pow, pow_add]
      ring
    _ ≤ L * c j * L^j * (y^(j+3) * Real.exp (-(b*y))) := by
      have hc : 0 ≤ c j := by unfold c; positivity
      have hex : Real.exp (-(y * (Complex.exp t).re)) ≤ Real.exp (-(b*y)) :=
        Real.exp_le_exp.mpr (neg_le_neg (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left ht.le hy))
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right ht'.le hc)
        (pow_le_pow_left₀ (norm_nonneg _) ht'.le j) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hex (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le _ hy hb) (by unfold c; positivity)

variable {d : ℕ}

def wt (a : ℕ → ℂ) (c : ℝ) (m : ℕ) (z : ℂ) (p : ℕ × (Fin d → ℝ)) : ℂ :=
  (a p.1 * (Real.exp (-(∑ i, Real.exp (p.2 i))) : ℂ)) *
    (Complex.exp z * bst m (-((c * p.1 * Real.exp (-(∑ i, p.2 i)) : ℝ) : ℂ) * Complex.exp z))

def μd (d : ℕ) : Measure (ℕ × (Fin d → ℝ)) := Measure.count.prod volume
def mom (d : ℕ) (a : ℕ → ℂ) (c : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  ∫ p, wt a c m z p ∂μd d

variable {a : ℕ → ℂ} {c : ℝ} (ha0 : a 0 = 0)
  (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^3)) (hc : 0 < c)

lemma wt_cont (a : ℕ → ℂ) (c : ℝ) (m : ℕ) (z : ℂ) :
    Continuous (wt (d := d) a c m z) := by
  have ha : Continuous a := continuous_of_discreteTopology
  unfold wt bst
  fun_prop

include ha0 ha hc in
lemma wt_dom (d m : ℕ) {z : ℂ} (hz : 0 < (Complex.exp z).re) :
    ∃ B : ℕ × (Fin d → ℝ) → ℝ, Integrable B (μd d) ∧
      ∀ᶠ t : ℂ in 𝓝 z, ∀ p, ‖wt a c m t p‖ ≤ B p := by
  obtain ⟨C, hC⟩ := moment_bound m hz
  let G (u : Fin d → ℝ) := ∏ i, (Real.exp (3 * u i) * Real.exp (-Real.exp (u i)))
  have hG : Integrable G := by
    exact Integrable.fintype_prod (f := fun (_ : Fin d) (u : ℝ) =>
      Real.exp (3*u) * Real.exp (-Real.exp u))
      fun _ => integrable_rexp_mul_exp_neg_exp (by norm_num)
  have hA : Integrable (fun n : ℕ => ‖a n‖ / (n : ℝ)^3) Measure.count :=
    integrable_count_iff.mpr ha.norm
  refine ⟨_, (hA.mul_prod hG).mul_const (C / c^3), ?_⟩
  filter_upwards [hC] with t ht
  rintro ⟨n,u⟩
  by_cases hn : n = 0
  · simp [hn, wt, ha0]
  let S := ∑ i, u i
  let V := ∑ i, Real.exp (u i)
  let y := c * n * Real.exp (-S)
  have hy : 0 < y := by unfold y; positivity
  have hg : G u = Real.exp S ^ 3 * Real.exp (-V) := by
    unfold G S V
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Finset.mul_sum,
      Finset.sum_neg_distrib]
    congr 1
    simpa using Real.exp_nat_mul (∑ i, u i) 3
  change ‖(a n * (Real.exp (-V) : ℂ)) *
      (Complex.exp t * bst m (-(y : ℂ) * Complex.exp t))‖ ≤
      ‖a n‖ / (n : ℝ)^3 * G u * (C / c^3)
  rw [hg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < y^3)).mpr (ht y hy.le))
    (by positivity : 0 ≤ ‖a n‖ * Real.exp (-V))).trans ?_
  apply le_of_eq
  unfold y
  rw [Real.exp_neg S]
  field_simp

include ha0 ha hc in
lemma wt_int (d m : ℕ) {z : ℂ} (hz : 0 < (Complex.exp z).re) :
    Integrable (wt a c m z) (μd d) := by
  obtain ⟨B, hB, h⟩ := wt_dom ha0 ha hc d m hz
  exact hB.mono' (wt_cont a c m z).aestronglyMeasurable (ae_of_all _ h.self_of_nhds)

include ha0 ha hc in
lemma mom_deriv (d m : ℕ) {z : ℂ} (hz : 0 < (Complex.exp z).re) :
    HasDerivAt (mom d a c m) (mom d a c (m+1) z) z := by
  obtain ⟨B, hB, h⟩ := wt_dom ha0 ha hc d (m+1) hz
  let s := {t : ℂ | ∀ p, ‖wt a c (m+1) t p‖ ≤ B p}
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := wt a c m) (F' := wt a c (m+1)) (show s ∈ 𝓝 z from h)
    (Eventually.of_forall fun t => (wt_cont a c m t).aestronglyMeasurable)
    (wt_int ha0 ha hc d m hz) (wt_cont a c (m+1) z).aestronglyMeasurable
    (ae_of_all _ fun p t ht => ht p) hB (ae_of_all _ fun p t _ => ?_)).2
  exact (bst_chain m _ t).const_mul _

include ha0 ha hc in
lemma mom_expansion (d m : ℕ) {z : ℂ} (hz : 0 < (Complex.exp z).re) :
    mom d a c m z = ∑' n : ℕ, ∫ u : Fin d → ℝ, wt a c m z (n,u) := by
  have hi := wt_int ha0 ha hc d m hz
  unfold mom μd
  rw [integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp [measureReal_def]

lemma exp_real_pos (t : ℝ) : 0 < (Complex.exp (t : ℂ)).re := by
  rw [← Complex.ofReal_exp, Complex.ofReal_re]
  exact Real.exp_pos _

include ha0 ha hc in
lemma mom_real (d : ℕ) (t : ℝ) :
    mom d a c 0 t = (Real.exp t : ℂ) * ∑' n : ℕ, a n *
      (((∫ u : Fin d → ℝ, Real.exp (-(c * n * Real.exp t * Real.exp (-(∑ i, u i)) +
        ∑ i, Real.exp (u i)))) : ℝ) : ℂ) := by
  rw [mom_expansion ha0 ha hc d 0 (exp_real_pos t), ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [wt, bst, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.stirlingSecond_self, Nat.cast_one, pow_zero, mul_one, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
  rw [neg_add_rev, Complex.exp_add]
  ring_nf

include ha0 ha hc in
lemma mom_zero (d m : ℕ) :
    mom d a c m 0 = ∑' n : ℕ, a n *
      ((∫ u : Fin d → ℝ, let y := c * n * Real.exp (-(∑ i, u i))
        Real.exp (-(y + ∑ i, Real.exp (u i))) *
          (∑ j ∈ Finset.range (m+1), (Nat.stirlingSecond (m+1) (j+1) : ℝ) * (-y)^j)) : ℂ) := by
  rw [mom_expansion ha0 ha hc d m (by simp)]
  apply tsum_congr
  intro n
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [wt, bst, Complex.exp_zero, one_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_neg, Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  rw [neg_add_rev, Complex.exp_add]
  ring

def region := {t : ℂ | 0 < (Complex.exp t).re}

lemma region_open : IsOpen region :=
  isOpen_lt continuous_const (by fun_prop : Continuous (fun t => (Complex.exp t).re))

include ha0 ha hc in
lemma mom_differentiable (d : ℕ) : DifferentiableOn ℂ (mom d a c 0) region :=
  fun _ hz => (mom_deriv ha0 ha hc d 0 hz).differentiableAt.differentiableWithinAt

include ha0 ha hc in
lemma mom_at_zero (d m : ℕ) :
    iteratedDeriv m (mom d a c 0) 0 = mom d a c m 0 := by
  suffices h : ∀ k : ℕ, iteratedDeriv m (mom d a c k) 0 = mom d a c (k+m) 0 by
    simpa using h 0
  intro k
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have he : deriv (mom d a c k) =ᶠ[𝓝 0] mom d a c (k+1) := by
      filter_upwards [region_open.mem_nhds (show (0:ℂ) ∈ region by simp [region])] with t ht
      exact (mom_deriv ha0 ha hc d k ht).deriv
    rw [he.iteratedDeriv_eq, ih, show k + 1 + m = k + (m+1) by omega]

/-- For any Dirichlet coefficients absolutely summable at 3 and vanishing at zero,
the log-rescaled gamma-kernel transform is real analytic with these Stirling moments. -/
theorem analytic_moments (d : ℕ) {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^3)) :
    let W := fun x : ℝ => ∫ u : Fin d → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let g := fun (c t : ℝ) => (Real.exp t : ℂ) * ∑' n : ℕ, a n * (W (c * n * Real.exp t) : ℂ)
    let A := fun (c : ℝ) (m : ℕ) =>
      ∑' n : ℕ, a n *
        ((∫ u : Fin d → ℝ,
          let y := c * n * Real.exp (-(∑ i, u i))
          Real.exp (-(y + ∑ i, Real.exp (u i))) *
            (∑ j ∈ Finset.range (m+1), (Nat.stirlingSecond (m+1) (j+1) : ℝ) * (-y)^j)) : ℂ) /
          (m.factorial : ℂ)
    ∀ c : ℝ, 0 < c → (∀ t : ℝ, AnalyticAt ℝ (g c) t) ∧
      ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun m : ℕ => A c m * (t : ℂ)^m) (g c t) := by
  intro W g A c hc
  have hd := mom_differentiable ha0 ha hc d
  have hg : g c = (mom d a c 0) ∘ Complex.ofRealCLM := by
    funext t
    exact (mom_real ha0 ha hc d t).symm
  have hA (m : ℕ) : A c m = iteratedDeriv m (mom d a c 0) 0 / (m.factorial : ℂ) := by
    rw [mom_at_zero ha0 ha hc d m, mom_zero ha0 ha hc d m]
    dsimp only [A]
    rw [tsum_div_const]
  rw [hg]
  constructor
  · intro t
    have han : AnalyticAt ℂ (mom d a c 0) (t : ℂ) :=
      hd.analyticAt (region_open.mem_nhds (exp_real_pos t))
    exact (han.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
  · obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
      (region_open.mem_nhds (show (0:ℂ) ∈ region by simp [region]))
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ))
    filter_upwards [ht (Metric.ball_mem_nhds (0:ℂ) hr)] with t h
    change (t : ℂ) ∈ Metric.ball 0 r at h
    have hs := Complex.hasSum_taylorSeries_on_ball (hd.mono hr') h
    have he (m : ℕ) : A c m * (t : ℂ)^m =
        (m.factorial : ℂ)⁻¹ • ((t : ℂ) - 0)^m • iteratedDeriv m (mom d a c 0) 0 := by
      rw [hA, sub_zero, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [he]
    exact hs

end
end GammaMoments

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro K _ _ _ E _ _
  exact GammaMoments.analytic_moments (Module.finrank ℚ K - 1)
    (a := fun n => (E.LFunction n : ℂ)) (by simp) (GammaMoments.lFunction_summable_three K E)
