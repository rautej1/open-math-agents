import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R1
import Mathlib

/-!
# Large-argument decay for the number-field theta series

For degree d ≥ 2, any integer k ≥ 3 and any 0 < r < d/2, we obtain
a bound B y^(-k) exp(-r y^(1/d)) for y ≥ 1. The proof retains the joint
scale (ny)^(1/d) of the archimedean kernel long enough to absorb both
the n^3 from absolute Dirichlet convergence and the power y^k.
The target takes k = 3 and r = d/4, dropping one power of y at the end.
-/

-- Credit: @rautej1
-- Large-argument theta estimate for the reciprocal theta reduction by @theopavlove.
-- The local arithmetic, Gaussian majorant, and scalar exponential estimate below
-- are due to @csjune. The source of each reused lemma is recorded inline.

namespace ThetaTail
open MeasureTheory Finset Set Filter Asymptotics Complex ArithmeticFunction WeierstrassCurve
  NumberField IsDedekindDomain Polynomial
open scoped MatrixGroups ModularForm Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L869-L889 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L891-L917 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L919-L974 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L976-L1009 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1011-L1021 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1023-L1070 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1072-L1075 (via LTS Wiki)
lemma local_card_eq_norm {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  obtain ⟨e⟩ := adicCompletionIntegers_residueField_equiv v
  exact Nat.card_congr e.symm.toEquiv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1077-L1114 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1116-L1153 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1155-L1262 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1264-L1304 (via LTS Wiki)
lemma amgm_exp_lower (m : ℕ) {t : ℝ} (ht : 0 < t) (u : Fin m → ℝ) :
    ((m + 1 : ℕ) : ℝ) * t ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤
      t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let s : ℝ := Real.log t / d
  have hes : Real.exp s = t ^ (1 / d) := by
    rw [Real.rpow_def_of_pos ht]
    congr 1; dsimp [s]; ring
  have hms : Real.exp ((m + 1 : ℝ) * s) = t := by
    have : (m + 1 : ℝ) * s = Real.log t := by
      dsimp [s, d]; push_cast; field_simp [hd.ne']
    rw [this, Real.exp_log ht]
  have h0 : Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i) ≤ t * Real.exp (-(∑ i, u i)) := by
    have hlin := Real.add_one_le_exp ((m : ℝ) * s - ∑ i, u i)
    calc
      Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i)
          = Real.exp s * (((m : ℝ) * s - ∑ i, u i) + 1) := by ring
      _ ≤ Real.exp s * Real.exp ((m : ℝ) * s - ∑ i, u i) :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
      _ = Real.exp ((m + 1 : ℝ) * s) * Real.exp (-(∑ i, u i)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = t * Real.exp (-(∑ i, u i)) := by rw [hms]
  have hi : ∀ i : Fin m, Real.exp s * (1 + u i - s) ≤ Real.exp (u i) := by
    intro i
    have hlin := Real.add_one_le_exp (u i - s)
    calc
      Real.exp s * (1 + u i - s) = Real.exp s * ((u i - s) + 1) := by ring
      _ ≤ Real.exp s * Real.exp (u i - s) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
      _ = Real.exp (u i) := by rw [← Real.exp_add]; congr 1; ring
  have hsum : ∑ i : Fin m, Real.exp s * (1 + u i - s) ≤ ∑ i : Fin m, Real.exp (u i) :=
    Finset.sum_le_sum fun i _ ↦ hi i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
  rw [show t ^ (1 / ((m + 1 : ℕ) : ℝ)) = Real.exp s from hes.symm]
  have hcomb := add_le_add h0 hsum
  calc
    ((m + 1 : ℕ) : ℝ) * Real.exp s
        = Real.exp s * (1 + (m : ℝ) * s - ∑ i, u i) +
            Real.exp s * ((m : ℝ) + ∑ i, u i - (m : ℝ) * s) := by push_cast; ring
    _ ≤ t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := hcomb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1306-L1370 (via LTS Wiki)
lemma phi_one_coord_sq_le {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) (j : Fin m) :
    (u j) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hexp_ge : Real.exp (|u j| / (m : ℝ)) ≤ Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
    rcases le_total 0 (u j) with huj | huj
    · rw [abs_of_nonneg huj]
      have hdiv : u j / (m : ℝ) ≤ u j := div_le_self huj hmR
      have h1 : Real.exp (u j / (m : ℝ)) ≤ Real.exp (u j) := Real.exp_le_exp.mpr hdiv
      have h2 : Real.exp (u j) ≤ ∑ i, Real.exp (u i) :=
        Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (u i)).le) (Finset.mem_univ j)
      linarith [Real.exp_pos (-(∑ i, u i))]
    · rw [abs_of_nonpos huj]
      let s : ℝ := -(u j) / (m : ℝ)
      have hms : (m : ℝ) * s = -(u j) := by dsimp [s]; field_simp [hm0.ne']
      have hsum_split : ∑ i : Fin m, u i = u j + ∑ i ∈ Finset.univ.erase j, u i :=
        (Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)).symm
      have h0 : Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) ≤
          Real.exp (-(∑ i, u i)) := by
        have hlin := Real.add_one_le_exp (((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i)
        calc
          Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i)
              = Real.exp s * ((((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) + 1) := by ring
          _ ≤ Real.exp s * Real.exp (((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) :=
              mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
          _ = Real.exp (-(∑ i, u i)) := by
              rw [← Real.exp_add, hsum_split]
              congr 1
              linarith [hms]
      have hi : ∀ i ∈ Finset.univ.erase j, Real.exp s * (1 + u i - s) ≤ Real.exp (u i) := by
        intro i _
        have hlin := Real.add_one_le_exp (u i - s)
        calc
          Real.exp s * (1 + u i - s) = Real.exp s * ((u i - s) + 1) := by ring
          _ ≤ Real.exp s * Real.exp (u i - s) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos s).le
          _ = Real.exp (u i) := by rw [← Real.exp_add]; congr 1; ring
      have herase := Finset.sum_le_sum hi
      have hcard : ((Finset.univ.erase j : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        simpa using Nat.cast_sub hm
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, hcard] at herase
      have hle_sum : ∑ i ∈ Finset.univ.erase j, Real.exp (u i) ≤ ∑ i : Fin m, Real.exp (u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
          (fun i _ _ ↦ (Real.exp_pos (u i)).le)
      have hcomb : (m : ℝ) * Real.exp s ≤ Real.exp (-(∑ i, u i)) + ∑ i : Fin m, Real.exp (u i) := by
        have hadd := add_le_add h0 (herase.trans hle_sum)
        calc
          (m : ℝ) * Real.exp s = Real.exp s * (1 + ((m : ℝ) - 1) * s - ∑ i ∈ Finset.univ.erase j, u i) +
              Real.exp s * ((m : ℝ) - 1 + ∑ i ∈ Finset.univ.erase j, u i - ((m : ℝ) - 1) * s) := by ring
          _ ≤ _ := hadd
      have h1m : Real.exp s ≤ (m : ℝ) * Real.exp s :=
        le_mul_of_one_le_left (Real.exp_pos s).le hmR
      exact h1m.trans hcomb
  have hsq : (u j) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ Real.exp (|u j| / (m : ℝ)) := by
    have hn : 0 ≤ |u j| / (2 * (m : ℝ)) := by positivity
    have hle : |u j| / (2 * (m : ℝ)) ≤ Real.exp (|u j| / (2 * (m : ℝ))) := by
      linarith [Real.add_one_le_exp (|u j| / (2 * (m : ℝ)))]
    calc
      (u j) ^ 2 / (4 * (m : ℝ) ^ 2) = (|u j| / (2 * (m : ℝ))) ^ 2 := by
        rw [div_pow, sq_abs]; ring
      _ ≤ Real.exp (|u j| / (2 * (m : ℝ))) ^ 2 := pow_le_pow_left₀ hn hle 2
      _ = Real.exp (|u j| / (m : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact hsq.trans hexp_ge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1372-L1384 (via LTS Wiki)
lemma phi_one_sum_sq_le {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) :
    ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3) ≤
      Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ phi_one_coord_sq_le hm u j
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div] at hsum
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  calc
    ∑ j : Fin m, (u j) ^ 2 = ((∑ j : Fin m, (u j) ^ 2) / (4 * (m : ℝ) ^ 2)) * (4 * (m : ℝ) ^ 2) := by
      field_simp [hm0.ne']
    _ ≤ ((m : ℝ) * (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) * (4 * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = (Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)) * (4 * (m : ℝ) ^ 3) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1386-L1431 (via LTS Wiki)
lemma kernel_bound_multidim {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    ‖∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))‖ ≤
      ((∫ y : ℝ, Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * y ^ 2)) ^ m) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) / 2) * t ^ (1 / ((m + 1 : ℕ) : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < 1 / (8 * (m : ℝ) ^ 3) := by positivity
  let f : (Fin m → ℝ) → ℝ :=
    fun u ↦ Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let g1 : ℝ → ℝ := fun y ↦ Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * y ^ 2)
  let g : (Fin m → ℝ) → ℝ := fun u ↦ ∏ j : Fin m, g1 (u j)
  have hg1 : Integrable g1 := integrable_exp_neg_mul_sq hc
  have hg : Integrable g := Integrable.fintype_prod (f := fun _ y ↦ g1 y) (fun _ ↦ hg1)
  let E_decay : ℝ := Real.exp (-(((m + 1 : ℕ) : ℝ) / 2) * t ^ (1 / ((m + 1 : ℕ) : ℝ)))
  have hmajor : ∀ u : Fin m → ℝ, f u ≤ E_decay * g u := by
    intro u
    have ht_pos : 0 < t := by linarith
    have ham := amgm_exp_lower m ht_pos u
    have hphi1 : Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) ≤
        t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
      have : 1 * Real.exp (-(∑ i, u i)) ≤ t * Real.exp (-(∑ i, u i)) :=
        mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
      linarith
    have hsq := (phi_one_sum_sq_le hm u).trans hphi1
    have hg_eq : g u = Real.exp (-(∑ j : Fin m, (1 / (8 * (m : ℝ) ^ 3)) * (u j) ^ 2)) := by
      dsimp [g, g1]
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    dsimp [f, E_decay]
    rw [hg_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq' : ∑ j : Fin m, (1 / (8 * (m : ℝ) ^ 3)) * (u j) ^ 2 =
        (1 / 2) * ∑ j : Fin m, (u j) ^ 2 / (4 * (m : ℝ) ^ 3) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq']
    linarith
  have hgp : Integrable (fun u ↦ E_decay * g u) := hg.const_mul E_decay
  have hfn : ∀ u, 0 ≤ f u := fun _ ↦ (Real.exp_pos _).le
  have hf : Integrable f := hgp.mono' (by dsimp [f]; fun_prop) (Eventually.of_forall fun u ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn u)]
    exact hmajor u)
  change ‖∫ u, f u‖ ≤ ((∫ y, g1 y) ^ m) * E_decay
  have hprod_int : ∫ u : Fin m → ℝ, g u = (∫ y : ℝ, g1 y) ^ m := by
    simpa [g, Fintype.card_fin] using integral_fintype_prod_volume_eq_pow (ι := Fin m) g1
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hfn), mul_comm, ← hprod_int,
    ← integral_const_mul]
  exact integral_mono hf hgp hmajor

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2.R2.lean#L1475-L1499 (via LTS Wiki)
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

/-- Retaining the joint scale is useful here. Pay for both powers of the
coefficient index and powers of the real argument out of *one* part of
the exponential. The other part may keep any rate below the input rate. -/
lemma absorb {d k : ℕ} (hd : 0 < d) (hk : 3 ≤ k)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {n y : ℝ} (hn : 1 ≤ n) (hy : 1 ≤ y) :
    n ^ 3 * y ^ k * Real.exp (-(s + r) * (n * y) ^ (1 / (d : ℝ))) ≤
      (((d * k : ℕ) : ℝ) / s) ^ (d * k) * Real.exp (-r * y ^ (1 / (d : ℝ))) := by
  let z := (n * y) ^ (1 / (d : ℝ))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' := zero_le_one.trans hn
  have hy' := zero_le_one.trans hy
  have hz : 0 ≤ z := Real.rpow_nonneg (mul_nonneg hn' hy') _
  have hzpow : z ^ d = n * y := by
    unfold z
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hn' hy'),
      one_div_mul_cancel (ne_of_gt hd'), Real.rpow_one]
  have hpoly : n ^ 3 * y ^ k ≤ z ^ (d * k) := by
    rw [pow_mul, hzpow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn hk) (pow_nonneg hy' _)
  have he : Real.exp (-(s + r) * z) ≤ Real.exp (-(s * z)) * Real.exp (-r * y ^ (1 / (d : ℝ))) := by
    have hzy : y ^ (1 / (d : ℝ)) ≤ z :=
      Real.rpow_le_rpow hy' (le_mul_of_one_le_left hy' hn) (by positivity)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hzy hr.le]
  calc
    _ ≤ z ^ (d * k) * (Real.exp (-(s * z)) * Real.exp (-r * y ^ (1 / (d : ℝ)))) :=
      mul_le_mul hpoly he (Real.exp_pos _).le (pow_nonneg hz _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le _ hz hs) (Real.exp_pos _).le

/-- Uniform power savings with the same positive stretched exponent for
every prescribed k. The input need only have a finite third Dirichlet moment. -/
lemma theta_tail {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ 3) {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) (hk : 3 ≤ k) (r : ℝ) (hr : 0 < r) (hr' : r < ((m+1 : ℕ) : ℝ) / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 1 ≤ y →
      ‖∑' n : ℕ, a n * ((∫ u : Fin m → ℝ,
        Real.exp (-((n : ℝ) * y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)‖ ≤
        (B / y ^ k) * Real.exp (-r * y ^ (1 / ((m+1 : ℕ) : ℝ))) := by
  let d := m + 1
  let s := (d : ℝ) / 2 - r
  have hs : 0 < s := sub_pos.mpr hr'
  let G := (∫ t : ℝ, Real.exp (-(1 / (8 * (m : ℝ) ^ 3)) * t ^ 2)) ^ m
  have hG : 0 ≤ G := pow_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) m
  let C := (((d * k : ℕ) : ℝ) / s) ^ (d * k)
  have hC : 0 ≤ C := by unfold C; positivity
  let v : ℕ → ℝ := fun n => ‖a n‖ / (n : ℝ) ^ 3
  have hv (n) : 0 ≤ v n := by unfold v; positivity
  refine ⟨(∑' n, v n) * (G * C), mul_nonneg (tsum_nonneg hv) (mul_nonneg hG hC), ?_⟩
  intro y hy
  have hy' : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let X := Real.exp (-r * y ^ (1 / (d : ℝ)))
  let term (n : ℕ) := a n * ((∫ u : Fin m → ℝ,
      Real.exp (-((n : ℝ) * y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) : ℝ) : ℂ)
  have hmajor (n : ℕ) : ‖term n‖ ≤ v n * (G * C * X / y ^ k) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term, ha0, v]
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hw := kernel_bound_multidim hm (one_le_mul_of_one_le_of_one_le hn' hy)
    let e := Real.exp (-((d : ℝ) / 2) * ((n : ℝ) * y) ^ (1 / (d : ℝ)))
    have hdecay : (n : ℝ)^3 * y^k * e ≤ C * X := by
      have hh := absorb (show 0 < d from Nat.succ_pos _) hk hr hs hn' hy
      rw [show s + r = (d : ℝ) / 2 from sub_add_cancel _ _] at hh
      exact hh
    have hvn : ‖a n‖ = v n * (n : ℝ)^3 :=
      (div_mul_cancel₀ _ (by positivity : (n : ℝ)^3 ≠ 0)).symm
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < y ^ k)]
    unfold term
    rw [norm_mul, Complex.norm_real, hvn]
    calc
      _ ≤ v n * (n : ℝ)^3 * (G * e) * y ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
          (mul_nonneg (hv n) (by positivity))) (by positivity)
      _ = v n * G * ((n : ℝ)^3 * y^k * e) := by ring
      _ ≤ v n * G * (C * X) := mul_le_mul_of_nonneg_left hdecay (mul_nonneg (hv n) hG)
      _ = _ := by ring
  have hsum : Summable (fun n => v n * (G * C * X / y ^ k)) := ha.mul_right _
  have hnorm := hsum.of_nonneg_of_le (fun n => norm_nonneg (term n)) hmajor
  calc
    ‖∑' n, term n‖ ≤ ∑' n, ‖term n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, v n * (G * C * X / y ^ k) := hnorm.tsum_le_tsum hmajor hsum
    _ = ((∑' n, v n) * (G * C) / y ^ k) * X := by rw [tsum_mul_right]; ring

end ThetaTail

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R1.H1 := by
  intro K _ _ _ E _ hd
  let m := Module.finrank ℚ K - 1
  have hm : 1 ≤ m := by unfold m; omega
  let d : ℝ := ((m + 1 : ℕ) : ℝ)
  have hd' : 0 < d := by unfold d; positivity
  have h₀ : (fun n : ℕ => (E.LFunction n : ℂ)) 0 = 0 := by
    change ((E.LFunction 0 : ℤ) : ℂ) = 0
    rw [ArithmeticFunction.map_zero, Int.cast_zero]
  obtain ⟨B, hB, h⟩ := ThetaTail.theta_tail h₀
    (ThetaTail.lFunction_summable_three K E) hm 3 le_rfl (d/4)
    (by positivity) (show d/4 < d/2 by linarith)
  refine ⟨B, d/4, 1/d, hB, by positivity, by positivity, ?_⟩
  intro y hy
  exact (h y hy).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hB (by positivity : 0 < y^2)
      (pow_le_pow_right₀ hy (by decide : 2 ≤ 3))) (Real.exp_pos _).le)
