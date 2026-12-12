import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R1.H2.R1
-- Credit: @rautej1

/-!
# Detecting positive spectrum via the weight-zero OPE

H1 is a measure-theoretic lemma, proved separately at
https://lefttoask.com/contribute/8d5dc98746272328db8b .

H2 asks for agreement between two Euclidean pairs of zero fields.
The two representatives give exactly the same reconstructed label
by linearity. The definition of correlation itself, however, takes
graded tags, so agreement is a genuine remaining hypothesis. It
suffices to have it along arbitrarily short time-axis separations in
the selected phase if the centered trace vanishes.

Absence of positive energy implies vacuum collapse, then the centered
trace vanishes by faithfulness. The order-zero OPE bounds the second
representative by O(1/r), even with all spectator slots absent in an
arbitrary enumeration. After multiplying by r^8 log^2(1/r) this tends
to zero, whereas the first representative has positive limiting
amplitude. The original hierarchy, integer gap witness and every
other input are preserved.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology InnerProductSpace Classical

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1_H2_R1


/-- A general Fourier detection lemma. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (t : E → ℝ), (∀ᵐ p ∂μ, p = 0 ∨ 0 < t p) →
    ∀ x : E, charFun μ x ≠ charFun μ 0 →
    ∃ m : ℕ, μ {p | 0 < t p ∧ t p < (m : ℝ) + 1} ≠ 0

/-- Weak agreement of two names for the zero field. Only a sequence
approaching coincidence is needed, and only in the selected phase. -/
def H2 : Prop :=
  ∀ {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    T.centeredTrace = 0 →
    ∃ᶠ r : ℝ in 𝓝[>] 0,
      T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4, 0⟩) (Hierarchy.timePair r) =
      T.correlation (some T.selected) (fun _ : Fin 2 => ⟨0, 0⟩) (Hierarchy.timePair r)

-- The spectral argument is related to Efim S. Markov's vacuum collapse lemma
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1.lean#L127-L161 (via LTS Wiki)
-- Here we work directly with the individual scalar measures, without a
-- disjoint union of operator-valued spectral shells.
lemma zero_diagonal {H : YangMills.HilbertSpace} (D : EnergyMomentumMeasure H)
    {A : Set Spacetime} (hA : MeasurableSet A) (hz : D.projection A = 0)
    (v : H.carrier) : D.diagonal v A = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply Complex.ofReal_eq_zero.mp
  rw [D.diagonalIdentity hA, hz, zero_apply, inner_zero_right]

lemma collapse (detect : H1) {H : YangMills.HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hw : W.W0)
    (hz : ∀ m : ℕ, W.energyMomentum.projection
      {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (v : H.carrier) : ∃ c : ℂ, c • W.fields.vacuum.val = v := by
  have ht : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  have hs : Continuous spatial := by unfold spatial; fun_prop
  have hcone : ∀ᵐ p ∂(W.energyMomentum.diagonal v), p ∈ forwardCone := by
    rw [ae_iff]
    exact zero_diagonal W.energyMomentum (measurableSet_le hs.norm.measurable
      ht.measurable).compl hw.positiveEnergy v
  have hsupport : ∀ᵐ p ∂(W.energyMomentum.diagonal v), p = 0 ∨ 0 < time p := by
    filter_upwards [hcone] with p hp
    change ‖spatial p‖ ≤ time p at hp
    by_cases h : 0 < time p
    · exact Or.inr h
    have e : spatial p = 0 := norm_le_zero_iff.mp (hp.trans (le_of_not_gt h))
    have et : time p = 0 := le_antisymm (le_of_not_gt h) ((norm_nonneg _).trans hp)
    left
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact et
    · exact congrArg (fun z : Space => z j) e
  apply hw.uniqueVacuum
  intro x
  have hchar : charFun (W.energyMomentum.diagonal v) x =
      charFun (W.energyMomentum.diagonal v) 0 := by
    by_contra hn
    obtain ⟨m, hm⟩ := detect Spacetime _ time hsupport x hn
    exact hm (zero_diagonal W.energyMomentum
      ((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const)).measurableSet (hz m) v)
  rw [hw.spectralRepresentation, hw.spectralRepresentation,
    W.translations.identity, ContinuousLinearMap.id_apply] at hchar
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
    ← inner_conj_symm (W.translations.operator x v) v, hchar, inner_self_eq_norm_sq_to_K,
    W.translations.unitary x v]
  simp

/-- Faithfulness upgrades vacuum collapse to an assertion about the actual
vector in the filtered field space, not just its matrix elements. -/
lemma trace_eq_zero (detect : H1) {g : GaugeGroup} {C : WilsonFamily g}
    {order : ℕ → ℕ} (T : Hierarchy C) (h : T.Properties order)
    (hz : ∀ m : ℕ, T.theory.energyMomentum.projection
      {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0) : T.centeredTrace = 0 := by
  have hv := collapse detect T.theory h.reconstruction.wightman.w0 hz
  let W := T.theory.fields
  let l := T.toLabel 4 T.centeredTrace
  suffices hl : l = 0 from h.reconstruction.injective 4 (hl.trans (map_zero _).symm)
  by_contra hne
  obtain ⟨f, hf⟩ := h.reconstruction.faithful l hne
  have hzv : W.field l f W.vacuum = 0 := by
    obtain ⟨a, ha⟩ := hv (W.field l f W.vacuum).val
    apply Subtype.ext
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = inner ℂ (a • W.vacuum.val) (W.field l f W.vacuum).val := by rw [ha]
      _ = 0 := by rw [inner_smul_left, show inner ℂ W.vacuum.val
          (W.field l f W.vacuum).val = 0 from h.nonfree.centered f, mul_zero]
  apply hf
  apply LinearMap.ext
  intro v
  obtain ⟨a, ha⟩ := hv v.val
  have e : a • W.vacuum = v := Subtype.ext ha
  change W.field l f v = 0
  rw [← e, map_smul, hzv, smul_zero]


lemma pair_within {r : ℝ} (hr : 0 < r) :
    Hierarchy.Within r 1 1 (Hierarchy.timePair r).ofLp 0 := by
  have e₀ : Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) 0 = -(r/2) := rfl
  have e₁ : Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) 1 = r/2 := rfl
  constructor
  · intro i
    rw [sub_zero, one_mul, ← sq_le_sq₀ (norm_nonneg _) hr.le]
    fin_cases i <;>
      norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Hierarchy.timePair,
        Real.norm_eq_abs, sq_abs, Fin.snoc, e₀, e₁] <;> nlinarith
  · intro i j h
    rw [one_mul, ← sq_le_sq₀ hr.le (norm_nonneg _)]
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | skip
    all_goals
      norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Hierarchy.timePair,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.snoc, e₀, e₁] <;> nlinarith


lemma reorder {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (h : T.Reconstructed)
    {m n : ℕ} (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n)
    (e : Fin m ≃ Fin n) (s : Option T.Character) :
    T.correlation s (a ∘ e) (WithLp.toLp 2 (x.ofLp ∘ e)) = T.correlation s a x := by
  have hcard : m = n := by simpa using Fintype.card_congr e
  subst m
  exact h.permutation s a x hx e

lemma grouped_pair {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (h : T.Reconstructed) (a : Fin 2 → T.Tag) (b : Empty → T.Tag)
    (y : Empty → Spacetime) (s : Option T.Character) {r : ℝ} (hr : 0 < r) :
    T.grouped s a (Hierarchy.timePair r).ofLp b y = T.correlation s a (Hierarchy.timePair r) := by
  have hx : Hierarchy.timePair r ∈ WilsonFamily.separated 2 := by
    intro i j he
    by_contra hn
    have d := (pair_within hr).2 i j hn
    rw [he, sub_self, norm_zero, one_mul] at d
    exact hr.not_ge d
  let e := (Fintype.equivFin (Fin 2 ⊕ Empty)).symm.trans (Equiv.sumEmpty (Fin 2) Empty)
  rw [← reorder T h a _ hx e s]
  have z {B : Type} (f : Fin 2 → B) (q : Empty → B) :
      Sum.elim f q = f ∘ (Equiv.sumEmpty (Fin 2) Empty) := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact i.elim
  unfold Hierarchy.grouped
  rw [z a b, z _ y]
  rfl


/-- The order-zero OPE and the coefficient bound with epsilon one control
a whole two-point function of grade zero, including the remainder. -/
lemma low_pair_bound {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (h : T.Properties order) (a : Fin 2 → T.Tag) (hw : T.weight a = 0)
    (s : Option T.Character) :
    ∃ A : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      r * ‖T.correlation s a (Hierarchy.timePair r)‖ ≤ A := by
  let b : Empty → T.Tag := fun i => i.elim
  let y : Empty → Spacetime := fun _ => 0
  have clear : Hierarchy.Clear (0 : Spacetime) y 1 :=
    ⟨by intro i; exact i.elim, by intro i; exact i.elim⟩
  let F : T.Channel 0 → ℂ := fun i =>
    T.grouped s (fun _ : Unit => ⟨0, T.actor 0 i⟩) (fun _ => 0) b y
  refine ⟨1 + ∑ i, ‖F i‖, ?_⟩
  have hc := eventually_all.mpr fun i : T.Channel 0 =>
    h.ope.coefficients a 1 1 1 (by norm_num) (by norm_num) (by norm_num) 0 i
  have hrm := h.ope.remainder a b 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0
  filter_upwards [hc, hrm, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with r hc hrm hr hr1
  change 0 < r at hr
  change r < 1 at hr1
  let x := (Hierarchy.timePair r).ofLp
  have hx := pair_within hr
  let G : T.Channel 0 → ℂ := fun i => T.coefficient a 0 i x 0 * F i
  have hrem : ‖T.grouped s a x b y - ∑ i, G i‖ ≤ 1 := by
    simpa [hw, F, G] using hrm x 0 y hx clear s
  rw [← grouped_pair T h.reconstruction a b y s hr]
  calc
    _ ≤ r * (‖T.grouped s a x b y - ∑ i, G i‖ + ‖∑ i, G i‖) :=
      mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) hr.le
    _ ≤ r * (1 + ∑ i, ‖G i‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hrem (norm_sum_le _ _)) hr.le
    _ ≤ _ := by
      rw [mul_add, mul_one, Finset.mul_sum]
      refine add_le_add hr1.le (Finset.sum_le_sum fun i _ => ?_)
      have hcoef : ‖T.coefficient a 0 i x 0‖ ≤ r⁻¹ := by
        simpa [hw, Real.rpow_neg_one] using hc i x 0 hx
      dsimp only [G]
      rw [norm_mul, ← mul_assoc]
      have ht := mul_le_mul_of_nonneg_left hcoef hr.le
      rw [mul_inv_cancel₀ hr.ne'] at ht
      exact mul_le_of_le_one_left (norm_nonneg _) ht


/-- The measured degree-zero bound is incompatible with a nonzero trace
amplitude at the stipulated logarithmically corrected scaling. -/
lemma scaled_vanish (F : ℝ → ℂ) (A : ℝ)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, r * ‖F r‖ ≤ A) :
    Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • F r) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun r : ℝ => r^5 * A)
  · filter_upwards [h, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with r hr hpos hsmall
    change 0 < r at hpos
    change r < 1 at hsmall
    have hu : 1 ≤ r⁻¹ := (one_le_inv₀ hpos).mpr hsmall.le
    have hl := Real.log_nonneg hu
    have hl' : Real.log r⁻¹ ≤ r⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans (sub_le_self _ zero_le_one)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ r^8 * (r⁻¹)^2 * ‖F r‖ := by gcongr
      _ = r^5 * (r * ‖F r‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  · have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hh.pow 5).mul_const A


/-- If the centered trace were zero, its two-point function would agree
frequently with a grade-zero pair, impossible at its prescribed scale. -/
lemma trace_nonzero (agree : H2) {g : GaugeGroup} {C : WilsonFamily g}
    {order : ℕ → ℕ} (T : Hierarchy C) (hn : 1 ≤ g.n) (hg : g.IsSimple)
    (hC : WilsonRegularity C) (ho : StrictMono order) (hp : T.Properties order)
    (hc : HasCurvatureFieldContent T) (ht : HasTranslationStressTensor T) :
    T.centeredTrace ≠ 0 := by
  intro hz
  let a : Fin 2 → T.Tag := fun _ => ⟨0, 0⟩
  let F : ℝ → ℂ := fun r => T.correlation (some T.selected) a (Hierarchy.timePair r)
  obtain ⟨A, hA⟩ := low_pair_bound T hp a (by simp [Hierarchy.weight, a]) (some T.selected)
  have hl := hp.nonfree.shortDistance.sub (scaled_vanish F A hA)
  rw [sub_zero] at hl
  have hne := hl.eventually_ne (Complex.ofReal_ne_zero.mpr hp.nonfree.amplitudePositive.ne')
  obtain ⟨r, hr, hdiff⟩ := ((agree T hn hg hC ho hp hc ht hz).and_eventually hne).exists
  apply hdiff
  have he : T.traceTwo r = F r := by
    unfold Hierarchy.traceTwo
    rw [hz]
    exact hr
  rw [he, sub_self]


theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1.H2 := by
  intro detect agree g hn hg
  rintro ⟨C, hC, order, ho, T, hp, hc, ht, k, hk⟩
  refine ⟨C, hC, order, ho, T, hp, hc, ht, k, hk, ?_⟩
  by_contra! hz
  exact trace_nonzero agree T hn hg hC ho hp hc ht (trace_eq_zero detect T hp hz)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1_H2_R1

