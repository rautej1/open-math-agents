import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1

/-!
# An infrared integrability criterion for the lower Yang–Mills gap

Continuing @fomamarkov-creator's reciprocal gap step. H2 asks only for a
countable menu of weights tending arbitrarily slowly to infinity at zero
from above. Each state in a set of second category may use a different
entry and a different finite integral. The weights may vanish at zero
and at high energies. No decay rate or comparison among states is assumed.

H1 is an abstract fact about bounded idempotents. In the proof below the
category argument first finds one weight and one finite bound on a set
of second category. Its diagonal integrals then control small bands
uniformly on that set. H1 turns this smallness into exact vanishing.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-- Abstract norm test for a sequence of idempotents. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℕ → E →L[ℂ] E), (∀ k x, P k (P k x) = P k x) →
    ∀ S : Set E, ¬IsMeagre S →
    (∀ ε : ℝ, 0 < ε → ∃ k, ∀ ψ ∈ S, ‖P k ψ‖ ≤ ε) →
    ∃ k, P k = 0

/-- The remaining field-theoretic estimate. Category is in Hilbert norm.
For example one may try a single logarithmic weight cut off to (0,1). -/
def H2 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ w : ℕ → ℝ → ℝ, (∀ i, Tendsto (w i) (𝓝[>] 0) atTop) ∧
      ¬IsMeagre {ψ : T.H.carrier | ∃ i,
        Integrable (fun p => w i (time p)) (T.theory.energyMomentum.diagonal ψ)}

/-- Fix the weight and the size of its integral without assuming continuity
of integration as a function of the state. -/
lemma uniformize {E : Type} [TopologicalSpace E]
    (μ : E → Measure Spacetime) (w : ℕ → ℝ → ℝ)
    (h : ¬IsMeagre {ψ : E | ∃ i, Integrable (fun p => w i (time p)) (μ ψ)}) :
    ∃ i M : ℕ, ¬IsMeagre {ψ : E | Integrable (fun p => w i (time p)) (μ ψ) ∧
      (∫ p, ‖w i (time p)‖ ∂μ ψ) ≤ (M : ℝ)} := by
  by_contra! hsmall
  apply h
  refine IsMeagre.mono ?_ (isMeagre_iUnion fun i => isMeagre_iUnion (hsmall i))
  rintro ψ ⟨i, hi⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (∫ p, ‖w i (time p)‖ ∂μ ψ)
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨M, hi, hM.le⟩⟩

lemma projection_square {H : HilbertSpace} (A : EnergyMomentumMeasure H)
    {B : Set Spacetime} (hB : MeasurableSet B) (ψ : H.carrier) :
    (A.diagonal ψ).real B = ‖A.projection B ψ‖ ^ 2 := by
  have hid : A.projection B (A.projection B ψ) = A.projection B ψ := by
    change ((A.projection B).comp (A.projection B)) ψ = _
    rw [A.intersection hB hB, inter_self]
  apply Complex.ofReal_injective
  rw [A.diagonalIdentity hB, Complex.ofReal_pow]
  have he := (A.projection B).adjoint_inner_left (A.projection B ψ) ψ
  rw [A.selfAdjoint hB, hid, inner_self_eq_norm_sq_to_K] at he
  exact he.symm

lemma band_measurable (a : ℝ) :
    MeasurableSet {p : Spacetime | 0 < time p ∧ time p < a} := by
  have ht : Continuous time := by unfold time; fun_prop
  exact (isOpen_Ioo.preimage ht).measurableSet

lemma infrared_bound {H : HilbertSpace} (A : EnergyMomentumMeasure H)
    (u : ℝ → ℝ) (hu : Tendsto u (𝓝[>] 0) atTop) (M : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ ψ : H.carrier, Integrable (fun p => u (time p)) (A.diagonal ψ) →
      (∫ p, ‖u (time p)‖ ∂A.diagonal ψ) ≤ (M : ℝ) →
      ‖A.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} ψ‖ ≤ ε := by
  let L : ℝ := ((M : ℝ) + 1) / ε ^ 2
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨a, ha, ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hu.eventually (eventually_ge_atTop L))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < a from ha)
  let B : Set Spacetime := {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
  have hB : MeasurableSet B := band_measurable _
  refine ⟨k, ?_⟩
  intro ψ hint hM
  have hb : ‖A.projection B ψ‖ ^ 2 * L ≤ (M : ℝ) := by
    rw [← projection_square A hB ψ]
    calc
      _ = ∫ _ in B, L ∂A.diagonal ψ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ p in B, ‖u (time p)‖ ∂A.diagonal ψ := by
        apply setIntegral_mono_on (integrable_const L) hint.norm.integrableOn hB
        intro p hp
        exact (show L ≤ u (time p) from ha' ⟨hp.1, hp.2.trans hk⟩).trans (le_abs_self _)
      _ ≤ ∫ p, ‖u (time p)‖ ∂A.diagonal ψ :=
        setIntegral_le_integral hint.norm (Eventually.of_forall fun p => norm_nonneg _)
      _ ≤ _ := hM
  have hid : ε ^ 2 * L = (M : ℝ) + 1 := by
    unfold L
    rw [mul_div_cancel₀ _ (by positivity : ε ^ 2 ≠ 0)]
  change ‖A.projection B ψ‖ ≤ ε
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hn hε.le (by decide : 2 ≠ 0)) hL
  linarith

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H2 := by
  intro hproj hfield g C order T hn hg hC hord hT hc hs
  obtain ⟨w, hw, hlarge⟩ := hfield g C order T hn hg hC hord hT hc hs
  let A := T.theory.energyMomentum
  obtain ⟨i, M, hS⟩ := uniformize A.diagonal w hlarge
  let B := fun k : ℕ => {p : Spacetime | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
  apply hproj T.H.carrier (fun k => A.projection (B k)) _ _ hS
  · intro ε hε
    obtain ⟨k, hk⟩ := infrared_bound A (w i) (hw i) M ε hε
    exact ⟨k, fun ψ hψ => hk ψ hψ.1 hψ.2⟩
  · intro k ψ
    change ((A.projection (B k)).comp (A.projection (B k))) ψ = _
    have hb : MeasurableSet (B k) := band_measurable _
    rw [A.intersection hb hb, inter_self]
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R2
