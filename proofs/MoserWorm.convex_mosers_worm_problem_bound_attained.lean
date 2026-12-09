import FormalConjectures.Wikipedia.MoserWorm
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Group.Action

/-! Translate each cover to contain a fixed ball obtained from a circle of circumference one. An area
cap then bounds its radius. Blaschke selection and lower semicontinuity of area give a
minimizer among those normalized compact convex covers. -/

open EuclideanGeometry MeasureTheory TopologicalSpace Set Filter
open scoped Topology Pointwise ENNReal BigOperators EuclideanGeometry

-- Credit: @rautej1 (unit-circumference normalization).
-- The compactness and attainment proof retains the work of @Genbox (PR #2118)
-- and @bouchetcyril-commits, commit 0ad19761abfd03b8043ffdf3acdc7b966e329a6d.

namespace WormCompact

abbrev Plane := ℝ²
abbrev Bodies := NonemptyCompacts Plane

lemma closed_membership {E : Type*} [MetricSpace E] :
    IsClosed {p : E × NonemptyCompacts E | p.1 ∈ (p.2 : Set E)} := by
  have h : {p : E × NonemptyCompacts E | p.1 ∈ (p.2 : Set E)} =
      (fun p : E × NonemptyCompacts E => Metric.infDist p.1 (p.2 : Set E)) ⁻¹' {0} := by
    ext p
    exact p.2.isCompact.isClosed.mem_iff_infDist_zero p.2.nonempty
  rw [h]
  exact isClosed_singleton.preimage Metric.lipschitz_infDist.continuous

lemma closed_supersets (S : Set Plane) : IsClosed {K : Bodies | S ⊆ (K : Set Plane)} := by
  have h : {K : Bodies | S ⊆ (K : Set Plane)} =
      ⋂ x : S, {K : Bodies | (x : Plane) ∈ (K : Set Plane)} := by
    ext K
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h x => h x.property, fun h x hx => h ⟨x, hx⟩⟩
  rw [h]
  apply isClosed_iInter
  intro x
  exact closed_membership.preimage
    (continuous_const.prodMk continuous_id : Continuous (fun K : Bodies => ((x : Plane), K)))

private lemma finiteHausdorff (K L : Bodies) :
    Metric.hausdorffEDist (K : Set Plane) (L : Set Plane) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
    K.isCompact.isBounded L.isCompact.isBounded

private lemma approximate {K L : Bodies} {δ : ℝ} {x : Plane} (hx : x ∈ (K : Set Plane))
    (hKL : dist K L < δ) : ∃ y ∈ (L : Set Plane), dist x y < δ :=
  Metric.exists_dist_lt_of_hausdorffDist_lt (s := (K : Set Plane)) (t := (L : Set Plane))
    hx hKL (finiteHausdorff K L)

private lemma tendsto_points {Ks : ℕ → Bodies} {K : Bodies}
    (hKs : Tendsto Ks atTop (𝓝 K)) {x : Plane} (hx : x ∈ (K : Set Plane)) :
    ∃ xs : ℕ → Plane, (∀ n, xs n ∈ (Ks n : Set Plane)) ∧ Tendsto xs atTop (𝓝 x) := by
  have hh (n : ℕ) : ∃ y ∈ (Ks n : Set Plane),
      Metric.infDist x (Ks n : Set Plane) = dist x y :=
    (Ks n).isCompact.exists_infDist_eq_dist (Ks n).nonempty x
  choose xs hmem hdist using hh
  refine ⟨xs, hmem, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hN : Tendsto (fun n => dist K (Ks n)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
    simpa using hc.dist hKs
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hN
  rw [dist_comm (xs n), ← hdist n, Metric.NonemptyCompacts.dist_eq]
  exact Metric.infDist_le_hausdorffDist_of_mem hx (finiteHausdorff K (Ks n))

lemma closed_convex : IsClosed {K : Bodies | Convex ℝ (K : Set Plane)} := by
  apply IsSeqClosed.isClosed
  intro Ks K hconv hK
  change Convex ℝ (K : Set Plane)
  intro x hx y hy a b ha hb hab
  obtain ⟨xs, hxs, hxt⟩ := tendsto_points hK hx
  obtain ⟨ys, hys, hyt⟩ := tendsto_points hK hy
  let zs (n : ℕ) := a • xs n + b • ys n
  have hzt : Tendsto zs atTop (𝓝 (a • x + b • y)) :=
    (tendsto_const_nhds.smul hxt).add (tendsto_const_nhds.smul hyt)
  exact closed_membership.mem_of_tendsto (hzt.prodMk_nhds hK)
    (Eventually.of_forall fun n => hconv n (hxs n) (hys n) ha hb hab)

private lemma smul_subset {K L : Bodies} {t r : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (hr : 0 < r) (hconv : Convex ℝ (L : Set Plane))
    (hball : Metric.closedBall (0 : Plane) r ⊆ (L : Set Plane))
    (hclose : dist K L < (1 - t) * r) :
    t • (K : Set Plane) ⊆ (L : Set Plane) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := approximate hx hclose
  have ht' : 0 < 1 - t := sub_pos.mpr ht1
  let z := (t / (1 - t)) • (x - y)
  have hz : z ∈ (L : Set Plane) := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(t / (1 - t)) • (x - y)‖ ≤ r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht ht'.le), ← dist_eq_norm]
    calc
      _ ≤ (t / (1 - t)) * ((1 - t) * r) :=
        mul_le_mul_of_nonneg_left hxy.le (div_nonneg ht ht'.le)
      _ = t * r := by field_simp
      _ ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right ht1.le hr.le]
  have hscalar : (1 - t) * (t / (1 - t)) = t := by field_simp
  have hzEq : t • x = t • y + (1 - t) • z := by
    dsimp [z]
    rw [smul_smul, hscalar, smul_sub]
    abel
  change t • x ∈ (L : Set Plane)
  rw [hzEq]
  exact hconv hy hz ht ht'.le (by ring)

lemma volume_lowerSemicontinuous {r : ℝ} (hr : 0 < r) {S : Set Bodies}
    (hS : ∀ K ∈ S, Convex ℝ (K : Set Plane) ∧ Metric.closedBall (0 : Plane) r ⊆ (K : Set Plane)) :
    LowerSemicontinuousOn (fun K : Bodies => volume (K : Set Plane)) S := by
  intro K hK v hv
  let d := Module.finrank ℝ Plane
  have hfinite : volume (K : Set Plane) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  let scale (t : ℝ) := ENNReal.ofReal (t ^ d) * volume (K : Set Plane)
  have hscale : Continuous scale :=
    (ENNReal.continuous_mul_const hfinite).comp (ENNReal.continuous_ofReal.comp (continuous_pow d))
  have hside : Tendsto scale (𝓝[<] (1 : ℝ)) (𝓝 (volume (K : Set Plane))) := by
    have h : scale 1 = volume (K : Set Plane) := by simp [scale]
    rw [← h]
    exact hscale.continuousAt.continuousWithinAt
  have hm : ∀ᶠ t in 𝓝[<] (1 : ℝ), v < scale t := hside.eventually (Ioi_mem_nhds hv)
  have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t := nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hone : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, hvt, ht, ht1⟩ := (hm.and (hpos.and hone)).exists
  have hδ : 0 < (1 - t) * r := mul_pos (sub_pos.mpr ht1) hr
  have hadj : ∀ᶠ L in 𝓝[S] K, L ∈ Metric.ball K ((1 - t) * r) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)
  filter_upwards [self_mem_nhdsWithin, hadj] with L hL hclose
  have hsub := smul_subset ht.le ht1 hr (hS L hL).1 (hS L hL).2
    (by simpa only [Metric.mem_ball, dist_comm] using hclose : dist K L < (1 - t) * r)
  have hvol : scale t ≤ volume (L : Set Plane) := by
    change ENNReal.ofReal (t ^ Module.finrank ℝ Plane) * volume (K : Set Plane) ≤ volume (L : Set Plane)
    rw [← Measure.addHaar_smul_of_nonneg volume ht.le (K : Set Plane)]
    exact measure_mono hsub
  exact hvt.trans_le hvol


def family (r R : ℝ) : Set Bodies :=
  {K | ((K : Set Plane) ⊆ Metric.closedBall 0 R ∧ (K : Set Plane) ∈ MoserWorm.WormCovers) ∧
    Convex ℝ (K : Set Plane) ∧ Metric.closedBall 0 r ⊆ (K : Set Plane)}

lemma minimizes {r R : ℝ} (hr : 0 < r)
    (hc : IsClosed {K : Bodies | (K : Set Plane) ⊆ Metric.closedBall 0 R ∧
      (K : Set Plane) ∈ MoserWorm.WormCovers})
    (hne : (family r R).Nonempty) :
    ∃ K ∈ family r R, IsMinOn (fun L : Bodies => volume (L : Set Plane)) (family r R) K := by
  have hClosed : IsClosed (family r R) := hc.inter (closed_convex.inter (closed_supersets _))
  have hCompact : IsCompact (family r R) := by
    have hb := NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall (0 : Plane) R)
    exact hb.of_isClosed_subset hClosed (fun K hK => hK.1.1)
  exact LowerSemicontinuousOn.exists_isMinOn hne hCompact
    (volume_lowerSemicontinuous hr fun K hK => hK.2)

end WormCompact

namespace WormInball

open Metric Real


/-- A radius for which one complete turn has unit length. -/
private noncomputable abbrev radius := (2 * Real.pi)⁻¹

/-- A circle of circumference one is itself a worm. -/
theorem sphere_mem_worms : sphere (0 : ℝ²) radius ∈ MoserWorm.Worms := by
  let e := Complex.orthonormalBasisOneI.repr
  let f (t : Icc (0 : ℝ) 1) := e (circleMap 0 radius (2 * π * (t : ℝ)))
  refine ⟨f, LipschitzWith.of_dist_le_mul fun x y => ?_, ?_⟩
  · have h := (lipschitzWith_circleMap 0 radius).dist_le_mul (2 * π * (x : ℝ)) (2 * π * (y : ℝ))
    simp only [f, e.isometry.dist_eq, NNReal.coe_one, one_mul]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos two_pi_pos] at h
    change _ ≤ |(x : ℝ) - (y : ℝ)|
    rwa [Real.coe_nnabs, abs_of_pos (inv_pos.mpr two_pi_pos), ← mul_assoc,
      inv_mul_cancel₀ two_pi_pos.ne', one_mul] at h
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      change dist (e _) 0 = radius
      rw [← map_zero e, e.isometry.dist_eq, dist_zero_right, norm_circleMap_zero,
        abs_of_pos (inv_pos.mpr two_pi_pos)]
    · intro hz
      have hz' : e.symm z ∈ sphere (0 : ℂ) |radius| := by
        rw [abs_of_pos (inv_pos.mpr two_pi_pos)]
        change dist (e.symm z) 0 = radius
        calc
          _ = dist z 0 := by simpa only [map_zero] using e.symm.isometry.dist_eq z 0
          _ = _ := hz
      rw [← image_circleMap_Ioc] at hz'
      obtain ⟨a, ha, he⟩ := hz'
      refine ⟨⟨a / (2 * π), div_nonneg ha.1.le two_pi_pos.le,
        (div_le_one two_pi_pos).mpr ha.2⟩, ?_⟩
      dsimp [f]
      rw [show 2 * π * (a / (2 * π)) = a by field_simp, he, e.apply_symm_apply]

private lemma translated_worm_cover {X : Set ℝ²} (hX : X ∈ MoserWorm.WormCovers) (p : ℝ²) :
    ((p + ·) ⁻¹' X) ∈ MoserWorm.WormCovers := by
  refine ⟨hX.1.preimage (continuous_const.add continuous_id).measurable, ?_⟩
  intro W hW
  obtain ⟨e,v,hdet,hSub⟩ := hX.2 W hW
  refine ⟨e,e p + v,hdet,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hSub hz
  refine ⟨x-p,?_,?_⟩
  · change p + (x-p) ∈ X
    rwa [show p + (x-p) = x by abel]
  · change e (x-p) + (e p + v) = e x + v
    rw [map_sub]
    abel

theorem normalize :
    ∃ r : ℝ, 0 < r ∧ ∀ X : Set ℝ², X ∈ MoserWorm.WormCovers → Convex ℝ X →
      ∃ Y : Set ℝ², Y ∈ MoserWorm.WormCovers ∧ Convex ℝ Y ∧
        Metric.closedBall 0 r ⊆ Y ∧ volume Y = volume X := by
  refine ⟨radius, inv_pos.mpr two_pi_pos, ?_⟩
  intro X hX hConv
  obtain ⟨e,v,_,hW⟩ := hX.2 (sphere 0 radius) sphere_mem_worms
  have hConvImage : Convex ℝ ((fun x => e x + v) '' X) := by
    simpa [Set.image_image, add_comm] using
      (hConv.linear_image e.toLinearEquiv.toLinearMap).translate v
  have hC : closedBall (0 : ℝ²) radius ⊆ (fun x => e x + v) '' X := by
    rw [← convexHull_sphere_eq_closedBall _ (inv_pos.mpr two_pi_pos).le]
    exact convexHull_min hW hConvImage
  let p := e.symm (-v)
  have hp : e p + v = 0 := by simp [p]
  have hBall : closedBall p radius ⊆ X := by
    intro x hx
    have hDist : dist (e x + v) 0 = dist x p := by
      rw [← hp, dist_eq_norm, show e x + v - (e p + v) = e x - e p by abel, ← dist_eq_norm,
        e.isometry.dist_eq]
    obtain ⟨y,hy,heq⟩ := hC (Metric.mem_closedBall.2 (hDist.trans_le (Metric.mem_closedBall.1 hx)))
    have hEq : y = x := e.injective (add_right_cancel heq)
    exact hEq ▸ hy
  let Y : Set ℝ² := (p + ·) ⁻¹' X
  refine ⟨Y, translated_worm_cover hX p, hConv.translate_preimage_right p, ?_, ?_⟩
  · intro x hx
    apply hBall
    have hdist : dist (p+x) p = dist x 0 := by
      rw [dist_eq_norm,dist_zero_right,show p+x-p=x by abel]
    exact Metric.mem_closedBall.2 (hdist.trans_le (Metric.mem_closedBall.1 hx))
  · exact measure_preimage_vadd (volume : Measure ℝ²) p X

end WormInball

namespace WormBound

open EuclideanGeometry MeasureTheory
open scoped ENNReal

private lemma one_le_abs_cast_sub {i j : ℕ} (h : i ≠ j) :
    1 ≤ |(i : ℝ) - (j : ℝ)| := by
  rcases lt_or_gt_of_ne h with hij | hji
  · have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hij
    exact (show 1 ≤ -((i : ℝ) - j) by linarith).trans (neg_le_abs _)
  · have hcast : (j : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hji
    exact (show 1 ≤ (i : ℝ) - j by linarith).trans (le_abs_self _)

/-- Convex sets containing an origin-centered ball and with bounded area have a common radius. -/
theorem exists_radius (r : ℝ) (hr : 0 < r) (M : ℝ≥0∞) (hM : M < ⊤) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ Y : Set ℝ², Convex ℝ Y → Metric.closedBall 0 r ⊆ Y →
      volume Y ≤ M → Y ⊆ Metric.closedBall 0 R := by
  let v : ℝ≥0∞ := volume (Metric.ball (0 : ℝ²) (r / 2))
  have hv : 0 < v := Metric.measure_ball_pos volume _ (half_pos hr)
  obtain ⟨N, hNpos, hN⟩ := ENNReal.exists_nat_pos_mul_gt hv.ne' hM.ne
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let D : ℝ := 2 * N
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * r, mul_nonneg hD.le hr.le, ?_⟩
  intro Y hY hball hvol y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hFar
  let t (i : Fin N) : ℝ := (i.val : ℝ) / D
  let center (i : Fin N) : ℝ² := t i • y
  have ht0 (i : Fin N) : 0 ≤ t i := div_nonneg (Nat.cast_nonneg _) hD.le
  have htHalf (i : Fin N) : t i ≤ 1 / 2 := by
    change (i.val : ℝ) / D ≤ 1 / 2
    apply (div_le_iff₀ hD).2
    have h : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    dsimp [D]
    linarith
  have hContained (i : Fin N) : Metric.ball (center i) (r / 2) ⊆ Y := by
    intro z hz
    let d := 1 - t i
    have hHalf : (1 / 2 : ℝ) ≤ d := by dsimp [d]; linarith [htHalf i]
    have hd : 0 < d := by linarith
    let w := d⁻¹ • (z - center i)
    have hw : w ∈ Metric.closedBall (0 : ℝ²) r := by
      have hz' : ‖z - center i‖ < r / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖d⁻¹ • (z - center i)‖ ≤ r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      apply (inv_mul_le_iff₀ hd).2
      have hle := mul_le_mul_of_nonneg_right hHalf hr.le
      exact hz'.le.trans (by linarith)
    have hsum : d + t i = 1 := sub_add_cancel _ _
    have hmem := hY (hball hw) hy hd.le (ht0 i) hsum
    have hwc : d • w = z - center i := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    change d • w + center i ∈ Y at hmem
    rwa [hwc, sub_add_cancel] at hmem
  have hDisjoint : Pairwise (fun i j : Fin N =>
      Disjoint (Metric.ball (center i) (r / 2)) (Metric.ball (center j) (r / 2))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [add_halves]
    have hi : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hgap := one_le_abs_cast_sub hi
    change r ≤ dist (t i • y) (t j • y)
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    dsimp [t]
    rw [← sub_div, abs_div, abs_of_pos hD, div_mul_eq_mul_div]
    apply (le_div_iff₀ hD).2
    calc
      r * D ≤ ‖y‖ := by simpa only [mul_comm] using hFar.le
      _ ≤ |(i.val : ℝ) - (j.val : ℝ)| * ‖y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hgap (norm_nonneg y)
  have hSameVolume (i : Fin N) : volume (Metric.ball (center i) (r / 2)) = v := by
    simp [v, EuclideanSpace.volume_ball]
  have hVolume : volume (⋃ i : Fin N, Metric.ball (center i) (r / 2)) =
      (N : ℝ≥0∞) * v := by
    rw [measure_iUnion hDisjoint (fun _ => measurableSet_ball)]
    simp only [hSameVolume, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hUpper := (measure_mono (Set.iUnion_subset hContained)).trans hvol
  rw [hVolume] at hUpper
  exact (not_lt_of_ge hUpper) hN

/-- The closure of a convex set has the same area. -/
theorem volume_closure {Y : Set ℝ²} (hY : Convex ℝ Y) :
    volume (closure Y) = volume Y :=
  measure_closure_of_null_frontier (hY.addHaar_frontier volume)

/-- Closing a worm cover preserves its covering property. -/
theorem closure_cover {Y : Set ℝ²} (hY : Y ∈ MoserWorm.WormCovers) :
    closure Y ∈ MoserWorm.WormCovers := by
  refine ⟨isClosed_closure.measurableSet, ?_⟩
  intro w hw
  obtain ⟨e, v, he, hwY⟩ := hY.2 w hw
  exact ⟨e, v, he, hwY.trans (Set.image_mono subset_closure)⟩

end WormBound

namespace WormCompact

lemma attains
    (hclosed : ∀ R : ℝ, IsClosed {K : Bodies | (K : Set Plane) ⊆ Metric.closedBall 0 R ∧
      (K : Set Plane) ∈ MoserWorm.WormCovers}) :
    ∃ X ∈ MoserWorm.WormCovers, Convex ℝ X ∧ volume X = MoserWorm.convexWormCoverConstant := by
  obtain ⟨r, hr, hInball⟩ := WormInball.normalize
  let D : Set Plane := Metric.closedBall 0 0.5
  let M : ℝ≥0∞ := volume D
  have hD : D ∈ MoserWorm.WormCovers := MoserWorm.disc_mem_worm_covers
  have hDconv : Convex ℝ D := convex_closedBall _ _
  have hDcompact : IsCompact D := isCompact_closedBall _ _
  obtain ⟨R, _, hBound⟩ := WormBound.exists_radius r hr M hDcompact.measure_lt_top
  have represent (X : Set Plane) (hX : X ∈ MoserWorm.WormCovers) (hConv : Convex ℝ X)
      (hVol : volume X ≤ M) :
      ∃ K ∈ family r R, volume (K : Set Plane) = volume X := by
    obtain ⟨Y, hY, hYconv, hrY, hYvol⟩ := hInball X hX hConv
    have hYR : Y ⊆ Metric.closedBall 0 R := hBound Y hYconv hrY (hYvol ▸ hVol)
    have hCR : closure Y ⊆ Metric.closedBall 0 R := closure_minimal hYR Metric.isClosed_closedBall
    have hC : IsCompact (closure Y) :=
      Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, Metric.isBounded_closedBall.subset hCR⟩
    have hne : (closure Y).Nonempty := ⟨0, subset_closure (hrY (Metric.mem_closedBall_self hr.le))⟩
    let K : Bodies := ⟨⟨closure Y, hC⟩, hne⟩
    exact ⟨K, ⟨⟨hCR, WormBound.closure_cover hY⟩, hYconv.closure, hrY.trans subset_closure⟩,
      (WormBound.volume_closure hYconv).trans hYvol⟩
  obtain ⟨L, hL, hLv⟩ := represent D hD hDconv le_rfl
  obtain ⟨K, hK, hmin⟩ := minimizes hr (hclosed R) ⟨L, hL⟩
  have hKM : volume (K : Set Plane) ≤ M := ((isMinOn_iff.mp hmin) L hL).trans_eq hLv
  refine ⟨(K : Set Plane), hK.1.2, hK.2.1, le_antisymm ?_ ?_⟩
  · unfold MoserWorm.convexWormCoverConstant
    apply le_sInf
    rintro _ ⟨X, hX, hConv, rfl⟩
    by_cases hV : volume X ≤ M
    · obtain ⟨K', hK', hKv⟩ := represent X hX hConv hV
      exact ((isMinOn_iff.mp hmin) K' hK').trans_eq hKv
    · exact hKM.trans (le_of_not_ge hV)
  · exact sInf_le ⟨(K : Set Plane), hK.1.2, hK.2.1, rfl⟩

end WormCompact

namespace WormCoverLimit

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma mem_limit {E : Type*} [MetricSpace E]
    {K : ℕ → NonemptyCompacts E} {Klim : NonemptyCompacts E} {x : ℕ → E} {xlim : E}
    (hK : Tendsto K atTop (𝓝 Klim)) (hx : Tendsto x atTop (𝓝 xlim))
    (hmem : ∀ n, x n ∈ (K n : Set E)) : xlim ∈ (Klim : Set E) :=
  WormCompact.closed_membership.mem_of_tendsto (hx.prodMk_nhds hK)
    (Eventually.of_forall hmem)

private lemma det_symm_eq_one {e : Plane ≃ₗᵢ[ℝ] Plane} (h : e.toLinearEquiv.det = 1) :
    e.symm.toLinearEquiv.det = 1 := by
  simp [LinearIsometryEquiv.toLinearEquiv_symm, LinearEquiv.det_symm, h]

set_option maxHeartbeats 800000 in
/-- A Hausdorff limit of worm covers lying in a fixed closed ball is a worm cover
in the same closed ball. -/
theorem isClosed_covers (R : ℝ) :
    IsClosed {K : NonemptyCompacts Plane |
      (K : Set Plane) ⊆ Metric.closedBall 0 R ∧
        (K : Set Plane) ∈ MoserWorm.WormCovers} := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro K Klim hKs hKt
  have hball (n : ℕ) : (K n : Set Plane) ⊆ Metric.closedBall 0 R := (hKs n).1
  have hclosed := NonemptyCompacts.isClosed_subsets_of_isClosed
    (F := Metric.closedBall (0 : Plane) R) Metric.isClosed_closedBall
  refine ⟨hclosed.mem_of_tendsto hKt (Eventually.of_forall hball),
    Klim.isCompact.measurableSet, ?_⟩
  intro w hw
  have hW : w.Nonempty := by
    obtain ⟨f, _, rfl⟩ := hw
    exact ⟨f ⟨0, by norm_num⟩, _, rfl⟩
  obtain ⟨w0, hw0⟩ := hW
  have hM (n : ℕ) : ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      e.toLinearEquiv.det = 1 ∧ w ⊆ (fun x => e x + v) '' (K n : Set Plane) :=
    (hKs n).2.2 w hw
  choose e v hDet hCover using hM
  let F (n : ℕ) : Plane →L[ℝ] Plane := (e n).symm.toContinuousLinearMap
  let p (n : ℕ) : Plane := (e n).symm (w0 - v n)
  have hBack (n : ℕ) {x : Plane} (hx : x ∈ w) :
      F n (x - w0) + p n ∈ (K n : Set Plane) := by
    obtain ⟨y, hy, he⟩ := hCover n hx
    have hEq : (e n).symm (x - v n) = y := by
      rw [← he, add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
    have hEq' : F n (x - w0) + p n = (e n).symm (x - v n) := by
      change (e n).symm (x - w0) + (e n).symm (w0 - v n) = (e n).symm (x - v n)
      rw [← map_add]
      congr 1
      abel
    rwa [hEq', hEq]
  have hp (n : ℕ) : p n ∈ (K n : Set Plane) := by simpa using hBack n hw0
  let _ : FiniteDimensional ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.finiteDimensional
  let S := Metric.closedBall (0 : Plane →L[ℝ] Plane) 1 ×ˢ Metric.closedBall (0 : Plane) R
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hSeq (n : ℕ) : (F n, p n) ∈ S := by
    refine ⟨Metric.mem_closedBall.mpr ?_, hball n (hp n)⟩
    rw [dist_zero_right]
    exact (LinearIsometryEquiv.norm_toContinuousLinearMap (e n).symm).le
  obtain ⟨⟨Flim, plim⟩, _, φ, hφ, hLim⟩ := hS.tendsto_subseq hSeq
  have hF : Tendsto (F ∘ φ) atTop (𝓝 Flim) := hLim.fst_nhds
  have hpLim : Tendsto (p ∘ φ) atTop (𝓝 plim) := hLim.snd_nhds
  have hEval (x : Plane) : Tendsto (fun n => F (φ n) x) atTop (𝓝 (Flim x)) :=
    (ContinuousLinearMap.apply ℝ Plane x).continuous.continuousAt.tendsto.comp hF
  have hNorm (x : Plane) : ‖Flim x‖ = ‖x‖ := by
    apply tendsto_nhds_unique (hEval x).norm
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun n => ((e (φ n)).symm.norm_map x).symm)
  have hDetF (n : ℕ) : (F n).det = 1 := by
    have h := congrArg (fun u : ℝˣ => (u : ℝ)) (det_symm_eq_one (hDet n))
    rw [LinearEquiv.coe_det] at h
    exact h
  have hdLim : Tendsto (fun n => (F (φ n)).det) atTop (𝓝 Flim.det) :=
    ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hF
  have hd : Flim.det = 1 := by
    apply tendsto_nhds_unique hdLim
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hDetF (φ n)).symm))
  let L : Plane →ₗᵢ[ℝ] Plane := ⟨Flim.toLinearMap, hNorm⟩
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp L.injective
  let f := LinearIsometryEquiv.ofSurjective L hsurj
  have hfdet : f.toLinearEquiv.det = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact hd
  refine ⟨f.symm, w0 - f.symm plim, det_symm_eq_one hfdet, ?_⟩
  intro x hx
  have hxLim : Tendsto (fun n => F (φ n) (x - w0) + p (φ n)) atTop
      (𝓝 (Flim (x - w0) + plim)) := (hEval (x - w0)).add hpLim
  have hxMem : Flim (x - w0) + plim ∈ (Klim : Set Plane) :=
    mem_limit (hKt.comp hφ.tendsto_atTop) hxLim (fun n => hBack (φ n) hx)
  refine ⟨f (x - w0) + plim, hxMem, ?_⟩
  change f.symm (f (x - w0) + plim) + (w0 - f.symm plim) = x
  rw [map_add, LinearIsometryEquiv.symm_apply_apply]
  abel

end WormCoverLimit

theorem OMA.solution : type_of% @MoserWorm.convex_mosers_worm_problem_bound_attained :=
  WormCompact.attains WormCoverLimit.isClosed_covers