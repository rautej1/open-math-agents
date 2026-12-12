import OMAReductions.R_Erdos99_erdos_99_R2_H1_R1
import Mathlib

/-!
In a minimum-diameter packing, every point without a unit contact gives two
dimensions of freedom, even with a unit edge pinned and the entire contact
graph fixed. No genericity or finiteness of the set of minimizers is assumed.
The packing comparison and a Hausdorff dimension estimate are separated.
Related finite-multiplicity argument of @Naveen18888 (formal-conjectures #7419).
Credit: @rautej1
-/

open Metric EuclideanGeometry Filter
open scoped Topology ENNReal InnerProductSpace

namespace OMA.R_Erdos99_erdos_99_R2_H1_R1_H1_R1

/-- The area comparison at the triangular lattice density, with no error term. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ B : Finset ℝ², B.card = n ∧ Erdos99.HasMinDist1 B ∧
    Real.pi / (2 * Real.sqrt 3) * diam (B : Set ℝ²) ^ 2 ≤ (n : ℝ)

/-- Bound the Hausdorff dimension of triangle-free optimal packings after
fixing a unit edge. No contact minimality or skeleton appears in this condition. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ D : ℝ,
    (∀ B : Finset ℝ², B.card = n → Erdos99.HasMinDist1 B → D ≤ diam (B : Set ℝ²)) →
    ∀ (I : Type) [Fintype I], Fintype.card I = n →
    ∀ (i j : I) (p q : ℝ²), dist p q = 1 →
      dimH {f : I → ℝ² | f i = p ∧ f j = q ∧
        (∀ x y : I, x ≠ y → 1 ≤ dist (f x) (f y)) ∧
        (∀ x y : I, dist (f x) (f y) ≤ D) ∧
        ¬ ∃ x y z : I, dist (f x) (f y) = 1 ∧ dist (f y) (f z) = 1 ∧ dist (f x) (f z) = 1} ≤
        ENNReal.ofReal (38 * D)

/-- Move just the points of F a little towards one fixed anchor, and then
vary their positions independently in a full open neighborhood. -/
lemma free_box {A F : Finset ℝ²} (hsub : F ⊆ A)
    {p : ℝ²} (hp : p ∈ A) (hpF : p ∉ F)
    (hfree : ∀ x ∈ F, ∀ y ∈ A, x ≠ y → 1 < dist x y) :
    ∃ z : F → ℝ², ∀ᶠ g : F → ℝ² in 𝓝 z,
      ∀ x : F, ∀ y : A, x.val ≠ y.val →
        1 < dist (g x) (if h : y.val ∈ F then g ⟨y.val, h⟩ else y.val) ∧
        dist (g x) (if h : y.val ∈ F then g ⟨y.val, h⟩ else y.val) < diam (A : Set ℝ²) := by
  classical
  let D := diam (A : Set ℝ²)
  let e (g : F → ℝ²) (y : A) := if h : y.val ∈ F then g ⟨y.val,h⟩ else y.val
  have he (y : A) : Continuous (fun g => e g y) := by
    by_cases h : y.val ∈ F <;> simp only [e, h, ↓reduceDIte] <;> fun_prop
  let z (t : ℝ) (x : F) := (1-t) • x.val + t • p
  have hz : Continuous z := by unfold z; fun_prop
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : F, ∀ y : A,
      x.val ≠ y.val → 1 < dist (z t x) (e (z t) y) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases h : x.val = y.val
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hc : Continuous fun t => dist (z t x) (e (z t) y) :=
      ((continuous_apply x).comp hz).dist ((he y).comp hz)
    have h0 : 1 < dist (z 0 x) (e (z 0) y) := by
      by_cases hy : y.val ∈ F <;> simpa [e, z, hy] using hfree x.val x.property y.val y.property h
    exact (hc.continuousAt.eventually (lt_mem_nhds h0)).mono fun _ ht _ => ht
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨t, hlt, ht, h1⟩ := (hsmall.and (ht0.and ht1)).exists
  have hh (x : F) (y : A) (hne : x.val ≠ y.val) : dist (z t x) (e (z t) y) < D := by
    have hxy : dist x.val y.val ≤ D :=
      dist_le_diam_of_mem A.finite_toSet.isBounded (hsub x.property) y.property
    by_cases h : y.val ∈ F
    · simp only [e, h, ↓reduceDIte, z, dist_eq_norm, add_sub_add_right_eq_sub,
        ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)]
      rw [dist_eq_norm] at hxy
      have hpos := norm_sub_pos_iff.mpr hne
      nlinarith
    · simp only [e, h, ↓reduceDIte]
      have hpy : dist p y.val ≤ D :=
        dist_le_diam_of_mem A.finite_toSet.isBounded hp y.property
      exact mem_ball.mp (combo_mem_ball_of_ne (mem_closedBall.mpr hxy)
        (mem_closedBall.mpr hpy) (by intro hxp; exact hpF (hxp ▸ x.property))
        (sub_pos.mpr h1) ht (by ring))
  refine ⟨z t, eventually_all.mpr fun x => eventually_all.mpr fun y => ?_⟩
  by_cases h : x.val = y.val
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  have hc : Continuous fun g => dist (g x) (e g y) := (continuous_apply x).dist (he y)
  exact (hc.continuousAt.eventually (isOpen_Ioo.mem_nhds
    (show dist (z t x) (e (z t) y) ∈ Set.Ioo 1 D from ⟨hlt x y h, hh x y h⟩))).mono
    fun _ hu _ => hu

/-- An open set of fiber coordinates survives any extension which has a
1-Lipschitz left inverse. -/
lemma pinned_dimension {I J : Type} [Fintype I] [Fintype J] (s : Set (I → ℝ²))
    (e : (J → ℝ²) → (I → ℝ²)) (r : J → I) (he : ∀ g j, e g (r j) = g j)
    (z : J → ℝ²) (hz : ∀ᶠ g in 𝓝 z, e g ∈ s) :
    (Fintype.card J : ℝ≥0∞) * 2 ≤ dimH s := by
  let P (f : I → ℝ²) (j : J) := f (r j)
  have hc : LipschitzWith 1 P := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    simp only [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist f g (r j)
  have hp : (P '' s) ∈ 𝓝 z := by
    apply Filter.mem_of_superset hz
    intro g hg
    exact ⟨e g, hg, funext (he g)⟩
  have h := hc.dimH_image_le s
  rw [Real.dimH_of_mem_nhds hp] at h
  simpa [Module.finrank_pi_fintype, finrank_euclideanSpace] using h

/-- Every isolated point contributes two independent dimensions in a
pinned configuration, even though its old location could lie at diameter
distance from several other points. -/
lemma free_dimension (A F : Finset ℝ²) (hsub : F ⊆ A)
    (hA : Erdos99.HasMinDist1 A)
    (htri : ¬ ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, dist x y = 1 ∧ dist y z = 1 ∧ dist x z = 1)
    (hfree : ∀ x ∈ F, ∀ y ∈ A, dist x y ≠ 1)
    (i j : A) (hij : dist i.val j.val = 1) :
    (F.card : ℝ≥0∞) * 2 ≤
      dimH {f : A → ℝ² | f i = i.val ∧ f j = j.val ∧
        (∀ x y : A, x ≠ y → 1 ≤ dist (f x) (f y)) ∧
        (∀ x y : A, dist (f x) (f y) ≤ diam (A : Set ℝ²)) ∧
        ¬ ∃ x y z : A, dist (f x) (f y) = 1 ∧ dist (f y) (f z) = 1 ∧ dist (f x) (f z) = 1} := by
  classical
  have hi : i.val ∉ F := fun h => hfree i.val h j.val j.property hij
  have hj : j.val ∉ F := fun h => hfree j.val h i.val i.property (by rwa [dist_comm])
  have hg (x) (hx : x ∈ F) (y) (hy : y ∈ A) (hne : x ≠ y) : 1 < dist x y :=
    lt_of_le_of_ne (hA.1 x (hsub hx) y hy hne) (hfree x hx y hy).symm
  obtain ⟨z, hz⟩ := free_box hsub i.property hi hg
  let e (g : F → ℝ²) (x : A) := if h : x.val ∈ F then g ⟨x.val,h⟩ else x.val
  let r (x : F) : A := ⟨x.val, hsub x.property⟩
  have he (g : F → ℝ²) (x : F) : e g (r x) = g x := by simp [e, r, x.property]
  rw [← Fintype.card_coe]
  refine pinned_dimension _ e r he z ?_
  filter_upwards [hz] with g h
  have one (x y : A) (hne : x.val ≠ y.val) (hx : x.val ∈ F) :
      1 < dist (e g x) (e g y) ∧ dist (e g x) (e g y) < diam (A : Set ℝ²) := by
    have hex : e g x = g ⟨x.val,hx⟩ := by simp [e, hx]
    rw [hex]
    exact h ⟨x.val,hx⟩ y hne
  have pair (x y : A) (hne : x ≠ y) :
      1 ≤ dist (e g x) (e g y) ∧ dist (e g x) (e g y) ≤ diam (A : Set ℝ²) ∧
        (dist (e g x) (e g y) = 1 → dist x.val y.val = 1) := by
    have hn : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    by_cases hx : x.val ∈ F
    · obtain ⟨h1,h2⟩ := one x y hn hx
      exact ⟨h1.le, h2.le, fun hh => (h1.ne' hh).elim⟩
    by_cases hy : y.val ∈ F
    · obtain ⟨h1,h2⟩ := one y x hn.symm hy
      rw [dist_comm (e g x)]
      exact ⟨h1.le, h2.le, fun hh => (h1.ne' hh).elim⟩
    simp only [e, hx, hy, ↓reduceDIte]
    exact ⟨hA.1 _ x.property _ y.property hn,
      dist_le_diam_of_mem A.finite_toSet.isBounded x.property y.property, fun h => h⟩
  have unit (x y : A) (hxy : dist (e g x) (e g y) = 1) : dist x.val y.val = 1 := by
    apply (pair x y ?_).2.2 hxy
    rintro rfl
    simp at hxy
  refine ⟨by simp [e, hi], by simp [e, hj], fun x y hne => (pair x y hne).1, ?_, ?_⟩
  · intro x y
    rcases eq_or_ne x y with rfl | hne
    · rw [dist_self]; exact diam_nonneg
    exact (pair x y hne).2.1
  · rintro ⟨x,y,w,hxy,hyw,hxw⟩
    exact htri ⟨x, x.property, y, y.property, w, w.property,
      unit x y hxy, unit y w hyw, unit x w hxw⟩

/-- The factor 38 in the dimension bound pays for 19 free points per
unit of diameter. In fact no lexicographic contact minimality is needed. -/
theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R2_H1_R1.H1 := by
  classical
  intro pack bound
  unfold H1 at pack
  unfold H2 at bound
  unfold OMA.R_Erdos99_erdos_99_R2_H1_R1.H1
  filter_upwards [pack, bound] with n hn hb
  intro A T u d S h
  obtain ⟨hc, ha, hmin, htri⟩ := h.1
  have hopt : ∀ B : Finset ℝ², B.card = n → Erdos99.HasMinDist1 B →
      diam (A : Set ℝ²) ≤ diam (B : Set ℝ²) := fun _ h1 h2 => hmin ⟨h1,h2⟩
  have hs : S ⊆ A := Finset.filter_subset _ _
  have hds : diam (S : Set ℝ²) = diam (A : Set ℝ²) := by
    refine le_antisymm (diam_mono (Finset.coe_subset.mpr hs) A.finite_toSet.isBounded) ?_
    obtain ⟨p,hp,q,hq,hpq,hpu,hqu⟩ :=
      OMA.R_Erdos99_erdos_99_R2.exists_nonisolated_diam_pair ha
        (by rw [hc]; exact hmin)
    have hps : p ∈ S := Finset.mem_filter.mpr ⟨hp,hpu⟩
    have hqs : q ∈ S := Finset.mem_filter.mpr ⟨hq,hqu⟩
    rw [← hpq]
    exact dist_le_diam_of_mem S.finite_toSet.isBounded hps hqs
  have hd : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have hf : ∀ x ∈ A \ S, ∀ y ∈ A, dist x y ≠ 1 := by
    intro x hx y hy he
    obtain ⟨hx',hx''⟩ := Finset.mem_sdiff.mp hx
    exact hx'' (Finset.mem_filter.mpr ⟨hx',y,hy,he⟩)
  obtain ⟨p,hp,q,hq,hpq⟩ := ha.2
  let i : A := ⟨p,hp⟩
  let j : A := ⟨q,hq⟩
  have dim := (free_dimension A (A \ S) Finset.sdiff_subset ha htri hf i j hpq).trans
    (hb (diam (A : Set ℝ²)) hopt A (by simpa using hc) i j p q hpq)
  have size := ENNReal.toReal_mono ENNReal.ofReal_ne_top dim
  rw [ENNReal.toReal_ofReal (by positivity)] at size
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at size
  obtain ⟨B,hB,hsep,harea⟩ := hn
  have cmp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (hopt B hB hsep) 2)
    (show (0:ℝ) ≤ Real.pi / (2 * Real.sqrt 3) by positivity)
  rw [hds]
  linarith only [size, cmp, harea]

end OMA.R_Erdos99_erdos_99_R2_H1_R1_H1_R1

