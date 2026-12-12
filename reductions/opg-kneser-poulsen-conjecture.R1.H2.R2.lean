import OMAReductions.R_opg_kneser_poulsen_conjecture_R1
import Mathlib

/-
# Kneser–Poulsen via lattice counts at arbitrarily sparse scales

The comparison H2 involves only integer squared distances and counts of
integer points. The larger union is allowed any fixed additive enlargement,
depending on the dimension and number of balls. The estimate need only hold
at arbitrarily large integer radii, with no bound on gaps.

Rounding both centre lists at scale k alone can reverse distance order.
Dilate just the expanded configuration to scale k+C before rounding.
A single C handles every positive separation, and zero separations persist
exactly. H1 is a grid-volume limit independent of distance comparisons.
-/

namespace OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R2
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def H1 : Prop :=
  ∀ (n m : ℕ) (p : Fin m → EuclideanSpace ℝ (Fin n)) (u : ℕ → Fin m → Fin n → ℤ),
    (∀ i, Tendsto (fun k : ℕ => (k:ℝ)⁻¹ • (WithLp.toLp 2 (fun j => (u k i j : ℝ)) :
      EuclideanSpace ℝ (Fin n))) atTop (𝓝 (p i))) → ∀ d : ℕ,
    Tendsto (fun k : ℕ =>
      (({z : Fin n → ℤ | ∃ i, (∑ j, (z j - u k i j)^2) ≤ ((k:ℤ)+d)^2} : Set (Fin n → ℤ)).ncard :
        ℝ≥0∞) / (k:ℝ≥0∞)^n) atTop (𝓝 (volume (⋃ i, closedBall (p i) 1)))

def H2 : Prop :=
  ∀ n m : ℕ, 3 ≤ n → 2 ≤ m → ∃ d : ℕ, ∃ᶠ k : ℕ in atTop,
    ∀ u v : Fin m → Fin n → ℤ,
      (∀ i l, ∑ j, (u i j - u l j)^2 ≤ ∑ j, (v i j - v l j)^2) →
      ({z : Fin n → ℤ | ∃ i, (∑ j, (z j - u i j)^2) ≤ (k:ℤ)^2} : Set (Fin n → ℤ)).ncard ≤
      ({z : Fin n → ℤ | ∃ i, (∑ j, (z j - v i j)^2) ≤ ((k:ℤ)+d)^2} : Set (Fin n → ℤ)).ncard

lemma floor_error {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    dist (WithLp.toLp 2 (fun j => (⌊x j⌋ : ℝ))) x ≤ (n:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq]
  calc
    _ ≤ ∑ _j : Fin n, (1:ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change dist (⌊x j⌋ : ℝ) (x j) ^ 2 ≤ 1
      rw [Real.dist_eq, sq_abs]
      nlinarith [Int.floor_le (x j), Int.lt_floor_add_one (x j)]
    _ ≤ (n:ℝ)^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n

lemma lattice_dist {n : ℕ} (u v : Fin n → ℤ) :
    dist (WithLp.toLp 2 (fun j => (u j : ℝ)) : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (fun j => (v j : ℝ))) ^ 2 =
        ((∑ j, (u j - v j)^2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq,Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change dist (u j : ℝ) (v j : ℝ) ^ 2 = _
  rw [Real.dist_eq, sq_abs,Int.cast_pow,Int.cast_sub]

lemma floor_limit {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (C : ℕ) :
    Tendsto (fun k : ℕ => (k:ℝ)⁻¹ • (WithLp.toLp 2
      (fun j => (⌊(((k:ℝ)+C) • x) j⌋ : ℝ)) : EuclideanSpace ℝ (Fin n)))
        atTop (𝓝 x) := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun k : ℕ => (k:ℝ)⁻¹ * ((n:ℝ) + C * ‖x‖)) atTop (𝓝 0) := by
    simpa using ht.mul_const ((n:ℝ) + C * ‖x‖)
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  let y := ((k:ℝ) + C) • x
  have he : dist y ((k:ℝ) • x) = (C:ℝ) * ‖x‖ := by
    dsimp [y]
    rw [add_smul,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
  have he' := (dist_triangle _ y ((k:ℝ) • x)).trans (add_le_add (floor_error y) he.le)
  have he'' := mul_le_mul_of_nonneg_left he' (show 0 ≤ ‖(k:ℝ)⁻¹‖ from norm_nonneg _)
  rw [←dist_smul₀,inv_smul_smul₀ (by positivity : (k:ℝ) ≠ 0),
    Real.norm_of_nonneg (by positivity)] at he''
  exact he''

lemma separation_scale {n m : ℕ} (q : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℕ, ∀ i j, q i ≠ q j → 4*(n:ℝ) ≤ C * dist (q i) (q j) := by
  suffices ∀ᶠ C : ℕ in atTop, ∀ i j, q i ≠ q j → 4*(n:ℝ) ≤ C * dist (q i) (q j) from
    this.exists
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : q i = q j
  · exact Eventually.of_forall fun _ hne => (hne h).elim
  have hd := dist_pos.mpr h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*(n:ℝ) / dist (q i) (q j)))] with C hC
  exact fun _ => (div_le_iff₀ hd).mp hC

lemma rounded_order {n : ℕ} (x y z w : EuclideanSpace ℝ (Fin n))
    (hxy : dist x y + 4*(n:ℝ) ≤ dist z w) :
    (∑ j, (⌊x j⌋ - ⌊y j⌋)^2) ≤ ∑ j, (⌊z j⌋ - ⌊w j⌋)^2 := by
  let a (p : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ := fun j => ⌊p j⌋
  let b (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j => (a p j : ℝ))
  have hb (p) : dist (b p) p ≤ (n:ℝ) := floor_error p
  have ht := dist_triangle4_right (b x) (b y) x y
  have hu := dist_triangle4_left (b z) (b w) z w
  have hd : dist (b x) (b y) ≤ dist (b z) (b w) := by
    linarith only [ht,hu,hxy,hb x,hb y,hb z,hb w]
  have hs := pow_le_pow_left₀ dist_nonneg hd 2
  dsimp only [b] at hs
  rw [lattice_dist (a x) (a y),lattice_dist (a z) (a w)] at hs
  exact_mod_cast hs

theorem main : H1 → H2 → OMA.R_opg_kneser_poulsen_conjecture_R1.H2 := by
  intro grid counting n m hn hm p q h
  obtain ⟨C,hC⟩ := separation_scale q
  obtain ⟨d,hcount⟩ := counting n m hn hm
  let u (k : ℕ) (i : Fin m) (j : Fin n) : ℤ := ⌊((k:ℝ) • p i) j⌋
  let v (k : ℕ) (i : Fin m) (j : Fin n) : ℤ := ⌊(((k:ℝ)+C) • q i) j⌋
  have hu := grid n m p u (fun i => by simpa [u] using floor_limit (p i) 0) 0
  have hv := grid n m q v (fun i => floor_limit (q i) C) d
  refine le_of_tendsto_of_tendsto_of_frequently hu hv ?_
  refine hcount.mono fun k hk => ENNReal.div_le_div_right ?_ _
  have hdis (i j : Fin m) :
      ∑ l, (u k i l - u k j l)^2 ≤ ∑ l, (v k i l - v k j l)^2 := by
    by_cases he : q i = q j
    · have he' : p i = p j := dist_le_zero.mp (by simpa [he] using h i j)
      simp [u,v,he,he']
    apply rounded_order
    rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
    linarith only [hC i j he,mul_le_mul_of_nonneg_left (h i j) (Nat.cast_nonneg (α := ℝ) k)]
  simpa only [Nat.cast_zero,add_zero] using
    (Nat.cast_le (α := ℝ≥0∞)).mpr (hk (u k) (v k) hdis)

end OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R2
