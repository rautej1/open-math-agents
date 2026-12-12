import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-
# Finite normal tables for illumination

Let m = 2ⁿ−1. For a fixed integer q the test has exactly (8qn+1)^(nm)
rows and m columns. Each row lists unit supporting normals incident at
one extreme point of K, possibly with repetitions. Can we color the rows
with m colors so every q-term sum of entries drawn from one color has
squared norm greater than 2q? Rows and entries may be repeated in a sum.
H2 asks for one q working for every such table for this body.

If illumination fails, test every tuple of m directions on a coordinate
grid of mesh 1/(4qn). For each tuple choose a missed point and a blocking
normal per direction. The supporting faces share an extreme point. These
are the rows. A successful coloring supplies m separating directions by
H1. Round these to the grid. In the corresponding row the normal in the
column of its own color would have both nonnegative and strictly negative inner product with the rounded direction.

H1 has an independent dimension-free proof by greedy selection at
https://lefttoask.com/contribute/8bf66b08efafd1307b92 .
The open geometric question is H2.
-/

namespace OMA.R_wpc_illumination_conjecture_R1_H2_R1_H2_R1_H2_R1
open Set Metric
open OMA.S_wpc_illumination_conjecture (IsParallelepiped)

def H1 : Prop :=
  ∀ (n q : ℕ), 0 < q → ∀ S : Set (EuclideanSpace ℝ (Fin n)),
    (∀ u ∈ S, ‖u‖ = 1) →
    (∀ f : Fin q → EuclideanSpace ℝ (Fin n), (∀ i, f i ∈ S) → 2 * (q:ℝ) < ‖∑ i, f i‖ ^ 2) →
    ∃ d ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ u ∈ S, 2 * (q:ℝ) * inner ℝ u d ≤ -1

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K → K ⊆ Metric.closedBall 0 1 →
    (∃ y ∈ K, ‖y‖ = 1) → ¬ IsParallelepiped K →
    ((2 ^ n - 2 : ℕ) : ℕ∞) <
      Set.encard {x | x ∈ K ∧ x ∉ interior K ∧ ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ v ≠ 0 ∧
        (∀ y ∈ K, inner ℝ u (y - x) ≤ 0) ∧ (∀ y ∈ K, inner ℝ v (y - x) ≤ 0) ∧
        ∀ t : ℝ, 0 < t → v ≠ t • u} →
    let m := 2 ^ n - 1
    ∃ q : ℕ, 0 < q ∧
      ∀ N : (Fin m → Fin n → Fin (8*q*n+1)) → Fin m → EuclideanSpace ℝ (Fin n),
        (∀ a, ∃ z ∈ K.extremePoints ℝ, ∀ i, ‖N a i‖ = 1 ∧ ∀ y ∈ K, inner ℝ (N a i) (y-z) ≤ 0) →
        ∃ c : (Fin m → Fin n → Fin (8*q*n+1)) → Fin m,
          ∀ j (a : Fin q → Fin m → Fin n → Fin (8*q*n+1)) (b : Fin q → Fin m),
            (∀ i, c (a i) = j) → 2 * (q:ℝ) < ‖∑ i, N (a i) (b i)‖ ^ 2

-- Credit: @pmaster. The next lemma and the separation argument are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/wpc-illumination-conjecture.R1.H2.R1.H2.R1.H1.lean#L30-L133 (via LTS Wiki)
theorem le_on_of_le_on_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hne : (interior K).Nonempty) (f : E →L[ℝ] ℝ) (a : ℝ)
    (h : ∀ y ∈ interior K, f y ≤ a) : ∀ y ∈ K, f y ≤ a := by
  intro y hy
  have hcl : y ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hy
  have hclosed : IsClosed {z : E | f z ≤ a} := isClosed_le f.continuous continuous_const
  exact closure_minimal (fun z hz => h z hz) hclosed hcl

theorem blocking_normal {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hne : (interior K).Nonempty) (x v : EuclideanSpace ℝ (Fin n))
    (hcon : ¬ ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ interior K) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
      (∀ y ∈ K, inner ℝ u (y - x) ≤ 0) ∧ 0 ≤ inner ℝ u v := by
  have hcon' : ∀ ε : ℝ, 0 < ε → x + ε • v ∉ interior K := fun ε hε hmem => hcon ⟨ε, hε, hmem⟩
  obtain ⟨c, hc⟩ := hne
  have hRconv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | ∃ ε : ℝ, 0 < ε ∧ z = x + ε • v} := by
    rintro _ ⟨e1, he1, rfl⟩ _ ⟨e2, he2, rfl⟩ a b ha hb hab
    refine ⟨a * e1 + b * e2, ?_, ?_⟩
    · rcases ha.eq_or_lt with h0 | h0
      · have hb1 : b = 1 := by linarith
        rw [← h0, hb1]
        linarith
      · have h1 := mul_pos h0 he1
        have h2 := mul_nonneg hb he2.le
        linarith
    · have hb1 : b = 1 - a := by linarith
      subst hb1
      module
  have hdisj : Disjoint (interior K)
      {z : EuclideanSpace ℝ (Fin n) | ∃ ε : ℝ, 0 < ε ∧ z = x + ε • v} := by
    rw [Set.disjoint_left]
    rintro z hz ⟨ε, hε, rfl⟩
    exact hcon' ε hε hz
  obtain ⟨g, s, hg1, hg2⟩ := geometric_hahn_banach_open hK.interior isOpen_interior hRconv hdisj
  have key : ∀ y ∈ interior K, ∀ ε : ℝ, 0 < ε → g y < g x + ε * g v := by
    intro y hy ε hε
    have h1 := hg1 y hy
    have h2 := hg2 (x + ε • v) ⟨ε, hε, rfl⟩
    have h3 : g (x + ε • v) = g x + ε * g v := by simp
    linarith
  have hgv : 0 ≤ g v := by
    by_contra hneg
    have hneg' : g v < 0 := lt_of_not_ge hneg
    have h1 := key c hc 1 one_pos
    have hnum : 0 < g x - g c + 1 := by linarith
    have hden : 0 < -(g v) := neg_pos.mpr hneg'
    have h2 := key c hc ((g x - g c + 1) / (-(g v))) (div_pos hnum hden)
    have h3 : (g x - g c + 1) / (-(g v)) * (-(g v)) = g x - g c + 1 :=
      div_mul_cancel₀ _ hden.ne'
    linarith
  have hle : ∀ y ∈ interior K, g y ≤ g x := by
    intro y hy
    by_contra hlt
    have hlt' : g x < g y := lt_of_not_ge hlt
    rcases hgv.eq_or_lt with h0 | h0
    · have h1 := key y hy 1 one_pos
      rw [← h0] at h1
      linarith
    · have h1 := key y hy ((g y - g x) / g v) (div_pos (by linarith) h0)
      have h2 : (g y - g x) / g v * g v = g y - g x := div_mul_cancel₀ _ h0.ne'
      linarith
  have hleK : ∀ y ∈ K, g y ≤ g x := le_on_of_le_on_interior hK ⟨c, hc⟩ g (g x) hle
  have hwin : ∀ z : EuclideanSpace ℝ (Fin n),
      inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm g) z = g z :=
    fun z => InnerProductSpace.toDual_symm_apply
  generalize (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm g = w at hwin
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 := key c hc 1 one_pos
    have h2 := hwin c
    have h3 := hwin x
    have h4 := hwin v
    rw [h0, inner_zero_left] at h2 h3 h4
    linarith
  have hp := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  · intro y hy
    rw [real_inner_smul_left, inner_sub_right, hwin, hwin]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hleK y hy))
  · rw [real_inner_smul_left, hwin]
    exact mul_nonneg (by positivity) hgv

/-- All supporting normals at a given point also support a single extreme point. -/
theorem move_normals {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hc : IsCompact K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K)
    (u : Fin m → EuclideanSpace ℝ (Fin n))
    (hu : ∀ i, ∀ y ∈ K, inner ℝ (u i) (y - x) ≤ 0) :
    ∃ z ∈ K.extremePoints ℝ, ∀ i, ∀ y ∈ K, inner ℝ (u i) (y - z) ≤ 0 := by
  let F := K ∩ ⋂ i, {z | inner ℝ (u i) x ≤ inner ℝ (u i) z}
  have hF : IsCompact F :=
    hc.inter_right (isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_const.inner continuous_id))
  have hxF : x ∈ F := ⟨hx, mem_iInter.mpr fun i => show inner ℝ (u i) x ≤ inner ℝ (u i) x from le_rfl⟩
  have hmax (i : Fin m) (y) (hy : y ∈ K) : inner ℝ (u i) y ≤ inner ℝ (u i) x := by
    simpa only [inner_sub_right, sub_nonpos] using hu i y hy
  have he : IsExtreme ℝ K F := by
    refine ⟨inter_subset_left, ?_⟩
    rintro a ha b hb z hz ⟨s,t,hs,ht,hst,rfl⟩
    refine ⟨ha, mem_iInter.mpr fun i => ?_⟩
    change inner ℝ (u i) x ≤ inner ℝ (u i) a
    have hh : inner ℝ (u i) x ≤ inner ℝ (u i) (s • a + t • b) := mem_iInter.mp hz.2 i
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hh
    by_contra! h
    have h1 := mul_lt_mul_of_pos_left h hs
    have h2 := mul_le_mul_of_nonneg_left (hmax i b hb) ht.le
    linarith [congrArg (fun r : ℝ => r * inner ℝ (u i) x) hst]
  obtain ⟨z,hz⟩ := hF.extremePoints_nonempty ⟨x, hxF⟩
  refine ⟨z, he.extremePoints_subset_extremePoints hz, ?_⟩
  intro i y hy
  rw [inner_sub_right, sub_nonpos]
  exact (hmax i y hy).trans (mem_iInter.mp (extremePoints_subset hz).2 i)

/-- A grid of explicit size covers the direction ball at fraction 1/(4q). -/
theorem directional_net (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    ∃ G : (Fin n → Fin (8*q*n+1)) → EuclideanSpace ℝ (Fin n),
      ∀ d ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∃ a : Fin n → Fin (8*q*n+1), 4 * (q:ℝ) * ‖G a - d‖ ≤ 1 := by
  let L : ℝ := 4 * (q:ℝ) * n
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hL : 0 < L := by unfold L; positivity
  let G := fun a : Fin n → Fin (8*q*n+1) =>
    (WithLp.toLp 2 fun i => ((a i).val : ℝ) / L - 1 : EuclideanSpace ℝ (Fin n))
  refine ⟨G, ?_⟩
  intro d hd
  rw [mem_closedBall, dist_zero_right] at hd
  have hco (i : Fin n) : -1 ≤ d i ∧ d i ≤ 1 :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le d i).trans hd)
  let t (i : Fin n) := (d i + 1) * L
  have ht (i : Fin n) : 0 ≤ t i := mul_nonneg (by linarith [(hco i).1]) hL.le
  have hbound (i : Fin n) : ⌊t i⌋₊ < 8*q*n+1 := by
    apply Nat.lt_succ_of_le
    have h : (⌊t i⌋₊:ℝ) ≤ ((8*q*n:ℕ):ℝ) := by
      calc
        _ ≤ t i := Nat.floor_le (ht i)
        _ ≤ 2 * L := mul_le_mul_of_nonneg_right (by linarith [(hco i).2]) hL.le
        _ = _ := by unfold L; push_cast; ring
    exact_mod_cast h
  let a : Fin n → Fin (8*q*n+1) := fun i => ⟨⌊t i⌋₊, hbound i⟩
  refine ⟨a, ?_⟩
  have herr (i : Fin n) : |(G a - d) i| ≤ 1 / L := by
    change |(⌊t i⌋₊:ℝ) / L - 1 - d i| ≤ 1 / L
    have hlo := Nat.floor_le (ht i)
    have hhi := Nat.lt_floor_add_one (t i)
    have bound (z : ℝ) (hz : z ≤ t i) (hz' : t i < z+1) :
        |z / L - 1 - d i| ≤ 1 / L := by
      dsimp only [t] at hz hz'
      rw [abs_le]
      constructor <;> field_simp <;> linarith
    exact bound _ hlo hhi
  have hnorm : ‖G a - d‖ ≤ (n:ℝ) * (1 / L) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin n, (1 / L) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact sq_le_sq.mpr ((herr i).trans (le_abs_self _))
      _ = (n:ℝ) * (1 / L)^2 := by simp
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  calc
    _ ≤ 4 * (q:ℝ) * ((n:ℝ) * (1 / L)) := by gcongr
    _ = 1 := by unfold L; field_simp

/-- If a tuple of trial directions misses a point, each coordinate
admits a blocking normal. They can all be moved to one extreme point. -/
theorem witness_tuple {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hk : Convex ℝ K) (hc : IsCompact K) (hne : (interior K).Nonempty)
    (d : Fin m → EuclideanSpace ℝ (Fin n))
    (hf : ¬ ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K) :
    ∃ u : Fin m → EuclideanSpace ℝ (Fin n),
      (∃ z ∈ K.extremePoints ℝ, ∀ i, ‖u i‖ = 1 ∧ ∀ y ∈ K, inner ℝ (u i) (y-z) ≤ 0) ∧
      ∀ i, 0 ≤ inner ℝ (u i) (d i) := by
  classical
  push Not at hf
  obtain ⟨x,hx,hbad⟩ := hf
  have hn (i : Fin m) : ¬ ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K := by
    rintro ⟨ε,hε,h⟩
    exact hbad i ε hε h
  choose u hunit hsupp hblock using fun i => blocking_normal hk hne x (d i) (hn i)
  obtain ⟨z,hz,huz⟩ := move_normals hc hx u hsupp
  exact ⟨u, ⟨z,hz,fun i => ⟨hunit i, huz i⟩⟩, hblock⟩

theorem finite_test (hsep : H1) {n m : ℕ} (hn : 0 < n)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hk : Convex ℝ K) (hc : IsCompact K) (hne : (interior K).Nonempty)
    (q : ℕ) (hq : 0 < q)
    (htest : ∀ N : (Fin m → Fin n → Fin (8*q*n+1)) → Fin m → EuclideanSpace ℝ (Fin n),
      (∀ a, ∃ z ∈ K.extremePoints ℝ, ∀ i, ‖N a i‖ = 1 ∧ ∀ y ∈ K, inner ℝ (N a i) (y-z) ≤ 0) →
      ∃ c : (Fin m → Fin n → Fin (8*q*n+1)) → Fin m,
        ∀ j (a : Fin q → Fin m → Fin n → Fin (8*q*n+1)) (b : Fin q → Fin m),
          (∀ i, c (a i) = j) → 2 * (q:ℝ) < ‖∑ i, N (a i) (b i)‖ ^ 2) :
    ∃ d : Fin m → EuclideanSpace ℝ (Fin n),
      ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K := by
  classical
  by_contra hf
  obtain ⟨G,hG⟩ := directional_net n q hn hq
  let A := Fin m → Fin n → Fin (8*q*n+1)
  have miss (a : A) : ¬ ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • G (a i) ∈ interior K :=
    fun h => hf ⟨fun i => G (a i), h⟩
  choose N hN hblock using fun a : A => witness_tuple hk hc hne (fun i => G (a i)) (miss a)
  obtain ⟨c,hc'⟩ := htest N hN
  let S := fun j : Fin m => {u | ∃ (a : A) (i : Fin m), c a = j ∧ u = N a i}
  have hunit (a : A) (i : Fin m) : ‖N a i‖ = 1 := by
    obtain ⟨_,_,h⟩ := hN a
    exact (h i).1
  have hu (j : Fin m) : ∀ u ∈ S j, ‖u‖ = 1 := by
    rintro _ ⟨a,i,_,rfl⟩
    exact hunit a i
  have hsum (j : Fin m) (f : Fin q → EuclideanSpace ℝ (Fin n)) (h : ∀ i, f i ∈ S j) :
      2 * (q:ℝ) < ‖∑ i, f i‖ ^ 2 := by
    change ∀ i, ∃ (a : A) (b : Fin m), c a = j ∧ f i = N a b at h
    choose a b ha hb using h
    simp_rw [hb]
    exact hc' j a b ha
  choose d hd hs using fun j => hsep n q hq (S j) (hu j) (hsum j)
  choose a ha using fun i => hG (d i) (hd i)
  let j := c a
  have hsep' := hs j (N a j) ⟨a,j,rfl,rfl⟩
  have hinner : inner ℝ (N a j) (G (a j) - d j) ≤ ‖G (a j) - d j‖ := by
    simpa only [hunit, one_mul] using real_inner_le_norm (N a j) (G (a j) - d j)
  rw [inner_sub_right] at hinner
  have hb : 0 ≤ inner ℝ (N a j) (G (a j)) := hblock a j
  have hle := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 4 * (q:ℝ) by positivity)
  have hpos := mul_nonneg (show 0 ≤ 4 * (q:ℝ) by positivity) hb
  linarith [ha j]

theorem main : H1 → H2 → OMA.R_wpc_illumination_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn K hk hc h0 hb htouch hshape hsing
  obtain ⟨q,hq,htest⟩ := h2 n hn K hk hc h0 hb htouch hshape hsing
  exact finite_test h1 (by omega) hk hc ⟨0,h0⟩ q hq htest

end OMA.R_wpc_illumination_conjecture_R1_H2_R1_H2_R1_H2_R1
