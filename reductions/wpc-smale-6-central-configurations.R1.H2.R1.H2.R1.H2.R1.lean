import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1
import Mathlib

/-
# Quantitative compactness for central configurations

With two bodies pinned at 0 and 1 we prove compactness for fixed positive
masses. No a priori bounds on positions, separations or multipliers enter
the hypotheses. In the projection along a body of maximal radius R, find
a gap separating a block of positive mass. After cancellation inside the
block the inverse-square forces across the gap bound |L| R³. The virial
identity now bounds each distance below by a uniform multiple of R.

H1 excludes accumulation on the collinear locus. It has a separate Lean
proof using a maximal slope argument at https://lefttoask.com/contribute/b1062ba679baf904b0fa .
The remaining problem H2 concerns only local isolation at noncollinear
solutions. It makes no uniformity demand in the masses or configuration.
-/

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1_H2_R1
open OMA.S_wpc_smale_6_central_configurations
open Set Filter Topology Finset
open scoped InnerProductSpace

def H1 : Prop :=
  ∀ {n : ℕ} [NeZero n] (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ p : Fin n → ℂ, Function.Injective p → (∀ i, (p i).im = 0) →
      ∀ᶠ q in 𝓝 p, IsCentralConfiguration m q → q 0 = 0 → q 1 = 1 → ∀ i, (q i).im = 0

def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ m : Fin (k+3) → ℝ, (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∀ p, IsCentralConfiguration m p → p 0 = 0 → p 1 = 1 → (∃ i, (p i).im ≠ 0) →
      ∀ᶠ q in 𝓝 p, IsCentralConfiguration m q → q 0 = 0 → q 1 = 1 →
        (∃ i, (q i).im ≠ 0) → q = p


lemma cut_aux {α : Type*} (f : α → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (s : Finset α) (h : s.card ≤ n) (x : ℝ) :
    ∃ t : ℝ, x ≤ t ∧ t ≤ x + n * δ ∧
      ∀ i ∈ s, f i ≤ t ∨ t + δ ≤ f i := by
  classical
  induction n generalizing s x with
  | zero =>
    have : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst s
    exact ⟨x, by simp⟩
  | succ n ih =>
    by_cases hcut : ∀ i ∈ s, f i ≤ x ∨ x + δ ≤ f i
    · exact ⟨x, le_rfl, le_add_of_nonneg_right (by positivity), hcut⟩
    push Not at hcut
    obtain ⟨i,hi,_,hfi⟩ := hcut
    have hs : (s.erase i).card ≤ n := by rw [card_erase_of_mem hi]; omega
    obtain ⟨t,hlo,hhi,hgap⟩ := ih (s.erase i) hs (x+δ)
    refine ⟨t, by linarith, by push_cast; linarith, ?_⟩
    intro j hj
    by_cases he : j = i
    · subst j; exact Or.inl (hfi.le.trans hlo)
    exact hgap j (mem_erase.mpr ⟨he,hj⟩)

lemma cross_sum {n : ℕ} (m f : Fin n → ℝ) (b : Fin n → Fin n → ℝ)
    (S : Finset (Fin n)) (hne : S.Nonempty) (hm : ∀ i, 0 < m i)
    (hs : ∑ i, m i = 1) (hf : ∀ i ∈ S, 0 < f i)
    {A B : ℝ} (hB : 0 ≤ B)
    (hanti : ∀ i j, b i j = -b j i)
    (heq : ∀ i, ∑ j, b i j = A * (m i * f i))
    (hcross : ∀ i ∈ S, ∀ j ∉ S, |b i j| ≤ B * (m i * f i) * m j) : |A| ≤ B := by
  have hint : ∑ i ∈ S, ∑ j ∈ S, b i j = 0 := by
    have hx : ∑ i ∈ S, ∑ j ∈ S, b i j = -(∑ i ∈ S, ∑ j ∈ S, b i j) := by
      conv_rhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hanti i j
    linarith
  have hp : 0 < ∑ i ∈ S, m i * f i := sum_pos (fun i hi => mul_pos (hm i) (hf i hi)) hne
  have hid : A * (∑ i ∈ S, m i * f i) = ∑ i ∈ S, ∑ j ∈ Sᶜ, b i j := by
    rw [mul_sum]
    simp_rw [← heq]
    calc
      _ = ∑ i ∈ S, ((∑ j ∈ S, b i j) + ∑ j ∈ Sᶜ, b i j) :=
        sum_congr rfl fun i _ => (sum_add_sum_compl S (b i)).symm
      _ = _ := by rw [sum_add_distrib, hint, zero_add]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, hid, abs_of_pos hp, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Sᶜ, B * (m i * f i) * m j :=
      sum_le_sum fun j hj => hcross i hi j (mem_compl.mp hj)
    _ ≤ ∑ j, B * (m i * f i) * m j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        mul_nonneg (mul_nonneg hB (mul_pos (hm i) (hf i hi)).le) (hm j).le
    _ = _ := by rw [← mul_sum, hs, mul_one]


/-- The factor 3 comes from comparing the extremes −R² and R² with the
lower bound R²/2 on the selected block. -/
lemma cross_bound {R C d x y : ℝ} (hR : 0 < R) (hC : 0 < C) (hd : 0 < d)
    (hx : R^2 / 2 ≤ x) (hy : -R^2 ≤ y)
    (hgap : R^2 / C ≤ x-y) (hproj : x-y ≤ R*d) :
    |(x-y) * R^3 / d^3| ≤ 3 * C^3 * x := by
  have hp : 0 ≤ x-y := (by positivity : 0 ≤ R^2 / C).trans hgap
  have hl : R ≤ C*d := by
    apply le_of_mul_le_mul_left _ hR
    have := (div_le_iff₀ hC).mp (hgap.trans hproj)
    nlinarith
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < d^3)).mpr
  calc
    _ ≤ 3*x * (C*d)^3 := mul_le_mul (by linarith) (pow_le_pow_left₀ hR.le hl 3)
      (by positivity) (by nlinarith)
    _ = _ := by ring

/- At the outermost radius a gap in one scalar projection separates a
positive-mass block. Its internal forces cancel, so the multiplier is
controlled solely by the well-separated interactions crossing the gap. -/
set_option maxHeartbeats 850000 in
lemma multiplier_bound {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (hs : ∑ i, m i = 1) (p : Fin n → ℂ) (hinj : Function.Injective p)
    (L : ℝ) (he : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i)
      = L • (p i - centreOfMass m p))
    (a : Fin n) (R : ℝ) (hR : 0 < R) (ha : ‖p a - centreOfMass m p‖ = R)
    (hr : ∀ i, ‖p i - centreOfMass m p‖ ≤ R) :
    |L| * R^3 ≤ 3 * (2 * ((n:ℝ)+1))^3 := by
  classical
  let c := centreOfMass m p
  let u := p a - c
  let f (i : Fin n) := ⟪u,p i - c⟫_ℝ
  have hu : ‖u‖ = R := ha
  have hfa : f a = R^2 := by
    change ⟪u,u⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq,hu]
  have hf (i : Fin n) : |f i| ≤ R^2 := by
    refine (abs_real_inner_le_norm u (p i - c)).trans ?_
    rw [hu, sq]
    exact mul_le_mul_of_nonneg_left (hr i) hR.le
  let C := 2 * ((n:ℝ)+1)
  have hC : 0 < C := by unfold C; positivity
  let δ := R^2 / C
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht,ht',hg⟩ := cut_aux f δ hδ n Finset.univ (by simp) (R^2 / 2)
  have htop : t+δ ≤ R^2 := by
    have heq : R^2 / 2 + n * δ + δ = R^2 := by
      unfold δ C
      field_simp
      ring
    linarith
  let S := Finset.univ.filter fun i => t+δ ≤ f i
  have hS (i : Fin n) : i ∈ S ↔ t+δ ≤ f i := by simp [S]
  have hne : S.Nonempty := ⟨a,(hS a).mpr (hfa.symm ▸ htop)⟩
  let b (i j : Fin n) := (f j - f i) * R^3 / ‖p j - p i‖^3 * m i * m j
  have hanti (i j : Fin n) : b i j = - b j i := by
    unfold b
    rw [norm_sub_rev (p i) (p j)]
    ring
  have hdiff (i j : Fin n) : ⟪u,p j-p i⟫_ℝ = f j - f i := by
    unfold f
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have heq (i : Fin n) : ∑ j, b i j = (L*R^3) * (m i * f i) := by
    calc
      _ = R^3 * m i * ⟪u,∑ j, (m j / ‖p j-p i‖^3) • (p j-p i)⟫_ℝ := by
        rw [inner_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_right,hdiff]
        unfold b
        ring
      _ = _ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), he i, sub_self, smul_zero, add_zero,
          real_inner_smul_right]
        change R^3*m i * (L*f i) = _
        ring
  have hfpos (i) (hi : i ∈ S) : 0 < f i := by
    have := (hS i).mp hi
    nlinarith
  rw [← abs_of_pos (pow_pos hR 3), ← abs_mul]
  refine cross_sum m f b S hne hm hs hfpos (by positivity) hanti heq ?_
  intro i hi j hj
  have hfi := (hS i).mp hi
  have hfj := (hg j (Finset.mem_univ _)).resolve_right (mt (hS j).mpr hj)
  have hgap : R^2 / C ≤ f i - f j := by change δ ≤ _; linarith
  have hd : 0 < ‖p j - p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (hinj.ne (show j ≠ i by rintro rfl; contradiction)))
  have hp : f i - f j ≤ R * ‖p j - p i‖ := by
    rw [← hdiff j i, ← hu, norm_sub_rev (p j) (p i)]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hb := cross_bound hR hC hd (by linarith : R^2/2 ≤ f i)
    (abs_le.mp (hf j)).1 hgap hp
  unfold b
  rw [abs_mul, abs_mul, abs_of_pos (hm i), abs_of_pos (hm j)]
  rw [← neg_sub (f i) (f j),neg_mul,neg_div,abs_neg]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (hm i).le) (hm j).le).trans ?_
  change 3*C^3*f i*m i*m j ≤ 3*C^3*(m i*f i)*m j
  exact le_of_eq (by ring)


/-- Sum the central equations against the mass-weighted displacements.
The ordered-pair potential includes diagonal terms, equal to zero in Lean. -/
theorem virial_identity {n : ℕ} (m : Fin n → ℝ) (p : Fin n → ℂ) (L : ℝ)
    (he : ∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) =
      L • (p i - centreOfMass m p)) :
    (∑ i, ∑ j, m i * m j / ‖p i - p j‖) =
      2 * (-L) * ∑ i, m i * ‖p i - centreOfMass m p‖ ^ 2 := by
  let c := centreOfMass m p
  let F (i j : Fin n) : ℝ := m i * ⟪p i - c, (m j / ‖p j - p i‖ ^ 3) • (p j - p i)⟫_ℝ
  have pair (i j : Fin n) : m i * m j / ‖p i - p j‖ = -(F i j + F j i) := by
    by_cases h : p i = p j
    · simp [F, h]
    have hn : ‖p i - p j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hi : ⟪p i - c, p i - p j⟫_ℝ - ⟪p j - c, p i - p j⟫_ℝ = ‖p i - p j‖ ^ 2 := by
      rw [← inner_sub_left, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq]
    unfold F
    rw [real_inner_smul_right, real_inner_smul_right, norm_sub_rev (p j) (p i),
      ← neg_sub (p i) (p j), inner_neg_right]
    field_simp
    linear_combination -m i * m j * hi
  have row (i : Fin n) : (∑ j, F i j) = L * (m i * ‖p i - c‖ ^ 2) := by
    unfold F
    rw [← Finset.mul_sum, ← inner_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), he i,
      sub_self, smul_zero, add_zero, real_inner_smul_right]
    change m i * (L * ⟪p i - c, p i - c⟫_ℝ) = _
    rw [real_inner_self_eq_norm_sq]
    ring
  simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => F j i)]
  simp_rw [row, ← Finset.mul_sum]
  unfold c
  ring

/-- With normalized positive masses, a diameter bound controls every
pairwise interaction through the scalar multiplier. -/
theorem virial_bound {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hs : ∑ i, m i = 1)
    (p : Fin n → ℂ) (hinj : Function.Injective p) (L D : ℝ)
    (he : ∀ i, ∑ j ∈ Finset.univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) =
      L • (p i - centreOfMass m p))
    (hd : ∀ i j, ‖p i - p j‖ ≤ D) (i j : Fin n) (hij : i ≠ j) :
    m i * m j ≤ 2 * |L| * D ^ 2 * ‖p i - p j‖ := by
  have radius (a : Fin n) : ‖p a - centreOfMass m p‖ ≤ D := by
    have h : p a - centreOfMass m p = ∑ b, m b • (p a - p b) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, centreOfMass, hs,
        inv_one, one_smul]
    rw [h]
    calc
      _ ≤ ∑ b, ‖m b • (p a - p b)‖ := norm_sum_le _ _
      _ ≤ ∑ b, m b * D := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hm b)]
        exact mul_le_mul_of_nonneg_left (hd a b) (hm b).le
      _ = D := by rw [← Finset.sum_mul, hs, one_mul]
  have inertia : (∑ a, m a * ‖p a - centreOfMass m p‖ ^ 2) ≤ D ^ 2 := by
    calc
      _ ≤ ∑ a, m a * D ^ 2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (radius a) 2) (hm a).le
      _ = D ^ 2 := by rw [← Finset.sum_mul, hs, one_mul]
  have pos (a b : Fin n) : 0 ≤ m a * m b / ‖p a - p b‖ :=
    div_nonneg (mul_nonneg (hm a).le (hm b).le) (norm_nonneg _)
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij)))).mp
  calc
    _ ≤ ∑ b, m i * m b / ‖p i - p b‖ :=
      Finset.single_le_sum (fun b _ => pos i b) (mem_univ j)
    _ ≤ ∑ a, ∑ b, m a * m b / ‖p a - p b‖ :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => pos a b) (mem_univ i)
    _ = _ := virial_identity m p L he
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (neg_le_abs L) (by norm_num)) inertia
      (Finset.sum_nonneg fun a _ => mul_nonneg (hm a).le (sq_nonneg _)) (by positivity)


/- In the gauge with one edge of length one, normalized central
configurations lie inside a uniform box disjoint from all collisions. -/
set_option maxHeartbeats 650000 in
lemma uniform_box {n : ℕ} [NeZero n] (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (hs : ∑ i, m i = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Fin n → ℂ, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 →
      (∀ i, ‖p i‖ ≤ 1 / δ) ∧ (∀ i j, i ≠ j → δ ≤ ‖p i - p j‖) := by
  classical
  obtain ⟨r,_,hmin⟩ := Finset.univ.exists_min_image m ⟨0,Finset.mem_univ _⟩
  let B : ℝ := 3 * (2 * ((n:ℝ)+1))^3
  have hB : 0 < B := by unfold B; positivity
  let δ : ℝ := (m r)^2 / (16*B)
  have hδ : 0 < δ := by have := hm r; unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  rintro p ⟨hinj,L,he⟩ hp0 hp1
  let c := centreOfMass m p
  obtain ⟨a,_,hmax⟩ := Finset.univ.exists_max_image (fun i => ‖p i - c‖) ⟨0,Finset.mem_univ _⟩
  let R := ‖p a - c‖
  have hr (i : Fin n) : ‖p i - c‖ ≤ R := hmax i (Finset.mem_univ i)
  have hd (i j : Fin n) : ‖p i - p j‖ ≤ 2*R := by
    have := norm_sub_le (p i - c) (p j - c)
    rw [sub_sub_sub_cancel_right] at this
    linarith [hr i,hr j]
  have hunit : ‖p 1 - p 0‖ = 1 := by rw [hp1,hp0,sub_zero,norm_one]
  have hdiff : (1 : Fin n) ≠ 0 := by
    intro h
    rw [h,sub_self,norm_zero] at hunit
    exact zero_ne_one hunit
  have hlo : 1 ≤ 2*R := hunit.ge.trans (hd 1 0)
  have hR : 0 < R := by linarith
  have hL : |L| * R^3 ≤ B := multiplier_bound m hm hs p hinj L he a R hR rfl hr
  have hpair (i j : Fin n) (hij : i ≠ j) : 2*R * δ ≤ ‖p i - p j‖ := by
    have hv := virial_bound m hm hs p hinj L (2*R) he hd i j hij
    have hmij : (m r)^2 ≤ m i * m j := by
      rw [sq]
      exact mul_le_mul (hmin i (Finset.mem_univ i)) (hmin j (Finset.mem_univ j))
        (hm r).le (hm i).le
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16*B)]
    calc
      _ ≤ 2*R * (2 * |L| * (2*R)^2 * ‖p i - p j‖) :=
        mul_le_mul_of_nonneg_left (hmij.trans hv) (by positivity)
      _ = ‖p i - p j‖ * (16 * (|L| * R^3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hL (by norm_num)) (norm_nonneg _)
  have hhi : 2*R ≤ 1/δ := (le_div_iff₀ hδ).mpr ((hpair 1 0 hdiff).trans hunit.le)
  constructor
  · intro i
    simpa [hp0] using (hd i 0).trans hhi
  · intro i j hij
    exact (le_mul_of_one_le_left hδ.le hlo).trans (hpair i j hij)


/-- In the gauge with two prescribed points, the central configurations with
bounded positions and uniform positive separation form a compact family. -/
theorem compact_family {n : ℕ} [NeZero n] (m : Fin n → ℝ) (C δ : ℝ) (hδ : 0 < δ) :
    IsCompact {p : Fin n → ℂ | p 0 = 0 ∧ p 1 = 1 ∧ (∀ i, ‖p i‖ ≤ C) ∧
      (∀ i j, i ≠ j → δ ≤ ‖p i - p j‖) ∧ IsCentralConfiguration m p} := by
  let F (i : Fin n) (p : Fin n → ℂ) :=
    ∑ j ∈ univ.erase i, (m j / (max δ ‖p j - p i‖) ^ 3) • (p j - p i)
  let L (p : Fin n → ℂ) := (F 1 p - F 0 p).re
  have hf (i : Fin n) : Continuous (F i) := by
    unfold F
    refine continuous_finsetSum _ fun j _ => ?_
    have hd : Continuous (fun p : Fin n → ℂ => p j - p i) :=
      (continuous_apply j).sub (continuous_apply i)
    exact (continuous_const.div ((continuous_const.max hd.norm).pow 3)
      (fun p => pow_ne_zero _ (lt_of_lt_of_le hδ (le_max_left _ _)).ne')).smul hd
  have hL : Continuous L := Complex.continuous_re.comp ((hf 1).sub (hf 0))
  have hc : Continuous (centreOfMass m) := by
    unfold centreOfMass
    fun_prop
  have hequiv (p : Fin n → ℂ) (h0 : p 0 = 0) (h1 : p 1 = 1)
      (hs : ∀ i j, i ≠ j → δ ≤ ‖p i - p j‖) :
      IsCentralConfiguration m p ↔ ∀ i, F i p = L p • (p i - centreOfMass m p) := by
    have hF (i : Fin n) : F i p =
        ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) := by
      refine sum_congr rfl fun j hj => ?_
      rw [max_eq_right (hs j i (mem_erase.mp hj).1)]
    constructor
    · rintro ⟨_, l, h⟩
      have he (i : Fin n) := (hF i).trans (h i)
      have hl : L p = l := by
        unfold L
        rw [he, he, ← smul_sub, sub_sub_sub_cancel_right, h1, h0, sub_zero]
        simp
      rw [hl]
      exact he
    · intro h
      refine ⟨?_, L p, fun i => (hF i).symm.trans (h i)⟩
      intro i j hij
      by_contra hne
      have hbad := hs i j hne
      rw [hij, sub_self, norm_zero] at hbad
      exact (not_le_of_gt hδ) hbad
  let K := {p : Fin n → ℂ | ∀ i, ‖p i‖ ≤ C}
  have hK : IsCompact K := by
    simpa [Metric.mem_closedBall, dist_zero_right, K] using
      (isCompact_pi_infinite (s := fun _ : Fin n => Metric.closedBall (0 : ℂ) C)
        fun _ => isCompact_closedBall _ _)
  have hsep : IsClosed {p : Fin n → ℂ | ∀ i j, i ≠ j → δ ≤ ‖p i - p j‖} := by
    have h : IsClosed (⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≠ j,
        {p : Fin n → ℂ | δ ≤ ‖p i - p j‖}) :=
      isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply i).sub (continuous_apply j)).norm
    convert h using 1
    ext p
    simp
  have hcentral : IsClosed {p : Fin n → ℂ | ∀ i, F i p = L p • (p i - centreOfMass m p)} := by
    have h : IsClosed (⋂ i : Fin n, {p : Fin n → ℂ | F i p = L p • (p i - centreOfMass m p)}) :=
      isClosed_iInter fun i => isClosed_eq (hf i) (hL.smul ((continuous_apply i).sub hc))
    convert h using 1
    ext p
    simp
  have hset : {p : Fin n → ℂ | p 0 = 0 ∧ p 1 = 1 ∧ (∀ i, ‖p i‖ ≤ C) ∧
      (∀ i j, i ≠ j → δ ≤ ‖p i - p j‖) ∧ IsCentralConfiguration m p} =
      K ∩ {p : Fin n → ℂ | p 0 = 0} ∩ {p : Fin n → ℂ | p 1 = 1} ∩
        {p : Fin n → ℂ | ∀ i j, i ≠ j → δ ≤ ‖p i - p j‖} ∩
        {p : Fin n → ℂ | ∀ i, F i p = L p • (p i - centreOfMass m p)} := by
    ext p
    constructor
    · rintro ⟨h0, h1, hb, hs, h⟩
      exact ⟨⟨⟨⟨hb, h0⟩, h1⟩, hs⟩, (hequiv p h0 h1 hs).mp h⟩
    · rintro ⟨⟨⟨⟨hb, h0⟩, h1⟩, hs⟩, h⟩
      exact ⟨h0, h1, hb, hs, (hequiv p h0 h1 hs).mpr h⟩
  rw [hset]
  exact ((((hK.inter_right (isClosed_eq (continuous_apply 0) continuous_const)).inter_right
    (isClosed_eq (continuous_apply 1) continuous_const)).inter_right hsep).inter_right hcentral)

theorem normalized_compact {n : ℕ} [NeZero n] (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (hs : ∑ i, m i = 1) :
    IsCompact {p : Fin n → ℂ | IsCentralConfiguration m p ∧ p 0 = 0 ∧ p 1 = 1} := by
  obtain ⟨δ,hδ,hu⟩ := uniform_box m hm hs
  have heq : {p : Fin n → ℂ | IsCentralConfiguration m p ∧ p 0 = 0 ∧ p 1 = 1} =
      {p : Fin n → ℂ | p 0 = 0 ∧ p 1 = 1 ∧ (∀ i, ‖p i‖ ≤ 1 / δ) ∧
        (∀ i j, i ≠ j → δ ≤ ‖p i - p j‖) ∧ IsCentralConfiguration m p} := by
    ext p
    constructor
    · rintro ⟨hp,h0,h1⟩
      exact ⟨h0,h1,(hu p hp h0 h1).1,(hu p hp h0 h1).2,hp⟩
    · rintro ⟨h0,h1,_,_,hp⟩
      exact ⟨hp,h0,h1⟩
  rw [heq]
  exact compact_family m _ _ hδ

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hreal hplane k hk m hm hs
  let S := {p : Fin (k+3) → ℂ | IsCentralConfiguration m p ∧ p 0 = 0 ∧ p 1 = 1}
  have hc : IsCompact S := normalized_compact m hm hs
  have hlocal (p : S) : ∃ U : Set (Fin (k+3) → ℂ), IsOpen U ∧ p.val ∈ U ∧
      ∀ q ∈ U, q ∈ S → (∃ i, (q i).im ≠ 0) → q = p.val := by
    have hg : ∀ᶠ q in 𝓝 p.val, q ∈ S → (∃ i, (q i).im ≠ 0) → q = p.val := by
      by_cases h : ∃ i, (p.val i).im ≠ 0
      · filter_upwards [hplane k hk m hm hs p.val p.property.1 p.property.2.1 p.property.2.2 h]
          with q hq hmem
        exact hq hmem.1 hmem.2.1 hmem.2.2
      · push Not at h
        filter_upwards [hreal m hm p.val p.property.1.1 h] with q hq hmem
        rintro ⟨i,hi⟩
        exact (hi (hq hmem.1 hmem.2.1 hmem.2.2 i)).elim
    obtain ⟨U,hu,ho,hp⟩ := mem_nhds_iff.mp hg
    exact ⟨U,ho,hp,fun _ hq => hu hq⟩
  choose U hU hmem huniq using hlocal
  obtain ⟨T,ht⟩ := hc.elim_finite_subcover U hU
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hmem _⟩)
  refine ⟨T.image Subtype.val, ?_⟩
  intro p hp h0 h1 hnc
  have hps : p ∈ S := ⟨hp,h0,h1⟩
  obtain ⟨q,hq,hpq⟩ := Set.mem_iUnion₂.mp (ht hps)
  exact Finset.mem_image.mpr ⟨q,hq,(huniq q p hpq hps hnc).symm⟩

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1_H2_R1
