import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2_H2_R1
import Mathlib

/-!
# An integer partition sum with an arbitrary finite constant

Use an integer model preserving precisely the projection fibers and the
injectivity of the first column. In H3 any uniform constant works. Packing
two copies in widely spaced integer digits preserves first-column
injectivity. A projected collision in both copies is still a collision
after packing, so the partition sum can only increase relative to the
square. Iteration sharpens the constant to one. The entropy comparison
then follows by a finite Gibbs inequality. This argument treats all
positive laws without the high nonlinearity restriction.

The entropy definition is from the statement by @BhaveshKSinha. The
integer lemma uses one rational linear form, related to the earlier
finite-basis argument by @IvanWest33. Checked companion proofs follow.
-/

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.S_aist_arithmetic_kakeya_conjecture

/-- Finite Gibbs bound. Companion https://lefttoask.com/contribute/f54d2e1f9c4feeaff3f7 -/
def H1 : Prop :=
  ∀ (n k : ℕ) (p : Fin k → Fin n → ℝ) (w d : Fin n → ℝ)
    (_hw : ∀ j, 0 < w j) (_hw1 : ∑ j, w j = 1) (_hd : Function.Injective d) (c : ℝ)
    (_h : ∑ j, ∏ i, (∑ l with p i l = p i j, w l) ^ c ≤ 1),
    entropy w d ≤ c * ∑ i, entropy w (p i)

/-- Preserve every relevant collision. Companion https://lefttoask.com/contribute/e9a96aef11ce1b4ca7eb -/
def H2 : Prop :=
  ∀ (n k : ℕ) (r : Fin k → ℚ) (d y : Fin n → ℝ)
    (_hd : Function.Injective d),
    ∃ a b : Fin n → ℤ, Function.Injective a ∧ ∀ (i : Fin k) (s t : Fin n),
      (d s + (1 + (r i : ℝ)) * y s = d t + (1 + (r i : ℝ)) * y t) ↔
      ((a s : ℚ) + (1 + r i) * b s = (a t : ℚ) + (1 + r i) * b t)

/-- Weighted incidence estimate on integer graphs, with no sharp constant required. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (r : Fin k → ℚ) (C : ℝ), 0 < k ∧ 2 ≤ ε * ((k : ℝ) - 1) ∧
      Function.Injective r ∧ (∀ i, r i ≠ -1) ∧
      ∀ (ι : Type) [Fintype ι] (a b : ι → ℤ) (w : ι → ℝ),
        Function.Injective a → (∀ j, 0 < w j) → (∑ j, w j) = 1 →
        ∑ j, ∏ i : Fin k, (∑ l with
          (a l : ℚ) + (1 + r i) * b l = (a j : ℚ) + (1 + r i) * b j, w l) ^
            ((1 + ε) / (k : ℝ)) ≤ C

lemma pack_digits {ι : Type} [Fintype ι] (a : ι → ℤ) (ha : Function.Injective a) :
    ∃ B : ℤ, Function.Injective (fun j : ι × ι => a j.1 + B * a j.2) := by
  let L : ℕ := univ.sup (fun j : ι × ι => (a j.1 - a j.2).natAbs)
  let B : ℤ := (L : ℤ) + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B, ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change a i + B * a j = a k + B * a l at h
  have hdiv : B ∣ (a i - a k) := ⟨a l - a j, by rw [mul_sub]; linarith⟩
  have hsm : (a i - a k).natAbs ≤ L :=
    le_sup (f := fun z : ι × ι => (a z.1 - a z.2).natAbs) (mem_univ (i,k))
  have hit := Int.eq_zero_of_abs_lt_dvd hdiv (by unfold B; rw [abs_lt]; omega)
  have he := sub_eq_zero.mp hit
  rw [he] at h
  exact Prod.ext (ha he) (ha (mul_left_cancel₀ hb.ne' (add_left_cancel h)))

lemma amplify {k : ℕ} (r : Fin k → ℚ) (c C : ℝ) (hc : 0 ≤ c)
    (h : ∀ (ι : Type) [Fintype ι] (a b : ι → ℤ) (w : ι → ℝ),
      Function.Injective a → (∀ j, 0 < w j) → (∑ j, w j) = 1 →
      ∑ j, ∏ i : Fin k, (∑ l with
        (a l : ℚ) + (1 + r i) * b l = (a j : ℚ) + (1 + r i) * b j, w l) ^ c ≤ C)
    (ι : Type) [Fintype ι] (a b : ι → ℤ) (w : ι → ℝ)
    (ha : Function.Injective a) (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) :
    ∑ j, ∏ i : Fin k, (∑ l with
      (a l : ℚ) + (1 + r i) * b l = (a j : ℚ) + (1 + r i) * b j, w l) ^ c ≤ 1 := by
  let Z (α : Type) [Fintype α] (u v : α → ℤ) (q : α → ℝ) :=
    ∑ j, ∏ i : Fin k, (∑ l with
      (u l : ℚ) + (1 + r i) * v l = (u j : ℚ) + (1 + r i) * v j, q l) ^ c
  have bound (m : ℕ) (α : Type) [Fintype α] (u v : α → ℤ) (q : α → ℝ)
      (hu : Function.Injective u) (hq : ∀ j, 0 < q j) (hq1 : ∑ j, q j = 1) :
      Z α u v q ^ (2^m : ℕ) ≤ C := by
    induction m generalizing α with
    | zero => simpa only [pow_zero, pow_one] using h α u v q hu hq hq1
    | succ m ih =>
      obtain ⟨B,hB⟩ := pack_digits u hu
      let U := fun j : α × α => u j.1 + B * u j.2
      let V := fun j : α × α => v j.1 + B * v j.2
      let Q := fun j : α × α => q j.1 * q j.2
      have hQ (j) : 0 < Q j := mul_pos (hq _) (hq _)
      have hQ1 : ∑ j, Q j = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [Q, ← mul_sum, hq1, mul_one]
      rw [pow_succ', pow_mul]
      refine le_trans (pow_le_pow_left₀ (sq_nonneg _) ?_ _) (ih _ U V Q hB hQ hQ1)
      dsimp only [Z]
      rw [sq, sum_mul_sum, Fintype.sum_prod_type]
      refine sum_le_sum fun j _ => sum_le_sum fun t _ => ?_
      rw [← prod_mul_distrib]
      refine prod_le_prod (fun i _ => mul_nonneg
        (Real.rpow_nonneg (sum_nonneg fun l _ => (hq l).le) _)
        (Real.rpow_nonneg (sum_nonneg fun l _ => (hq l).le) _)) (fun i _ => ?_)
      rw [← Real.mul_rpow (sum_nonneg fun l _ => (hq l).le)
        (sum_nonneg fun l _ => (hq l).le)]
      refine Real.rpow_le_rpow
        (mul_nonneg (sum_nonneg fun l _ => (hq l).le) (sum_nonneg fun l _ => (hq l).le)) ?_ hc
      let S (x : α) := univ.filter (fun l =>
        (u l : ℚ) + (1 + r i) * v l = (u x : ℚ) + (1 + r i) * v x)
      calc
        _ = ∑ z ∈ S j ×ˢ S t, Q z := by rw [sum_product, sum_mul_sum]
        _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (hQ z).le)
          rintro ⟨l,s⟩ hls
          obtain ⟨hl,hs⟩ := mem_product.mp hls
          have h1 := (mem_filter.mp hl).2
          have h2 := (mem_filter.mp hs).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          dsimp only [U,V] at *
          push_cast
          linear_combination h1 + (B : ℚ) * h2
  change Z ι a b w ≤ 1
  by_contra! hbad
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C hbad
  exact hm.not_ge ((pow_le_pow_right₀ hbad.le (Nat.lt_two_pow_self (n := m)).le).trans
    (bound m ι a b w ha hw hw1))

theorem main : H1 → H2 → H3 → OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R1.H2 := by
  intro hdual hmodel hbound ε hε
  obtain ⟨k, r, C, hk, hkr, hr, hneg, hC⟩ := hbound ε hε
  refine ⟨k, r, hk, hkr, hr, hneg, ?_⟩
  intro n w d f hw hw1 hd _
  let p := fun (i : Fin k) (j : Fin n) => d j + (1 + (r i : ℝ)) * f (d j)
  let c := (1 + ε) / (k : ℝ)
  obtain ⟨a, b, ha, hp⟩ := hmodel n k r d (fun j => f (d j)) hd
  have hsharp := amplify r c C (by unfold c; positivity) hC (Fin n) a b w ha hw hw1
  have hf (i : Fin k) (j : Fin n) :
      univ.filter (fun l => p i l = p i j) =
      univ.filter (fun l => (a l : ℚ) + (1 + r i) * b l = (a j : ℚ) + (1 + r i) * b j) := by
    ext l
    simp only [mem_filter, mem_univ, true_and]
    exact hp i l j
  have hsum : ∑ j, ∏ i, (∑ l with p i l = p i j, w l) ^ c ≤ 1 := by
    simp_rw [hf]
    exact hsharp
  have he := hdual n k p w d hw hw1 hd c hsum
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm := mul_le_mul_of_nonneg_left he hk'.le
  rw [← mul_assoc, show (k : ℝ) * c = 1 + ε from mul_div_cancel₀ _ hk'.ne'] at hm
  exact hm

end OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R1_H2_R1
