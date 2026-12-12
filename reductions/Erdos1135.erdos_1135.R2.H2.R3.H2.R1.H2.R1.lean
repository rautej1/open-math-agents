import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1
import Mathlib

/-!
A parity word solving the affine equation recovers an actual cycle.
Pass to the image of the orbit so that repeated visits cost nothing.
On its odd vertices two independent constraints hold. Counting the two
unit classes modulo six gives a ninth-power estimate linear in the size
of the set. Matching vertices below the cut to their larger successors
gives a second estimate, useful even when the minimum is very large.
The finite checks in H1 and H2 leave a set of at least 2301 distinct
odd vertices in the remaining obstruction H3.
-/

-- Credit: @rautej1
-- Parent reductions by @ubuwaits and @aaddbda.
-- Uses: #2445774, #2445775, #2445776, #2445777, #2445778
-- The realization and orbit-minimum arguments below adapt @AlAntonov's
-- desk contribution on this exact step. The ninth power estimate refines
-- the rank argument from @ubuwaits in the ancestor reduction R2.
namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1_H2_R1

open Finset Function

/-- Bounded descent. A finite certificate by splitting affine progressions
at each parity change suffices for this step. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 1 < n → n ≤ 524288 → ∃ k : ℕ, T^[k] n < n

/-- Only the least exponent k with 3^s < 2^k needs checking for each
s < 2301. The linear window suffices except at 1636. The paired
window rules out this exception. -/
def H2 : Prop :=
  ∀ B s k : ℕ, 524288 ≤ B → 3 ^ s < 2 ^ k →
    (B - 3) * (2 ^ k) ^ 9 ≤ (B - 3 + 3 * s) * (3 ^ s) ^ 9 →
    (3 * 524288 * (4 * 524288 - 1)) ^ s * (2 ^ k) ^ 2 ≤
      ((3 * 524288 + 1) * (4 * 524288)) ^ s * (3 ^ s) ^ 2 → 2301 ≤ s

/-- Find a missing incoming edge in a finite set of distinct odd units.
Only sets in the narrow power window, with exact product balance, and
with prescribed edges in the bottom part of the set need be considered. -/
def H3 : Prop :=
  ∀ (U : Finset ℕ) (m k : ℕ), m ∈ U → 524288 < m → 2301 ≤ U.card →
    (∀ x ∈ U, m ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0) →
    (∀ x ∈ U, 3 * x + 1 < 4 * m → x % 4 = 3 ∧ (3 * x + 1) / 2 ∈ U) →
    3 ^ U.card < 2 ^ k →
    (m - 3) * (2 ^ k) ^ 9 ≤ (m - 3 + 3 * U.card) * (3 ^ U.card) ^ 9 →
    2 ^ k * (∏ x ∈ U, x) = (∏ x ∈ U, (3 * x + 1)) →
    ∃ x ∈ U, ∀ y ∈ U, ∀ d : ℕ, 3 * y + 1 ≠ 2 ^ (d + 1) * x

lemma offset_insert (P : Finset ℕ → ℕ) (hP : ∀ S, P S = ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card)
    (S : Finset ℕ) {k : ℕ} (hS : S ⊆ range k) :
    P (insert k S) = 3 * P S + 2 ^ k := by
  have hn : k ∉ S := fun h => (lt_irrefl k) (mem_range.mp (hS h))
  have hz : (insert k S).filter (fun j => k < j) = ∅ := by
    ext j
    simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
    rintro (rfl | hj) hlt
    · exact (lt_irrefl _) hlt
    · exact (not_lt_of_ge (mem_range.mp (hS hj)).le) hlt
  have ht (i : ℕ) (hi : i ∈ S) :
      2 ^ i * 3 ^ ((insert k S).filter fun j => i < j).card =
        3 * (2 ^ i * 3 ^ (S.filter fun j => i < j).card) := by
    rw [filter_insert, if_pos (mem_range.mp (hS hi)), card_insert_of_notMem, pow_succ]
    · ring
    · exact fun h => hn (mem_filter.mp h).1
  rw [hP, hP]
  rw [sum_insert hn, hz, card_empty, pow_zero, mul_one, sum_congr rfl ht, ← mul_sum]
  ac_rfl

lemma realize (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (P : Finset ℕ → ℕ) (hP : ∀ S, P S = ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card)
    (k n : ℕ) (S : Finset ℕ) (hS : S ⊆ range k)
    (hd : 2 ^ k ∣ 3 ^ S.card * n + P S) :
    S = (range k).filter (fun i => T^[i] n % 2 = 1) ∧
      3 ^ S.card * n + P S = 2 ^ k * T^[k] n := by
  induction k generalizing S with
  | zero =>
    have h : S = ∅ := by simpa using hS
    subst S
    simp [hP]
  | succ k ih =>
    rw [pow_succ] at hd
    by_cases hk : k ∈ S
    · let A := S.erase k
      have hiS : insert k A = S := insert_erase hk
      have hA : A ⊆ range k := by
        intro j hj
        have hne := (mem_erase.mp hj).1
        have hj' := mem_range.mp (hS (mem_erase.mp hj).2)
        exact mem_range.mpr (by omega)
      have hnot : k ∉ A := by exact notMem_erase _ _
      have hform : 3 ^ S.card * n + P S =
          3 * (3 ^ A.card * n + P A) + 2 ^ k := by
        rw [← hiS, offset_insert P hP A hA, card_insert_of_notMem hnot, pow_succ]
        ring
      rw [hform] at hd
      have hdiv : 2 ^ k ∣ 3 * (3 ^ A.card * n + P A) := by
        exact (Nat.dvd_add_iff_left dvd_rfl).mpr (dvd_trans (dvd_mul_right _ 2) hd)
      have hc : (2 ^ k : ℕ).Coprime 3 := ((by decide : Nat.Coprime 3 2).pow_right k).symm
      obtain ⟨hfilter, hval⟩ := ih A hA (hc.dvd_of_dvd_mul_left hdiv)
      rw [hval, show 3 * (2 ^ k * T^[k] n) + 2 ^ k =
        2 ^ k * (3 * T^[k] n + 1) by ring] at hd
      have hodd : T^[k] n % 2 = 1 := by
        have hh := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd)
        omega
      refine ⟨?_, ?_⟩
      · rw [← hiS, range_add_one, filter_insert, if_pos hodd, hfilter]
      · rw [hform, hval, iterate_succ_apply', hT, if_neg (by omega), pow_succ]
        have hmul : 2 * ((3 * T^[k] n + 1) / 2) =
            3 * T^[k] n + 1 := by omega
        rw [Nat.mul_assoc, hmul]
        ring
    · have hsmall : S ⊆ range k := by
        intro j hj
        have hne : j ≠ k := fun he => hk (he ▸ hj)
        have hj' := mem_range.mp (hS hj)
        exact mem_range.mpr (by omega)
      obtain ⟨hfilter, hval⟩ := ih S hsmall (dvd_trans (dvd_mul_right _ 2) hd)
      rw [hval] at hd
      have heven : T^[k] n % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd)
      refine ⟨?_, ?_⟩
      · rw [range_add_one, filter_insert, if_neg (by omega)]
        exact hfilter
      · rw [hval, iterate_succ_apply', hT, if_pos heven, pow_succ]
        have hmul : 2 * (T^[k] n / 2) = T^[k] n := by omega
        rw [Nat.mul_assoc, hmul]

lemma cycle_of_equation (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (P : Finset ℕ → ℕ) (hP : ∀ S, P S = ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card)
    (k n : ℕ) (S : Finset ℕ) (hS : S ⊆ range k)
    (h : 2 ^ k * n = 3 ^ S.card * n + P S) :
    S = (range k).filter (fun i => T^[i] n % 2 = 1) ∧ T^[k] n = n := by
  obtain ⟨hS', ht⟩ := realize T hT P hP k n S hS (h ▸ dvd_mul_right _ _)
  rw [← h] at ht
  exact ⟨hS', (Nat.eq_of_mul_eq_mul_left (by positivity) ht).symm⟩

lemma positive_iterate (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (n : ℕ) (hn : 0 < n) (i : ℕ) : 0 < T^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [iterate_succ_apply', hT]
    split <;> omega

lemma multiples_fix (T : ℕ → ℕ) (k n : ℕ) (hfix : T^[k] n = n) (a : ℕ) :
    T^[a * k] n = n := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, iterate_add_apply, hfix, ih]

lemma one_orbit (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (i : ℕ) : T^[i] 1 = 1 ∨ T^[i] 1 = 2 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h <;> rw [h, hT] <;> decide

lemma cycle_gt_of_descent (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (B k n : ℕ) (hk : 0 < k) (hn : 2 < n)
    (hfix : T^[k] n = n)
    (hdesc : ∀ x : ℕ, 1 < x → x ≤ B → ∃ j : ℕ, T^[j] x < x) :
    ∀ i : ℕ, B < T^[i] n := by
  classical
  have hex : ∃ v : ℕ, ∃ t : ℕ, T^[t] n = v := ⟨n, 0, rfl⟩
  let v := Nat.find hex
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  change T^[t] n = v at ht
  have hmin (i : ℕ) : v ≤ T^[i] n := Nat.find_min' hex ⟨i, rfl⟩
  have hpos : 0 < v := ht ▸ positive_iterate T hT n (by omega) t
  have hv : 1 < v := by
    by_contra! h
    have hone : v = 1 := by omega
    have htk : t ≤ (t + 1) * k := by
      exact (Nat.le_succ t).trans (Nat.le_mul_of_pos_right _ hk)
    let d := (t + 1) * k - t
    have hf : T^[d] v = n := by
      rw [← ht, ← iterate_add_apply, show d + t = (t + 1) * k by
        exact Nat.sub_add_cancel htk]
      exact multiples_fix T k n hfix (t + 1)
    rw [hone] at hf
    rcases one_orbit T hT d with hx | hx <;> omega
  have hB : B < v := by
    by_contra! h
    obtain ⟨j, hj⟩ := hdesc v hv h
    have hj' : T^[j] v = T^[j + t] n := by rw [← ht, iterate_add_apply]
    rw [hj'] at hj
    exact (not_lt_of_ge (hmin (j + t))) hj
  exact fun i => hB.trans_le (hmin i)

/-- Map the residues 6i+1, 6i+5 to adjacent slots 2i, 2i+1. -/
lemma unit_rank (b u : ℕ) (S : Finset ℕ)
    (hu : b + 3 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0)
    (hs : ∀ j ∈ S, b + 3 ≤ j ∧ j % 2 = 1 ∧ j % 3 ≠ 0)
    (hm : ∀ j ∈ S, j < u) : b + 3 * S.card + 2 ≤ u := by
  let f := fun j : ℕ => 2 * (j / 6) + if j % 6 = 1 then 0 else 1
  have hf (j : ℕ) (hj : j % 2 = 1) (hj' : j % 3 ≠ 0) :
      3 * f j + 1 ≤ j ∧ j ≤ 3 * f j + 2 := by
    dsimp [f]
    split <;> omega
  have hu' := hf u hu.2.1 hu.2.2
  have hcard : S.card ≤ (Ico ((b + 3) / 3) (f u)).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      have h := hs j hj
      have h' := hf j h.2.1 h.2.2
      have hju := hm j hj
      apply mem_Ico.mpr
      omega
    · intro i hi j hj hij
      have h := hs i hi
      have g := hs j hj
      have h' := hf i h.2.1 h.2.2
      have g' := hf j g.2.1 g.2.2
      omega
  rw [Nat.card_Ico] at hcard
  omega

set_option maxHeartbeats 800000 in
lemma unit_factor (c u : ℕ) (h : c + 2 ≤ u) :
    (3 * u + 1) ^ 9 * c ≤ (3 * u) ^ 9 * (c + 3) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- Packing distinct odd units gives a telescoping ninth-power estimate. -/
lemma unit_correction (b : ℕ) (S : Finset ℕ)
    (hs : ∀ j ∈ S, b + 3 ≤ j ∧ j % 2 = 1 ∧ j % 3 ≠ 0) :
    b * (∏ j ∈ S, (3 * j + 1)) ^ 9 ≤
      (b + 3 * S.card) * (∏ j ∈ S, (3 * j)) ^ 9 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert u S hm ih =>
    have hu := hs u (mem_insert_self _ _)
    have hp : ∀ j ∈ S, b + 3 ≤ j ∧ j % 2 = 1 ∧ j % 3 ≠ 0 :=
      fun j hj => hs j (mem_insert_of_mem hj)
    have hn : u ∉ S := fun h => (lt_irrefl u) (hm u h)
    have hr := unit_factor (b + 3 * S.card) u (unit_rank b u S hu hp hm)
    rw [prod_insert hn, prod_insert hn, card_insert_of_notMem hn, mul_pow, mul_pow]
    calc
      _ = (3 * u + 1) ^ 9 * (b * (∏ j ∈ S, (3 * j + 1)) ^ 9) := by ring
      _ ≤ (3 * u + 1) ^ 9 * ((b + 3 * S.card) * (∏ j ∈ S, (3 * j)) ^ 9) :=
        Nat.mul_le_mul_left _ (ih hp)
      _ = (3 * u + 1) ^ 9 * (b + 3 * S.card) * (∏ j ∈ S, (3 * j)) ^ 9 := by ring
      _ ≤ (3 * u) ^ 9 * (b + 3 * S.card + 3) * (∏ j ∈ S, (3 * j)) ^ 9 :=
        Nat.mul_le_mul_right _ hr
      _ = _ := by ring

/-- Pass to a finite invariant set before counting odd values.
This discards all duplications if the supplied word repeats a shorter word. -/
lemma invariant_image (T : ℕ → ℕ) (k n : ℕ) (hk : 0 < k) (hfix : T^[k] n = n) :
    ∃ V : Finset ℕ, V.Nonempty ∧ V.image T = V ∧
      ∀ x ∈ V, ∃ i : ℕ, T^[i] n = x := by
  let V := (range k).image fun i => T^[i] n
  have hn : n ∈ V := mem_image.mpr ⟨0, mem_range.mpr hk, rfl⟩
  refine ⟨V, ⟨n, hn⟩, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rw [← iterate_succ_apply' T]
      have hik := mem_range.mp hi
      by_cases he : i.succ = k
      · rw [he, hfix]
        exact hn
      · exact mem_image.mpr ⟨i + 1, mem_range.mpr (by omega), rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hik := mem_range.mp hi
      cases i with
      | zero =>
        refine mem_image.mpr ⟨T^[k-1] n, mem_image.mpr ⟨k-1, mem_range.mpr (by omega), rfl⟩, ?_⟩
        rw [← iterate_succ_apply' T, show (k-1).succ = k by omega, hfix, iterate_zero_apply]
      | succ i =>
        exact mem_image.mpr ⟨T^[i] n, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩,
          (iterate_succ_apply' T i n).symm⟩
  · intro x hx
    obtain ⟨i, _, he⟩ := mem_image.mp hx
    exact ⟨i, he⟩

/-- An even predecessor is strictly larger. A largest point without an
odd ancestor would therefore have an odd ancestor after all. -/
lemma odd_predecessor (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (V : Finset ℕ) (hV : V.image T = V) (hp : ∀ x ∈ V, 0 < x) :
    ∀ x ∈ V, ∃ y ∈ V, y % 2 = 1 ∧ ∃ d : ℕ, 3 * y + 1 = 2 ^ (d + 1) * x := by
  classical
  let P := fun x : ℕ => ∃ y ∈ V, y % 2 = 1 ∧ ∃ d : ℕ, 3 * y + 1 = 2 ^ (d + 1) * x
  change ∀ x ∈ V, P x
  by_contra! h
  obtain ⟨z, hz, hz'⟩ := h
  let D := V.filter fun x => ¬ P x
  have hd : D.Nonempty := ⟨z, mem_filter.mpr ⟨hz, hz'⟩⟩
  let x := D.max' hd
  obtain ⟨hx, hbad⟩ := mem_filter.mp (D.max'_mem hd)
  have hh : x ∈ V.image T := hV.symm ▸ (show x ∈ V from hx)
  obtain ⟨y, hy, he⟩ := mem_image.mp hh
  have hxpos := hp x hx
  change ¬ P x at hbad
  apply hbad
  rw [hT] at he
  split at he
  · have hyx : y = 2 * x := by omega
    have hg : P y := by
      by_contra hn
      have hl : y ≤ x := D.le_max' y (mem_filter.mpr ⟨hy, hn⟩)
      omega
    obtain ⟨w, hw, hw', d, hdw⟩ := hg
    refine ⟨w, hw, hw', d + 1, ?_⟩
    rw [hdw, hyx, pow_succ _ (d+1), mul_assoc]
  · exact ⟨y, hy, by omega, 0, by norm_num; omega⟩

/-- Cancel the even terms from the product of the shortcut equations
over the invariant set. The map really permutes the set. -/
lemma balance (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (V : Finset ℕ) (hV : V.image T = V) (hp : ∀ x ∈ V, 0 < x) :
    let U := V.filter (fun x => x % 2 = 1)
    2 ^ V.card * (∏ x ∈ U, x) = ∏ x ∈ U, (3 * x + 1) := by
  let p := fun x : ℕ => x % 2 = 1
  let U := V.filter p
  let E := V.filter fun x => ¬ p x
  have he : 0 < ∏ x ∈ E, x := prod_pos fun x hx => hp x (mem_filter.mp hx).1
  have hperm : (∏ x ∈ V, T x) = ∏ x ∈ V, x := by
    have hi : Set.InjOn T V := card_image_iff.mp (by rw [hV])
    calc
      _ = ∏ x ∈ V.image T, x := (prod_image (f := fun x => x) hi).symm
      _ = _ := by rw [hV]
  have ho : (∏ x ∈ U, 2 * T x) = ∏ x ∈ U, (3 * x + 1) := by
    apply prod_congr rfl
    intro x hx
    have h : x % 2 = 1 := (mem_filter.mp hx).2
    rw [hT, if_neg (by omega)]
    omega
  have hn : (∏ x ∈ E, 2 * T x) = ∏ x ∈ E, x := by
    apply prod_congr rfl
    intro x hx
    have h : x % 2 ≠ 1 := (mem_filter.mp hx).2
    rw [hT, if_pos (by omega)]
    omega
  apply Nat.eq_of_mul_eq_mul_right he
  calc
    _ = 2 ^ V.card * (∏ x ∈ V, x) := by
      rw [mul_assoc, ← prod_filter_mul_prod_filter_not V p (fun x => x)]
    _ = ∏ x ∈ V, 2 * T x := by rw [prod_mul_distrib, prod_const, hperm]
    _ = _ := by rw [← prod_filter_mul_prod_filter_not V p (fun x => 2 * T x), ho, hn]

lemma window (U : Finset ℕ) (hU : U.Nonempty) (b k : ℕ)
    (hu : ∀ x ∈ U, b + 3 ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0)
    (hbal : 2 ^ k * (∏ x ∈ U, x) = ∏ x ∈ U, (3 * x + 1)) :
    3 ^ U.card < 2 ^ k ∧ b * (2 ^ k) ^ 9 ≤ (b + 3 * U.card) * (3 ^ U.card) ^ 9 := by
  have hp (x : ℕ) (hx : x ∈ U) : 0 < x := by have := (hu x hx).1; omega
  have hprod : 0 < ∏ x ∈ U, x := prod_pos hp
  have ht : (∏ x ∈ U, 3 * x) = 3 ^ U.card * (∏ x ∈ U, x) := by
    rw [prod_mul_distrib, prod_const]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := ∏ x ∈ U, x)
    rw [hbal, ← ht]
    exact prod_lt_prod_of_nonempty (fun x hx => Nat.mul_pos (by decide) (hp x hx))
      (fun x _ => Nat.lt_succ_self _) hU
  · have h := unit_correction b U hu
    rw [← hbal, ht, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos hprod _)

/-- A uniform upper bound for the correction on one part of a partition. -/
lemma uniform (a : ℕ) (S : Finset ℕ) (ha : ∀ x ∈ S, a ≤ 3 * x) :
    a ^ S.card * (∏ x ∈ S, (3 * x + 1)) ≤
      (a + 1) ^ S.card * (∏ x ∈ S, (3 * x)) := by
  rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod'
  intro x hx
  nlinarith only [ha x hx]

/-- If the lower part has at most as many points as the upper part, we
can bound each pair by the two endpoint factors. Extra upper points only
improve this bound. -/
lemma pair_bound (a c l h r t : ℕ) (ha : 0 < a) (hac : a ≤ c) (hl : l ≤ h)
    (hr : a ^ l * c ^ h * r ≤ (a + 1) ^ l * (c + 1) ^ h * t) :
    (a * c) ^ (l + h) * r ^ 2 ≤ ((a + 1) * (c + 1)) ^ (l + h) * t ^ 2 := by
  have hc : 0 < c := ha.trans_le hac
  have hbase : a * c * (c + 1) ^ 2 ≤ (a + 1) * (c + 1) * c ^ 2 := by
    have := Nat.mul_le_mul_right (c * (c + 1)) hac
    nlinarith only [this]
  have hrel : (a * c) ^ (l + h) * ((a + 1) ^ l * (c + 1) ^ h) ^ 2 ≤
      ((a + 1) * (c + 1)) ^ (l + h) * (a ^ l * c ^ h) ^ 2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hd := Nat.pow_le_pow_left hbase d
    have hp := Nat.mul_le_mul_left ((a * c) ^ (l + l) * ((a + 1) * (c + 1)) ^ (l + l)) hd
    simp only [pow_add, mul_pow, ← pow_mul, Nat.mul_comm 2 d] at hp ⊢
    convert hp using 1 <;> ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (a ^ l * c ^ h) ^ 2 by positivity)
  calc
    _ = (a * c) ^ (l + h) * (a ^ l * c ^ h * r) ^ 2 := by ring
    _ ≤ (a * c) ^ (l + h) * ((a + 1) ^ l * (c + 1) ^ h * t) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = (a * c) ^ (l + h) * ((a + 1) ^ l * (c + 1) ^ h) ^ 2 * t ^ 2 := by ring
    _ ≤ ((a + 1) * (c + 1)) ^ (l + h) * (a ^ l * c ^ h) ^ 2 * t ^ 2 :=
      Nat.mul_le_mul_right _ hrel
    _ = _ := by ring

/-- Each small odd value has a distinct successor above the cut.
This compensates for the larger correction on the small values. -/
lemma paired_window (U : Finset ℕ) (B m k : ℕ) (hb : 1 ≤ B) (hbm : B ≤ m)
    (hm : ∀ x ∈ U, m ≤ x)
    (hlow : ∀ x ∈ U, 3 * x + 1 < 4 * m → x % 4 = 3 ∧ (3 * x + 1) / 2 ∈ U)
    (hbal : 2 ^ k * (∏ x ∈ U, x) = ∏ x ∈ U, (3 * x + 1)) :
    (3 * B * (4 * B - 1)) ^ U.card * (2 ^ k) ^ 2 ≤
      ((3 * B + 1) * (4 * B)) ^ U.card * (3 ^ U.card) ^ 2 := by
  let p := fun x : ℕ => 3 * x + 1 < 4 * m
  let L := U.filter p
  let H := U.filter fun x => ¬ p x
  have hcard : L.card ≤ H.card := by
    apply card_le_card_of_injOn (fun x => (3 * x + 1) / 2)
    · intro x hx
      obtain ⟨h, h'⟩ := mem_filter.mp hx
      have hy := (hlow x h h').2
      have := hm x h
      exact mem_filter.mpr ⟨hy, show ¬ (3 * ((3 * x + 1) / 2) + 1 < 4 * m) by omega⟩
    · intro x _ y _ he
      dsimp at he
      omega
  have hL := uniform (3 * B) L (by
    intro x hx
    have := hm x (mem_filter.mp hx).1
    omega)
  have hH := uniform (4 * B - 1) H (by
    intro x hx
    have h : ¬ (3 * x + 1 < 4 * m) := (mem_filter.mp hx).2
    omega)
  have hsum : L.card + H.card = U.card := card_filter_add_card_filter_not p
  have hp : 0 < ∏ x ∈ U, x := prod_pos fun x hx => by have := hm x hx; omega
  have h := Nat.mul_le_mul hL hH
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((3 * B + 1) ^ L.card),
      prod_filter_mul_prod_filter_not U p (fun x => 3 * x + 1),
      prod_filter_mul_prod_filter_not U p (fun x => 3 * x), ← hbal,
      prod_mul_distrib, prod_const, ← mul_assoc, ← mul_assoc] at h
  have ht := Nat.le_of_mul_le_mul_right h hp
  have hh := pair_bound _ _ _ _ _ _ (by omega) (by omega) hcard ht
  rwa [hsum, show 4 * B - 1 + 1 = 4 * B by omega] at hh

/-- At the bottom of the set an odd step cannot be followed by a
second halving. That would give a value below the minimum. -/
lemma bottom (T : ℕ → ℕ) (hT : ∀ a, T a = if a % 2 = 0 then a / 2 else (3 * a + 1) / 2)
    (V : Finset ℕ) (hV : V.image T = V) (m : ℕ) (hm : ∀ x ∈ V, m ≤ x)
    (x : ℕ) (hx : x ∈ V) (ho : x % 2 = 1) (hl : 3 * x + 1 < 4 * m) :
    x % 4 = 3 ∧ (3 * x + 1) / 2 ∈ V.filter (fun y => y % 2 = 1) := by
  have hs (y : ℕ) (hy : y ∈ V) : T y ∈ V := by
    exact hV ▸ (show T y ∈ V.image T from mem_image_of_mem T hy)
  have he : T x = (3 * x + 1) / 2 := by rw [hT, if_neg (by omega)]
  have h1 := hs x hx
  rw [he] at h1
  have h2 := hm _ (hs _ h1)
  rw [hT] at h2
  split at h2
  · omega
  · exact ⟨by omega, mem_filter.mpr ⟨h1, by omega⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 k n S hn hS _ hlt _ heq
  let T := fun a : ℕ => if a % 2 = 0 then a / 2 else (3 * a + 1) / 2
  let P := fun A : Finset ℕ => ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hlt
    exact (not_lt_of_ge (Nat.one_le_pow S.card 3 (by decide))) hlt
  obtain ⟨_, hfix⟩ := cycle_of_equation T (fun _ => rfl) P (fun _ => rfl) k n S hS heq
  have hlarge := cycle_gt_of_descent T (fun _ => rfl) 524288 k n hk (by omega) hfix h1
  obtain ⟨V, hv, hV, hiter⟩ := invariant_image T k n hk hfix
  have hbig (x : ℕ) (hx : x ∈ V) : 524288 < x := by
    obtain ⟨i, rfl⟩ := hiter x hx
    exact hlarge i
  have hp (x : ℕ) (hx : x ∈ V) : 0 < x := lt_trans (by decide) (hbig x hx)
  let m := V.min' hv
  have hm : m ∈ V := V.min'_mem hv
  have hmin (x : ℕ) (hx : x ∈ V) : m ≤ x := V.min'_le x hx
  have hm' := hbig m hm
  let U := V.filter fun x => x % 2 = 1
  have hmu : m ∈ U := by
    have hh : T m ∈ V := hV ▸ (show T m ∈ V.image T from mem_image_of_mem T hm)
    have h := hmin _ hh
    dsimp [T] at h
    exact mem_filter.mpr ⟨hm, by split at h <;> omega⟩
  have hpred := odd_predecessor T (fun _ => rfl) V hV hp
  have hu (x : ℕ) (hx : x ∈ U) : m ≤ x ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
    obtain ⟨hx', ho⟩ := mem_filter.mp hx
    refine ⟨hmin x hx', ho, ?_⟩
    obtain ⟨y, _, _, d, hd⟩ := hpred x hx'
    intro h
    have hh : 3 ∣ 3 * y + 1 := hd.symm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
    omega
  have hlow (x : ℕ) (hx : x ∈ U) := bottom T (fun _ => rfl) V hV m hmin x
    (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hbal := balance T (fun _ => rfl) V hV hp
  obtain ⟨hl, hw⟩ := window U ⟨m, hmu⟩ (m - 3) V.card (by
    intro x hx
    obtain ⟨ha, hb, hc⟩ := hu x hx
    exact ⟨by omega, hb, hc⟩) hbal
  have hpair := paired_window U 524288 m V.card (by decide) hm'.le
    (fun x hx => (hu x hx).1) hlow hbal
  have hcount := h2 m U.card V.card hm'.le hl hw hpair
  obtain ⟨x, hx, hmiss⟩ := h3 U m V.card hmu hm' hcount hu hlow hl hw hbal
  obtain ⟨y, hy, ho, d, he⟩ := hpred x (mem_filter.mp hx).1
  exact hmiss y (mem_filter.mpr ⟨hy, ho⟩) d he

end OMA.R_Erdos1135_erdos_1135_R2_H2_R3_H2_R1_H2_R1

