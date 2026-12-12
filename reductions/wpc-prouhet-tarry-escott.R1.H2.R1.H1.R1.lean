import OMAReductions.R_wpc_prouhet_tarry_escott_R1_H2_R1
import Mathlib

/-!
# An explicit quintic test for the size-eleven antisymmetric PTE problem

Choose five rationals and adjoin 1 as the normalized first entry. Their six
values must be distinct and contain no opposite pair. Form the monic sextic
P with those roots. At their negatives interpolate the reciprocal values
of P. The sole arithmetic test left is whether this polynomial has degree
five and splits over the rationals. Multiplicities in the quintic are fine.

By reflected interpolation F = P Q satisfies F(X) + F(−X) = 1, so it
has no opposite roots. Newton sums force the odd moments through degree
nine to vanish. Clear denominators simultaneously on its root multiset.

For the interpolation method see Coppersmith, Mossinghoff, Scheinerman
and VanderKam, https://arxiv.org/abs/2304.11254. The Newton and denominator
lemmas below are from our earlier general reconstruction (@rautej1)
https://lefttoask.com/contribute/b385884f50395fed1b70 .
H1 and uniqueness are proved independently at
https://lefttoask.com/contribute/cabed419fa04fbf94844 .
H2 is open.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H1_R1
open Polynomial Lagrange Finset

def H1 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ a : Fin m → ℚ,
    Function.Injective a → (∀ i j, -a i ≠ a j) →
    let P := nodal univ a
    let Q := interpolate univ (fun i => -a i) (fun i => (P.eval (-a i))⁻¹)
    P * Q + (P * Q).comp (-X) = 1

def H2 : Prop :=
  ∃ x : Fin 5 → ℚ,
    let a : Fin 6 → ℚ := Fin.cons 1 x
    Function.Injective a ∧ (∀ i j, -a i ≠ a j) ∧
    let P := nodal univ a
    let Q := interpolate univ (fun i => -a i) (fun i => (P.eval (-a i))⁻¹)
    Q.natDegree = 5 ∧ Q.Splits

/-- Newton's recursion for a multiset, so repetitions are retained. -/
lemma moments_rec (A : Multiset ℚ) (i : ℕ) (hi : 0 < i) :
    (A.map (· ^ i)).sum = (-1 : ℚ) ^ (i + 1) * i * A.esymm i -
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i with a.1 ∈ Set.Ioo 0 i,
        (-1 : ℚ) ^ a.1 * A.esymm a.1 * (A.map (· ^ a.2)).sum := by
  let f := A.toList.get
  have hf : Finset.univ.val.map f = A := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hp (j : ℕ) : MvPolynomial.aeval f (MvPolynomial.psum _ ℚ j) =
      (A.map (· ^ j)).sum := by
    rw [MvPolynomial.psum, map_sum]
    simp only [map_pow, MvPolynomial.aeval_X]
    conv_rhs => rw [← hf, Multiset.map_map]
    rfl
  have h := congrArg (MvPolynomial.aeval f)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin A.toList.length) ℚ i hi)
  simp only [hp, map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hf] at h
  exact h

lemma moments_of_esymm {A B : Multiset ℚ} (k : ℕ)
    (he : ∀ j, 1 ≤ j → j ≤ k → A.esymm j = B.esymm j) :
    ∀ i, 1 ≤ i → i ≤ k → (A.map (· ^ i)).sum = (B.map (· ^ i)).sum := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro h1 h2
    rw [moments_rec A i h1, moments_rec B i h1, he i h1 h2]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro a ha
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    have hs : a.1 + a.2 = i := by simpa using ha
    obtain ⟨hp, hl⟩ := Set.mem_Ioo.mp ha'
    rw [he a.1 hp (by omega), ih a.2 (by omega) (by omega) (by omega)]

lemma gap_moments {F G : ℚ[X]} {k : ℕ} (hf : F.Splits) (hg : G.Splits)
    (df : F.natDegree = k + 1) (dg : G.natDegree = k + 1)
    (h : F + G = 1) :
    ∀ i, 1 ≤ i → i ≤ k → (F.roots.map (· ^ i)).sum = (G.roots.map (· ^ i)).sum := by
  have coeffs (j : ℕ) (hp : 0 < j) : F.coeff j = -G.coeff j := by
    apply eq_neg_of_add_eq_zero_left
    rw [← coeff_add, h, coeff_one, if_neg hp.ne']
  have hl : F.leadingCoeff = -G.leadingCoeff := by
    simpa only [leadingCoeff, df, dg] using coeffs (k + 1) (by omega)
  apply moments_of_esymm
  intro j hp hj
  have he := coeffs (k + 1 - j) (by omega)
  rw [coeff_eq_esymm_roots_of_splits hf (by omega),
    coeff_eq_esymm_roots_of_splits hg (by omega), df, dg,
    Nat.sub_sub_self (show j ≤ k + 1 by omega), hl, neg_mul, neg_mul, neg_inj] at he
  have hn : G ≠ 0 := by
    intro hz
    simp [hz] at dg
  exact mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hn)
    (pow_ne_zero _ (by norm_num))) he

lemma common_denom (S : Multiset ℚ) :
    ∃ t : ℕ, 0 < t ∧ ∀ a ∈ S, a.den ∣ t := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | cons a S ih =>
    obtain ⟨t, ht, h⟩ := ih
    refine ⟨a.den * t, Nat.mul_pos a.den_pos ht, ?_⟩
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (h x hx) _

lemma cast_scaled (z : ℚ → ℤ) (t : ℕ) (A : Multiset ℚ)
    (hz : ∀ a ∈ A, (z a : ℚ) = t * a) (i : ℕ) :
    ((((A.map z).map (fun n => (n ^ i : ℤ))).sum : ℤ) : ℚ) = (t : ℚ) ^ i * (A.map (· ^ i)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    have h := ih (fun x hx => hz x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, Int.cast_pow,
      hz a (Multiset.mem_cons_self _ _), h, mul_pow, mul_add]

/-- A rational split reflected gap supplies a genuine integer witness,
    including in the case of repeated roots. -/
lemma integer_witness {k : ℕ} (F : ℚ[X]) (hf : F.Splits)
    (df : F.natDegree = 2 * k + 1) (hg : F + F.comp (-X) = 1) :
    ∃ A : Multiset ℤ, A.card = 2 * k + 1 ∧ (∀ a ∈ A, -a ∉ A) ∧
      ∀ j ∈ range k, (A.map (fun a => a ^ (2 * j + 1))).sum = 0 := by
  have hn : F ≠ 0 := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  have hc : F.roots.card = 2 * k + 1 := (splits_iff_card_roots.mp hf).trans df
  have dg : (F.comp (-X)).natDegree = 2 * k + 1 := by simpa [natDegree_comp] using df
  have hs : (F.comp (-X)).Splits := by
    rw [splits_iff_card_roots, roots_comp_neg_X, Multiset.card_map, hc, dg]
  have hno (x : ℚ) (hx : x ∈ F.roots) (hy : -x ∈ F.roots) : False := by
    have hu : F.eval x = 0 := (mem_roots hn).mp hx
    have hv : F.eval (-x) = 0 := (mem_roots hn).mp hy
    have he := congrArg (eval x) hg
    rw [eval_add, eval_comp, eval_neg, eval_X, hu, hv, eval_one] at he
    norm_num at he
  obtain ⟨t, ht, h⟩ := common_denom F.roots
  let z : ℚ → ℤ := fun a => ((t / a.den : ℕ) : ℤ) * a.num
  have hz (a : ℚ) (ha : a ∈ F.roots) : (z a : ℚ) = t * a := by
    unfold z
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (h a ha)]
  refine ⟨F.roots.map z, by rw [Multiset.card_map, hc], ?_, ?_⟩
  · intro a ha hb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.mp hb
    have he : y = -x := mul_left_cancel₀ (show (t : ℚ) ≠ 0 by positivity)
      (by rw [mul_neg, ← hz x hx, ← hz y hy, e, Int.cast_neg])
    exact hno x hx (he ▸ hy)
  · intro j hj
    have hj' := mem_range.mp hj
    have hm := gap_moments hf hs df dg hg (2 * j + 1) (by omega) (by omega)
    rw [roots_comp_neg_X, Multiset.map_map] at hm
    have he : ((fun a : ℚ => a ^ (2 * j + 1)) ∘ (fun x => -x)) =
        fun x => -(x ^ (2 * j + 1)) := by
      funext x
      exact (show Odd (2 * j + 1) from ⟨j, rfl⟩).neg_pow x
    rw [he, Multiset.sum_map_neg] at hm
    have hz' : (F.roots.map (· ^ (2 * j + 1))).sum = 0 := by linarith
    apply Int.cast_injective (α := ℚ)
    rw [cast_scaled z t F.roots hz, hz', mul_zero, Int.cast_zero]

theorem main : H1 → H2 → OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1.H1 := by
  intro hi hx
  obtain ⟨x, ha, hn, hd, hs⟩ := hx
  let a : Fin 6 → ℚ := Fin.cons 1 x
  let P := nodal univ a
  let Q := interpolate univ (fun i => -a i) (fun i => (P.eval (-a i))⁻¹)
  change Q.natDegree = 5 at hd
  change Q.Splits at hs
  have hp : P.Splits := by
    rw [show P = ∏ i, (X - C (a i)) from nodal_eq _ _]
    exact Splits.prod (fun i _ => Splits.X_sub_C _)
  have hdeg : (P * Q).natDegree = 2 * 5 + 1 := by
    have hq : Q ≠ 0 := ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega)
    rw [natDegree_mul nodal_ne_zero hq, natDegree_nodal, card_univ, Fintype.card_fin, hd]
  exact integer_witness (P * Q) (hp.mul hs) hdeg (hi 6 (by decide) a ha hn)

end OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H1_R1
