import OMAStatements.S_wpc_prouhet_tarry_escott
import Mathlib

/-!
# Balanced Bézout reconstruction of ideal Prouhet–Tarry–Escott pairs

For size n = k + 1 take n + 1 seed roots across both sides, split as
evenly as possible. Given their monic polynomials P and Q, recover both
missing factors from P U + Q V = 1. Degree bounds force uniqueness.
It suffices that both cofactors split over the rationals and that U
has the largest possible degree. No distinct-root condition is needed.

This uses the constant-gap approach to PTE. Compare the symmetric
interpolation searches in Coppersmith, Mossinghoff, Scheinerman and
VanderKam, https://arxiv.org/abs/2304.11254. Here neither symmetry nor
simplicity of the roots is imposed. H2 is the unresolved seed search.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R2
open Polynomial

/-- Existence of degree-bounded Bézout cofactors. No splitting hypothesis here. -/
def H1 : Prop :=
  ∀ P Q : ℚ[X], 0 < P.natDegree → 0 < Q.natDegree → IsCoprime P Q →
    ∃ U V : ℚ[X], P * U + Q * V = 1 ∧ U.natDegree < Q.natDegree ∧ V.natDegree < P.natDegree

/-- Only k+2 rational roots are to be chosen, counting multiplicity. For these
    two seed polynomials the reduced Bézout pair is unique (see below).
    Test it for rational splitting and a single maximal-degree condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ P Q : ℚ[X],
    P.natDegree = k / 2 + 1 ∧ Q.natDegree = (k + 1) / 2 + 1 ∧
    P.Monic ∧ Q.Monic ∧ P.Splits ∧ Q.Splits ∧ IsCoprime P Q ∧
    ∀ U V : ℚ[X], P * U + Q * V = 1 →
      U.natDegree < Q.natDegree → V.natDegree < P.natDegree →
      U.natDegree + 1 = Q.natDegree ∧ U.Splits ∧ V.Splits

/-- Uniqueness allows a single extended-Euclidean computation for each pair of seeds. -/
lemma unique_pair {P Q U V S T : ℚ[X]} (hq : 0 < Q.natDegree) (hc : IsCoprime P Q)
    (e : P * U + Q * V = 1) (f : P * S + Q * T = 1)
    (hu : U.natDegree < Q.natDegree) (hs : S.natDegree < Q.natDegree) :
    U = S ∧ V = T := by
  have hd : Q ∣ P * (U - S) := by
    refine ⟨T - V, ?_⟩
    linear_combination e - f
  have he : U = S := by
    by_contra hn
    have := natDegree_le_of_dvd (hc.symm.dvd_of_dvd_mul_left hd) (sub_ne_zero.mpr hn)
    exact (not_lt.mpr this) ((natDegree_sub_le U S).trans_lt (max_lt hu hs))
  subst S
  exact ⟨rfl, mul_left_cancel₀ (ne_zero_of_natDegree_gt hq) (add_left_cancel (e.trans f.symm))⟩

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

lemma integral_moments (k : ℕ) (A B : Multiset ℚ)
    (ha : A.card = k + 1) (hb : B.card = k + 1) (hd : Disjoint A B)
    (hm : ∀ i, 1 ≤ i → i ≤ k → (A.map (· ^ i)).sum = (B.map (· ^ i)).sum) :
    ∃ U V : Multiset ℤ, U.card = k + 1 ∧ V.card = k + 1 ∧ Disjoint U V ∧
      ∀ i ∈ Finset.Icc 1 k, (U.map (· ^ i)).sum = (V.map (· ^ i)).sum := by
  obtain ⟨t, ht, h⟩ := common_denom (A + B)
  let z : ℚ → ℤ := fun a => ((t / a.den : ℕ) : ℤ) * a.num
  have hz (a : ℚ) (ha : a ∈ A + B) : (z a : ℚ) = t * a := by
    unfold z
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (h a ha)]
  have za (a) (hx : a ∈ A) := hz a (Multiset.mem_add.mpr (.inl hx))
  have zb (b) (hx : b ∈ B) := hz b (Multiset.mem_add.mpr (.inr hx))
  refine ⟨A.map z, B.map z, by simpa using ha, by simpa using hb, ?_, ?_⟩
  · apply Multiset.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨a, ha', rfl⟩ := Multiset.mem_map.mp hxa
    obtain ⟨b, hb', e⟩ := Multiset.mem_map.mp hxb
    have hab : b = a := mul_left_cancel₀ (show (t : ℚ) ≠ 0 by positivity)
      (by rw [← zb b hb', ← za a ha', e])
    exact Multiset.disjoint_left.mp hd ha' (hab ▸ hb')
  · intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    apply Int.cast_injective (α := ℚ)
    rw [cast_scaled z t A za, cast_scaled z t B zb, hm i h1 h2]

theorem main : H1 → H2 → type_of% @OMA.S_wpc_prouhet_tarry_escott.main := by
  intro h₁ h₂ k
  obtain ⟨P,Q,hp,hq,mp,mq,sp,sq,hc,hs⟩ := h₂ k
  obtain ⟨U,V,e,hu,hv⟩ := h₁ P Q (by omega) (by omega) hc
  obtain ⟨du,su,sv⟩ := hs U V e hu hv
  have nu : U ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_add] at e
    have h := natDegree_le_of_dvd (show Q ∣ (1 : ℚ[X]) from ⟨V, e.symm⟩) one_ne_zero
    rw [natDegree_one] at h
    omega
  have df : (P * U).natDegree = k + 1 := by rw [natDegree_mul mp.ne_zero nu]; omega
  have dg : (Q * V).natDegree = k + 1 := by
    rw [← natDegree_eq_of_natDegree_add_lt_left (P * U) (Q * V)
      (by rw [e, natDegree_one, df]; omega), df]
  have sf := sp.mul su
  have sg := sq.mul sv
  apply integral_moments k (P * U).roots (Q * V).roots
  · exact sf.natDegree_eq_card_roots.symm.trans df
  · exact sg.natDegree_eq_card_roots.symm.trans dg
  · apply Multiset.disjoint_left.mpr
    intro a ha hb
    have fa : eval a (P * U) = 0 := (mem_roots (ne_zero_of_natDegree_gt (show 0 < (P * U).natDegree by omega))).mp ha
    have ga : eval a (Q * V) = 0 := (mem_roots (ne_zero_of_natDegree_gt (show 0 < (Q * V).natDegree by omega))).mp hb
    have h := congrArg (eval a) e
    rw [eval_add, fa, ga, eval_one, zero_add] at h
    exact zero_ne_one h
  · exact gap_moments sf sg df dg e

end OMA.R_wpc_prouhet_tarry_escott_R2
