import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R3
import Mathlib

/-!
# Sawin's relative class-number bound in absolute degree six

For every totally complex quadratic extension K of a cubic base field F, the
relative class-number inequality in Sawin's Lemma 9 holds for every admissible
real parameter. The proof needs no residue inequality, theta reflection,
finite-conductor assumption, or enumeration of number fields.

Choose least-norm integral ideals in the relative class group. Prime-ideal
factorization embeds their representatives into three pairs of positive integers
with bounded product. The coordinates within each pair are coprime. Excluding
pairs with two even entries gives a sharp enough hyperbola count. Telescoping
harmonic sums and exact rational polynomial certificates prove
  #tuples ≤ B^(7/6) (log B + 86/25)^3 / 6.
The discriminant tower and explicit scalar comparison with π recover Sawin's
constant. The public theorem is OMA.SawinSextic.sextic_class_number_bound.

Will Sawin, An explicit lower bound for the unit distance problem, Lemma 9.
https://arxiv.org/abs/2605.20579
Credit: @rautej1. SPDX-License-Identifier: Apache-2.0.
-/
-- Credit: @rautej1
/- Relative class representatives in quadratic extensions, paired prime coordinates,
and the harmonic simplex estimate for six positive integers. -/

namespace OMA.PrimePacking

open scoped Classical

variable {A J : Type*}

noncomputable def coord (p f : A → ℕ) (label : A → J) (l : Multiset A) (j : J) : ℕ :=
  (l.map fun x => if label x = j then (p x)^(f x) else 1).prod

theorem coord_pos (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
    (l : Multiset A) (j : J) : 0 < coord p f label l j := by
  induction l using Multiset.induction with
  | empty => simp [coord]
  | cons x l ih =>
    simp only [coord, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    split <;> positivity [hp x |>.pos]

theorem coord_prod [Fintype J] (p f : A → ℕ) (label : A → J) (l : Multiset A) :
    ∏ j, coord p f label l j = (l.map fun x => (p x)^(f x)).prod := by
  induction l using Multiset.induction with
  | empty => simp [coord]
  | cons x l ih =>
    simp only [coord, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [Finset.prod_mul_distrib, ih]
    simp

theorem coord_valuation (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
    (unique : ∀ x y, p x = p y → label x = label y → x = y)
    (l : Multiset A) (x : A) :
    (coord p f label l (label x)).factorization (p x) = l.count x * f x := by
  induction l using Multiset.induction with
  | empty => simp [coord]
  | cons y l ih =>
    have hc : coord p f label (y ::ₘ l) (label x) =
        (if label y = label x then p y ^ f y else 1) * coord p f label l (label x) := by simp [coord]
    rw [hc, Nat.factorization_mul (by split <;> positivity [hp y |>.pos])
      (coord_pos p f label hp l (label x)).ne', Finsupp.add_apply, ih]
    by_cases e : y = x
    · subst y
      simp [Nat.Prime.factorization_pow (hp x), Nat.add_mul, Nat.add_comm]
    · have ene : x ≠ y := Ne.symm e
      by_cases h : label y = label x
      · have hne : p y ≠ p x := fun eq => e (unique y x eq h)
        simp [ene, h, Ne.symm hne, (hp y).factorization_pow]
      · simp [ene, h]

theorem coord_injective (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
    (hf : ∀ x, 0 < f x) (unique : ∀ x y, p x = p y → label x = label y → x = y) :
    Function.Injective (coord p f label) := by
  intro l m heq
  apply Multiset.ext.mpr
  intro x
  have h := congrArg (fun a : J → ℕ => (a (label x)).factorization (p x)) heq
  change (coord p f label l (label x)).factorization (p x) =
    (coord p f label m (label x)).factorization (p x) at h
  simp only [coord_valuation p f label hp unique] at h
  exact Nat.eq_of_mul_eq_mul_right (hf x) h

end OMA.PrimePacking

namespace OMA.Louboutin

open NumberField
open scoped NumberField Classical

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

noncomputable local instance primeFiberFintype (P : Ideal (𝓞 F)) [P.IsPrime] :
    Fintype (P.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver P).fintype

/-- The three possible decomposition types of a prime in a quadratic extension. -/
theorem quadratic_splitting (hdeg : Module.finrank F K = 2) (P : Ideal (𝓞 F)) [P.IsPrime] :
    (Nat.card (P.primesOver (𝓞 K)) = 2 ∧ ∀ Q : P.primesOver (𝓞 K),
      Q.val.ramificationIdx (𝓞 F) = 1 ∧ Q.val.inertiaDeg (𝓞 F) = 1) ∨
    (Nat.card (P.primesOver (𝓞 K)) = 1 ∧ ∀ Q : P.primesOver (𝓞 K),
      Q.val.ramificationIdx (𝓞 F) = 1 ∧ Q.val.inertiaDeg (𝓞 F) = 2) ∨
    (Nat.card (P.primesOver (𝓞 K)) = 1 ∧ ∀ Q : P.primesOver (𝓞 K),
      Q.val.ramificationIdx (𝓞 F) = 2 ∧ Q.val.inertiaDeg (𝓞 F) = 1) := by
  let V := P.primesOver (𝓞 K)
  let e := fun Q : V => Q.val.ramificationIdx (𝓞 F)
  let f := fun Q : V => Q.val.inertiaDeg (𝓞 F)
  have ep (Q : V) : 0 < e Q := Q.val.ramificationIdx_pos _
  have fp (Q : V) : 0 < f Q := Q.val.inertiaDeg_pos _
  have wt (Q : V) : 0 < e Q*f Q := Nat.mul_pos (ep Q) (fp Q)
  have one_case (Q : V) (h : e Q*f Q = 1) : e Q = 1 ∧ f Q = 1 :=
    ⟨Nat.dvd_one.mp (h ▸ Nat.dvd_mul_right _ _), Nat.dvd_one.mp (h ▸ Nat.dvd_mul_left _ _)⟩
  have total : ∑ q : V, e q * f q = 2 := by
    rw [← hdeg, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K]
    exact Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
  have upper : Fintype.card V ≤ 2 := calc
    _ = ∑ _ : V, 1 := by simp
    _ ≤ ∑ q : V, e q * f q := Finset.sum_le_sum (fun q _ => wt q)
    _ = 2 := total
  have pos : 0 < Fintype.card V := Fintype.card_pos
  simp only [Nat.card_eq_fintype_card]
  by_cases hc : Fintype.card V = 2
  · refine Or.inl ⟨hc, ?_⟩
    obtain ⟨a,b,hab,all⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset V).card = 2 from hc)
    rw [all, Finset.sum_pair hab] at total
    have ha : e a * f a = 1 := by have := wt a; have := wt b; omega
    have hb : e b * f b = 1 := by have := wt a; have := wt b; omega
    intro Q
    have hm : Q ∈ ({a,b} : Finset V) := all ▸ Finset.mem_univ Q
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact one_case _ ha
    · obtain rfl := Finset.mem_singleton.mp h
      exact one_case _ hb
  · have hc1 : Fintype.card V = 1 := by omega
    obtain ⟨a,all⟩ := Finset.card_eq_one.mp (show (Finset.univ : Finset V).card = 1 from hc1)
    rw [all,Finset.sum_singleton] at total
    have eq_a (Q : V) : Q = a := Finset.mem_singleton.mp (all ▸ Finset.mem_univ Q)
    have dv : e a ∣ 2 := total ▸ Nat.dvd_mul_right (e a) (f a)
    rcases (Nat.dvd_prime Nat.prime_two).mp dv with he | he
    · refine Or.inr (Or.inl ⟨hc1, fun Q => ?_⟩)
      obtain rfl := eq_a Q
      exact ⟨he,by simpa [he] using total⟩
    · rw [he] at total
      have hf : f a = 1 := by omega
      exact Or.inr (Or.inr ⟨hc1, fun Q => eq_a Q ▸ ⟨he,hf⟩⟩)

end OMA.Louboutin

namespace OMA.SawinSextic

open NumberField NumberField.InfinitePlace Module Real
open scoped nonZeroDivisors

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- The relative quotient of the class group by extension of base classes. -/
abbrev RelativeClasses := ClassGroup (𝓞 K) ⧸ (ClassGroup.extendedHom (𝓞 F) (𝓞 K)).range

noncomputable def relativeIdealClass : (Ideal (𝓞 K))⁰ →* RelativeClasses F K :=
  (QuotientGroup.mk' (ClassGroup.extendedHom (𝓞 F) (𝓞 K)).range).comp ClassGroup.mk0

theorem relative_extended_ideal (I : (Ideal (𝓞 F))⁰) :
    relativeIdealClass F K (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) I) = 1 := by
  change QuotientGroup.mk' _ (ClassGroup.mk0 _) = 1
  rw [← ClassGroup.extendedHom_mk0]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨ClassGroup.mk0 I,rfl⟩

/-- The cardinality of the relative quotient controls the ratio of class numbers
even when the class group of the base capitulates in the extension. -/
theorem classNumber_le_relative :
    classNumber K ≤ classNumber F * Nat.card (RelativeClasses F K) := by
  let e := ClassGroup.extendedHom (𝓞 F) (𝓞 K)
  have h : Nat.card e.range ≤ Nat.card (ClassGroup (𝓞 F)) :=
    Nat.card_le_card_of_surjective e.rangeRestrict e.rangeRestrict_surjective
  change Fintype.card (ClassGroup (𝓞 K)) ≤ Fintype.card (ClassGroup (𝓞 F)) * e.range.index
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← e.range.card_mul_index]
  exact Nat.mul_le_mul_right _ h

/-- Each relative class has an integral representative below Minkowski's bound
that is divisible by no extended ideal of norm greater than one. -/
theorem exists_relative_primitive_ideal (q : RelativeClasses F K) :
    ∃ I : (Ideal (𝓞 K))⁰, relativeIdealClass F K I = q ∧
      (I.val.absNorm:ℝ) ≤ (4 / π)^nrComplexPlaces K *
        (((finrank ℚ K).factorial:ℝ)/(finrank ℚ K:ℝ)^finrank ℚ K *
          sqrt |(discr K:ℝ)|) ∧
      ∀ J : (Ideal (𝓞 F))⁰, 1 < (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val.absNorm →
        ¬ (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val ∣ I.val := by
  classical
  obtain ⟨c,hc⟩ := QuotientGroup.mk'_surjective (ClassGroup.extendedHom (𝓞 F) (𝓞 K)).range q
  obtain ⟨I₀, hI₀, hb⟩ := exists_ideal_in_class_of_norm_le (K := K) c
  have hq₀ : relativeIdealClass F K I₀ = q := by
    change QuotientGroup.mk' _ (ClassGroup.mk0 I₀) = q
    rw [hI₀,hc]
  let S (n : ℕ) := ∃ I : (Ideal (𝓞 K))⁰, relativeIdealClass F K I = q ∧ I.val.absNorm = n
  have hex : ∃ n, S n := ⟨_,I₀,hq₀,rfl⟩
  obtain ⟨I,hq,hi⟩ := Nat.find_spec hex
  have hmin (J : (Ideal (𝓞 K))⁰) (hj : relativeIdealClass F K J = q) :
      I.val.absNorm ≤ J.val.absNorm := by
    rw [hi]
    exact Nat.find_min' hex ⟨J,hj,rfl⟩
  refine ⟨I,hq, (Nat.cast_le.mpr (hmin I₀ hq₀)).trans hb, ?_⟩
  intro J hJ
  let A := ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J
  rintro ⟨D,hd⟩
  have hD : D ≠ 0 := by
    intro hz
    have hIz : I.val = 0 := by rw [hd,hz,mul_zero]
    exact nonZeroDivisors.coe_ne_zero I hIz
  let D' : (Ideal (𝓞 K))⁰ := ⟨D,mem_nonZeroDivisors_iff_ne_zero.mpr hD⟩
  have eqI : I = A * D' := Subtype.ext hd
  have hqd : relativeIdealClass F K D' = q := by
    rw [eqI, map_mul, relative_extended_ideal, one_mul] at hq
    exact hq
  have hlt : D.absNorm < I.val.absNorm := by
    rw [hd, map_mul]
    exact lt_mul_of_one_lt_left (Ideal.absNorm_pos_of_nonZeroDivisors D') hJ
  exact (not_lt_of_ge (hmin D' hqd)) hlt

end OMA.SawinSextic

namespace OMA.SawinSextic

open NumberField
open scoped NumberField nonZeroDivisors

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- Two distinct primes in a quadratic fiber already account for the
entire extension of the prime ideal. -/
theorem extended_eq_pair (hdeg : Module.finrank F K = 2) {P : Ideal (𝓞 F)}
    [P.IsMaximal] (hp : P ≠ 0) (Q R : P.primesOver (𝓞 K)) (hqr : Q ≠ R) :
    P.map (algebraMap (𝓞 F) (𝓞 K)) = Q.val * R.val := by
  classical
  let V := P.primesOver (𝓞 K)
  let : Fintype V := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have hc : 1 < Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨Q,R,hqr⟩
  have two : Nat.card V = 2 ∧ ∀ A : V, A.val.ramificationIdx (𝓞 F) = 1 ∧
      A.val.inertiaDeg (𝓞 F) = 1 := by
    rcases OMA.Louboutin.quadratic_splitting hdeg P with two|inert|ram
    · exact two
    · exact False.elim (by rw [inert.1] at hc; omega)
    · exact False.elim (by rw [ram.1] at hc; omega)
  have univ : (Finset.univ : Finset V) = {Q,R} := by
    symm
    apply Finset.eq_of_subset_of_card_le (by simp)
    simp [hqr, ← Nat.card_eq_fintype_card, two.1]
  rw [Ideal.map_algebraMap_eq_finsetProd_pow hp]
  change ∏ A ∈ (P.primesOver (𝓞 K)).toFinset, A ^ A.ramificationIdx (𝓞 F) = _
  rw [← Finset.prod_set_coe]
  change ∏ A : V, A.val ^ A.val.ramificationIdx (𝓞 F) = _
  simp_rw [fun A => (two.2 A).1, pow_one]
  rw [univ, Finset.prod_pair hqr]

/-- A primitive representative cannot contain both primes in a split pair. -/
theorem not_both_dvd_of_relative_primitive (hdeg : Module.finrank F K = 2)
    (I : (Ideal (𝓞 K))⁰)
    (primitive : ∀ J : (Ideal (𝓞 F))⁰, 1 < (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val.absNorm →
      ¬ (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val ∣ I.val)
    {P : Ideal (𝓞 F)} [P.IsMaximal] (hp : P ≠ 0)
    (Q R : P.primesOver (𝓞 K)) (hqr : Q ≠ R) :
    ¬ (Q.val ∣ I.val ∧ R.val ∣ I.val) := by
  classical
  have pair := extended_eq_pair hdeg hp Q R hqr
  let J : (Ideal (𝓞 F))⁰ := ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr hp⟩
  let : Q.val.LiesOver P := Q.2.2
  let : R.val.LiesOver P := R.2.2
  have Qp : Prime Q.val := Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hp _) Q.2.1
  have Rp : Prime R.val := Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hp _) R.2.1
  have hne : Q.val ≠ R.val := fun e => hqr (Subtype.ext e)
  have hnot : ¬ Q.val ∣ R.val := by
    intro h
    exact hne (associated_iff_eq.mp (Qp.irreducible.associated_of_dvd Rp.irreducible h))
  rintro ⟨hq,hr⟩
  have both : Q.val * R.val ∣ I.val := by
    obtain ⟨D,hD⟩ := hr
    rw [hD] at hq ⊢
    have hd := (Qp.dvd_or_dvd hq).resolve_left hnot
    simpa only [mul_comm Q.val R.val] using mul_dvd_mul_left R.val hd
  have hbig : 1 < (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val.absNorm := by
    change 1 < (P.map (algebraMap (𝓞 F) (𝓞 K))).absNorm
    rw [pair, map_mul]
    have qp : 0 < Q.val.absNorm := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr Qp.ne_zero)
    have qne : Q.val.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr Q.2.1.ne_top
    have qbig : 1 < Q.val.absNorm := by omega
    have rpos : 0 < R.val.absNorm := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr Rp.ne_zero)
    exact lt_of_lt_of_le qbig (Nat.le_mul_of_pos_right _ rpos)
  apply primitive J hbig
  change P.map (algebraMap (𝓞 F) (𝓞 K)) ∣ I.val
  rwa [pair]

end OMA.SawinSextic

namespace OMA.SawinSextic.Encoding

open NumberField UniqueFactorizationMonoid
open scoped NumberField Classical nonZeroDivisors

variable (F : Type*) [Field F] [NumberField F]

private abbrev PrimeIdeal := { P : Ideal (𝓞 F) // Prime P }
private abbrev primeFiber (p : ℕ) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)

/-- Enumerate the primes above each rational prime among at most `[F:ℚ]` slots. -/
private noncomputable def fiberSlot (p : ℕ) (hp : p.Prime) :
    primeFiber F p ↪ Fin (Module.finrank ℚ F) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p:ℤ)}) (𝓞 F)
  rw [RingOfIntegers.rank] at h
  have hc : Fintype.card (primeFiber F p) ≤ Module.finrank ℚ F := by
    rw [← h, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun q _ => Nat.mul_pos
      (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ))
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)

private noncomputable def ratPrime (P : PrimeIdeal F) : ℕ := (P.val.under ℤ).absNorm

private theorem ratPrime_prime (P : PrimeIdeal F) : (ratPrime F P).Prime := by
  let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
  let : NeZero P.val := ⟨P.property.ne_zero⟩
  exact Nat.absNorm_under_prime P.val

private def asOver (P : PrimeIdeal F) : primeFiber F (ratPrime F P) :=
  ⟨P.val, Ideal.isPrime_of_prime P.property, Int.liesOver_span_absNorm P.val⟩

private noncomputable def slot (P : PrimeIdeal F) := fiberSlot F _ (ratPrime_prime F P) (asOver F P)

private theorem slot_unique (P Q : PrimeIdeal F) (hpp : ratPrime F P = ratPrime F Q)
    (hslot : slot F P = slot F Q) : P = Q := by
  have recover {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (A : primeFiber F p) (B : primeFiber F q)
      (he : p = q) (hs : fiberSlot F p hp A = fiberSlot F q hq B) : A.val = B.val := by
    subst q
    exact congrArg Subtype.val ((fiberSlot F p hp).injective hs)
  exact Subtype.ext <| recover _ _ (asOver F P) (asOver F Q) hpp hslot

private noncomputable def degreeAt (P : PrimeIdeal F) := P.val.inertiaDeg ℤ

private theorem degreeAt_pos (P : PrimeIdeal F) : 0 < degreeAt F P := by
  let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
  exact P.val.inertiaDeg_pos ℤ

private theorem norm_atom (P : PrimeIdeal F) : (ratPrime F P)^(degreeAt F P) = P.val.absNorm := by
  let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
  let : P.val.LiesOver (Ideal.span {((ratPrime F P : ℕ) : ℤ)}) := Int.liesOver_span_absNorm P.val
  exact Ideal.pow_inertiaDeg _ _

private noncomputable def primeFactors (I : Ideal (𝓞 F)) : Multiset (PrimeIdeal F) :=
  (normalizedFactors I).attach.map fun P => ⟨P.val, prime_of_normalized_factor _ P.property⟩

private theorem factor_ideals (I : Ideal (𝓞 F)) :
    (primeFactors F I).map Subtype.val = normalizedFactors I := by
  simp [primeFactors]

private theorem recover_ideal {I : Ideal (𝓞 F)} (hne : I ≠ ⊥) :
    ((primeFactors F I).map Subtype.val).prod = I := by
  rw [factor_ideals]
  exact associated_iff_eq.mp (prod_normalizedFactors hne)


variable (K : Type*) [Field K] [NumberField K] [Algebra F K]

private def contraction (Q : PrimeIdeal K) : PrimeIdeal F := by
  letI : Q.val.IsPrime := Ideal.isPrime_of_prime Q.2
  exact ⟨Q.val.under (𝓞 F), Ideal.prime_of_isPrime
    (Ideal.under_ne_bot (𝓞 F) Q.2.ne_zero) inferInstance⟩

private theorem ratPrime_contraction (Q : PrimeIdeal K) :
    ratPrime F (contraction F K Q) = ratPrime K Q := by
  change ((Q.val.under (𝓞 F)).under ℤ).absNorm = (Q.val.under ℤ).absNorm
  rw [Ideal.under_under]

private def aboveContraction (Q : PrimeIdeal K) : (contraction F K Q).val.primesOver (𝓞 K) :=
  ⟨Q.val,Ideal.isPrime_of_prime Q.2,by change Q.val.LiesOver (Q.val.under (𝓞 F)); infer_instance⟩

private noncomputable def relativeSlot (hd : Module.finrank F K = 2) (P : PrimeIdeal F) :
    P.val.primesOver (𝓞 K) ↪ Fin 2 := by
  letI : P.val.IsPrime := Ideal.isPrime_of_prime P.2
  letI : Fintype (P.val.primesOver (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver P.val).fintype
  have hc : Nat.card (P.val.primesOver (𝓞 K)) ≤ 2 := by
    rcases OMA.Louboutin.quadratic_splitting hd P.val with s|s|s <;> have := s.1 <;> omega
  rw [Nat.card_eq_fintype_card] at hc
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)

private noncomputable def pairLabel (hd : Module.finrank F K = 2) (Q : PrimeIdeal K) :
    Fin (Module.finrank ℚ F) × Fin 2 :=
  (slot F (contraction F K Q),relativeSlot F K hd (contraction F K Q) (aboveContraction F K Q))

private theorem eq_contraction_of_label (hd : Module.finrank F K = 2) (Q R : PrimeIdeal K)
    (hp : ratPrime K Q = ratPrime K R)
    (h : (pairLabel F K hd Q).1 = (pairLabel F K hd R).1) :
    contraction F K Q = contraction F K R :=
  slot_unique F _ _ (by simpa only [ratPrime_contraction] using hp) h

private theorem pairLabel_unique (hd : Module.finrank F K = 2) (Q R : PrimeIdeal K)
    (hp : ratPrime K Q = ratPrime K R)
    (h : pairLabel F K hd Q = pairLabel F K hd R) : Q = R := by
  have base := eq_contraction_of_label F K hd Q R hp (congrArg Prod.fst h)
  have recover {P P' : PrimeIdeal F} (A : P.val.primesOver (𝓞 K)) (B : P'.val.primesOver (𝓞 K))
      (he : P = P') (hs : relativeSlot F K hd P A = relativeSlot F K hd P' B) : A.val = B.val := by
    subst P'
    exact congrArg Subtype.val ((relativeSlot F K hd P).injective hs)
  apply Subtype.ext
  exact recover (aboveContraction F K Q) (aboveContraction F K R) base (congrArg Prod.snd h)

private theorem atom_of_dvd_coordinate {A J : Type*} (p f : A → ℕ) (lab : A → J)
    (hp : ∀ a, (p a).Prime) {u : ℕ} (hu : u.Prime)
    (l : Multiset A) (j : J) (h : u ∣ OMA.PrimePacking.coord p f lab l j) :
    ∃ x ∈ l, p x = u ∧ lab x = j := by
  classical
  induction l using Multiset.induction with
  | empty =>
    simp [OMA.PrimePacking.coord, hu.not_dvd_one] at h
  | cons a l ih =>
    simp only [OMA.PrimePacking.coord, Multiset.map_cons, Multiset.prod_cons] at h
    rcases hu.dvd_mul.mp h with head|tail
    · by_cases hj : lab a = j
      · rw [if_pos hj] at head
        exact ⟨a,Multiset.mem_cons_self _ _, ((Nat.prime_dvd_prime_iff_eq hu (hp a)).mp
          (hu.dvd_of_dvd_pow head)).symm,hj⟩
      · rw [if_neg hj] at head
        exact (hu.not_dvd_one head).elim
    · obtain ⟨x,hx,he,hj⟩ := ih tail
      exact ⟨x,Multiset.mem_cons_of_mem hx,he,hj⟩

private theorem forbids_pair (hd : Module.finrank F K = 2) (I : (Ideal (𝓞 K))⁰)
    (primitive : ∀ J : (Ideal (𝓞 F))⁰, 1 < (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val.absNorm →
      ¬ (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val ∣ I.val)
    (Q R : PrimeIdeal K) (hQ : Q ∈ primeFactors K I.val) (hR : R ∈ primeFactors K I.val)
    (he : contraction F K Q = contraction F K R) (hne : Q ≠ R) : False := by
  let P := contraction F K Q
  let : P.val.IsMaximal := (Ideal.isPrime_of_prime P.2).isMaximal P.2.ne_zero
  let A := aboveContraction F K Q
  let B : P.val.primesOver (𝓞 K) := ⟨R.val,Ideal.isPrime_of_prime R.2,by
    change R.val.LiesOver (contraction F K Q).val
    rw [he]
    exact (aboveContraction F K R).2.2⟩
  have neq : A ≠ B := fun e => hne (Subtype.ext (congrArg (fun C : P.val.primesOver (𝓞 K) => C.val) e))
  have dvd {S : PrimeIdeal K} (hs : S ∈ primeFactors K I.val) : S.val ∣ I.val := by
    apply dvd_of_mem_normalizedFactors
    rw [← factor_ideals]
    exact Multiset.mem_map_of_mem _ hs
  exact OMA.SawinSextic.not_both_dvd_of_relative_primitive hd I primitive P.2.ne_zero A B neq
    ⟨dvd hQ,dvd hR⟩

/-- A norm-preserving coordinate injection in a quadratic extension. Within each pair,
the coordinates of a primitive representative have no common prime factor. -/
theorem exists_paired_ideal_encoding (hd : Module.finrank F K = 2) :
    ∃ e : (Ideal (𝓞 K))⁰ ↪ ((Fin (Module.finrank ℚ F) × Fin 2) → ℕ),
      (∀ I j, 0 < e I j) ∧ (∀ I, ∏ j, e I j = I.val.absNorm) ∧
      ∀ I, (∀ J : (Ideal (𝓞 F))⁰, 1 < (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val.absNorm →
        ¬ (ClassGroup.extendedIdeal (𝓞 F) (𝓞 K) J).val ∣ I.val) →
        ∀ j, (e I (j,0)).Coprime (e I (j,1)) := by
  classical
  let lab := pairLabel F K hd
  let enc := OMA.PrimePacking.coord (ratPrime K) (degreeAt K) lab
  have inj := OMA.PrimePacking.coord_injective _ _ _ (ratPrime_prime K) (degreeAt_pos K)
    (pairLabel_unique F K hd)
  let e : (Ideal (𝓞 K))⁰ ↪ ((Fin (Module.finrank ℚ F) × Fin 2) → ℕ) :=
    ⟨fun I => enc (primeFactors K I.val), by
      intro I J h
      have he := inj h
      apply Subtype.ext
      rw [← recover_ideal K (nonZeroDivisors.coe_ne_zero I),
        ← recover_ideal K (nonZeroDivisors.coe_ne_zero J), he]⟩
  refine ⟨e,fun I j => OMA.PrimePacking.coord_pos _ _ _ (ratPrime_prime K) _ j, ?_, ?_⟩
  · intro I
    change ∏ j, OMA.PrimePacking.coord _ _ _ (primeFactors K I.val) j = _
    rw [OMA.PrimePacking.coord_prod]
    simp_rw [norm_atom]
    have hm := congrArg Ideal.absNorm (recover_ideal K (nonZeroDivisors.coe_ne_zero I))
    simpa only [map_multiset_prod, Multiset.map_map, Function.comp_def] using hm
  · intro I prim j
    apply Nat.coprime_of_dvd
    intro p hp hd₀ hd₁
    obtain ⟨Q,hQ,hpQ,hjQ⟩ := atom_of_dvd_coordinate _ _ _ (ratPrime_prime K) hp _ _ hd₀
    obtain ⟨R,hR,hpR,hjR⟩ := atom_of_dvd_coordinate _ _ _ (ratPrime_prime K) hp _ _ hd₁
    have first : (pairLabel F K hd Q).1 = (pairLabel F K hd R).1 :=
      (congrArg Prod.fst hjQ).trans (congrArg Prod.fst hjR).symm
    have he := eq_contraction_of_label F K hd Q R (hpQ.trans hpR.symm) first
    exact forbids_pair F K hd I prim Q R hQ hR he (by
      rintro rfl
      have := congrArg Prod.snd (hjQ.symm.trans hjR)
      norm_num at this)

end OMA.SawinSextic.Encoding

namespace OMA.SawinSextic

open NumberField Module Real NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- Every relative class embeds in a distinct tuple of positive integers.
Its product is at most the Minkowski bound, and both entries in each pair
are relatively prime. -/
theorem exists_relative_class_encoding (hd : finrank F K = 2) :
    ∃ e : RelativeClasses F K ↪ ((Fin (finrank ℚ F) × Fin 2) → ℕ),
      (∀ q j, 0 < e q j) ∧ (∀ q, ((∏ j, e q j : ℕ):ℝ) ≤
        (4 / π)^nrComplexPlaces K * (((finrank ℚ K).factorial:ℝ) /
        (finrank ℚ K:ℝ)^finrank ℚ K * sqrt |(discr K:ℝ)|)) ∧
      ∀ q j, (e q (j,0)).Coprime (e q (j,1)) := by
  classical
  choose rep hclass hbound hprim using exists_relative_primitive_ideal F K
  have inj : Function.Injective rep := by
    intro q r he
    simpa only [hclass] using congrArg (relativeIdealClass F K) he
  obtain ⟨encode, hpos, hprod, hcop⟩ := Encoding.exists_paired_ideal_encoding F K hd
  let e : RelativeClasses F K ↪ ((Fin (finrank ℚ F) × Fin 2) → ℕ) :=
    ⟨fun q => encode (rep q),encode.injective.comp inj⟩
  refine ⟨e,fun q j => hpos (rep q) j, ?_, fun q j => hcop (rep q) (hprim q) j⟩
  intro q
  change ((∏ j, encode (rep q) j : ℕ):ℝ) ≤ _
  rw [hprod]
  exact hbound q

end OMA.SawinSextic

namespace OMA.SawinSextic

open Real Finset

/-- A closed logarithmic simplex of dimension zero is the step function. -/
noncomputable def simplexTerm (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x^k / (k.factorial:ℝ) else 0

theorem simplexTerm_nonneg (k : ℕ) (x : ℝ) : 0 ≤ simplexTerm k x := by
  unfold simplexTerm
  split <;> positivity

private theorem power_step (k : ℕ) (x h : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    ((k:ℝ)+1)*h*x^k ≤ (x+h)^(k+1)-x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ge := pow_le_pow_left₀ hx (show x ≤ x+h by linarith) (k+1)
    calc
      _ = x*(((k:ℝ)+1)*h*x^k) + h*x^(k+1) := by push_cast; ring
      _ ≤ x*((x+h)^(k+1)-x^(k+1)) + h*(x+h)^(k+1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hx) (mul_le_mul_of_nonneg_left ge hh)
      _ = _ := by ring

theorem simplexTerm_step (k : ℕ) (x h : ℝ) (hh : 0 ≤ h) :
    h*simplexTerm k x ≤ simplexTerm (k+1) (x+h) - simplexTerm (k+1) x := by
  by_cases hx : 0 ≤ x
  · have hxh : 0 ≤ x+h := add_nonneg hx hh
    simp only [simplexTerm, if_pos hx, if_pos hxh, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have hf : 0 < (k.factorial:ℝ) := by positivity
    have hk : 0 < (k:ℝ)+1 := by positivity
    calc
      _ = (((k:ℝ)+1)*h*x^k)/(((k:ℝ)+1)*(k.factorial:ℝ)) := by field_simp
      _ ≤ ((x+h)^(k+1)-x^(k+1))/(((k:ℝ)+1)*(k.factorial:ℝ)) :=
        div_le_div_of_nonneg_right (power_step k x h hx hh) (by positivity)
      _ = _ := by ring
  · simp only [simplexTerm, if_neg hx, mul_zero, sub_zero]
    split <;> positivity

/-- A harmonic summand is bounded by a finite difference one simplex dimension higher.
The interval ends can be consecutive integers or consecutive members of a parity class. -/
theorem harmonic_simplex_step (k : ℕ) (t n d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    simplexTerm k (t-log (n+d))/(n+d) ≤
      (simplexTerm (k+1) (t-log n) - simplexTerm (k+1) (t-log (n+d)))/d := by
  have hnd := add_pos hn hd
  let v := log (n+d)-log n
  have gap : d/(n+d) ≤ v := by
    have h := log_le_sub_one_of_pos (div_pos hn hnd)
    rw [Real.log_div hn.ne' hnd.ne'] at h
    have hr : d/(n+d) = 1 - n/(n+d) := by field_simp; ring
    dsimp [v]
    linarith
  have hv : 0 ≤ v := le_trans (by positivity) gap
  have hs := simplexTerm_step k (t-log (n+d)) v hv
  have eq : t-log (n+d)+v = t-log n := by dsimp [v]; ring
  rw [eq] at hs
  apply (le_div_iff₀ hd).mpr
  calc
    _ = (d/(n+d))*simplexTerm k (t-log (n+d)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right gap (simplexTerm_nonneg _ _)).trans hs

/-- Exact finite telescoping on a real arithmetic progression, including the
endpoint subtraction. Dropping the last nonnegative term gives the infinite-tail bound. -/
theorem harmonic_simplex_tail (k N : ℕ) (t m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    (∑ j ∈ range N, simplexTerm k (t-log (m+((j:ℝ)+1)*d))/(m+((j:ℝ)+1)*d)) ≤
      (simplexTerm (k+1) (t-log m) - simplexTerm (k+1) (t-log (m+(N:ℝ)*d)))/d := by
  induction N with
  | zero => simp
  | succ N ih =>
    have step := harmonic_simplex_step k t (m+(N:ℝ)*d) d (by positivity) hd
    rw [show m+(N:ℝ)*d+d = m+((N:ℝ)+1)*d by ring] at step
    rw [sum_range_succ]
    calc
      _ ≤ _ := add_le_add ih step
      _ = _ := by push_cast; ring

end OMA.SawinSextic

namespace OMA.SawinSextic

open Real Finset

theorem simplexTerm_mono (k : ℕ) : Monotone (simplexTerm k) := by
  intro a b h
  by_cases ha : 0 ≤ a
  · simp only [simplexTerm, if_pos ha, if_pos (ha.trans h)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha h _) (by positivity)
  · simpa only [simplexTerm, if_neg ha] using simplexTerm_nonneg k b

noncomputable def shiftedTerm (k z : ℕ) (t : ℝ) := simplexTerm k (t-(z:ℝ)/32)

def logTick : ℕ → ℕ
  | 2 => 22
  | 3 => 35
  | 4 => 44
  | 5 => 51
  | 6 => 57
  | 7 => 62
  | _ => 0

theorem logTick_le {n : ℕ} (hn : 0 < n) : (logTick n:ℝ)/32 ≤ log (n:ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  have h6 : 1791/1000 ≤ log 6 := by
    rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h7 : 62/32 ≤ log 7 := by
    have h := Real.le_log_one_add_of_nonneg (x:=1/6) (by norm_num)
    rw [show (1:ℝ)+1/6 = 7/6 by norm_num, Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith
  by_cases hl : n ≤ 7
  · interval_cases n <;> norm_num [logTick]
    all_goals first | linarith | (rw [show (4:ℝ) = 2*2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]; linarith)
  · have hzero : logTick n = 0 := by
      unfold logTick
      split <;> omega
    rw [hzero, Nat.cast_zero, zero_div]
    exact Real.log_nonneg (by exact_mod_cast hn)

def parityValue (even : Bool) (j : ℕ) : ℕ := 2*j+(if even then 2 else 1)

theorem parityValue_pos (even : Bool) (j : ℕ) : 0 < parityValue even j := by
  cases even <;> simp [parityValue]

noncomputable def parityHarmonic (even : Bool) (N : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ range N, f (t-log (parityValue even j : ℝ))/(parityValue even j:ℝ)

theorem parityHarmonic_mono (even : Bool) (N : ℕ) {f g : ℝ → ℝ} (h : ∀ u, f u ≤ g u)
    (t : ℝ) : parityHarmonic even N f t ≤ parityHarmonic even N g t := by
  exact sum_le_sum (fun j _ => div_le_div_of_nonneg_right (h _) (by positivity))

theorem parityHarmonic_add (even : Bool) (N : ℕ) (f g : ℝ → ℝ) (t : ℝ) :
    parityHarmonic even N (fun u => f u + g u) t =
      parityHarmonic even N f t + parityHarmonic even N g t := by
  simp [parityHarmonic,add_div,Finset.sum_add_distrib]

theorem parityHarmonic_smul (even : Bool) (N : ℕ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    parityHarmonic even N (fun u => c*f u) t = c*parityHarmonic even N f t := by
  simp [parityHarmonic,Finset.mul_sum,mul_div_assoc]

private theorem simplex_at_atom (k z n : ℕ) (hn : 0 < n) (t : ℝ) :
    shiftedTerm k z (t-log (n:ℝ)) ≤ shiftedTerm k (z+logTick n) t := by
  apply simplexTerm_mono
  push_cast
  linarith [logTick_le hn]

private theorem parity_atom_tail (even : Bool) (m N k z : ℕ) (t : ℝ) :
    parityHarmonic even N (shiftedTerm k z) t ≤
      (∑ j ∈ range (m+1), shiftedTerm k (z+logTick (parityValue even j)) t /
          (parityValue even j:ℝ)) +
        shiftedTerm (k+1) (z+logTick (parityValue even m)) t / 2 := by
  let w (j : ℕ) := shiftedTerm k z (t-log (parityValue even j : ℝ))/(parityValue even j:ℝ)
  have allpos (j : ℕ) : 0 ≤ w j := div_nonneg (simplexTerm_nonneg _ _) (by positivity)
  have extend : parityHarmonic even N (shiftedTerm k z) t ≤ ∑ j ∈ range ((m+1)+N), w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => allpos j)
  have atoms : (∑ j ∈ range (m+1), w j) ≤ _ := Finset.sum_le_sum (s:=range (m+1))
    (fun j _ => div_le_div_of_nonneg_right (simplex_at_atom k z _ (parityValue_pos even j) t)
      (by positivity : 0 ≤ (parityValue even j:ℝ)))
  have ev : 0 < (parityValue even m:ℝ) := by exact_mod_cast parityValue_pos even m
  have tail := harmonic_simplex_tail k N (t-(z:ℝ)/32) (parityValue even m:ℝ) 2 ev (by norm_num)
  have ht (j : ℕ) : (parityValue even (m+1+j):ℝ) =
      (parityValue even m:ℝ) + ((j:ℝ)+1)*2 := by
    cases even <;> simp [parityValue] <;> ring
  have tail' : (∑ j ∈ range N, w (m+1+j)) ≤
        shiftedTerm (k+1) (z+logTick (parityValue even m)) t / 2 := by
    calc
      _ = ∑ j ∈ range N, simplexTerm k ((t-(z:ℝ)/32) -
          log ((parityValue even m:ℝ)+((j:ℝ)+1)*2)) /
          ((parityValue even m:ℝ)+((j:ℝ)+1)*2) := by
            apply Finset.sum_congr rfl
            intro j _
            simp only [w,ht,shiftedTerm]
            ring_nf
      _ ≤ _ := tail
      _ ≤ shiftedTerm (k+1) z (t-log (parityValue even m:ℝ))/2 := by
        unfold shiftedTerm
        have hn := simplexTerm_nonneg (k+1)
          (t-(z:ℝ)/32-log ((parityValue even m:ℝ)+(N:ℝ)*2))
        rw [show t-log (parityValue even m:ℝ)-(z:ℝ)/32 =
          t-(z:ℝ)/32-log (parityValue even m:ℝ) by ring]
        linarith
      _ ≤ _ := by gcongr; exact simplex_at_atom _ _ _ (parityValue_pos even m) _
  apply extend.trans
  rw [Finset.sum_range_add]
  exact add_le_add atoms tail'

def parityUpper {α : Type*} [Add α] [SMul ℚ α] (even : Bool) (f : ℕ → ℕ → α)
    (k z : ℕ) : α :=
  if even then (1/2:ℚ) • f k (z+22) + (1/4:ℚ) • f k (z+44) +
    (1/6:ℚ) • f k (z+57) + (1/2:ℚ) • f (k+1) (z+57)
  else f k z + (1/3:ℚ) • f k (z+35) + (1/5:ℚ) • f k (z+51) +
    (1/7:ℚ) • f k (z+62) + (1/2:ℚ) • f (k+1) (z+62)

theorem parityHarmonic_shiftedTerm_le (even : Bool) (N k z : ℕ) (t : ℝ) :
    parityHarmonic even N (shiftedTerm k z) t ≤
      parityUpper even (fun i a => shiftedTerm i a t) k z := by
  cases even
  · have h := parity_atom_tail false 3 N k z t
    norm_num [Finset.sum_range_succ, parityValue,logTick,parityUpper,Rat.smul_def] at h ⊢
    linarith
  · have h := parity_atom_tail true 2 N k z t
    norm_num [Finset.sum_range_succ, parityValue,logTick,parityUpper,Rat.smul_def] at h ⊢
    linarith

end OMA.SawinSextic

namespace OMA.SawinSextic

open Real

/-- The first parity in the list is applied to the innermost coordinate. -/
noncomputable def wordH (N : ℕ) : List Bool → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | a::s, f => wordH N s (parityHarmonic a N f)

def wordUpper {α : Type*} [Add α] [SMul ℚ α] :
    List Bool → (ℕ → ℕ → α) → ℕ → ℕ → α
  | [], f => f
  | a::s, f => parityUpper a (wordUpper s f)

theorem wordH_mono (N : ℕ) (s : List Bool) {f g : ℝ → ℝ} (h : ∀ t, f t ≤ g t)
    (t : ℝ) : wordH N s f t ≤ wordH N s g t := by
  induction s generalizing t f g with
  | nil => exact h t
  | cons b s ih => exact ih (parityHarmonic_mono b N h) t

theorem wordH_add (N : ℕ) (s : List Bool) (f g : ℝ → ℝ) (t : ℝ) :
    wordH N s (fun x => f x + g x) t = wordH N s f t + wordH N s g t := by
  induction s generalizing t f g with
  | nil => rfl
  | cons b s ih =>
    simp only [wordH, show parityHarmonic b N (fun x => f x + g x) =
      fun y => parityHarmonic b N f y + parityHarmonic b N g y from
      funext (parityHarmonic_add b N f g), ih]

theorem wordH_smul (N : ℕ) (s : List Bool) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    wordH N s (fun x => c*f x) t = c * wordH N s f t := by
  induction s generalizing t f with
  | nil => rfl
  | cons b s ih =>
    simp only [wordH, show parityHarmonic b N (fun x => c*f x) =
      fun y => c*parityHarmonic b N f y from funext (parityHarmonic_smul b N c f), ih]

private theorem wordH_upper (N : ℕ) (s : List Bool) (b : Bool)
    (f : ℕ → ℕ → ℝ → ℝ) (k z : ℕ) (t : ℝ) :
    wordH N s (fun y => parityUpper b (fun i a => f i a y) k z) t =
      parityUpper b (fun i a => wordH N s (f i a) t) k z := by
  cases b <;> simp [parityUpper,Rat.smul_def,wordH_add,wordH_smul]

private theorem parityUpper_mono (b : Bool) {f g : ℕ → ℕ → ℝ} (h : ∀ k z, f k z ≤ g k z)
    (k z : ℕ) : parityUpper b f k z ≤ parityUpper b g k z := by
  cases b <;> norm_num [parityUpper,Rat.smul_def] <;> gcongr <;> apply h

theorem wordH_le_wordUpper (N : ℕ) (s : List Bool) (k z : ℕ) (t : ℝ) :
    wordH N s (shiftedTerm k z) t ≤ wordUpper s (fun i a => shiftedTerm i a t) k z := by
  induction s generalizing k z with
  | nil => rfl
  | cons b s ih =>
    apply (wordH_mono N s (parityHarmonic_shiftedTerm_le b N k z) t).trans
    rw [wordH_upper]
    exact parityUpper_mono b ih k z

def pairPatterns : List (List Bool) := [[false,false],[false,true],[true,false]]

def fourPatterns : List (List Bool) := pairPatterns.flatMap (fun a => pairPatterns.map (a ++ ·))

/-- The parity-restricted four- and five-coordinate harmonic upper bound for
three positive pairs, excluding simultaneously even members of a pair. -/
noncomputable def pairedHarmonic (N : ℕ) (t : ℝ) : ℝ :=
  (fourPatterns.map fun s =>
    wordH N (false::s) (shiftedTerm 0 0) t + (1/2)*wordH N (true::s) (shiftedTerm 0 0) t +
    (1/4)*wordH N s (shiftedTerm 0 0) t).sum

def pairedUpper {α : Type*} [AddMonoid α] [SMul ℚ α] (f : ℕ → ℕ → α) : α :=
  (fourPatterns.map fun s =>
    wordUpper (false::s) f 0 0 + (1/2:ℚ) • wordUpper (true::s) f 0 0 +
    (1/4:ℚ) • wordUpper s f 0 0).sum

theorem pairedHarmonic_le (N : ℕ) (t : ℝ) : pairedHarmonic N t ≤
    pairedUpper (fun k z => shiftedTerm k z t) := by
  let g := fun s : List Bool =>
    wordH N (false::s) (shiftedTerm 0 0) t + (1/2)*wordH N (true::s) (shiftedTerm 0 0) t +
    (1/4)*wordH N s (shiftedTerm 0 0) t
  let f := fun k z => shiftedTerm k z t
  let upper := fun s : List Bool =>
    wordUpper (false::s) f 0 0 + (1/2:ℚ) • wordUpper (true::s) f 0 0 +
    (1/4:ℚ) • wordUpper s f 0 0
  have mono (s : List Bool) : g s ≤ upper s := by
    dsimp [g, upper, f]
    norm_num [Rat.smul_def]
    linarith [wordH_le_wordUpper N (false::s) 0 0 t,
      wordH_le_wordUpper N (true::s) 0 0 t, wordH_le_wordUpper N s 0 0 t]
  change (fourPatterns.map g).sum ≤ (fourPatterns.map upper).sum
  induction fourPatterns with
  | nil => simp
  | cons s l ih => simpa only [List.map_cons,List.sum_cons] using add_le_add (mono s) ih

end OMA.SawinSextic

namespace OMA.SawinSextic

abbrev MomentKey := ℕ × ℕ
abbrev MomentEntry := MomentKey × ℚ

structure MomentList where
  entries : List MomentEntry
  deriving DecidableEq

namespace MomentList

def mergeAux : ℕ → List MomentEntry → List MomentEntry → List MomentEntry
  | 0,l,r => l++r
  | _+1,[],r => r
  | _+1,l,[] => l
  | n+1,a::l,b::r =>
    if a.1 = b.1 then (a.1,a.2+b.2)::mergeAux n l r
    else if a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)
      then a::mergeAux n l (b::r)
      else b::mergeAux n (a::l) r

instance : Add MomentList := ⟨fun l r => ⟨mergeAux (l.entries.length+r.entries.length)
  l.entries r.entries⟩⟩
instance : Zero MomentList := ⟨⟨[]⟩⟩
instance : SMul ℚ MomentList := ⟨fun c l => ⟨l.entries.map fun a => (a.1,c*a.2)⟩⟩

def single (k z : ℕ) : MomentList := ⟨[((k,z),1)]⟩

noncomputable def value (l : MomentList) (f : ℕ → ℕ → ℝ) :=
  (l.entries.map fun a => (a.2:ℝ)*f a.1.1 a.1.2).sum

private theorem merge_value (f : ℕ → ℕ → ℝ) (fuel : ℕ) (l r : List MomentEntry) :
    value ⟨mergeAux fuel l r⟩ f = value ⟨l⟩ f + value ⟨r⟩ f := by
  induction fuel generalizing l r with
  | zero => simp [mergeAux,value,List.map_append,List.sum_append]
  | succ n ih =>
    cases l with
    | nil => simp [mergeAux,value]
    | cons a l =>
      cases r with
      | nil => simp [mergeAux,value]
      | cons b r =>
        simp only [mergeAux]
        split
        · rename_i he
          simp only [value,List.map_cons,List.sum_cons] at *
          rw [ih]
          simp only [Rat.cast_add,he]
          ring
        · split
          · simp only [value,List.map_cons,List.sum_cons] at *
            rw [ih]
            simp only [List.map_cons,List.sum_cons]
            ring
          · simp only [value,List.map_cons,List.sum_cons] at *
            rw [ih]
            simp only [List.map_cons,List.sum_cons]
            ring

theorem value_add (l r : MomentList) (f : ℕ → ℕ → ℝ) :
    value (l+r) f = value l f + value r f :=
  merge_value f _ _ _

theorem value_smul (c : ℚ) (l : MomentList) (f : ℕ → ℕ → ℝ) :
    value (c • l) f = c • value l f := by
  rcases l with ⟨s⟩
  change ((s.map _).map _).sum = _
  induction s with
  | nil => simp [value]
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,value] at ih ⊢
    rw [ih]
    simp [Rat.smul_def,Rat.cast_mul,mul_assoc]

theorem value_single (k z : ℕ) (f : ℕ → ℕ → ℝ) : value (single k z) f = f k z := by
  simp [single,value]

end MomentList
end OMA.SawinSextic

namespace OMA.SawinSextic

namespace MomentList

/-- Shifting all exponents and offsets at once keeps each inner parity sum shared. -/
def translate (k z : ℕ) (l : MomentList) : MomentList :=
  ⟨l.entries.map (fun a => ((k+a.1.1,z+a.1.2),a.2))⟩

theorem value_translate (k z : ℕ) (l : MomentList) (f : ℕ → ℕ → ℝ) :
    (translate k z l).value f = l.value (fun i a => f (k+i) (z+a)) := by
  simp [translate,value,List.map_map,Function.comp_def]

theorem wordUpper_shift (s : List Bool) (f : ℕ → ℕ → ℝ) (k z i a : ℕ) :
    wordUpper s (fun n b => f (k+n) (z+b)) i a = wordUpper s f (k+i) (z+a) := by
  induction s generalizing i a with
  | nil => rfl
  | cons b s ih => cases b <;> simp [wordUpper,parityUpper,ih,Nat.add_assoc]

def fastWord : List Bool → MomentList
  | [] => single 0 0
  | b::s => let l := fastWord s; parityUpper b (fun k z => translate k z l) 0 0

theorem fastWord_value (s : List Bool) (f : ℕ → ℕ → ℝ) :
    (fastWord s).value f = wordUpper s f 0 0 := by
  induction s generalizing f with
  | nil => exact value_single _ _ _
  | cons b s ih =>
    have atom (k z : ℕ) :
        (translate k z (fastWord s)).value f = wordUpper s f k z := by
      rw [value_translate,ih,wordUpper_shift,Nat.add_zero,Nat.add_zero]
    cases b <;> simp [fastWord,parityUpper,value_add,value_smul,wordUpper,atom]

end MomentList

def allMoments : MomentList :=
  (fourPatterns.map fun s =>
    MomentList.fastWord (false::s) + (1/2:ℚ) • MomentList.fastWord (true::s) +
    (1/4:ℚ) • MomentList.fastWord s).sum

theorem allMoments_value (f : ℕ → ℕ → ℝ) : allMoments.value f = pairedUpper f := by
  unfold allMoments pairedUpper
  induction fourPatterns with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons,MomentList.value_add,MomentList.value_smul,
      MomentList.fastWord_value,ih]

end OMA.SawinSextic

namespace OMA.SawinSextic

open Real Finset

abbrev NatMoment := ℕ × ℕ × ℕ
def denom : ℕ := 4*420^5
def baseScale : ℕ := 120*32^5
def normFactor (k : ℕ) : ℕ := (120/k.factorial)*32^(5-k)
def toMoment (p : NatMoment) : MomentEntry := ((p.1,p.2.1),(p.2.2:ℚ)/denom)
noncomputable def scaledValue (l : List NatMoment) (t : ℝ) :=
  (l.map fun p => (p.2.2:ℝ)*shiftedTerm p.1 p.2.1 t).sum

theorem scaledValue_mono (l : List NatMoment) : Monotone (scaledValue l) := by
  intro x y hxy
  induction l with
  | nil => simp [scaledValue]
  | cons a l ih =>
    simp only [scaledValue,List.map_cons,List.sum_cons] at ih ⊢
    apply add_le_add _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact simplexTerm_mono _ (sub_le_sub_right hxy _)

theorem eq_scaledValue (l : List NatMoment) (hl : allMoments.entries = l.map toMoment) (t : ℝ) :
    pairedUpper (fun k z => shiftedTerm k z t) = scaledValue l t / denom := by
  rw [← allMoments_value, MomentList.value, hl]
  clear hl
  induction l with
  | nil => simp [scaledValue]
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,scaledValue,toMoment,Rat.cast_div,Rat.cast_natCast,add_div] at *
    rw [ih]
    ring
theorem normFactor_eq {k : ℕ} (hk : k ≤ 5) :
    (normFactor k:ℝ) = (baseScale:ℝ)/((k.factorial:ℝ)*32^k) := by
  interval_cases k <;> norm_num [baseScale,normFactor,Nat.factorial]

def gridAtom (u : ℕ) (p : NatMoment) : ℕ :=
  if p.2.1 ≤ u then p.2.2 * normFactor p.1 * (u-p.2.1)^p.1 else 0
def gridSum (l : List NatMoment) (u : ℕ) := (l.map (gridAtom u)).sum

private theorem gridAtom_eq (u : ℕ) (p : NatMoment) (hk : p.1 ≤ 5) :
    (gridAtom u p:ℝ) = (baseScale:ℝ)*(p.2.2:ℝ)*shiftedTerm p.1 p.2.1 ((u:ℝ)/32) := by
  obtain ⟨k,z,c⟩ := p
  by_cases h : z ≤ u
  · have hx : (0:ℝ) ≤ (u:ℝ)/32-(z:ℝ)/32 := by
      have hc : (z:ℝ) ≤ u := by exact_mod_cast h
      linarith
    simp only [gridAtom,h,if_true,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h,
      shiftedTerm,simplexTerm,if_pos hx, normFactor_eq hk]
    rw [show (u:ℝ)/32-(z:ℝ)/32 = ((u:ℝ)-z)/32 by ring, div_pow]
    ring
  · have hx : ¬ (0:ℝ) ≤ (u:ℝ)/32-(z:ℝ)/32 := by
      have hc : (u:ℝ) < z := by exact_mod_cast (Nat.lt_of_not_ge h)
      linarith
    simp [gridAtom,h,shiftedTerm,simplexTerm,hx]

theorem gridSum_eq (l : List NatMoment) (hk : ∀ p ∈ l, p.1 ≤ 5) (u : ℕ) :
    (gridSum l u:ℝ) = (baseScale:ℝ)*scaledValue l ((u:ℝ)/32) := by
  induction l with
  | nil => simp [gridSum, scaledValue]
  | cons p l ih =>
    simp only [gridSum,scaledValue,List.map_cons,List.sum_cons,Nat.cast_add]
    change (gridAtom u p:ℝ)+(gridSum l u:ℝ) = _
    rw [gridAtom_eq u p (hk p (by simp)),ih (fun a ha => hk a (by simp [ha]))]
    simp [scaledValue,mul_add,mul_assoc]

def coeff (j : ℕ) (p : NatMoment) : ℕ :=
  p.2.2 * normFactor p.1 * p.1.choose j * (320-p.2.1)^(p.1-j)
def coeffSum (l : List NatMoment) (j : ℕ) := (l.map (coeff j)).sum
def horner6 (a : ℕ → ℝ) (v : ℝ) :=
  a 0 + v*(a 1 + v*(a 2 + v*(a 3 + v*(a 4 + v*a 5))))

private theorem largeAtom (p : NatMoment) (t : ℝ) (ht : 10 ≤ t) (hk : p.1 ≤ 5)
    (hz : p.2.1 ≤ 320) :
    (baseScale:ℝ)*(p.2.2:ℝ)*shiftedTerm p.1 p.2.1 t =
      horner6 (fun j => (coeff j p:ℝ)) (32*(t-10)) := by
  obtain ⟨k,z,c⟩ := p
  change k ≤ 5 at hk
  change z ≤ 320 at hz
  have zle : (z:ℝ) ≤ 320 := by exact_mod_cast hz
  have hx : 0 ≤ t-(z:ℝ)/32 := by linarith
  interval_cases k <;>
    norm_num [coeff, horner6, shiftedTerm, simplexTerm, hx, normFactor, baseScale,
      Nat.factorial, Nat.choose, Nat.cast_sub hz] <;> ring

theorem largeSum (l : List NatMoment) (t : ℝ) (ht : 10 ≤ t)
    (h : ∀ p ∈ l, p.1 ≤ 5 ∧ p.2.1 ≤ 320) :
    (baseScale:ℝ)*scaledValue l t = horner6 (fun j => (coeffSum l j:ℝ)) (32*(t-10)) := by
  induction l with
  | nil => simp [scaledValue,horner6,coeffSum]
  | cons p l ih =>
    have he := largeAtom p t ht (h p (by simp)).1 (h p (by simp)).2
    have hl := ih (fun a ha => h a (by simp [ha]))
    simp only [scaledValue,List.map_cons,List.sum_cons,mul_add] at *
    rw [← mul_assoc,he,hl]
    simp only [coeffSum,List.map_cons,List.sum_cons,Nat.cast_add,horner6]
    ring

def boundDen : ℕ := 6*800^3*362880*192^9
def boundNum (u : ℕ) : ℕ := (25*u+2752)^3 *
  ∑ j ∈ range 10, u^j*(362880/j.factorial)*192^(9-j)

theorem grid_rhs (u : ℕ) : (boundNum u:ℝ) / (boundDen:ℝ) ≤
    (1/6) * ((u:ℝ)/32+86/25)^3 * exp (((u:ℝ)/32)/6) := by
  have expLower := Real.sum_le_exp_of_nonneg (show 0 ≤ ((u:ℝ)/32)/6 by positivity) 10
  apply le_trans _ (mul_le_mul_of_nonneg_left expLower (by positivity))
  norm_num [boundNum,boundDen,Finset.sum_range_succ,Nat.factorial]
  ring_nf
  rfl

end OMA.SawinSextic

namespace OMA.SawinSextic

private def part0 : List (ℕ × ℕ × ℕ) :=
  [(0,0,65345616000000), (0,22,143760355200000), (0,35,104552985600000), (0,44,163364040000000), (0,51,62731791360000), (0,57,230887843200000), (0,62,44808422400000), (0,66,104552985600000), (0,70,66797740800000), (0,73,109780634880000), (0,79,239600592000000), (0,84,78414739200000), (0,86,80157288960000), (0,88,42474650400000), (0,92,148116729600000), (0,95,107166810240000), (0,97,57255206400000), (0,101,139403980800000), (0,102,24047186688000), (0,105,21297830400000), (0,106,76547721600000), (0,108,141146530560000), (0,110,9801842400000), (0,113,34353123840000), (0,114,139403980800000), (0,117,57504142080000), (0,119,100818950400000), (0,121,38336094720000), (0,123,47920118400000), (0,124,43634868480000), (0,127,47436076800000), (0,128,41074387200000), (0,130,120235933440000), (0,132,29016565200000), (0,135,44808422400000), (0,136,71154115200000), (0,137,23001656832000), (0,139,20910597120000), (0,140,3388291200000), (0,141,85882809600000), (0,143,67959440640000), (0,145,9801842400000), (0,146,41618489472000), (0,148,32859509760000), (0,149,40175452800000), (0,150,14936140800000), (0,152,57504142080000), (0,153,4600331366400), (0,154,48542457600000), (0,156,8131898880000), (0,157,36593544960000), (0,158,19966716000000), (0,159,42055905024000), (0,161,3920736960000), (0,162,7583318400000)]

private def part1 : List (ℕ × ℕ × ℕ) :=
  [(0,163,41074387200000), (0,164,9857852928000), (0,165,49662668160000), (0,167,6897592800000), (0,168,23524421760000), (0,170,43314808320000), (0,171,16941456000000), (0,172,10119235392000), (0,174,16118585280000), (0,175,11229466572800), (0,176,35473334400000), (0,178,14521248000000), (0,179,14936140800000), (0,180,3267280800000), (0,181,35160386688000), (0,183,11108754720000), (0,184,5727825600000), (0,185,11513275200000), (0,186,10190105856000), (0,187,19748897280000), (0,188,2927483596800), (0,189,10372320000000), (0,190,8601616800000), (0,191,645388800000), (0,192,28129731840000), (0,193,3630312000000), (0,194,13959068256000), (0,196,2613824640000), (0,197,9179009280000), (0,198,14106355200000), (0,199,6273179136000), (0,200,8906365440000), (0,201,4667544000000), (0,202,642507600000), (0,203,17016531840000), (0,204,439122539520), (0,205,13940398080000), (0,206,1774819200000), (0,207,2641484160000), (0,208,7048944000000), (0,209,3920736960000), (0,210,7059815884800), (0,211,6361689600000), (0,212,2059053696000), (0,213,1161699840000), (0,214,9957427200000), (0,215,1617667027200), (0,216,9741682944000), (0,218,1324199520000), (0,219,4950764313600), (0,220,2800526400000), (0,221,6593239296000), (0,222,2517016320000), (0,223,1024785216000), (0,224,829785600000)]

private def part2 : List (ℕ × ℕ × ℕ) :=
  [(0,225,4863136320000), (0,226,1532448046080), (0,227,6804241920000), (0,228,242020800000), (0,229,1596250656000), (0,230,2296812672000), (0,231,435637440000), (0,232,4992938496000), (0,233,1797868800000), (0,234,1261125936000), (0,235,580849920000), (0,236,1867017600000), (0,237,1177821388800), (0,238,3649871232000), (0,239,139403980800), (0,240,1493614080000), (0,241,1170792358400), (0,242,311169600000), (0,243,3180280320000), (0,244,290424960000), (0,245,1222807622400), (0,246,414892800000), (0,247,797483232000), (0,248,784513175040), (0,249,1742549760000), (0,250,398297088000), (0,251,881943552000), (0,252,564677568000), (0,254,1809406771200), (0,255,224174877696), (0,256,1098852048000), (0,257,64538880000), (0,258,186701760000), (0,259,543187814400), (0,260,709466688000), (0,261,489478671360), (0,262,497871360000), (0,263,240045120000), (0,265,829108224000), (0,266,59744563200), (0,267,709822310400), (0,268,46099200000), (0,269,66679200000), (0,270,337042944000), (0,271,124467840000), (0,272,382446489600), (0,273,197172864000), (0,274,57153600000), (0,276,320060160000), (0,277,85349376000), (0,278,301771008000), (0,281,137168640000), (0,282,44452800000), (0,283,228324096000), (0,284,27659520000)]

private def part3 : List (ℕ × ℕ × ℕ) :=
  [(0,287,76204800000), (0,288,60963840000), (0,289,106686720000), (0,292,24494400000), (0,294,91445760000), (0,295,9878400000), (0,299,21772800000), (0,300,25401600000), (0,305,16329600000), (0,310,3110400000), (1,57,143760355200000), (1,62,156829478400000), (1,79,182967724800000), (1,84,274451587200000), (1,92,182967724800000), (1,97,200393222400000), (1,101,130691232000000), (1,106,267917025600000), (1,108,109780634880000), (1,113,120235933440000), (1,114,235244217600000), (1,119,431281065600000), (1,123,39207369600000), (1,124,85882809600000), (1,127,87127488000000), (1,128,143760355200000), (1,130,104552985600000), (1,132,95840236800000), (1,135,156829478400000), (1,136,139403980800000), (1,141,375270537600000), (1,143,104552985600000), (1,145,9801842400000), (1,146,112021056000000), (1,148,115008284160000), (1,149,113265734400000), (1,150,52276492800000), (1,152,67959440640000), (1,154,244579305600000), (1,157,128077407360000), (1,158,39207369600000), (1,159,113514670080000), (1,162,18393580800000), (1,163,192302812800000), (1,164,34502485248000), (1,165,101067886080000), (1,167,20329747200000), (1,168,91483862400000), (1,170,196410251520000), (1,171,53728617600000), (1,172,9801842400000), (1,174,15682947840000), (1,175,49289264640000), (1,176,196348017600000), (1,178,33108445440000)]

private def part4 : List (ℕ × ℕ × ℕ) :=
  [(1,179,52276492800000), (1,180,6534561600000), (1,181,144155096064000), (1,183,36593544960000), (1,184,24202080000000), (1,185,51498568800000), (1,186,47400909696000), (1,187,48791393280000), (1,189,59952009600000), (1,190,37340352000000), (1,192,126832728960000), (1,193,13069123200000), (1,194,47636954064000), (1,196,3920736960000), (1,197,44020126080000), (1,198,84223238400000), (1,199,21956126976000), (1,200,32527595520000), (1,201,16336404000000), (1,202,1613472000000), (1,203,91960396416000), (1,205,77170060800000), (1,206,8712748800000), (1,207,9335088000000), (1,208,34806542400000), (1,209,10455298560000), (1,210,35338909132800), (1,211,45499910400000), (1,212,11668860000000), (1,213,3485099520000), (1,214,51280750080000), (1,215,5480318995200), (1,216,57881101824000), (1,218,3872332800000), (1,219,29941430400000), (1,220,17269912800000), (1,221,39058008192000), (1,222,10455298560000), (1,223,1960368480000), (1,224,5393606400000), (1,225,32329632384000), (1,226,9409768704000), (1,227,42236087040000), (1,228,1452124800000), (1,229,6447088368000), (1,230,14706764352000), (1,231,1306912320000), (1,232,34967639347200), (1,233,13760611200000), (1,234,4885362720000), (1,235,3485099520000), (1,236,8774982720000), (1,237,8603217100800), (1,238,27771738624000), (1,240,9708491520000)]

private def part5 : List (ℕ × ℕ × ℕ) :=
  [(1,241,7205304960000), (1,242,2022602400000), (1,243,21846392064000), (1,244,1742549760000), (1,245,6560077507200), (1,246,3941481600000), (1,247,5859768096000), (1,248,5633058816000), (1,249,12073380480000), (1,250,1394039808000), (1,251,7425395712000), (1,252,3576672288000), (1,254,13749784473600), (1,255,1970740800000), (1,256,7836584112000), (1,257,580849920000), (1,258,1213561440000), (1,259,3821518310400), (1,260,7012873728000), (1,261,3175423534080), (1,262,4729777920000), (1,263,1680315840000), (1,265,7370528256000), (1,266,209105971200), (1,267,6819415142400), (1,268,576240000000), (1,269,666792000000), (1,270,2702222208000), (1,271,1182444480000), (1,272,3298753382400), (1,273,2485800576000), (1,274,600112800000), (1,276,3200601600000), (1,277,597445632000), (1,278,3476462976000), (1,281,1440270720000), (1,282,577886400000), (1,283,2428392960000), (1,284,345744000000), (1,287,1028764800000), (1,288,640120320000), (1,289,1386927360000), (1,292,342921600000), (1,294,1234517760000), (1,295,158054400000), (1,299,304819200000), (1,300,419126400000), (1,305,277603200000), (1,310,54432000000), (2,114,91483862400000), (2,119,274451587200000), (2,124,150294916800000), (2,136,39207369600000), (2,141,261382464000000), (2,146,196036848000000)]

private def part6 : List (ℕ × ℕ × ℕ) :=
  [(2,149,87127488000000), (2,154,261382464000000), (2,158,19603684800000), (2,159,143760355200000), (2,163,169898601600000), (2,165,52276492800000), (2,168,160096759200000), (2,170,156829478400000), (2,171,39207369600000), (2,175,86256213120000), (2,176,290010067200000), (2,181,301523342400000), (2,184,27590371200000), (2,185,39207369600000), (2,186,61611580800000), (2,187,15682947840000), (2,189,82771113600000), (2,190,65345616000000), (2,192,99325336320000), (2,193,13069123200000), (2,194,45741931200000), (2,197,74494002240000), (2,198,133180588800000), (2,200,33108445440000), (2,203,194014245600000), (2,205,99325336320000), (2,206,13069123200000), (2,207,9801842400000), (2,208,53210001600000), (2,209,7841473920000), (2,210,54890317440000), (2,211,104967878400000), (2,212,20420505000000), (2,214,57504142080000), (2,216,141868444032000), (2,219,51913461600000), (2,220,31739299200000), (2,221,69004970496000), (2,222,10455298560000), (2,224,8712748800000), (2,225,84638131200000), (2,226,16467095232000), (2,227,78663674880000), (2,228,2178187200000), (2,229,4840416000000), (2,230,35006580000000), (2,232,90923757120000), (2,233,33606316800000), (2,234,2450460600000), (2,235,5227649280000), (2,236,7841473920000), (2,237,23524421760000), (2,238,82457573184000), (2,240,15682947840000), (2,241,13214335680000)]

private def part7 : List (ℕ × ℕ × ℕ) :=
  [(2,242,3267280800000), (2,243,59152451904000), (2,244,2613824640000), (2,245,8712748800000), (2,246,12446784000000), (2,247,13769254800000), (2,248,15458905728000), (2,249,23151018240000), (2,251,20873256768000), (2,252,8401579200000), (2,254,33046211520000), (2,255,6223392000000), (2,256,16041570804000), (2,257,1742549760000), (2,258,1960368480000), (2,259,10081895040000), (2,260,24144093792000), (2,261,5227649280000), (2,262,14936140800000), (2,263,2940552720000), (2,265,23508418752000), (2,267,21911318553600), (2,268,2696803200000), (2,269,2217083400000), (2,270,7129340064000), (2,271,3734035200000), (2,272,9350024140800), (2,273,11769323328000), (2,274,2100394800000), (2,276,10642000320000), (2,277,1045529856000), (2,278,14882797440000), (2,281,5040947520000), (2,282,2811639600000), (2,283,9052368192000), (2,284,1618081920000), (2,287,5200977600000), (2,288,2240421120000), (2,289,6747935040000), (2,292,1800338400000), (2,294,6241173120000), (2,295,1010066400000), (2,299,1600300800000), (2,300,2762424000000), (2,305,1886068800000), (2,310,381024000000), (3,171,13069123200000), (3,176,130691232000000), (3,181,196036848000000), (3,186,71880177600000), (3,198,39207369600000), (3,203,124156670400000), (3,206,8712748800000), (3,208,62078335200000), (3,211,82771113600000)]

private def part8 : List (ℕ × ℕ × ℕ) :=
  [(3,216,124156670400000), (3,220,19603684800000), (3,221,45741931200000), (3,222,5227649280000), (3,225,71880177600000), (3,227,49662668160000), (3,230,40841010000000), (3,232,74494002240000), (3,233,29872281600000), (3,237,27445158720000), (3,238,116066260800000), (3,241,1452124800000), (3,243,93506464800000), (3,246,13069123200000), (3,247,9801842400000), (3,248,19603684800000), (3,249,7841473920000), (3,251,19603684800000), (3,252,9801842400000), (3,254,23524421760000), (3,255,6534561600000), (3,256,7260624000000), (3,257,1742549760000), (3,259,11762210880000), (3,260,31739299200000), (3,262,15682947840000), (3,265,33139562400000), (3,267,23524421760000), (3,268,5601052800000), (3,269,2450460600000), (3,270,8401579200000), (3,271,3920736960000), (3,272,8712748800000), (3,273,24793993728000), (3,274,2450460600000), (3,276,11762210880000), (3,278,28042604352000), (3,281,5881105440000), (3,282,6067807200000), (3,283,13280718528000), (3,284,3360631680000), (3,287,11668860000000), (3,288,2613824640000), (3,289,14562737280000), (3,292,4200789600000), (3,294,14002632000000), (3,295,3222828000000), (3,299,3734035200000), (3,300,9090597600000), (3,305,6401203200000), (3,310,1333584000000), (4,233,13069123200000), (4,238,62078335200000), (4,243,62078335200000), (4,248,17153224200000)]

private def part9 : List (ℕ × ℕ × ℕ) :=
  [(4,260,9801842400000), (4,265,19603684800000), (4,268,4356374400000), (4,270,7351381800000), (4,273,19603684800000), (4,278,19603684800000), (4,282,4900921200000), (4,283,5445468000000), (4,284,2613824640000), (4,287,9801842400000), (4,289,11762210880000), (4,292,3675690900000), (4,294,11762210880000), (4,295,5134298400000), (4,299,3267280800000), (4,300,14936140800000), (4,305,10852039800000), (4,310,2333772000000), (5,295,3267280800000), (5,300,9801842400000), (5,305,7351381800000), (5,310,1633640400000)]

def momentData : List (ℕ × ℕ × ℕ) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem momentData_correct : allMoments.entries =
    momentData.map (fun p => ((p.1,p.2.1),(p.2.2:ℚ)/(4*420^5))) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem momentData_degrees : ∀ p ∈ momentData, p.1 ≤ 5 ∧ p.2.1 ≤ 320 := by
  decide +kernel

end OMA.SawinSextic

namespace OMA.SawinSextic

open Real

theorem paired_scalar_of_grid (l : List NatMoment) (hm : allMoments.entries = l.map toMoment)
    (hdeg : ∀ p ∈ l, p.1 ≤ 5)
    (hg : ∀ r < 320, gridSum l (r+1)*boundDen ≤ denom*baseScale*boundNum r)
    (hlarge : ∀ t : ℝ, 10 ≤ t → scaledValue l t / denom ≤
      (1/6)*(t+86/25)^3*exp (t/6))
    {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    pairedHarmonic N t ≤ (1/6)*(t+86/25)^3*exp (t/6) := by
  apply (pairedHarmonic_le N t).trans
  rw [eq_scaledValue l hm]
  by_cases h10 : 10 ≤ t
  · exact hlarge t h10
  let r := ⌊32*t⌋₊
  have hlo : (r:ℝ) ≤ 32*t := Nat.floor_le (by positivity)
  have hhi : 32*t < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : r < 320 := by exact_mod_cast (show (r:ℝ) < 320 by linarith)
  have hc : (gridSum l (r+1):ℝ)*(boundDen:ℝ) ≤
      (denom:ℝ)*(baseScale:ℝ)*(boundNum r:ℝ) := by exact_mod_cast hg r hr
  rw [gridSum_eq l hdeg] at hc
  have hd : 0 < (denom:ℝ) := by norm_num [denom]
  have hb : 0 < (boundDen:ℝ) := by norm_num [boundDen]
  have hs : 0 < (baseScale:ℝ) := by norm_num [baseScale]
  calc
    _ ≤ scaledValue l ((r+1:ℕ)/32:ℝ)/denom := by
      apply div_le_div_of_nonneg_right _ hd.le
      apply scaledValue_mono
      push_cast
      linarith
    _ ≤ (boundNum r:ℝ)/boundDen := by
      apply (div_le_div_iff₀ hd hb).mpr
      apply (mul_le_mul_iff_right₀ hs).mp
      linarith only [hc]
    _ ≤ _ := grid_rhs r
    _ ≤ _ := by
      have ht' : (r:ℝ)/32 ≤ t := by linarith
      gcongr

end OMA.SawinSextic

namespace OMA.SawinSextic

def gridCheck (r : ℕ) : Bool :=
  decide (gridSum momentData (r+1)*boundDen ≤ denom*baseScale*boundNum r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid0 : (List.range 16).all (fun i => gridCheck (0+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid16 : (List.range 16).all (fun i => gridCheck (16+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid32 : (List.range 16).all (fun i => gridCheck (32+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid48 : (List.range 16).all (fun i => gridCheck (48+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid64 : (List.range 16).all (fun i => gridCheck (64+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid80 : (List.range 16).all (fun i => gridCheck (80+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid96 : (List.range 16).all (fun i => gridCheck (96+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid112 : (List.range 16).all (fun i => gridCheck (112+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid128 : (List.range 16).all (fun i => gridCheck (128+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid144 : (List.range 16).all (fun i => gridCheck (144+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid160 : (List.range 16).all (fun i => gridCheck (160+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid176 : (List.range 16).all (fun i => gridCheck (176+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid192 : (List.range 16).all (fun i => gridCheck (192+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid208 : (List.range 16).all (fun i => gridCheck (208+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid224 : (List.range 16).all (fun i => gridCheck (224+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid240 : (List.range 16).all (fun i => gridCheck (240+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid256 : (List.range 16).all (fun i => gridCheck (256+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid272 : (List.range 16).all (fun i => gridCheck (272+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid288 : (List.range 16).all (fun i => gridCheck (288+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem grid304 : (List.range 16).all (fun i => gridCheck (304+i)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem all_grid_checks (r : ℕ) (hr : r < 320) :
    gridSum momentData (r+1)*boundDen ≤ denom*baseScale*boundNum r := by
  have piece {a : ℕ} (h : (List.range 16).all (fun i => gridCheck (a+i)) = true)
      (lo : a ≤ r) (hi : r < a+16) : gridCheck r = true := by
    have hh := List.all_eq_true.mp h (r-a) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le lo] using hh
  apply of_decide_eq_true
  change gridCheck r = true
  by_cases h0 : r < 16
  · exact piece grid0 (by omega) h0
  by_cases h16 : r < 32
  · exact piece grid16 (by omega) h16
  by_cases h32 : r < 48
  · exact piece grid32 (by omega) h32
  by_cases h48 : r < 64
  · exact piece grid48 (by omega) h48
  by_cases h64 : r < 80
  · exact piece grid64 (by omega) h64
  by_cases h80 : r < 96
  · exact piece grid80 (by omega) h80
  by_cases h96 : r < 112
  · exact piece grid96 (by omega) h96
  by_cases h112 : r < 128
  · exact piece grid112 (by omega) h112
  by_cases h128 : r < 144
  · exact piece grid128 (by omega) h128
  by_cases h144 : r < 160
  · exact piece grid144 (by omega) h144
  by_cases h160 : r < 176
  · exact piece grid160 (by omega) h160
  by_cases h176 : r < 192
  · exact piece grid176 (by omega) h176
  by_cases h192 : r < 208
  · exact piece grid192 (by omega) h192
  by_cases h208 : r < 224
  · exact piece grid208 (by omega) h208
  by_cases h224 : r < 240
  · exact piece grid224 (by omega) h224
  by_cases h240 : r < 256
  · exact piece grid240 (by omega) h240
  by_cases h256 : r < 272
  · exact piece grid256 (by omega) h256
  by_cases h272 : r < 288
  · exact piece grid272 (by omega) h272
  by_cases h288 : r < 304
  · exact piece grid288 (by omega) h288
  exact piece grid304 (by omega) hr

end OMA.SawinSextic

namespace OMA.SawinSextic
open Real Finset

private def momentsAtTen : ℕ → ℕ
  | 0 => 437063781256314323539151040
  | 1 => 5033992096922985202305600
  | 2 => 22714696802587979952000
  | 3 => 49990043097141840000
  | 4 => 53411289435000000
  | 5 => 22054145400000
  | _ => 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
private theorem evalCoeffs (i : Fin 6) : coeffSum momentData i = momentsAtTen i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem large_grid_checks (t : ℝ) (ht : 10 ≤ t) : scaledValue momentData t / denom ≤
    (1/6)*(t+86/25)^3*exp (t/6) := by
  have he := largeSum momentData t ht momentData_degrees
  have repl : (baseScale:ℝ)*scaledValue momentData t =
      horner6 (fun j => (momentsAtTen j:ℝ)) (32*(t-10)) := by
    rw [he]
    unfold horner6
    simp only [show coeffSum momentData 0 = momentsAtTen 0 from evalCoeffs ⟨0,by decide⟩, show coeffSum momentData 1 = momentsAtTen 1 from evalCoeffs ⟨1,by decide⟩, show coeffSum momentData 2 = momentsAtTen 2 from evalCoeffs ⟨2,by decide⟩, show coeffSum momentData 3 = momentsAtTen 3 from evalCoeffs ⟨3,by decide⟩, show coeffSum momentData 4 = momentsAtTen 4 from evalCoeffs ⟨4,by decide⟩, show coeffSum momentData 5 = momentsAtTen 5 from evalCoeffs ⟨5,by decide⟩]
  have dex : scaledValue momentData t / denom =
      horner6 (fun j => (momentsAtTen j:ℝ)) (32*(t-10)) / (baseScale*denom) := by
    rw [← repl]
    norm_num [baseScale,denom]
    ring
  rw [dex]
  have ht0 : 0 ≤ t := by linarith
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ t/6 by positivity) 10
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  apply sub_nonneg.mp
  have pos : 0 ≤ t-10 := by linarith
  rw [show (1/6)*(t+86/25)^3 * (∑ j ∈ range 10, (t/6)^j/(j.factorial:ℝ)) -
      horner6 (fun j => (momentsAtTen j:ℝ)) (32*(t-10)) / (baseScale*denom) =
      (52627597459430322067406791/799215467913805824000000:ℝ) + (t-10)*((249428641847235082566659/3567926196043776000000:ℝ) + (t-10)*((824577334201049567177/23892362919936000000:ℝ) + (t-10)*((7026077644214991049/959961010176000000:ℝ) + (t-10)*((773009467947397/952342272000000:ℝ) + (t-10)*((7981328516941/148803480000000:ℝ) + (t-10)*((151252398649/63772920000000:ℝ) + (t-10)*((1687494449/21257640000000:ℝ) + (t-10)*((367470529/170061120000000:ℝ) + (t-10)*((11972299/255091680000000:ℝ) + (t-10)*((73177/95234227200000:ℝ) + (t-10)*((1/119042784000:ℝ) + (t-10)*((1/21941965946880:ℝ))))))))))))) by
        norm_num [Finset.sum_range_succ,Nat.factorial,horner6,momentsAtTen,baseScale,denom]
        ring]
  positivity

end OMA.SawinSextic

namespace OMA.SawinSextic

/-- A uniform estimate for the harmonic sum obtained by counting the six
coordinates in pairs. Every cutoff N is allowed, including N = 0. -/
theorem paired_harmonic_bound {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    pairedHarmonic N t ≤ (1/6)*(t+86/25)^3*Real.exp (t/6) := by
  have e : toMoment = fun p : NatMoment => ((p.1,p.2.1),(p.2.2:ℚ)/(4*420^5)) := by
    funext p
    norm_num [toMoment,denom]
  apply paired_scalar_of_grid momentData (by rw [e]; exact momentData_correct)
    (fun p hp => (momentData_degrees p hp).1) all_grid_checks large_grid_checks ht N

end OMA.SawinSextic

/- Convert an injection of paired positive tuples into the parity-restricted harmonic sum. -/
namespace OMA.SawinSextic
open Real Finset

theorem split_card {α : Type} [Finite α] (v : α → ℕ) (N : ℕ)
    (hpos : ∀ a, 0 < v a) (hcap : ∀ a, v a ≤ 2*N) :
    (Nat.card α : ℝ) ≤
      (∑ j : Fin N, (Nat.card {a : α // v a = parityValue false j} : ℝ)) +
      (∑ j : Fin N, (Nat.card {a : α // v a = parityValue true j} : ℝ)) := by
  classical
  let := Fintype.ofFinite α
  let tag (a : α) : Bool × Fin N :=
    (decide (v a % 2 = 0), ⟨(v a-1)/2,by have := hpos a; have := hcap a; omega⟩)
  have correct (a : α) : v a = parityValue (tag a).1 (tag a).2 := by
    dsimp [tag,parityValue]
    split <;> simp_all <;> have := hpos a <;> omega
  let e (a : α) : (b : Bool × Fin N) × {z : α // v z = parityValue b.1 b.2} :=
    ⟨tag a,⟨a,correct a⟩⟩
  have inj : Function.Injective e := fun a b h =>
    congrArg (fun z : (i : Bool × Fin N) × {z : α // v z = parityValue i.1 i.2} => z.2.1) h
  have bound := Fintype.card_le_of_injective e inj
  simp only [Fintype.card_sigma,Fintype.sum_prod_type,Fintype.sum_bool] at bound
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast (by simpa only [add_comm] using bound :
    Fintype.card α ≤ (∑ j : Fin N, Fintype.card {a : α // v a = parityValue false j}) +
      (∑ j : Fin N, Fintype.card {a : α // v a = parityValue true j}))

theorem scale_row (t : ℝ) (v : ℕ) (hv : 0 < v) (y : ℝ) :
    exp (t-log (v : ℝ))*y = exp t*(y/v) := by
  rw [Real.exp_sub,Real.exp_log (by exact_mod_cast hv)]
  ring

theorem split_bound {α : Type} [Finite α] (v : α → ℕ) (N : ℕ)
    (hpos : ∀ a, 0 < v a) (hcap : ∀ a, v a ≤ 2*N) (t : ℝ)
    (f : Bool → ℝ → ℝ)
    (hrow : ∀ (b : Bool) (j : Fin N),
      let x := parityValue b j
      (Nat.card {a : α // v a = x} : ℝ) ≤ exp (t-log (x:ℝ))*f b (t-log (x:ℝ))) :
    (Nat.card α : ℝ) ≤ exp t * (parityHarmonic false N (f false) t +
      parityHarmonic true N (f true) t) := by
  have rows (b : Bool) : (∑ j : Fin N, (Nat.card {a : α // v a = parityValue b j}:ℝ)) ≤
      exp t * parityHarmonic b N (f b) t := by
    unfold parityHarmonic
    rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact (hrow b j).trans_eq (scale_row t _ (parityValue_pos b j) _)
  exact (split_card v N hpos hcap).trans ((add_le_add (rows false) (rows true)).trans_eq
    (mul_add _ _ _).symm)

end OMA.SawinSextic

/- Peeling a coprime coordinate pair from a finite family of tuples. -/
namespace OMA.SawinSextic
open Real Finset

def PairBound (d : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ {α : Type} [Finite α] (e : α ↪ ((Fin d × Fin 2) → ℕ)) (N : ℕ) (t : ℝ),
    (∀ a j, 0 < e a j) → (∀ a j, e a j ≤ 2*N) →
    (∀ a i, (e a (i,0)).Coprime (e a (i,1))) →
    (∀ a, (∏ j, (e a j : ℝ)) ≤ exp t) → (Nat.card α : ℝ) ≤ exp t * f N t

noncomputable def allowed (f : ℝ → ℝ) (a b : Bool) (y : ℝ) : ℝ :=
  if a && b then 0 else f y

noncomputable def pairSum (N : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let inner (a : Bool) (x : ℝ) := parityHarmonic false N (allowed f a false) x +
    parityHarmonic true N (allowed f a true) x
  parityHarmonic false N (inner false) t + parityHarmonic true N (inner true) t

theorem peel_pair {d : ℕ} {f : ℕ → ℝ → ℝ} (ih : PairBound d f) :
    PairBound (d+1) (fun N => pairSum N (f N)) := by
  classical
  intro α _ e N t pos cap cop prod
  let x (a : α) := e a (0,0)
  let y (a : α) := e a (0,1)
  have eqprod (a : α) : (∏ j, (e a j : ℝ)) =
      x a * (y a : ℝ) * ∏ j : Fin d × Fin 2, (e a (j.1.succ,j.2) : ℝ) := by
    rw [Fintype.prod_prod_type,Fin.prod_univ_succ,Fintype.prod_prod_type,Fin.prod_univ_two]
  let inner (b : Bool) (z : ℝ) := parityHarmonic false N (allowed (f N) b false) z +
    parityHarmonic true N (allowed (f N) b true) z
  change (Nat.card α : ℝ) ≤ exp t *
    (parityHarmonic false N (inner false) t + parityHarmonic true N (inner true) t)
  apply split_bound x N (fun a => pos a (0,0)) (fun a => cap a (0,0))
  intro bx j
  let vx := parityValue bx j
  let β := {a : α // x a = vx}
  change (Nat.card β : ℝ) ≤ exp (t-log (vx:ℝ)) * inner bx (t-log (vx:ℝ))
  apply split_bound (fun a : β => y a.1) N (fun a => pos a.1 (0,1)) (fun a => cap a.1 (0,1))
  intro byy k
  let vy := parityValue byy k
  let γ := {a : β // y a.1 = vy}
  let t' := t-log (vx:ℝ)-log (vy:ℝ)
  change (Nat.card γ : ℝ) ≤ exp t' * allowed (f N) bx byy t'
  by_cases both : (bx && byy) = true
  · have eb : bx = true ∧ byy = true := by simpa only [Bool.and_eq_true] using both
    have empty : IsEmpty γ := ⟨fun a => by
      have cx := a.val.property
      have cy := a.property
      have h := cop a.1.1 0
      change (x a.1.1).Coprime (y a.1.1) at h
      rw [cx,cy] at h
      have hx : 2 ∣ vx := by simp [vx,eb.1,parityValue]
      have hy : 2 ∣ vy := by simp [vy,eb.2,parityValue]
      have bad : 2 ∣ 1 := h.gcd_eq_one ▸ Nat.dvd_gcd hx hy
      norm_num at bad⟩
    simp [allowed,both]
  · let g (a : γ) (z : Fin d × Fin 2) := e a.1.1 (z.1.succ,z.2)
    have inj : Function.Injective g := by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      apply e.injective
      funext z
      obtain ⟨i,c⟩ := z
      refine Fin.cases ?_ (fun i => congrFun h (i,c)) i
      fin_cases c
      · exact a.1.2.trans b.1.2.symm
      · exact a.2.trans b.2.symm
    have vxpos : (0:ℝ) < vx := by exact_mod_cast parityValue_pos bx (j:ℕ)
    have vypos : (0:ℝ) < vy := by exact_mod_cast parityValue_pos byy (k:ℕ)
    have pb (a : γ) : (∏ z, (g a z : ℝ)) ≤ exp t' := by
      have h := prod a.1.1
      rw [eqprod,a.1.2,a.2] at h
      dsimp only [t']
      rw [exp_sub,exp_sub,exp_log vxpos,exp_log vypos,le_div_iff₀ vypos,le_div_iff₀ vxpos]
      simpa only [g,mul_assoc,mul_comm,mul_left_comm] using h
    simpa [allowed,both] using ih ⟨g,inj⟩ N t'
      (fun a z => pos a.1.1 (z.1.succ,z.2)) (fun a z => cap a.1.1 (z.1.succ,z.2))
      (fun a i => cop a.1.1 i.succ) pb

end OMA.SawinSextic

/- Applying two pair layers to the exact last-pair estimate. -/
namespace OMA.SawinSextic
open Real Finset

noncomputable def lastWeight (N : ℕ) (t : ℝ) : ℝ :=
  parityHarmonic false N (shiftedTerm 0 0) t +
  (1/2)*parityHarmonic true N (shiftedTerm 0 0) t + (1/4)*shiftedTerm 0 0 t

private theorem harmonic_zero (b : Bool) (N : ℕ) (t : ℝ) :
    parityHarmonic b N (fun _ => 0) t = 0 := by simp [parityHarmonic]

private theorem hzero (b : Bool) (N : ℕ) :
    parityHarmonic b N (fun _ => 0) = fun _ => 0 := funext (harmonic_zero b N)

private theorem hplus (b : Bool) (N : ℕ) (f g : ℝ → ℝ) :
    parityHarmonic b N (fun u => f u + g u) =
      fun u => parityHarmonic b N f u + parityHarmonic b N g u := funext (parityHarmonic_add b N f g)

private theorem hmul (b : Bool) (N : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    parityHarmonic b N (fun u => c * f u) =
      fun u => c * parityHarmonic b N f u := funext (parityHarmonic_smul b N c f)

private theorem expand_pair (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    pairSum N f t = parityHarmonic false N (parityHarmonic false N f) t +
      parityHarmonic false N (parityHarmonic true N f) t +
      parityHarmonic true N (parityHarmonic false N f) t := by
  have hff : allowed f false false = f := rfl
  have hft : allowed f false true = f := rfl
  have htf : allowed f true false = f := rfl
  have htt : allowed f true true = fun _ => 0 := rfl
  simp only [pairSum,hff,hft,htf,htt,hzero,add_zero,hplus]

theorem two_pairs (N : ℕ) (t : ℝ) :
    pairSum N (pairSum N (lastWeight N)) t = pairedHarmonic N t := by
  have patterns : fourPatterns =
      [[false,false,false,false],[false,false,false,true],[false,false,true,false],
       [false,true,false,false],[false,true,false,true],[false,true,true,false],
       [true,false,false,false],[true,false,false,true],[true,false,true,false]] := by decide
  have expand (f : ℝ → ℝ) : pairSum N f = fun t =>
      parityHarmonic false N (parityHarmonic false N f) t +
      parityHarmonic false N (parityHarmonic true N f) t +
      parityHarmonic true N (parityHarmonic false N f) t := funext (expand_pair N f)
  have base : lastWeight N = fun t => parityHarmonic false N (shiftedTerm 0 0) t +
      (1/2)*parityHarmonic true N (shiftedTerm 0 0) t + (1/4)*shiftedTerm 0 0 t := rfl
  simp only [expand,pairedHarmonic,patterns,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    wordH,base,hplus,hmul,add_zero]
  ring

/-- An injection into three coprime pairs reduces to the four- and
five-coordinate harmonic expression, given the last-pair estimate. -/
theorem paired_harmonic_from_last (last : PairBound 1 lastWeight)
    {α : Type} [Finite α] (e : α ↪ ((Fin 3 × Fin 2) → ℕ))
    (pos : ∀ a j, 0 < e a j) (cop : ∀ a i, (e a (i,0)).Coprime (e a (i,1)))
    (B : ℝ) (hB : 1 ≤ B) (prod : ∀ a, (∏ j, (e a j : ℝ)) ≤ B) :
    (Nat.card α : ℝ) ≤ B * pairedHarmonic ⌈B⌉₊ (log B) := by
  let N := ⌈B⌉₊
  have cap (a j) : e a j ≤ 2*N := by
    have sn : e a j ≤ ∏ z, e a z :=
      Finset.single_le_prod' (fun z _ => pos a z) (Finset.mem_univ j)
    have single : (e a j : ℝ) ≤ ∏ z, (e a z : ℝ) := by exact_mod_cast sn
    have hreal := (single.trans (prod a)).trans (Nat.le_ceil B)
    have : e a j ≤ N := by exact_mod_cast hreal
    omega
  have hh := peel_pair (peel_pair last) e N (log B) pos cap cop (by
    rwa [exp_log (zero_lt_one.trans_le hB)])
  simpa only [exp_log (zero_lt_one.trans_le hB),two_pairs] using hh

end OMA.SawinSextic

/- # Counting the final pair of coprime positive coordinates -/

namespace OMA.SawinSextic
open Real Finset

private theorem unit_step (u : ℝ) : shiftedTerm 0 0 u = if 0 ≤ u then 1 else 0 := by
  simp [shiftedTerm, simplexTerm]

private theorem last_row {α : Type} [Finite α] (e : α ↪ (Fin 2 → ℕ)) (t : ℝ)
    (hpos : ∀ a i, 0 < e a i) (hcop : ∀ a, (e a 0).Coprime (e a 1))
    (hprod : ∀ a, (e a 0 : ℝ)*(e a 1 : ℝ) ≤ exp t) (b : Bool) (j : ℕ) :
    let v := parityValue b j
    (Nat.card {a : α // e a 0 = v} : ℝ) ≤
      (if b then 1/2 else 1) * (exp t * (shiftedTerm 0 0 (t-log (v:ℝ)) / v)) +
      (if b && decide ((v:ℝ) ≤ exp t) then 1/2 else 0) := by
  classical
  let v := parityValue b j
  change (Nat.card {a : α // e a 0 = v} : ℝ) ≤ _
  have hv : 0 < (v:ℝ) := by exact_mod_cast parityValue_pos b j
  have htiff : 0 ≤ t-log (v:ℝ) ↔ (v:ℝ) ≤ exp t := by
    rw [sub_nonneg, ← Real.exp_le_exp, Real.exp_log hv]
  let M := ⌊exp t/(v:ℝ)⌋₊
  let F := {a : α // e a 0 = v}
  have hmax (u : F) : e u.1 1 ≤ M := by
    apply Nat.le_floor
    apply (le_div_iff₀ hv).2
    simpa only [← u.property, mul_comm] using hprod u.1
  have hodd (u : F) (hb : b = true) : e u.1 1 % 2 = 1 := by
    by_contra h
    have hfirst : 2 ∣ e u.1 0 := by
      rw [u.property]
      simp [v,hb,parityValue]
    have hsecond : 2 ∣ e u.1 1 := by omega
    have d := Nat.dvd_gcd hfirst hsecond
    rw [(hcop _).gcd_eq_one] at d
    omega
  let M' := if b then (M+1)/2 else M
  let key (u : F) : Fin M' := ⟨if b then (e u.1 1 - 1)/2 else e u.1 1 - 1, by
    have hm := hmax u
    have hp := hpos u.1 1
    cases hb : b <;> simp [M',hb] <;> omega⟩
  have inj : Function.Injective key := by
    intro u w h
    have he := congrArg Fin.val h
    have hu := hpos u.1 1
    have hw := hpos w.1 1
    apply Subtype.ext
    apply e.injective
    funext i
    fin_cases i
    · exact u.property.trans w.property.symm
    · change e u.1 1 = e w.1 1
      change (if b then (e u.1 1 - 1)/2 else e u.1 1 - 1) =
        (if b then (e w.1 1 - 1)/2 else e w.1 1 - 1) at he
      cases hb : b
      · simp [hb] at he
        omega
      · have h₁ := hodd u hb
        have h₂ := hodd w hb
        simp [hb] at he
        omega
  have hc : Nat.card F ≤ M' := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective key inj
  have hM : (M:ℝ) ≤ exp t/(v:ℝ) := Nat.floor_le (by positivity)
  change (Nat.card F : ℝ) ≤ (if b then 1/2 else 1) *
    (exp t * (shiftedTerm 0 0 (t-log (v:ℝ))/v)) +
    (if b && decide ((v:ℝ) ≤ exp t) then 1/2 else 0)
  simp only [unit_step, htiff]
  by_cases hvT : (v:ℝ) ≤ exp t
  · cases hb : b
    · have hnat : Nat.card F ≤ M := by simpa [M',hb] using hc
      have hreal : (Nat.card F:ℝ) ≤ (M:ℝ) := by exact_mod_cast hnat
      simpa [hvT,div_eq_mul_inv] using hreal.trans hM
    · have hc' : 2*Nat.card F ≤ M+1 := by simp [M',hb] at hc; omega
      have hreal : 2*(Nat.card F:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hc'
      have htotal : (Nat.card F:ℝ) ≤ 1/2*(exp t/v)+1/2 := by linarith only [hM,hreal]
      simpa [hvT,div_eq_mul_inv] using htotal
  · have hM0 : M = 0 := by
      apply Nat.floor_eq_zero.mpr
      exact (div_lt_one hv).mpr (lt_of_not_ge hvT)
    have hc0 : Nat.card F = 0 := by cases hb : b <;> simp [M',hb,hM0] at hc <;> omega
    simp [hvT, hc0]

private theorem quarter_charge (N : ℕ) (t : ℝ) :
    (∑ j : Fin N, (if (parityValue true j:ℝ) ≤ exp t then (1/2:ℝ) else 0)) ≤
      exp t * (1/4 * shiftedTerm 0 0 t) := by
  classical
  rw [unit_step]
  by_cases ht : 0 ≤ t
  · rw [if_pos ht]
    let S := (range N).filter fun j => (parityValue true j:ℝ) ≤ exp t
    have hs : S ⊆ range ⌊exp t/2⌋₊ := by
      intro j hj
      have h : (parityValue true j:ℝ) ≤ exp t := (mem_filter.mp hj).2
      simp [parityValue] at h
      apply mem_range.mpr
      apply Nat.lt_of_succ_le
      apply Nat.le_floor
      push_cast
      linarith
    have hcard : S.card ≤ ⌊exp t/2⌋₊ := (card_le_card hs).trans_eq (card_range _)
    have hreal : (S.card:ℝ) ≤ exp t/2 :=
      (by exact_mod_cast hcard : (S.card:ℝ) ≤ (⌊exp t/2⌋₊:ℕ)).trans
        (Nat.floor_le (by positivity))
    let g (j : ℕ) : ℝ := if (parityValue true j:ℝ) ≤ exp t then 1/2 else 0
    change (∑ j : Fin N, g j) ≤ _
    rw [Fin.sum_univ_eq_sum_range]
    unfold g
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    change (S.card:ℝ)*(1/2) ≤ _
    linarith
  · have hl : exp t < 1 := by simpa using (Real.exp_lt_exp.mpr (lt_of_not_ge ht))
    have zero (j : Fin N) : ¬ (parityValue true j:ℝ) ≤ exp t := by
      have h : (1:ℝ) ≤ parityValue true j := by exact_mod_cast parityValue_pos true j
      linarith
    simp [ht,zero]

/-- The last two coordinates of a positive tuple, with their coprimality constraint. -/
theorem last_pair_bound {α : Type} [Finite α] (e : α ↪ (Fin 2 → ℕ)) (N : ℕ) (t : ℝ)
    (hpos : ∀ a i, 0 < e a i) (hcap : ∀ a i, e a i ≤ 2*N)
    (hcop : ∀ a, (e a 0).Coprime (e a 1))
    (hprod : ∀ a, (e a 0 : ℝ)*(e a 1 : ℝ) ≤ exp t) :
    (Nat.card α : ℝ) ≤ exp t * (parityHarmonic false N (shiftedTerm 0 0) t +
      (1/2)*parityHarmonic true N (shiftedTerm 0 0) t + (1/4)*shiftedTerm 0 0 t) := by
  classical
  have h := split_card (fun a => e a 0) N (fun a => hpos a 0) (fun a => hcap a 0)
  have sumrow (b : Bool) := Finset.sum_le_sum (s := (univ : Finset (Fin N)))
    (fun j _ => last_row e t hpos hcop hprod b (j:ℕ))
  have odd := sumrow false
  have even := sumrow true
  simp only [Bool.false_eq_true,if_false,Bool.false_and,Bool.true_and,
    if_true, decide_eq_true_eq,one_mul, add_zero] at odd even
  have he := quarter_charge N t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at odd even
  unfold parityHarmonic
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  linarith

end OMA.SawinSextic

/- A bound for the number of coprime paired six-tuples in terms of their harmonic sum. -/
namespace OMA.SawinSextic
open Real

private theorem one_pair : PairBound 1 lastWeight := by
  intro α _ e N t pos cap cop prod
  let g (a : α) (j : Fin 2) := e a (0,j)
  have inj : Function.Injective g := by
    intro a b h
    apply e.injective
    funext i
    obtain ⟨i,j⟩ := i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact congrFun h j
  apply last_pair_bound ⟨g,inj⟩ N t (fun a j => pos a (0,j))
    (fun a j => cap a (0,j)) (fun a => cop a 0)
  intro a
  change (e a (0,0):ℝ) * (e a (0,1):ℝ) ≤ exp t
  simpa only [Fintype.prod_prod_type,Fin.prod_univ_one,Fin.prod_univ_two] using prod a

theorem card_le_paired_harmonic
    {α : Type} [Finite α] (e : α ↪ ((Fin 3 × Fin 2) → ℕ))
    (pos : ∀ a j, 0 < e a j) (cop : ∀ a i, (e a (i,0)).Coprime (e a (i,1)))
    (B : ℝ) (hB : 1 ≤ B) (prod : ∀ a, (∏ j, (e a j : ℝ)) ≤ B) :
    (Nat.card α : ℝ) ≤ B * pairedHarmonic ⌈B⌉₊ (log B) :=
  paired_harmonic_from_last one_pair e pos cop B hB prod

end OMA.SawinSextic

/- Scalar comparison from the paired-ideal estimate to the sextic CM class bound. -/
namespace OMA.SawinSextic
open Real

theorem paired_scalar {B lam : ℝ} (hB : 1 ≤ B) (hl : 1 < lam)
    (hcap : B ≤ 80/(81*π^3)*lam^3) :
    (1/6)*B^(7/6:ℝ)*(log B+86/25)^3 ≤
      8*lam^2*(sqrt lam*log lam*(exp 1/(4*π)))^3 := by
  have hp : (3.14:ℝ) ≤ π := by linarith [pi_gt_d4]
  have piU : π ≤ (3.142:ℝ) := by linarith [pi_lt_d4]
  have lp : 0 < lam := zero_lt_one.trans hl
  have bp : 0 < B := zero_lt_one.trans_le hB
  let A : ℝ := 80 / (81 * (3.14:ℝ)^3)
  let u : ℝ := 0.01797
  let r := sqrt lam
  have ap : 0 < A := by norm_num [A]
  have up : 0 < u := by norm_num [u]
  have rp : 0 < r := sqrt_pos.mpr lp
  have rsq : r^2 = lam := sq_sqrt lp.le
  have hc : B ≤ A*lam^3 := by
    refine hcap.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg lp.le _))
    dsimp [A]
    gcongr
  have expcap : (exp 1)^86 ≤ (A⁻¹)^25 := by
    calc
      _ ≤ (2.719:ℝ)^86 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
      _ ≤ _ := by norm_num [A]
  have logcap := log_le_log (pow_pos (exp_pos 1) 86) expcap
  rw [log_pow,log_exp,log_pow,log_inv] at logcap
  have lb := log_le_log bp hc
  rw [log_mul ap.ne' (pow_ne_zero _ lp.ne'), log_pow] at lb
  have logs : log B + 86/25 ≤ 3*log lam := by norm_num at logcap lb; linarith
  have cap' : B ≤ A*r^6 := by
    convert hc using 1
    rw [show 6 = 2*3 by decide,pow_mul,rsq]
  have hpow : (B^(7/6:ℝ))^6 = B^7 := by
    rw [← Real.rpow_natCast (B^(7/6:ℝ)) 6,← Real.rpow_mul bp.le]
    norm_num
  have coeff : A^7 ≤ u^6 := by norm_num [A,u]
  have pr : B^(7/6:ℝ) ≤ u*r^7 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ 0)).mp
    rw [hpow,mul_pow]
    calc
      B^7 ≤ (A*r^6)^7 := pow_le_pow_left₀ bp.le cap' _
      _ = A^7*(r^7)^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coeff (by positivity)
  have c0 : (2.718:ℝ)/(4*3.142) ≤ exp 1/(4*π) := by
    gcongr
    linarith [exp_one_gt_d9]
  have cc : (1/6)*u*27 ≤ 8*(exp 1/(4*π))^3 := by
    calc
      _ ≤ 8*((2.718:ℝ)/(4*3.142))^3 := by norm_num [u]
      _ ≤ _ := by gcongr
  have ll : 0 ≤ log lam := log_nonneg hl.le
  have lb0 : 0 ≤ log B + 86/25 := by linarith [log_nonneg hB]
  calc
    _ ≤ (1/6)*(u*r^7)*(3*log lam)^3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left pr (by norm_num))
        (pow_le_pow_left₀ lb0 logs _) (pow_nonneg lb0 _) (by positivity)
    _ = ((1/6)*u*27)*(r^7*(log lam)^3) := by ring
    _ ≤ (8*(exp 1/(4*π))^3)*(r^7*(log lam)^3) := mul_le_mul_of_nonneg_right cc (by positivity)
    _ = 8*(r^2)^2*(r*log lam*(exp 1/(4*π)))^3 := by ring
    _ = _ := by rw [rsq]

end OMA.SawinSextic

/- The paired six-tuple count implies the full sextic CM inequality. -/

namespace OMA.SawinSextic
open NumberField NumberField.InfinitePlace Module Real
open scoped NumberField

/-- The only remaining input is a universal elementary paired-tuple count. -/
theorem sextic_class_bound_from_count
    (count : ∀ {α : Type} [Finite α] (e : α ↪ ((Fin 3 × Fin 2) → ℕ)),
      (∀ a j, 0 < e a j) → (∀ a i, (e a (i,0)).Coprime (e a (i,1))) →
      ∀ B : ℝ, 1 ≤ B → (∀ a, (∏ j, (e a j : ℝ)) ≤ B) →
      (Nat.card α : ℝ) ≤ (1/6)*B^(7/6:ℝ)*(log B+86/25)^3)
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] (hd : finrank ℚ F = 3)
    (lam : ℝ) (hl : 1 < lam) (cap : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam^3) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8*lam^2*(sqrt lam*log lam*(exp 1/(4*π)))^3) := by
  have hk : finrank ℚ K = 6 := by
    rw [← finrank_mul_finrank ℚ F K,Algebra.IsQuadraticExtension.finrank_eq_two F K,hd]
  have places := IsTotallyComplex.finrank K
  have arch : nrComplexPlaces K = 3 := by omega
  have enc := exists_relative_class_encoding F K (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  rw [hd] at enc
  obtain ⟨e,hpos,hprod,hcop⟩ := enc
  let B := 80/(81*π^3)*sqrt |(discr K:ℝ)|
  have mink : (4/π)^nrComplexPlaces K * (((finrank ℚ K).factorial : ℝ) /
      (finrank ℚ K : ℝ)^(finrank ℚ K) * sqrt |(discr K:ℝ)|) = B := by
    rw [hk,arch]; norm_num [Nat.factorial,B]; ring
  rw [mink] at hprod
  have hprodR (a) : (∏ j, (e a j : ℝ)) ≤ B := by exact_mod_cast hprod a
  have oneB : 1 ≤ B := (show (1:ℝ) ≤ (∏ j, (e (1 : RelativeClasses F K) j : ℝ)) by
    exact Finset.one_le_prod (fun i _ => by exact_mod_cast hpos 1 i)).trans (hprodR 1)
  have rc := count e hpos hcop B oneB hprodR
  have base := (OMA.SawinLarge.base_discr_le_ratio F K).trans cap
  have bound := OMA.SawinLarge.discr_bound_of_scale
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))
    (zero_lt_one.trans hl).le (le_rfl : lam ≤ lam) 3 base cap
  have sk : sqrt |(discr K : ℝ)| ≤ lam^3 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [← pow_mul]; exact bound
  have bc : B ≤ 80/(81*π^3)*lam^3 := mul_le_mul_of_nonneg_left sk (by positivity)
  have cr : (classNumber K : ℝ) ≤ (classNumber F : ℝ)*(Nat.card (RelativeClasses F K) : ℝ) := by
    exact_mod_cast classNumber_le_relative F K
  exact cr.trans (mul_le_mul_of_nonneg_left (rc.trans (paired_scalar oneB hl bc)) (by positivity))

end OMA.SawinSextic

/- An unconditional relative class-number bound for sextic CM fields. -/
namespace OMA.SawinSextic
open Real Module NumberField

theorem paired_count_bound {α : Type} [Finite α]
    (e : α ↪ ((Fin 3 × Fin 2) → ℕ))
    (pos : ∀ a j, 0 < e a j) (cop : ∀ a i, (e a (i,0)).Coprime (e a (i,1)))
    (B : ℝ) (hB : 1 ≤ B) (prod : ∀ a, (∏ j, (e a j : ℝ)) ≤ B) :
    (Nat.card α : ℝ) ≤ (1/6)*B^(7/6:ℝ)*(log B+86/25)^3 := by
  have bp : 0 < B := zero_lt_one.trans_le hB
  have h := card_le_paired_harmonic e pos cop B hB prod
  have s := paired_harmonic_bound (log_nonneg hB) ⌈B⌉₊
  have ex : exp (log B/6) = B^(1/6:ℝ) := by rw [rpow_def_of_pos bp]; congr 1; ring
  rw [ex] at s
  have combine : B*B^(1/6:ℝ) = B^(7/6:ℝ) := by
    rw [show (7/6:ℝ) = 1+1/6 by norm_num,rpow_add bp,rpow_one]
  calc
    _ ≤ B*((1/6)*(log B+86/25)^3*B^(1/6:ℝ)) := h.trans (mul_le_mul_of_nonneg_left s bp.le)
    _ = (1/6)*(B*B^(1/6:ℝ))*(log B+86/25)^3 := by ring
    _ = _ := by rw [combine]

/-- Sawin's relative class-number inequality, uniformly for every totally complex
quadratic extension of a cubic number field and every admissible parameter. -/
theorem sextic_class_number_bound
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] (hd : finrank ℚ F = 3)
    (lam : ℝ) (hl : 1 < lam) (cap : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam^3) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8*lam^2*(sqrt lam*log lam*(exp 1/(4*π)))^3) :=
  sextic_class_bound_from_count @paired_count_bound F K hd lam hl cap

end OMA.SawinSextic

open NumberField Real Module

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R3.H1 := by
  intro F K _ _ _ _ _ _ _ _
  dsimp only
  intro hd _
  let R := |(discr K : ℝ)| / |(discr F : ℝ)|
  have bound := OMA.Louboutin.quadratic_discriminant_ratio F K
    (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  rw [hd] at bound
  have hR : 1 < R := (show (1:ℝ) < (3/2:ℝ)^3 by norm_num).trans_le bound
  let x := R^((3:ℝ)⁻¹)
  have hx : 1 < x := one_lt_rpow hR (by norm_num)
  have hp : x^3 = R := Real.rpow_inv_natCast_pow (n := 3) (zero_lt_one.trans hR).le (by decide)
  have result := OMA.SawinSextic.sextic_class_number_bound F K hd x hx hp.ge
  simpa only [hd,Nat.cast_ofNat] using result
