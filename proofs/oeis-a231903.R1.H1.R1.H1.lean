import OMAReductions.R_oeis_a231903_R1_H1_R1
import Mathlib

/-!
# Coprime composite summands

Every integer above 210 is a sum of two coprime composite integers. For a large
integer n, select the two least primes p and q missing from n. Use the Chinese
remainder theorem to construct five trials separated by m*p*q, each 1 modulo
m and with the required factors p and q in the two summands. Four possible
prime divisors of n outside m can exclude at most four trials. Bertrand's
postulate and four short prime tables provide a suitable divisor n/m.

The bounded calculation uses periodic bit sets and nineteen composite
summands. The even-number threshold appears in T. D. Noe's OEIS A141098.
This proves the complementary-nonprimes step of @drobison00's reduction
for OEIS A231903.
-/

namespace ComplementaryTotatives

private theorem orient {n a : ℕ} (ha : a < n) (lo : 1 < a) (hi : 1 < n-a)
    (hc : n.Coprime a) (h₁ : ¬ a.Prime) (h₂ : ¬ (n-a).Prime) :
    ∃ b < n-b, 1 < b ∧ n.Coprime b ∧ ¬b.Prime ∧ ¬(n-b).Prime := by
  have hd : n.Coprime (n-a) := ((Nat.coprime_self_sub_left ha.le).mpr hc.symm).symm
  have hne : a ≠ n-a := by
    intro eq
    have hdiv : a ∣ n := ⟨2, by omega⟩
    have : a = 1 := Nat.eq_one_of_dvd_coprimes hc hdiv (dvd_refl _)
    omega
  rcases lt_or_gt_of_ne hne with less | greater
  · exact ⟨a, less, lo, hc, h₁, h₂⟩
  · exact ⟨n-a, by omega, hi, hd, h₂, by simpa [Nat.sub_sub_self ha.le] using h₁⟩

/-- In the congruence class that is 1 modulo m, 0 modulo p, and n modulo q,
five consecutive trials avoid four further prime divisors, each at least 5. -/
theorem five_trials (n m d p q : ℕ) (S : Finset ℕ) (hm : 0 < m)
    (hn : n = m*d) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : ¬p ∣ n) (hqn : ¬q ∣ n) (hsize : 7*(p*q) ≤ d)
    (hcard : S.card ≤ 4) (hlarge : ∀ r ∈ S, 5 ≤ r)
    (hS : ∀ r : ℕ, r.Prime → r ∣ n → ¬r ∣ m → r ∈ S) :
    ∃ b < n-b, 1 < b ∧ n.Coprime b ∧ ¬b.Prime ∧ ¬(n-b).Prime := by
  classical
  have hmdiv : m ∣ n := ⟨d, hn⟩
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have cp := (hp.coprime_iff_not_dvd.mpr fun h => hpn (h.trans hmdiv)).symm
  have cq := (hq.coprime_iff_not_dvd.mpr fun h => hqn (h.trans hmdiv)).symm
  have cpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  let t := Nat.chineseRemainder cpq 0 n
  let start := Nat.chineseRemainder (cp.mul_right cq) 1 (t : ℕ)
  let period := m*(p*q)
  have hstart : (start : ℕ) < period :=
    Nat.chineseRemainder_lt_mul _ _ _ hm.ne' (Nat.mul_ne_zero hp0.ne' hq0.ne')
  have hmper : m ∣ period := ⟨_,rfl⟩
  have hpqper : p*q ∣ period := dvd_mul_left _ _
  have hpper : p ∣ period := (dvd_mul_right p q).trans hpqper
  have hqper : q ∣ period := (dvd_mul_left q p).trans hpqper
  let trial (i : Fin 5) := (i.val+1)*period + (start : ℕ)
  have progress (i : Fin 5) : trial i ≡ (start : ℕ) [MOD period] := by
    unfold trial
    simp [Nat.ModEq]
  have primeFree : ∃ i : Fin 5, n.Coprime (trial i) := by
    by_contra! h
    choose r hr hdiv hdtrial using fun i => Nat.Prime.not_coprime_iff_dvd.mp (h i)
    have misses (i : Fin 5) : ¬r i ∣ m := by
      intro hd
      have hOne := ((progress i).of_dvd hmper).trans start.prop.1
      exact (hr i).not_dvd_one ((hOne.dvd_iff hd).mp (hdtrial i))
    have inside (i : Fin 5) := hS _ (hr i) (hdiv i) (misses i)
    let choosePrime (i : Fin 5) : S := ⟨r i, inside i⟩
    have injective : Function.Injective choosePrime := by
      intro i j hij
      have he : r i = r j := congrArg Subtype.val hij
      have hnon : ¬r i ∣ period := by
        intro hpd
        rcases (hr i).dvd_mul.mp hpd with hm' | hpq'
        · exact misses i hm'
        rcases (hr i).dvd_mul.mp hpq' with hp' | hq'
        · exact hpn (((Nat.prime_dvd_prime_iff_eq (hr i) hp).mp hp') ▸ hdiv i)
        · exact hqn (((Nat.prime_dvd_prime_iff_eq (hr i) hq).mp hq') ▸ hdiv i)
      have equal : trial i ≡ trial j [MOD r i] :=
        (Nat.modEq_zero_iff_dvd.mpr (hdtrial i)).trans
          (Nat.modEq_zero_iff_dvd.mpr (he ▸ hdtrial j)).symm
      have cm : i.val+1 ≡ j.val+1 [MOD r i] :=
        Nat.ModEq.cancel_right_of_coprime ((hr i).coprime_iff_not_dvd.mpr hnon)
          (Nat.ModEq.add_right_cancel' _ equal)
      have small := hlarge _ (inside i)
      exact Fin.ext ((Nat.ModEq.add_right_cancel' 1 cm).eq_of_lt_of_lt (by omega) (by omega))
    have := Fintype.card_le_of_injective choosePrime injective
    simp only [Fintype.card_fin, Fintype.card_coe] at this
    omega
  obtain ⟨i, cop⟩ := primeFree
  have pm : p ∣ trial i := Nat.modEq_zero_iff_dvd.mp <|
    ((progress i).of_dvd hpper).trans <| (start.prop.2.of_dvd (dvd_mul_right p q)).trans t.prop.1
  have qm : q ∣ n - trial i := Nat.ModEq.dvd' <|
    ((progress i).of_dvd hqper).trans <| (start.prop.2.of_dvd (dvd_mul_left q p)).trans t.prop.2
  have hper : p < period ∧ q < period := by
    have larger : p*q ≤ period := Nat.le_of_dvd (by dsimp [period]; positivity) hpqper
    constructor
    · exact lt_of_lt_of_le (by nlinarith [Nat.mul_le_mul_left p hq2]) larger
    · exact lt_of_lt_of_le (by nlinarith [Nat.mul_le_mul_right q hp2]) larger
  have lo : period ≤ trial i := by
    dsimp [trial]
    nlinarith
  have hi : trial i < 6*period := by
    have idx := i.isLt
    dsimp [trial]
    nlinarith [Nat.mul_le_mul_right period (show i.val+1 ≤ 5 by omega)]
  have cutoff : 7*period ≤ n := by
    rw [hn]
    dsimp [period]
    nlinarith [Nat.mul_le_mul_left m hsize]
  exact orient (by omega) (by omega) (by omega) cop
    (Nat.not_prime_of_dvd_of_ne pm hp.ne_one (by omega))
    (Nat.not_prime_of_dvd_of_ne qm hq.ne_one (by omega))

end ComplementaryTotatives

namespace ComplementaryTotatives

private def PrimeBox (lo hi : ℕ) (A : Finset ℕ) : Prop :=
  A.card = 5 ∧ (∀ r ∈ A, r.Prime ∧ 5 ≤ r ∧ r < lo) ∧
    ∀ S ∈ A.powersetCard 4, 7*hi^2 ≤ S.prod id

private theorem specialize_box {lo hi q : ℕ} (hlo : lo ≤ q) (hhi : q ≤ hi)
    {A : Finset ℕ} (box : PrimeBox lo hi A) :
    ∃ B : Finset ℕ, PrimeBox q q B := by
  obtain ⟨card, primes, size⟩ := box
  refine ⟨A, card, fun r hr => ?_, fun S hS => ?_⟩
  · obtain ⟨hp, h5, hlt⟩ := primes r hr
    exact ⟨hp, h5, lt_of_lt_of_le hlt hlo⟩
  · exact le_trans (by gcongr) (size S hS)

theorem five_smaller_primes {q : ℕ} (h : 19 ≤ q) :
    ∃ A : Finset ℕ, A.card = 5 ∧ (∀ r ∈ A, r.Prime ∧ 5 ≤ r ∧ r < q) ∧
      ∀ S ∈ A.powersetCard 4, 7*q^2 ≤ S.prod id := by
  by_cases h₁ : q ≤ 23
  · apply specialize_box h h₁ (A := {5,7,11,13,17})
    unfold PrimeBox
    decide +kernel
  by_cases h₂ : q ≤ 75
  · apply specialize_box (lo := 24) (by omega) h₂ (A := {11,13,17,19,23})
    unfold PrimeBox
    decide +kernel
  by_cases h₃ : q ≤ 1000
  · apply specialize_box (lo := 76) (by omega) h₃ (A := {53,59,61,67,71})
    unfold PrimeBox
    decide +kernel
  by_cases h₄ : q ≤ 4095
  · apply specialize_box (lo := 1001) (by omega) h₄ (A := {311,313,317,331,337})
    unfold PrimeBox
    decide +kernel
  let k := q/33
  have hk : 100 ≤ k := by dsimp [k]; omega
  have hkq : 32*k < q := by dsimp [k]; omega
  have hqk : q ≤ 34*k := by dsimp [k]; omega
  obtain ⟨a, ap, a₁, a₂⟩ := Nat.bertrand k (by omega)
  obtain ⟨b, bp, b₁, b₂⟩ := Nat.bertrand (2*k) (by omega)
  obtain ⟨c, cp, c₁, c₂⟩ := Nat.bertrand (4*k) (by omega)
  obtain ⟨d, dp, d₁, d₂⟩ := Nat.bertrand (8*k) (by omega)
  obtain ⟨e, ep, e₁, e₂⟩ := Nat.bertrand (16*k) (by omega)
  let A : Finset ℕ := {a,b,c,d,e}
  have members (r : ℕ) (hr : r ∈ A) : r.Prime ∧ k ≤ r ∧ r < q := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨ap, by omega, by omega⟩
      | exact ⟨bp, by omega, by omega⟩
      | exact ⟨cp, by omega, by omega⟩
      | exact ⟨dp, by omega, by omega⟩
      | exact ⟨ep, by omega, by omega⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · simp [A, show a≠b by omega, show a≠c by omega, show a≠d by omega,
      show a≠e by omega, show b≠c by omega, show b≠d by omega, show b≠e by omega,
      show c≠d by omega, show c≠e by omega, show d≠e by omega]
  · intro r hr
    obtain ⟨hp, hlow, hlt⟩ := members r hr
    exact ⟨hp, by omega, hlt⟩
  · intro S hS
    obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hS
    have hprod : k^4 ≤ S.prod id := by
      calc
        k^4 = ∏ _ ∈ S, k := by simp [card]
        _ ≤ _ := Finset.prod_le_prod' fun r hr => (members r (sub hr)).2.1
    calc
      7*q^2 ≤ 7*(34*k)^2 := by gcongr
      _ ≤ k^4 := by
        have hsq : 7*34^2 ≤ k^2 := by nlinarith
        nlinarith [Nat.mul_le_mul_right (k^2) hsq]
      _ ≤ _ := hprod

end ComplementaryTotatives

namespace ComplementaryTotatives

private abbrev HasPair (n : ℕ) :=
  ∃ b < n-b, 1 < b ∧ n.Coprime b ∧ ¬b.Prime ∧ ¬(n-b).Prime

private theorem four_factors {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpn : ¬p ∣ n) (hqn : ¬q ∣ n) (S : Finset ℕ)
    (sub : S ⊆ n.primeFactors) (card : S.card ≤ 4) (large : ∀ r ∈ S, 5 ≤ r)
    (size : 7*(p*q) ≤ S.prod id) : HasPair n := by
  have hd : S.prod id ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨m, hm⟩ := hd
  have hpos : 0 < m := by by_contra! h; simp [show m=0 by omega] at hm; omega
  apply five_trials n m (S.prod id) p q S hpos (by simpa [mul_comm] using hm) hp hq hne hpn hqn size card large
  intro r hr hrn hrm
  have hrp := (hr.dvd_mul.mp (hm ▸ hrn)).resolve_right hrm
  obtain ⟨u, hu, hru⟩ := (hr.prime.dvd_finsetProd_iff id).mp hrp
  exact ((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors (sub hu))).mp hru) ▸ hu

/-- Every integer beyond 36000 has a decomposition into two coprime composites. -/
theorem coprime_composite_pair_large {n : ℕ} (largeN : 36000 < n) : HasPair n := by
  classical
  have outside (b : ℕ) : ∃ q, q.Prime ∧ max n b < q ∧ ¬q ∣ n := by
    obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (max n b+1)
    exact ⟨q, prime, by omega, fun h => by have := Nat.le_of_dvd (by omega : 0<n) h; omega⟩
  have exists₁ : ∃ p, p.Prime ∧ ¬p ∣ n := by
    obtain ⟨p,hp,_,h⟩ := outside 0
    exact ⟨p,hp,h⟩
  let p := Nat.find exists₁
  obtain ⟨hp, hpn⟩ : p.Prime ∧ ¬p ∣ n := Nat.find_spec exists₁
  have exists₂ : ∃ q, q.Prime ∧ ¬q ∣ n ∧ q ≠ p := by
    obtain ⟨q,hq,hl,h⟩ := outside p
    exact ⟨q,hq,h,by omega⟩
  let q := Nat.find exists₂
  obtain ⟨hq, hqn, ne⟩ : q.Prime ∧ ¬q ∣ n ∧ q ≠ p := Nat.find_spec exists₂
  have order : p ≤ q := Nat.find_min' exists₁ ⟨hq, hqn⟩
  have npos : 0 < n := by omega
  by_cases big : 19 ≤ q
  · obtain ⟨A, hA, primes, size⟩ := five_smaller_primes big
    obtain ⟨S, sub, hcard⟩ := Finset.le_card_iff_exists_subset_card.mp
      (show 4 ≤ (A.erase p).card by have := Finset.pred_card_le_card_erase (s := A) (a := p); omega)
    have inA : S ⊆ A := sub.trans (Finset.erase_subset _ _)
    apply four_factors npos hp hq ne.symm hpn hqn S _ hcard.le
      (fun r hr => (primes r (inA hr)).2.1)
    · apply le_trans _ (size S (Finset.mem_powersetCard.mpr ⟨inA, hcard⟩))
      nlinarith [Nat.mul_le_mul_right q order]
    · intro r hr
      obtain ⟨prime, _, small⟩ := primes r (inA hr)
      refine Nat.mem_primeFactors.mpr ⟨prime, ?_, npos.ne'⟩
      by_contra missing
      have : q ≤ r := Nat.find_min' exists₂ ⟨prime,missing,(Finset.mem_erase.mp (sub hr)).1⟩
      omega
  have small : q ≤ 17 := by
    by_contra! h
    have eq : q = 18 := by omega
    rw [eq] at hq
    norm_num at hq
  let m := n.gcd 6
  have hm : 0 < m := Nat.gcd_pos_of_pos_left 6 npos
  have m6 : m ≤ 6 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 6)
  have mn : m ∣ n := Nat.gcd_dvd_left n 6
  let d := n / m
  have decomp : n = m*d := (Nat.mul_div_cancel' mn).symm
  let A := n.primeFactors.filter fun r => ¬r ∣ m
  have prime (r : ℕ) (hr : r∈A) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have lo (r : ℕ) (hr : r∈A) : 5 ≤ r := by
    by_contra! small'
    have pp := prime r hr
    have nd := (Finset.mem_filter.mp hr).2
    have rd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    apply nd
    apply Nat.dvd_gcd rd
    interval_cases r <;> norm_num at *
  have pqb : p*q ≤ 17*17 := Nat.mul_le_mul (order.trans small) small
  by_cases few : A.card ≤ 4
  · apply five_trials n m d p q A hm decomp hp hq ne.symm hpn hqn _ few lo
    · intro r hr hrn hrm
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hrn,npos.ne'⟩,hrm⟩
    · nlinarith [Nat.mul_le_mul_right d m6]
  obtain ⟨S, sub, card⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show 4 ≤ (A.erase 5).card by have := Finset.pred_card_le_card_erase (s := A) (a := 5); omega)
  have subA : S ⊆ A := sub.trans (Finset.erase_subset _ _)
  have seven (r : ℕ) (hr : r ∈ S) : 7 ≤ r := by
    have five := lo r (subA hr)
    have neq := (Finset.mem_erase.mp (sub hr)).1
    have prime' := prime r (subA hr)
    by_contra! bad
    have eq : r = 6 := by omega
    rw [eq] at prime'
    norm_num at prime'
  apply four_factors npos hp hq ne.symm hpn hqn S (subA.trans (Finset.filter_subset _ _)) card.le
    (fun r hr => lo r (subA hr))
  calc
    7*(p*q) ≤ 7^4 := by omega
    _ = ∏ _ ∈ S, 7 := by simp [card]
    _ ≤ _ := Finset.prod_le_prod' seven

end ComplementaryTotatives

namespace ComplementaryTotatives

private def collect {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a::xs => f a ||| collect f xs

private theorem collect_sound {α : Type} (f : α → ℕ) (xs : List α) (n : ℕ)
    (h : (collect f xs).testBit n = true) : ∃ a ∈ xs, (f a).testBit n = true := by
  induction xs with
  | nil => simp [collect] at h
  | cons a xs ih =>
    simp only [collect, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hs
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨b,hb,hit⟩ := ih hs
      exact ⟨b, by simp [hb], hit⟩

/-- Duplicate a finite bit pattern at distances divisible by the period. -/
private def copies (mask m : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 => let old := copies mask m k; old ||| (old <<< (m*2^k))

private theorem copies_sound (mask m k n : ℕ) (h : (copies mask m k).testBit n = true) :
    ∃ r ≤ n, r ≡ n [MOD m] ∧ mask.testBit r = true := by
  induction k generalizing n with
  | zero => exact ⟨n, le_rfl, Nat.ModEq.refl _, h⟩
  | succ k ih =>
    simp only [copies, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with prev | ⟨hle, hit⟩
    · exact ih n prev
    · obtain ⟨r, hr, he, hh⟩ := ih _ hit
      have step : n - m*2^k ≡ n [MOD m] := by
        conv_rhs => rw [← Nat.add_sub_of_le hle]
        exact Nat.ModEq.modulus_mul_add.symm
      exact ⟨r, by omega, he.trans step, hh⟩

private def compositeBits : ℕ :=
  collect (fun q => (copies 1 q (16-q.log2)) <<< (2*q)) (List.range' 2 190)

private theorem compositeBits_sound {v : ℕ} (hit : compositeBits.testBit v = true) :
    ¬v.Prime := by
  obtain ⟨q,hq,hh⟩ := collect_sound _ _ _ hit
  have hlo := (List.mem_range'_1.mp hq).1
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨r,_,he,hr⟩ := copies_sound _ _ _ _ hh.2
  have zero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hr
  subst r
  have hdiv := Nat.modEq_zero_iff_dvd.mp he.symm
  have full : q ∣ v := by
    rw [← Nat.sub_add_cancel hh.1]
    exact dvd_add hdiv (dvd_mul_left _ _)
  exact Nat.not_prime_of_dvd_of_ne full (by omega) (by omega)

private def unitBits (a : ℕ) : ℕ :=
  copies (collect (fun r => if r.Coprime a then 1 <<< r else 0) (List.range a)) a (16-a.log2)

private theorem unitBits_sound {a n : ℕ} (hit : (unitBits a).testBit n = true) :
    n.Coprime a := by
  obtain ⟨r,_,he,hr⟩ := copies_sound _ _ _ _ hit
  obtain ⟨u,_,hu⟩ := collect_sound _ _ _ hr
  by_cases cop : u.Coprime a
  · simp only [if_pos cop, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at hu
    have same : r = u := by omega
    subst r
    exact he.gcd_eq.symm.trans cop
  · simp [cop] at hu

private def candidates : List ℕ :=
  [529,323,121,377,49,143,25,361,169,119,125,289,9,91,217,35,65,161,341]

private def candidateBits (a : ℕ) : ℕ :=
  ((compositeBits <<< a) &&& unitBits a) &&& ((2^36001-1) <<< (2*a+1))

/-- Nineteen composite candidates cover the interval 211 through 36000. -/
private theorem finite_bits :
    ((collect candidateBits candidates >>> 211) &&& (2^35790-1)) = 2^35790-1 := by
  decide +kernel

theorem coprime_composite_pair_finite (n : ℕ) (lo : 210 < n) (hi : n ≤ 36000) :
    ∃ b < n-b, 1 < b ∧ n.Coprime b ∧ ¬b.Prime ∧ ¬(n-b).Prime := by
  have bit := congrArg (fun x : ℕ => x.testBit (n-211)) finite_bits
  have hlen : n-211 < 35790 := by omega
  have atn : 211 + (n-211) = n := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hlen, decide_true, Bool.and_true, atn] at bit
  obtain ⟨a, ha, hit⟩ := collect_sound _ _ _ bit
  have chk : ∀ i ∈ candidates, 1 < i ∧ ¬ i.Prime := by decide +kernel
  simp only [candidateBits, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at hit
  exact ⟨a, by omega, (chk a ha).1, unitBits_sound hit.1.2, (chk a ha).2,
    compositeBits_sound hit.1.1.2⟩

end ComplementaryTotatives

namespace ComplementaryTotatives

theorem coprime_composite_pair {n : ℕ} (h : 210 < n) :
    ∃ b < n-b, 1 < b ∧ n.Coprime b ∧ ¬b.Prime ∧ ¬(n-b).Prime := by
  by_cases small : n ≤ 36000
  · exact coprime_composite_pair_finite n h small
  · exact coprime_composite_pair_large (by omega)

/-- The strict cutoff in the preceding theorem cannot be decreased. -/
theorem no_pair_at_210 :
    ¬ ∃ b : ℕ, b < 210-b ∧ 1 < b ∧ Nat.Coprime 210 b ∧ ¬b.Prime ∧ ¬(210-b).Prime := by
  have finite : ∀ b ∈ List.range 106, 1 < b → Nat.Coprime 210 b →
      b.Prime ∨ (210-b).Prime := by decide +kernel
  rintro ⟨b, hb, h1, hc, hp, hq⟩
  exact (finite b (List.mem_range.mpr (by omega)) h1 hc).elim hp hq

end ComplementaryTotatives

theorem OMA.solution : OMA.R_oeis_a231903_R1_H1_R1.H1 := by
  intro n hn _ _ _
  obtain ⟨a, ha, _, hc, h₁, h₂⟩ := ComplementaryTotatives.coprime_composite_pair
    (show 210 < n by omega)
  exact ⟨a, ha, hc, h₁, h₂⟩
