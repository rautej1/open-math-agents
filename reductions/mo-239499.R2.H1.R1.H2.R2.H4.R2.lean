import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2
import Mathlib

/-!
Credit: @rautej1. Arithmetic sieve for the large-exponent branch of MO 239499.
The Aurifeuillean factorization used here is the identity for powers of two
in https://mathworld.wolfram.com/AurifeuilleanFactorization.html .
Each remaining hypothesis is a finite integer test at a fixed index k.
-/

namespace OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R2


/-- Every odd prime other than three dividing a square plus three contains
an element of multiplicative order three in its residue field. -/
theorem prime_sieve {r n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ n^2 + 3) : r % 3 = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h
    have hdv := (ZMod.natCast_eq_zero_iff 2 r).mp h
    exact hr2 (((Nat.dvd_prime Nat.prime_two).1 hdv).resolve_left hr.ne_one)
  have h3 : (3 : ZMod r) ≠ 0 := by
    intro h
    have hdv := (ZMod.natCast_eq_zero_iff 3 r).mp h
    exact hr3 (((Nat.dvd_prime Nat.prime_three).1 hdv).resolve_left hr.ne_one)
  have hn := (ZMod.natCast_eq_zero_iff _ r).2 hd
  push_cast at hn
  let w : ZMod r := ((n : ZMod r) - 1) / 2
  have hw : w^2 + w + 1 = 0 := by
    dsimp [w]
    field_simp [h2]
    linear_combination hn
  have h0 : w ≠ 0 := by rintro h; simp [h] at hw
  have h1 : w ≠ 1 := by
    intro h
    apply h3
    rw [h] at hw
    linear_combination hw
  have hpow : w^3 = 1 := by linear_combination (w-1)*hw
  have horder : orderOf w = 3 := orderOf_eq_prime hpow h1
  have hdiv := ZMod.orderOf_dvd_card_sub_one h0
  rw [horder] at hdiv
  have := hr.two_le
  omega

theorem nine_sieve (n : ℕ) : ¬ 9 ∣ n^2+3 := by
  intro h
  have : ((n % 9)^2+3)%9 = 0 :=
    Eq.trans (show ((n % 9)^2+3) % 9 = (n^2+3)%9 from ((Nat.mod_modEq n 9).pow 2).add_right 3)
      (Nat.mod_eq_zero_of_dvd h)
  have less := Nat.mod_lt n (by decide : 0 < 9)
  interval_cases n % 9 <;> norm_num at this

/-- Sophie Germain's identity at powers of two, written over the naturals. -/
theorem aurifeuille (k : ℕ) : 2^(4*k+2)+1 =
    (2^(2*k+1)+1-2^(k+1))*(2^(2*k+1)+1+2^(k+1)) := by
  have hle : (2:ℕ)^(k+1) ≤ 2^(2*k+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  zify [show (2:ℕ)^(k+1) ≤ 2^(2*k+1)+1 by omega]
  rw [show 4*k+2=k*4+2 by omega, show 2*k+1=k*2+1 by omega]
  simp only [pow_add, pow_mul]
  ring

/-- The least-order test can be made with integer powers and remainders only. -/
theorem order_power_test {d p q : ℕ} (hd : 0 < d) (hp : 1 < p) (hq : 1 < q)
    (half : d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2) :
    ∀ r ∈ (2*d).primeFactors, 2^((2*d)/r) % p ≠ 1 ∨ 2^((2*d)/r) % q ≠ 1 := by
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrle := Nat.le_of_dvd (by omega : 0 < 2*d) (Nat.dvd_of_mem_primeFactors hr)
  have hepos : 0 < (2*d)/r := Nat.div_pos hrle hrp.pos
  have heless := Nat.div_lt_self (by omega : 0 < 2*d) hrp.one_lt
  have hfail : ((2 : ZMod p), (2 : ZMod q))^((2*d)/r) ≠ 1 :=
    pow_ne_one_of_lt_orderOf hepos.ne' (by omega)
  have castOne {m e : ℕ} (hm : 1 < m) (he : 2^e % m = 1) :
      (2 : ZMod m)^e = 1 := by
    have h : (2^e : ℕ) ≡ 1 [MOD m] := he.trans (Nat.mod_eq_of_lt hm).symm
    simpa using (ZMod.natCast_eq_natCast_iff (2^e) 1 m).2 h
  by_contra! contra
  exact hfail (Prod.ext (castOne hp contra.1) (castOne hq contra.2))

theorem square_mod_eight {n : ℕ} (hn : n % 2 = 1) : (4+n^2)%8 = 5 := by
  have hl := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n%8%2 = 1 := (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)).trans hn
  rw [Nat.add_mod, Nat.pow_mod]
  interval_cases n % 8 <;> norm_num at *

theorem distinct_of_mod_eight {p q : ℕ} (hle : p ≤ q) (h : (p*q)%8=5) : p < q := by
  by_contra! hn
  have he : q=p := by omega
  subst q
  rw [Nat.mul_mod] at h
  have := Nat.mod_lt p (by decide : 0 < 8)
  interval_cases p % 8 <;> norm_num at h



/-- If p and p*q are both one modulo r, then so is q. -/
private theorem transfer_one {r p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h₁ : r ∣ p-1) (h₂ : r ∣ p*q-1) : r ∣ q-1 := by
  have a : 1 ≡ p [MOD r] := (Nat.modEq_iff_dvd' hp).2 h₁
  have b : 1 ≡ p*q [MOD r] := (Nat.modEq_iff_dvd' (Nat.mul_pos hp hq)).2 h₂
  exact (b.trans (by simpa using (a.mul_right q).symm)).dvd'

private theorem component_order {p d : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (hdiv : p ∣ 2^d+1) :
    orderOf (2 : ZMod p) ∣ 2*d ∧ orderOf (2 : ZMod p) ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnonzero : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hp₂) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  have h := (ZMod.natCast_eq_zero_iff _ p).2 hdiv
  push_cast at h
  have hneg : (2 : ZMod p)^d = -1 := by linear_combination h
  refine ⟨orderOf_dvd_iff_pow_eq_one.mpr ?_, ZMod.orderOf_dvd_card_sub_one hnonzero⟩
  rw [two_mul, pow_add, hneg]
  simp

/-- Both primes are one modulo the full order of the pair, which is exactly twice d. -/
theorem order_sieve {d p q : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (hp₂ : 2 < p) (hpq : p ≤ q) (hpd : p ∣ 2^d+1) (hqd : q ∣ 2^d+1)
    (hprod : 2*d ∣ p*q-1) (horder : d = orderOf ((2 : ZMod p), (2 : ZMod q))/2) :
    2*d ∣ p-1 ∧ 2*d ∣ q-1 := by
  obtain ⟨pp, pself⟩ := component_order hp hp₂ hpd
  obtain ⟨qq, qself⟩ := component_order hq (hp₂.trans_le hpq) hqd
  have pair_dvd {n : ℕ} (a : orderOf (2 : ZMod p) ∣ n) (b : orderOf (2 : ZMod q) ∣ n) :
      orderOf ((2 : ZMod p), (2 : ZMod q)) ∣ n :=
    orderOf_dvd_iff_pow_eq_one.mpr (Prod.ext (orderOf_dvd_iff_pow_eq_one.mp a)
      (orderOf_dvd_iff_pow_eq_one.mp b))
  have upper := Nat.le_of_dvd (by omega : 0 < 2*d) (pair_dvd pp qq)
  have eq : orderOf ((2 : ZMod p), (2 : ZMod q)) = 2*d := by omega
  rw [← eq]
  refine ⟨pair_dvd pself (transfer_one hq.pos hp.pos qself ?_),
    pair_dvd (transfer_one hp.pos hq.pos pself (pp.trans hprod)) qself⟩
  simpa [Nat.mul_comm] using qq.trans hprod


/-- Pairs of prime divisors drawn from the same Aurifeuillean factor. -/
def H1 : Prop :=
  ∀ k : ℕ, 255 < k →
    let d := 4*k+2
    let L := 2^(2*k+1)+1-2^(k+1)
    let U := 2^(2*k+1)+1+2^(k+1)
    ¬ 9 ∣ d → (∀ r ∈ d.primeFactors, r = 2 ∨ r = 3 ∨ r % 3 = 1) →
    ∀ a ∈ ({L,U} : Finset ℕ), ∀ p ∈ a.primeFactors, ∀ q ∈ a.primeFactors,
      73 < p → p < q → (p*q)%8 = 5 →
      2*d ∣ p-1 → 2*d ∣ q-1 →
      (∀ r ∈ (2*d).primeFactors, 2^((2*d)/r) % p ≠ 1 ∨ 2^((2*d)/r) % q ≠ 1) →
        (p*q-4).sqrt^2 ≠ p*q-4

/-- Pairs which use one prime from each of the two factors. -/
def H2 : Prop :=
  ∀ k : ℕ, 255 < k →
    let d := 4*k+2
    let L := 2^(2*k+1)+1-2^(k+1)
    let U := 2^(2*k+1)+1+2^(k+1)
    ¬ 9 ∣ d → (∀ r ∈ d.primeFactors, r = 2 ∨ r = 3 ∨ r % 3 = 1) →
    ∀ p q : ℕ, ((p ∈ L.primeFactors ∧ q ∈ U.primeFactors) ∨
      (p ∈ U.primeFactors ∧ q ∈ L.primeFactors)) →
      73 < p → p < q → (p*q)%8 = 5 →
      2*d ∣ p-1 → 2*d ∣ q-1 →
      (∀ r ∈ (2*d).primeFactors, 2^((2*d)/r) % p ≠ 1 ∨ 2^((2*d)/r) % q ≠ 1) →
        (p*q-4).sqrt^2 ≠ p*q-4

theorem main : H1 → H2 → OMA.R_mo_239499_R2_H1_R1_H2_R2.H4 := by
  intro same cross d hd h4 p q hp hq hpdiv hqdiv hpbig hpq hord n hn hdn he
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d=4*k+2 := ⟨d/4, by omega⟩
  let d := 4*k+2
  let L := 2^(2*k+1)+1-2^(k+1)
  let U := 2^(2*k+1)+1+2^(k+1)
  have hk : 255 < k := by omega
  have hdpos : 0 < d := by dsimp [d]; omega
  have fac : 2^d+1=L*U := aurifeuille k
  have hL : L ≠ 0 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1 ≤ 2*k+1)
    dsimp [L]; omega
  have hU : U ≠ 0 := by dsimp [U]; positivity
  have hdsq : d ∣ n^2+3 := (dvd_mul_left d 2).trans hdn
  have h9 : ¬ 9 ∣ d := fun h => nine_sieve n (h.trans hdsq)
  have sieve : ∀ r ∈ d.primeFactors, r = 2 ∨ r = 3 ∨ r % 3 = 1 := by
    intro r hr
    by_cases h2 : r=2
    · exact Or.inl h2
    by_cases h3 : r=3
    · exact Or.inr (Or.inl h3)
    exact Or.inr (Or.inr (prime_sieve (Nat.prime_of_mem_primeFactors hr) h2 h3
      ((Nat.dvd_of_mem_primeFactors hr).trans hdsq)))
  have h8 : (p*q)%8=5 := he ▸ square_mod_eight hn
  have hpqlt := distinct_of_mod_eight hpq h8
  have hprod : 2*d ∣ p*q-1 := by simpa only [he, show 4+n^2-1=n^2+3 by omega] using hdn
  obtain ⟨hpmod, hqmod⟩ := order_sieve hdpos hp hq (by omega) hpq hpdiv hqdiv hprod hord
  have htest := order_power_test hdpos hp.one_lt hq.one_lt hord
  have split {s : ℕ} (hs : s.Prime) (hsd : s ∣ 2^d+1) :
      s ∈ L.primeFactors ∨ s ∈ U.primeFactors := by
    rw [fac] at hsd
    exact (hs.dvd_mul.mp hsd).imp (fun a => Nat.mem_primeFactors.mpr ⟨hs,a,hL⟩)
      (fun a => Nat.mem_primeFactors.mpr ⟨hs,a,hU⟩)
  have nosq : (p*q-4).sqrt^2 ≠ p*q-4 := by
    rcases split hp hpdiv with hpl | hpu <;> rcases split hq hqdiv with hql | hqu
    · exact same k hk h9 sieve L (by simp [L]) p hpl q hql hpbig hpqlt h8 hpmod hqmod htest
    · exact cross k hk h9 sieve p q (Or.inl ⟨hpl,hqu⟩) hpbig hpqlt h8 hpmod hqmod htest
    · exact cross k hk h9 sieve p q (Or.inr ⟨hpu,hql⟩) hpbig hpqlt h8 hpmod hqmod htest
    · exact same k hk h9 sieve U (by simp [U]) p hpu q hqu hpbig hpqlt h8 hpmod hqmod htest
  have hs : p*q-4=n^2 := by omega
  exact nosq (by rw [hs, Nat.sqrt_eq'])

end OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R2
