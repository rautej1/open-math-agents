import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1

-- Credit: @rautej1

namespace UnitarySplit

open Finset

/-- Adjoining a prime power whose prime is absent from the support
multiplies the sum of unitary divisors by one plus that power. -/
theorem insert_pow {r a m : ℕ} (hr : Nat.Prime r) (ha : 0 < a) (hm : m ≠ 0)
    (h : ¬ r ∣ m) :
    (∏ p ∈ (r^a*m).primeFactors, (1+p^(r^a*m).factorization p)) =
      (1+r^a) * ∏ p ∈ m.primeFactors, (1+p^m.factorization p) := by
  have hn : r ∉ m.primeFactors := fun e => h (Nat.dvd_of_mem_primeFactors e)
  have he := Nat.factorization_mul (pow_ne_zero a hr.ne_zero) hm
  rw [Nat.primeFactors_mul (pow_ne_zero _ hr.ne_zero) hm,
    Nat.primeFactors_prime_pow ha.ne' hr, singleton_union, prod_insert hn]
  have at_r : (r^a*m).factorization r = a := by
    rw [he, Finsupp.add_apply, Nat.factorization_pow_self hr,
      Nat.factorization_eq_zero_of_not_dvd h, add_zero]
  rw [at_r]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hpr : p ≠ r := fun e => hn (e ▸ hp)
  rw [he, Finsupp.add_apply, hr.factorization_pow, Finsupp.single_eq_of_ne hpr, zero_add]

end UnitarySplit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1.H1 := by
  intro c b hc hb
  have hd : 65 ∣ 1+2^(6*b) := by
    have h := hb.nat_add_dvd_pow_add_pow (1 : ℕ) (2^6)
    rw [one_pow] at h
    rw [pow_mul]
    exact h
  rw [Nat.mul_div_cancel' hd]
  exact UnitarySplit.insert_pow Nat.prime_two (Nat.mul_pos (by decide) hb.pos)
    hc.pos.ne' hc.not_two_dvd_nat

