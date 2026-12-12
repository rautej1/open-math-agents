import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R2_H2_R1
import Mathlib

open Finset

namespace ValuationBudget

/-- Only indices whose terms are divisible by p contribute to its exponent.
The multiplier a may be composite. No primality assumption on p is needed. -/
theorem filtered_balance {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (a n p : ℕ) (ha : a ≠ 0) (hn : n ≠ 0) (hf : ∀ i ∈ s, f i ≠ 0)
    (h : ∏ i ∈ s, f i = a * n) :
    a.factorization p + n.factorization p =
      ∑ i ∈ s.filter (fun i => p ∣ f i), (f i).factorization p := by
  calc
    _ = (a * n).factorization p := by rw [Nat.factorization_mul ha hn, Finsupp.add_apply]
    _ = ∑ i ∈ s, (f i).factorization p := by rw [← h, Nat.factorization_prod_apply hf]
    _ = _ := by
      symm
      exact sum_subset (filter_subset _ _) fun i hi hi' =>
        Nat.factorization_eq_zero_of_not_dvd fun hdiv => hi' (mem_filter.mpr ⟨hi, hdiv⟩)

/-- The odd part of any product equal to twice a natural number has no
contribution from the multiplier. -/
theorem odd_balance {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (n p : ℕ) (hp : 2 < p) (hn : n ≠ 0) (hf : ∀ i ∈ s, f i ≠ 0)
    (h : ∏ i ∈ s, f i = 2 * n) :
    n.factorization p =
      ∑ i ∈ s.filter (fun i => p ∣ f i), (f i).factorization p := by
  have hd : ¬ p ∣ 2 := fun hd => hp.not_ge (Nat.le_of_dvd (by decide) hd)
  simpa only [Nat.factorization_eq_zero_of_not_dvd hd, zero_add] using
    filtered_balance s f 2 n p (by decide) hn hf h

end ValuationBudget

open OMA.R_Erdos1052_erdos_1052_R4

-- The two unitary divisor sum identities are provided by the merged R4 ancestor.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1_H3_R2_H2_R1.H1 := by
  intro n p hn _ hp
  refine ValuationBudget.odd_balance n.primeFactors
    (fun q => q ^ n.factorization q + 1) n p hp hn.2.ne' (fun _ _ => Nat.succ_ne_zero _) ?_
  calc
    _ = ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      prod_congr rfl fun _ _ => add_comm _ _
    _ = 2 * n := (usig_eq_prod hn.2.ne').symm.trans (usig_of_perfect hn)

