import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Credit: @rautej1

-- The unitary divisor sum identities used below are due to @adammcarter,
-- as credited in @ubuwaits's merged R2 reduction.

namespace UnitaryBalances

open Finset

/-- At any prime r, split the valuation of a shifted product according
to the exponents 1 and ≥ 2. A factor indexed by r is 1 modulo r. -/
theorem split {m n r : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hr : r.Prime)
    (prod_eq : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = m * n) :
    n.factorization r + m.factorization r =
      (∑ p ∈ n.primeFactors.filter (fun p => p ≠ r ∧ n.factorization p = 1),
          (1 + p).factorization r) +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ r ∧ 2 ≤ n.factorization p),
          (1 + p ^ n.factorization p).factorization r := by
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 :=
    fun p _ => Nat.ne_of_gt (by omega)
  calc
    _ = (m * n).factorization r := by
      rw [Nat.factorization_mul hm hn, Finsupp.add_apply, add_comm]
    _ = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
      rw [← prod_eq, Nat.factorization_prod_apply hnz]
    _ = _ := by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)
      by_cases he : p = r
      · subst p
        have hpow : r ∣ r ^ n.factorization r := dvd_pow_self _ hpos.ne'
        have hdiv : ¬ r ∣ 1 + r ^ n.factorization r := by
          intro h
          have hd : r ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr h
          exact hr.not_dvd_one hd
        simp [Nat.factorization_eq_zero_of_not_dvd hdiv]
      by_cases h1 : n.factorization p = 1
      · simp [he, h1]
      have h2 : 2 ≤ n.factorization p := by omega
      simp [he, h1, h2]

end UnitaryBalances

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H3 := by
  intro n hn
  obtain ⟨hpos, hu⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hu
  simpa only [Nat.prime_two.factorization_self] using
    UnitaryBalances.split (by decide : (2 : ℕ) ≠ 0) hpos.ne' Nat.prime_two hu

