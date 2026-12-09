import OMAStatements.S_oeis_a086222

/- The divisor-set calculation follows @yasar11732, PR #172448.
The first verified proof was by @justusklocke-cloud, PR #10348. -/

open OMA.S_oeis_a086222

private theorem product_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    a (p * q) = 13 := by
  have h₁ := hp.one_lt
  have h₂ : q < p * q := by nlinarith
  have hd : (p * q).divisors = {1, p, q, p * q} := by
    ext d
    simp [Nat.divisors_mul, hp.divisors, hq.divisors, Finset.mem_mul]
    aesop
  have hh := ((Nat.coprime_primes hp hq).2 hlt.ne).lcm_eq_mul
  simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega) only
    [a, hd, Finset.sum_insert, Finset.sum_singleton]
  simp (disch := omega) [Nat.lcm_comm q p, hh, Nat.lcm_eq_left, Nat.lcm_eq_right]
  simp (disch := omega) only [if_pos, if_neg]
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a086222.main := by
  constructor
  · intro p q hp hq h
    rcases lt_or_gt_of_ne h with h | h
    · exact product_count hp hq h
    · simpa [mul_comm] using product_count hq hp h
  · intro p hp
    have h₁ := hp.one_lt
    have h₂ : p < p * p := by nlinarith
    simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton, pow_two] <;> omega) only
      [a, hp.divisors_sq, Finset.sum_insert, Finset.sum_singleton]
    simp (disch := omega) [pow_two, Nat.lcm_eq_left, Nat.lcm_eq_right]
    simp (disch := omega) only [if_pos, if_neg]
    rfl
