import OMAReductions.R_oeis_a284189_R1

/-!
# Prime powers in the A284189 greedy array

Bob Selcoe's 2017 comments (b) and (c) on OEIS A284189 observe that powers
of five appear in order and discuss ordering by common prime support.
We prove occurrence for every prime power and give a sufficient condition
for every value with a prescribed prime support to occur.
https://oeis.org/A284189
-/

namespace OMA.R_oeis_a284189_R1_H1_R1

open OMA.S_oeis_a284189

private theorem mem_history (t : ℕ) (e : ℕ × ℕ × ℕ) :
    e ∈ st t ↔ ∃ i < t, e = ((pos i).1, (pos i).2, val i) := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    rw [st, List.mem_cons, ih]
    change (e = ((pos t).1, (pos t).2, val t) ∨ _) ↔ _
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl

private def admissible (t m : ℕ) : Prop :=
  0 < m ∧ (∀ i < t, val i ≠ m) ∧ ∀ i < t, onLine (pos i) (pos t) → m.Coprime (val i)

private theorem value (t : ℕ) : val t = sInf {m | admissible t m} := by
  unfold val next
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, admissible, mem_history]
  constructor
  · intro ⟨hm, hf, hc⟩
    exact ⟨hm, fun i hi => hf _ ⟨i, hi, rfl⟩, fun i hi => hc _ ⟨i, hi, rfl⟩⟩
  · intro ⟨hm, hf, hc⟩
    refine ⟨hm, ?_, ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := he
      exact hf i hi
    · intro e he
      obtain ⟨i, hi, rfl⟩ := he
      exact hc i hi

private theorem chosen (t : ℕ) : admissible t (val t) := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [value]
    apply Nat.sInf_mem (s := {m | admissible t m})
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes ((Finset.range t).sup val + 1)
    have small (i : ℕ) (hi : i < t) : val i < p :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := val) (Finset.mem_range.mpr hi))) hp
    exact ⟨p, hp'.pos, fun i hi => (small i hi).ne,
      fun i hi _ => hp'.coprime_iff_not_dvd.mpr fun h => (small i hi).not_ge (Nat.le_of_dvd (ih i hi).1 h)⟩

theorem injective_val : Function.Injective val := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((chosen j).2.1 i hij h)
  · exact hij
  · exact False.elim ((chosen i).2.1 j hij h.symm)

private theorem walk (k i j t : ℕ) (h : pos t = (i + k + 1, j + 1)) :
    pos (t + k) = (i + 1, j + k + 1) := by
  induction k generalizing i with
  | zero => simpa using h
  | succ k ih =>
    have hm := ih (i + 1) (by convert h using 2; omega)
    rw [show t + (k + 1) = (t + k) + 1 by omega, pos, hm]
    simp [nextPos, Nat.add_assoc]

private theorem first_cell (k : ℕ) : ∃ t, pos t = (k + 1, 1) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have h := walk k 0 0 t (by simpa using ht)
    refine ⟨t + k + 1, ?_⟩
    rw [pos, h]
    simp [nextPos]

private theorem cell (i j : ℕ) : ∃ t, pos t = (i + 1, j + 1) := by
  obtain ⟨t, ht⟩ := first_cell (i + j)
  exact ⟨t+j, by simpa using walk j i 0 t ht⟩

private theorem escape (T : ℕ) : ∃ t ≥ T, ∀ i < T, ¬onLine (pos i) (pos t) := by
  classical
  let B := (Finset.range T).sup (fun i => (pos i).1 + (pos i).2)
  have low {i : ℕ} (h : i < T) : (pos i).1 + (pos i).2 ≤ B :=
    Finset.le_sup (f := fun i => (pos i).1 + (pos i).2) (Finset.mem_range.mpr h)
  obtain ⟨t, ht⟩ := cell B (2 * B + 1)
  refine ⟨t, ?_, ?_⟩
  · by_contra! h
    have := low h
    rw [ht] at this
    dsimp at this
    omega
  · intro i hi
    have := low hi
    rw [ht]
    unfold onLine
    dsimp only
    omega

/-- Every prime power occurs somewhere in the array. -/
theorem appears_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ t, val t = p ^ k := by
  by_contra! missing
  have tend : Filter.Tendsto val Filter.atTop Filter.atTop := by
    simpa only [Nat.cofinite_eq_atTop] using injective_val.tendsto_cofinite
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (tend.eventually (Filter.eventually_gt_atTop (p ^ k)))
  have reject {t : ℕ} (ht : T ≤ t) (h : admissible t (p ^ k)) : False := by
    have small : val t ≤ p ^ k := (value t).trans_le (Nat.sInf_le h)
    exact (hT t ht).not_ge small
  have late {t : ℕ} (ht : T ≤ t) (hd : p ∣ val t) : False := by
    apply reject ht
    refine ⟨pow_pos hp.pos _, fun i _ => missing i, fun i hi hline => ?_⟩
    exact (((chosen t).2.2 i hi hline).coprime_dvd_left hd).pow_left k
  obtain ⟨t, ht, hline⟩ := escape T
  apply reject ht
  refine ⟨pow_pos hp.pos _, fun i _ => missing i, fun i hi hc => ?_⟩
  by_cases he : i < T
  · exact False.elim (hline i he hc)
  · exact (hp.coprime_iff_not_dvd.mpr (late (by omega))).pow_left k

/-- If arbitrarily late entries contain all prime factors of a positive integer,
that integer occurs. No assumption on their exponents is needed. -/
theorem appears_of_cofinal_support {n : ℕ} (hn : 0 < n)
    (h : ∀ T : ℕ, ∃ t ≥ T, n.primeFactors ⊆ (val t).primeFactors) :
    ∃ t, val t = n := by
  by_contra! missing
  have tend : Filter.Tendsto val Filter.atTop Filter.atTop := by
    simpa only [Nat.cofinite_eq_atTop] using injective_val.tendsto_cofinite
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (tend.eventually (Filter.eventually_gt_atTop n))
  obtain ⟨t, ht, hsup⟩ := h T
  have had : admissible t n := by
    refine ⟨hn, fun i _ => missing i, fun i hi line => ?_⟩
    apply (Nat.disjoint_primeFactors hn.ne' (chosen i).1.ne').mp
    exact (((chosen t).2.2 i hi line).disjoint_primeFactors).mono_left hsup
  exact (hT t ht).not_ge ((value t).trans_le (Nat.sInf_le had))

/-- Each pair of primes is the exact prime support of arbitrarily late entries. -/
def H1 : Prop := ∀ S : Finset ℕ, S.card = 2 → (∀ p ∈ S, Nat.Prime p) →
  ∀ T : ℕ, ∃ t ≥ T, (val t).primeFactors = S

/-- Each finite set of at least three primes is the exact prime support of
arbitrarily late entries. -/
def H2 : Prop := ∀ S : Finset ℕ, 3 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
  ∀ T : ℕ, ∃ t ≥ T, (val t).primeFactors = S

theorem main : H1 → H2 → OMA.R_oeis_a284189_R1.H1 := by
  intro h₂ h₃
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    simpa [a, Nat.ne_of_gt hn] using (show 1 ≤ val (n - 1) by have := (chosen (n - 1)).1; omega)
  · intro i hi j hj heq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    simp only [a, Nat.ne_of_gt hi, Nat.ne_of_gt hj, if_false] at heq
    have := injective_val heq
    omega
  · intro n hn
    change 1 ≤ n at hn
    have found : ∃ t, val t = n := by
      by_cases one : n = 1
      · simpa [one] using appears_prime_power Nat.prime_two 0
      have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < n))
      by_cases single : n.primeFactors.card = 1
      · obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr single)
        exact appears_prime_power hp k
      apply appears_of_cofinal_support (by omega)
      intro T
      have hh : ∃ t ≥ T, (val t).primeFactors = n.primeFactors := by
        by_cases double : n.primeFactors.card = 2
        · exact h₂ n.primeFactors double (fun _ hp => Nat.prime_of_mem_primeFactors hp) T
        · exact h₃ n.primeFactors (by omega) (fun _ hp => Nat.prime_of_mem_primeFactors hp) T
      obtain ⟨t, ht, he⟩ := hh
      exact ⟨t, ht, by rw [he]⟩
    obtain ⟨t, ht⟩ := found
    exact ⟨t + 1, by change 1 ≤ t + 1; omega, by simpa [a] using ht⟩

end OMA.R_oeis_a284189_R1_H1_R1
