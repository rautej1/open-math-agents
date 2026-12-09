import OMAReductions.R_oeis_a284145_R1

/-!
# An explicit first-occurrence bound in the triangular greedy array

Bob Selcoe's A284145 (2017) asks whether the triangle enumerates the positive
integers and records ordering observations (a)-(c). We prove that every prime p
appears before any larger entry and in the first p entries. For each prime power m we prove that m appears at a zero-based index
strictly below 2(4m+1)^2. We count the triangular cells (2s,s), s positive:
a fixed smaller entry shares a queen line with at most four marked cells.
The basic greedy-choice and prime-support reasoning is adapted from the
square-array reduction in lefttosolve2/open-math-agents PR 237560.
Source: https://oeis.org/A284145
-/

namespace OMA.R_oeis_a284145_R1_H1_R1

open OMA.S_oeis_a284145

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

/-- A prime p appears before every array entry larger than p. -/
theorem smaller_prime_earlier {p t : ℕ} (hp : p.Prime) (hlt : p < val t) :
    ∃ i < t, val i = p := by
  by_contra! h
  have none {i : ℕ} (hi : i < t) (hd : p ∣ val i) : False := by
    have fit : admissible i p := ⟨hp.pos, fun j hj => h j (by omega), fun j hj line =>
      ((chosen i).2.2 j hj line).coprime_dvd_left hd⟩
    have low := (value i).trans_le (Nat.sInf_le fit)
    exact h i hi (le_antisymm low (Nat.le_of_dvd (chosen i).1 hd))
  have fit : admissible t p := ⟨hp.pos, h, fun i hi _ => hp.coprime_iff_not_dvd.mpr (none hi)⟩
  exact hlt.not_ge ((value t).trans_le (Nat.sInf_le fit))

/-- The first p entries, with zero-based indices 0 through p-1, already include p. -/
theorem first_prime_lt {p : ℕ} (hp : p.Prime) : ∃ t < p, val t = p := by
  classical
  by_contra! absent
  have sub : (Finset.range p).image val ⊆ (Finset.range p).erase 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have less := Finset.mem_range.mp hi
    refine Finset.mem_erase.mpr ⟨(chosen i).1.ne', Finset.mem_range.mpr ?_⟩
    by_contra! large
    have strict := lt_of_le_of_ne large (absent i less).symm
    obtain ⟨j, hj, hj'⟩ := smaller_prime_earlier hp strict
    exact absent j (by omega) hj'
  have hc := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective_val, Finset.card_range,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos), Finset.card_range] at hc
  have := hp.pos
  omega

private def rowStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => rowStart n + (n + 1)

private theorem row_walk {n t : ℕ} (ht : pos t = (n+1, 1)) (j : ℕ) (hj : j ≤ n) :
    pos (t+j) = (n+1, j+1) := by
  induction j with
  | zero => simpa using ht
  | succ j ih =>
    rw [show t+(j+1) = (t+j)+1 by omega, pos, ih (by omega)]
    simp [nextPos, show j+1<n+1 by omega]

private theorem row_start (n : ℕ) : pos (rowStart n) = (n+1,1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowStart, show rowStart n + (n+1) = (rowStart n+n)+1 by omega, pos, row_walk ih n le_rfl]
    simp [nextPos]

private theorem double_row_start (n : ℕ) : 2*rowStart n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rowStart]; nlinarith

private def markedTime (s : ℕ) : ℕ := rowStart (2*s+1)+s

private theorem marked_cell (s : ℕ) : pos (markedTime s) = (2*(s+1),s+1) := by
  have h := row_walk (row_start (2*s+1)) s (by omega)
  simpa only [markedTime, show 2*(s+1)=2*s+1+1 by omega] using h

private theorem marked_time (s : ℕ) : markedTime s + 1 = 2*(s+1)^2 := by
  have h := double_row_start (2*s+1)
  unfold markedTime
  nlinarith

private def marks (x : ℕ × ℕ) : Finset ℕ :=
  {x.1/2-1, x.2-1, x.1-x.2-1, (x.1+x.2)/3-1}

private theorem marks_card (x : ℕ × ℕ) : (marks x).card ≤ 4 := by
  unfold marks
  calc
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ _ := Nat.succ_le_succ (Finset.card_insert_le _ _)
    _ ≤ _ := Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))
    _ = _ := by simp

private theorem marked_on_line {x : ℕ × ℕ} {s : ℕ}
    (h : onLine x (2*(s+1),s+1)) : s ∈ marks x := by
  rcases x with ⟨i,j⟩
  simp only [onLine] at h
  simp only [marks, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Some marked triangular cell is off every line through every entry smaller than m. -/
private theorem free_mark (m : ℕ) : ∃ s ≤ 4*m, ∀ i, val i < m →
    ¬onLine (pos i) (pos (markedTime s)) := by
  classical
  let f (v : ℕ) := marks (pos (Function.invFun val v))
  let blocked := (Finset.range m).biUnion f
  have hcard : blocked.card ≤ 4*m := calc
    _ ≤ ∑ v ∈ Finset.range m, (f v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ Finset.range m, 4 := Finset.sum_le_sum (fun v _ => marks_card _)
    _ = _ := by simp [Nat.mul_comm]
  have clean : ∃ s ∈ Finset.range (4*m+1), s ∉ blocked := by
    by_contra! h
    have hc := Finset.card_le_card (show Finset.range (4*m+1) ⊆ blocked from h)
    rw [Finset.card_range] at hc
    omega
  obtain ⟨s, hs, hclean⟩ := clean
  refine ⟨s, by have := Finset.mem_range.mp hs; omega, ?_⟩
  intro i hi line
  apply hclean
  refine Finset.mem_biUnion.mpr ⟨val i, Finset.mem_range.mpr hi, ?_⟩
  dsimp only [f]
  rw [Function.leftInverse_invFun injective_val i]
  exact marked_on_line (by simpa only [marked_cell] using line)

/-- Every prime power m first appears before the zero-based index 2(4m+1)^2. -/
theorem first_prime_power_lt {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ t < 2*(4*p^k+1)^2, val t = p^k := by
  let m := p^k
  obtain ⟨s, hs, free⟩ := free_mark m
  let t := markedTime s
  have time_lt : t < 2*(4*m+1)^2 := by
    have h := marked_time s
    have hle : (s+1)^2 ≤ (4*m+1)^2 := Nat.pow_le_pow_left (by omega) _
    dsimp only [t]
    omega
  by_contra! missing
  have fresh {i : ℕ} (hi : i ≤ t) : val i ≠ m := missing i (lt_of_le_of_lt hi time_lt)
  have small {i : ℕ} (hi : i ≤ t) (hd : p ∣ val i) : val i < m := by
    have h : admissible i m := ⟨pow_pos hp.pos _, fun j hj => fresh (by omega), fun j hj line =>
      (((chosen i).2.2 j hj line).coprime_dvd_left hd).pow_left k⟩
    exact lt_of_le_of_ne ((value i).trans_le (Nat.sInf_le h)) (fresh hi)
  have h : admissible t m := by
    refine ⟨pow_pos hp.pos _, fun j hj => fresh (by omega), fun j hj line => ?_⟩
    apply Nat.Coprime.pow_left k
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact free j (small (by omega) hd) line
  have hsmall := lt_of_le_of_ne ((value t).trans_le (Nat.sInf_le h)) (fresh le_rfl)
  exact free t hsmall (Or.inl rfl)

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

theorem main : H1 → H2 → OMA.R_oeis_a284145_R1.H1 := by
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
      · obtain ⟨t, _, ht⟩ := first_prime_power_lt Nat.prime_two 0
        exact ⟨t, by simpa [one] using ht⟩
      have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < n))
      by_cases single : n.primeFactors.card = 1
      · obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff n).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr single)
        obtain ⟨t, _, ht⟩ := first_prime_power_lt hp k
        exact ⟨t, ht⟩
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

end OMA.R_oeis_a284145_R1_H1_R1
