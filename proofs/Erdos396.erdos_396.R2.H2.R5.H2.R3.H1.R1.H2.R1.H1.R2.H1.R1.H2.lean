import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1

-- Credit: @rautej1

namespace MangoldtWindow

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

noncomputable def exactSum (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℝ) * Λ d

noncomputable def harmonic (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, Λ d / d

/-- Adding the next integer adds precisely the contributions of its divisors.
This is the floor-sum identity for log(n!) in incremental form. -/
theorem exact_succ (n : ℕ) : exactSum (n+1) = exactSum n + log (n+1 : ℕ) := by
  have hd : (Icc 1 (n+1)).filter (fun d => d ∣ n+1) = (n+1).divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, by omega⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), Nat.le_of_dvd (by omega) h.1⟩,h.1⟩⟩
  have hprev : (∑ d ∈ Icc 1 (n+1), ((n / d : ℕ) : ℝ) * Λ d) = exactSum n := by
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.div_eq_of_lt (Nat.lt_succ_self n),
      Nat.cast_zero, zero_mul, add_zero]
    rfl
  calc
    _ = ∑ d ∈ Icc 1 (n+1), (((n / d : ℕ) : ℝ) * Λ d + if d ∣ n+1 then Λ d else 0) := by
      unfold exactSum
      apply sum_congr rfl
      intro d _
      by_cases h : d ∣ n+1
      · simp [Nat.succ_div_of_dvd h, h, add_mul]
      · simp [Nat.succ_div_of_not_dvd h, h]
    _ = _ := by
      rw [sum_add_distrib, hprev, ← sum_filter, hd, ArithmeticFunction.vonMangoldt_sum]

private theorem log_step {x : ℝ} (hx : 0 < x) :
    x * log (x+1) ≤ x * log x + 1 := by
  have h := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at h'
  linarith

theorem exact_bounds (n : ℕ) :
    (n:ℝ) * (log n - 1) ≤ exactSum n ∧ exactSum n ≤ n * log n := by
  induction n with
  | zero => simp [exactSum]
  | succ n ih =>
    rw [exact_succ, Nat.cast_add_one]
    have hstep : (n:ℝ) * log (n+1) ≤ (n:ℝ) * log n + 1 := by
      by_cases h : n = 0
      · simp [h]
      exact log_step (by positivity)
    have hmono : (n:ℝ) * log n ≤ (n:ℝ) * log (n+1) := by
      by_cases h : n = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) (by positivity)
    constructor <;> linarith

theorem harmonic_bounds {n : ℕ} (hn : 0 < n) :
    log n - 1 ≤ harmonic n ∧ harmonic n ≤ log n + 7 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hs : (∑ d ∈ Icc 1 n, Λ d) ≤ 7 * n := by
    have hc := Chebyshev.psi_le_const_mul_self hn'.le
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hc
    have hl := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    calc
      _ ≤ ∑ d ∈ Icc 0 n, Λ d :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := hc.trans (mul_le_mul_of_nonneg_right (by linarith) hn'.le)
  have he : exactSum n ≤ n * harmonic n := by
    unfold harmonic exactSum
    rw [mul_sum]
    apply sum_le_sum
    intro d _
    calc
      _ ≤ ((n : ℝ) / d) * Λ d :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by ring
  have hu : (n : ℝ) * harmonic n ≤ exactSum n + ∑ d ∈ Icc 1 n, Λ d := by
    unfold harmonic exactSum
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd' : 0 < d := (mem_Icc.mp hd).1
    have h : (n : ℝ)/d ≤ ((n/d : ℕ) : ℝ) + 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ n hd').le
    calc
      _ = ((n:ℝ)/d) * Λ d := by ring
      _ ≤ _ := by simpa only [add_mul,one_mul] using
        mul_le_mul_of_nonneg_right h (ArithmeticFunction.vonMangoldt_nonneg (n := d))
  obtain ⟨lo,hi⟩ := exact_bounds n
  exact ⟨(mul_le_mul_iff_right₀ hn').mp (lo.trans he),
    (mul_le_mul_iff_right₀ hn').mp (by linarith)⟩

end MangoldtWindow

namespace MangoldtWindow

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

/-- A bound for the reciprocal sum of any subset of the primes on a log interval. -/
theorem slice (s : Finset ℕ) {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hgap : b - a + 10 ≤ a * c)
    (h : ∀ p ∈ s, Nat.Prime p ∧ a ≤ log p ∧ log p ≤ b) :
    (∑ p ∈ s, (1:ℝ) / p) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  let m := s.min' hs
  let M := s.max' hs
  have hm : m ∈ s := s.min'_mem hs
  have hM : M ∈ s := s.max'_mem hs
  have hpm := (h m hm).1.pos
  have hpM := (h M hM).1.pos
  have sub : s.erase m ⊆ Icc 1 M \ Icc 1 m := by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨(h p hp).1.pos,s.le_max' p hp⟩,
      fun hh => hne (le_antisymm (mem_Icc.mp hh).2 (s.min'_le p hp))⟩
  have inc : Icc 1 m ⊆ Icc 1 M := Icc_subset_Icc le_rfl (s.le_max' m hm)
  have hsmall : (∑ p ∈ s.erase m, log p / p) ≤ harmonic M - harmonic m := by
    calc
      _ = ∑ p ∈ s.erase m, Λ p / p := by
        apply sum_congr rfl
        intro p hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime (h p (mem_of_mem_erase hp)).1]
      _ ≤ ∑ p ∈ Icc 1 M \ Icc 1 m, Λ p / p :=
        sum_le_sum_of_subset_of_nonneg sub fun p _ _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      _ = _ := sum_sdiff_eq_sub inc
  have hmin : log m / m ≤ 1 :=
    (div_le_one (by positivity : 0 < (m:ℝ))).mpr (log_le_self (by positivity))
  have he : (∑ p ∈ s, log p / p) ≤ b - a + 10 := by
    rw [← sum_erase_add _ _ hm]
    linarith [(harmonic_bounds hpM).2,(harmonic_bounds hpm).1,(h m hm).2.1,(h M hM).2.2]
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [mul_sum]
  refine le_trans ?_ (he.trans hgap)
  apply sum_le_sum
  intro p hp
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (h p hp).2.1 (by positivity)

private theorem splitAtLog (s : Finset ℕ) (u : ℝ) {x y : ℝ}
    (h₁ : (∑ p ∈ s.filter (fun t : ℕ => log t ≤ u), (1:ℝ)/p) ≤ x)
    (h₂ : (∑ p ∈ s.filter (fun t : ℕ => ¬log t ≤ u), (1:ℝ)/p) ≤ y) :
    (∑ p ∈ s, (1:ℝ)/p) ≤ x+y := by
  rw [← sum_filter_add_sum_filter_not s (fun t : ℕ => log t ≤ u)]
  exact add_le_add h₁ h₂

/-- Four short intervals suffice, with room for an additive term per prime. -/
theorem reciprocal_bound {L : ℝ} (hL : 1000000 ≤ L) (P : Finset ℕ)
    (h : ∀ p ∈ P, Nat.Prime p ∧ 0.4999 * L ≤ log p ∧ log p ≤ 0.75 * L) :
    (∑ p ∈ P, (1:ℝ) / p) ≤ 0.429 := by
  refine le_trans (b := 0.1003 + (0.1092 + (0.1149 + 0.1031))) ?_ (by norm_num)
  apply splitAtLog _ (0.55 * L)
  · refine slice _ (c := 0.1003) (a := 0.4999 * L) (b := 0.55 * L) (by linarith) (by norm_num)
      (by linarith) ?_
    intro p hp
    obtain ⟨hp,h₁⟩ := mem_filter.mp hp
    exact ⟨(h p hp).1,(h p hp).2.1,h₁⟩
  apply splitAtLog _ (0.61 * L)
  · refine slice _ (c := 0.1092) (a := 0.55 * L) (b := 0.61 * L) (by linarith) (by norm_num)
      (by linarith) ?_
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨⟨hp,h₁⟩,h₂⟩ := hp
    exact ⟨(h p hp).1,le_of_not_ge h₁,h₂⟩
  apply splitAtLog _ (0.68 * L)
  · refine slice _ (c := 0.1149) (a := 0.61 * L) (b := 0.68 * L) (by linarith) (by norm_num)
      (by linarith) ?_
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨⟨⟨hp,_⟩,h₂⟩,h₃⟩ := hp
    exact ⟨(h p hp).1,le_of_not_ge h₂,h₃⟩
  refine slice _ (c := 0.1031) (a := 0.68 * L) (b := 0.75 * L) (by linarith) (by norm_num)
    (by linarith) ?_
  intro p hp
  simp only [mem_filter] at hp
  obtain ⟨⟨⟨hp,_⟩,_⟩,h₃⟩ := hp
  exact ⟨(h p hp).1,le_of_not_ge h₃,(h p hp).2.2⟩

end MangoldtWindow

namespace MangoldtWindow

open Finset Real Filter

theorem logRange {x p : ℕ} (hx : 0 < x) (hL : 1000000 ≤ log x)
    (hp : Nat.Prime p) (h₁ : x < 100 * p ^ 2) (h₂ : p ^ 4 ≤ x ^ 3) :
    0.4999 * log x ≤ log p ∧ log p ≤ 0.75 * log x := by
  have hp' := hp.pos
  have ha := log_le_log (by positivity : 0 < (x:ℝ))
    (show (x:ℝ) ≤ 100 * p ^ 2 by exact_mod_cast h₁.le)
  have hb := log_le_log (by positivity : 0 < (p:ℝ) ^ 4)
    (show (p:ℝ) ^ 4 ≤ (x:ℝ) ^ 3 by exact_mod_cast h₂)
  rw [log_mul (by norm_num) (by positivity), log_pow] at ha
  rw [log_pow, log_pow] at hb
  norm_num at ha hb
  constructor <;> linarith [log_le_self (by norm_num : (0:ℝ) ≤ 100)]

theorem countPrimes {M T : ℕ} (hT : 1000 ^ 4 * M ^ 3 ≤ T) (P : Finset ℕ)
    (h : ∀ p ∈ P, 0 < p ∧ p ^ 4 ≤ (M * T) ^ 3) :
    P.card * 1000 ≤ T := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mp
  have sub : P ⊆ Icc 1 (T / 1000) := by
    intro p hp
    refine mem_Icc.mpr ⟨(h p hp).1,(Nat.le_div_iff_mul_le (by decide)).mpr ?_⟩
    by_contra! hlt
    apply (Nat.pow_lt_pow_left hlt (by decide : (4:ℕ) ≠ 0)).not_ge
    calc
      (p * 1000) ^ 4 = p ^ 4 * 1000 ^ 4 := mul_pow _ _ _
      _ ≤ (M * T) ^ 3 * 1000 ^ 4 := Nat.mul_le_mul_right _ (h p hp).2
      _ = (1000 ^ 4 * M ^ 3) * T ^ 3 := by ring
      _ ≤ T * T ^ 3 := Nat.mul_le_mul_right _ hT
      _ = T ^ 4 := by ring
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card sub

theorem eventual : ∀ M : ℕ, 0 < M → ∃ N : ℕ, ∀ T ≥ N,
    let x := M * T
    let P := (range (x+1)).filter (fun p => Nat.Prime p ∧ x < 100 * p^2 ∧ p^4 ≤ x^3)
    100 * (∑ p ∈ P, (T / p + 1)) ≤ 43 * T := by
  intro M hM
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1000000:ℝ)))
  refine ⟨max N (1000 ^ 4 * M ^ 3 + 1), ?_⟩
  intro T hT x P
  have ht : 0 < T := by omega
  have hx : 0 < x := Nat.mul_pos hM ht
  have hL : 1000000 ≤ log x := hN x (le_trans (by omega : N ≤ T)
    (Nat.le_mul_of_pos_left T hM))
  have hr : (∑ p ∈ P, (1:ℝ) / p) ≤ 0.429 := by
    apply reciprocal_bound hL
    intro p hp
    obtain ⟨_,hprime,h₁,h₂⟩ := mem_filter.mp hp
    exact ⟨hprime,logRange hx hL hprime h₁ h₂⟩
  have hc : (P.card : ℝ) * 1000 ≤ T := by
    have hc' : P.card * 1000 ≤ T := by
      apply countPrimes (M := M) (by omega)
      intro p hp
      obtain ⟨_,hprime,_,h₂⟩ := mem_filter.mp hp
      exact ⟨hprime.pos,h₂⟩
    exact_mod_cast hc'
  have hu : ((∑ p ∈ P, (T / p + 1) : ℕ) : ℝ) ≤
      T * (∑ p ∈ P, (1:ℝ)/p) + P.card := by
    rw [Nat.cast_sum, mul_sum]
    calc
      _ ≤ ∑ p ∈ P, ((T:ℝ)/p + 1) := by
        apply sum_le_sum
        intro p _
        rw [Nat.cast_add_one]
        exact add_le_add Nat.cast_div_le le_rfl
      _ = _ := by simp [sum_add_distrib, div_eq_mul_inv]
  have hv : (100:ℝ) * ((∑ p ∈ P, (T / p + 1) : ℕ) : ℝ) ≤ 43 * T := by
    linarith [mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ T by positivity)]
  exact_mod_cast hv

end MangoldtWindow

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1_H2_R1_H1_R2_H1_R1.H2 := by
  exact MangoldtWindow.eventual

