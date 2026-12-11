import OMAStatements.S_oeis_a247673
import Mathlib

-- Credit: @rautej1
/-!
# Search regions for Sun's prime-counting and divisor-sum equation

Zhi-Wei Sun posed the equation in Conjecture 4.3 of *A new theorem on the
prime-counting function*. The OEIS A247673 table records least witnesses for
indices 5 through 53, with computations by Sun and Hiroaki Yamanouchi.

Summing one logarithmic charge per dyadic threshold gives an explicit upper
bound for every witness. Chebyshev's lower bound, together with a dyadic
estimate of the sum of divisors, bounds the smaller member of a solution
pair by a quadratic in the binary logarithm of the larger one. These two
bounds leave a short search and a finite interval for a larger witness.
The quantitative separation is inspired by studer's reduction of the
different totient equation in OEIS A247602. The equality here uses the sum
of divisors of each argument separately.
-/

namespace SunSigmaPi
open Finset Nat

private theorem level_bound (k p : ℕ) :
    (k : ℝ) * Real.log 2 ≤ Real.log p +
      ∑ i ∈ range k, (if p ≤ 2^(i+1) then Real.log 2 else 0) := by
  induction k with
  | zero => simpa using Real.log_natCast_nonneg p
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    split_ifs with h
    · linarith
    · have hp : (2 : ℝ)^(k+1) < p := by exact_mod_cast lt_of_not_ge h
      have hlog := Real.log_le_log (by positivity) hp.le
      rw [Real.log_pow, Nat.cast_succ] at hlog
      have ht : 0 ≤ ∑ i ∈ range k, (if p ≤ 2^(i+1) then Real.log 2 else 0) := by positivity
      linarith

theorem multiscale_primeCounting (k x : ℕ) :
    k * x.primeCounting ≤ 2*x + ∑ i ∈ range k, (2^(i+1) : ℕ).primeCounting := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have sub (i : ℕ) :
      ∑ p ∈ primesLE x, (if p ≤ 2^(i+1) then Real.log 2 else 0) ≤
      ((2^(i+1) : ℕ).primeCounting : ℝ) * Real.log 2 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hl.le
    exact_mod_cast (show ((primesLE x).filter (· ≤ 2^(i+1))).card ≤
        (2^(i+1) : ℕ).primeCounting from
      (primesLE_card_eq_primeCounting _).le.trans' (card_le_card fun p hp ↦
        mem_primesLE.mpr ⟨(mem_filter.mp hp).2, (mem_primesLE.mp (mem_filter.mp hp).1).2⟩))
  have h : ((k*x.primeCounting : ℕ) : ℝ) * Real.log 2 ≤
      ((2*x + ∑ i ∈ range k, (2^(i+1) : ℕ).primeCounting : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    calc
      _ = ∑ p ∈ primesLE x, ((k : ℝ)*Real.log 2) := by simp; ring
      _ ≤ ∑ p ∈ primesLE x, (Real.log p +
          ∑ i ∈ range k, (if p ≤ 2^(i+1) then Real.log 2 else 0)) :=
        sum_le_sum fun p _ ↦ level_bound k p
      _ = Chebyshev.theta x + ∑ i ∈ range k, ∑ p ∈ primesLE x,
          (if p ≤ 2^(i+1) then Real.log 2 else 0) := by
        rw [sum_add_distrib, Chebyshev.theta_eq_sum_primesLE_log, Finset.sum_comm]
      _ ≤ Real.log 4 * x + ∑ i ∈ range k, ((2^(i+1) : ℕ).primeCounting : ℝ) * Real.log 2 :=
        add_le_add (Chebyshev.theta_le_log4_mul_x (by positivity)) (sum_le_sum fun i _ ↦ sub i)
      _ = _ := by
        rw [← sum_mul, show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
        push_cast
        ring
  exact_mod_cast (le_of_mul_le_mul_right h hl)

theorem witness_budget {m n : ℕ} (hm : 0 < m)
    (heq : (m*n).primeCounting = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n) :
    m + (2*n+1) * ArithmeticFunction.sigma 1 n ≤
      ∑ i ∈ range (2*n+1), (2^(i+1) : ℕ).primeCounting := by
  have ht : m ≤ ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact single_le_sum (f := id) (fun d _ ↦ Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)
  have hle : m + ArithmeticFunction.sigma 1 n ≤ (m*n).primeCounting := by omega
  have h := (Nat.mul_le_mul_left (2*n+1) hle).trans (multiscale_primeCounting (2*n+1) (m*n))
  nlinarith

end SunSigmaPi

namespace SunSigmaPi
open Finset Nat

private theorem sum_dyadic (a k : ℕ) : ∑ d ∈ Ico 1 (2^k), a/d ≤ a*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 2^k := by positivity
    have hh : 2^k ≤ 2^(k+1) := by rw [pow_succ]; omega
    rw [← sum_Ico_consecutive (fun d : ℕ ↦ a/d) (by omega : 1 ≤ 2^k) hh, Nat.mul_succ]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _d ∈ Ico (2^k) (2^(k+1)), a / 2^k := by
        apply sum_le_sum
        intro i hi
        exact Nat.div_le_div_left (mem_Ico.mp hi).1 hp
      _ = 2^k * (a / 2^k) := by simp [Nat.card_Ico, pow_succ, Nat.mul_two]
      _ ≤ a := by simpa [Nat.mul_comm] using Nat.div_mul_le_self a (2^k)

theorem sigma_dyadic_upper (n : ℕ) :
    ArithmeticFunction.sigma 1 n ≤ n * (Nat.log 2 n + 1) := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  simp only [pow_one]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (s := n.divisors)
    (t := Ico 1 (2^(Nat.log 2 n+1))) ?_ (fun _ _ _ ↦ Nat.zero_le _)) (sum_dyadic n _)
  intro d hd
  exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,
    lt_of_le_of_lt (Nat.divisor_le hd) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)⟩

theorem primeCounting_log_lower (x : ℕ) :
    x ≤ (x.primeCounting+1) * (Nat.log 2 x+1) := by
  by_cases hx : 1 < x
  · have hxR : 1 < (x : ℝ) := by exact_mod_cast hx
    have hp := (div_le_iff₀ (Real.log_pos hxR)).mp (Chebyshev.pi_ge x)
    let L := Nat.log 2 x+1
    have hpow : x < 2^L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    have h1 : Real.log ((x:ℝ)+1) ≤ L*Real.log 2 := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show x+1 ≤ 2^L by omega)
    have h2 : Real.log (x:ℝ) ≤ L*Real.log 2 :=
      (Real.log_le_log (by positivity) (show (x:ℝ) ≤ x+1 by linarith)).trans h1
    have hp' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg x.primeCounting)
    have hr : (x:ℝ)*Real.log 2 ≤ (((x.primeCounting : ℝ)+1)*L)*Real.log 2 := by
      linarith only [hp, h1, hp']
    exact_mod_cast (le_of_mul_le_mul_right hr (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  · interval_cases x <;> decide

theorem small_partner {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (he : (m*n).primeCounting = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n) :
    n ≤ 4*(Nat.log 2 m + 1)^2 + 2 := by
  let L := Nat.log 2 m+1
  have hm : 0 < m := by omega
  have hL : L ≤ m := Nat.log_lt_self 2 hm.ne'
  have hmL : m < 2^L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hmul : m*n < 2^(L+L) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (le_of_lt hmL) (lt_of_le_of_lt hnm hmL) (by positivity)
  have hlog : Nat.log 2 (m*n) + 1 ≤ L+L :=
    Nat.log_lt_of_lt_pow (Nat.mul_pos hm hn).ne' hmul
  have hs : (m*n).primeCounting ≤ 2*m*L := by
    rw [he]
    have hn' := (sigma_dyadic_upper n).trans (Nat.mul_le_mul hnm
      (Nat.succ_le_succ (Nat.log_mono_right hnm)))
    have hm' := sigma_dyadic_upper m
    change _ ≤ m*L at hn' hm'
    nlinarith only [hm', hn']
  have h := (primeCounting_log_lower (m*n)).trans
    (Nat.mul_le_mul (Nat.succ_le_succ hs) hlog)
  apply Nat.le_of_mul_le_mul_left _ hm
  change m*n ≤ m*(4*L^2+2)
  nlinarith only [h, hL]

end SunSigmaPi

namespace SunSigmaPi
open Finset Nat

theorem admissible_intervals (n : ℕ) (hn : 0 < n) :
    (∃ m : ℕ, 0 < m ∧
      (m*n).primeCounting = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n) ↔
    (∃ m ∈ Icc 1 (min (n-1) (4*(Nat.log 2 n+1)^2+2)),
      (m*n).primeCounting = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n) ∨
    (∃ m ∈ Icc (max n (2^(Nat.sqrt (n-2)/2 - 1)))
        ((∑ i ∈ range (2*n+1), (2^(i+1) : ℕ).primeCounting) -
        (2*n+1)*ArithmeticFunction.sigma 1 n),
      (m*n).primeCounting = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n) := by
  constructor
  · rintro ⟨m, hm, he⟩
    by_cases h : m < n
    · have hsmall := small_partner hm h.le (by simpa [Nat.mul_comm, Nat.add_comm] using he)
      exact Or.inl ⟨m, mem_Icc.mpr ⟨hm, le_min (by omega) hsmall⟩, he⟩
    · have hsmall := small_partner hn (by omega) he
      have hs : n-2 ≤ (2*(Nat.log 2 m+1))^2 := by
        rw [mul_pow]
        norm_num
        omega
      have hr := Nat.sqrt_le_sqrt hs
      rw [Nat.sqrt_eq'] at hr
      have hex : 2^(Nat.sqrt (n-2)/2 - 1) ≤ m :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Nat.sqrt (n-2)/2 - 1 ≤ Nat.log 2 m)).trans
          (Nat.pow_log_le_self _ hm.ne')
      have hbudget := witness_budget hm he
      exact Or.inr ⟨m, mem_Icc.mpr ⟨max_le (by omega) hex, by omega⟩, he⟩
  · rintro (⟨m,hm,he⟩ | ⟨m,hm,he⟩)
    · exact ⟨m,(mem_Icc.mp hm).1,he⟩
    · exact ⟨m,lt_of_lt_of_le hn ((le_max_left ..).trans (mem_Icc.mp hm).1),he⟩

end SunSigmaPi

namespace SunSigmaPi
open ArithmeticFunction

private theorem seed_count (x : ℕ) (hx : x < 51^2) :
    x.primeCounting = (List.range (x+1)).countP
      (fun p ↦ if p ≤ 50 then decide p.Prime else p.gcd (50 : ℕ).factorial == 1) := by
  apply List.countP_congr
  intro p hp
  have hp' : p < 51^2 := lt_of_le_of_lt (by have := List.mem_range.mp hp; omega : p ≤ x) hx
  split_ifs with h
  · rfl
  by_cases pr : p.Prime
  · simpa [pr] using (pr.coprime_factorial_of_lt (by omega : 50 < p)).gcd_eq_one
  have hq := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) pr
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p)
    (Nat.dvd_factorial hq.pos (by nlinarith : p.minFac ≤ 50))
  have hne : p.gcd (50 : ℕ).factorial ≠ 1 := fun e ↦ hq.not_dvd_one (e ▸ hd)
  simp [pr, hne]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem finite_seeds {n : ℕ} (hn : n ∈ ([5,6,7,8,23,25,47,53,85,359] : List ℕ)) :
    ∃ m : ℕ, 0 < m ∧ (m*n).primeCounting = sigma 1 m + sigma 1 n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨23, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨47, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨359, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨25, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨5, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨8, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨6, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨6, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨8, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩
  · exact ⟨7, by decide, by rw [seed_count _ (by decide)]; decide +kernel⟩

end SunSigmaPi

namespace OMA.R_oeis_a247673_R1

open Finset Nat

/-- The remaining inputs of the Sun–Yamanouchi finite table. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n ≤ 53 → n ∉ ([23,25,47,53] : List ℕ) →
    ∃ m ∈ Icc 1 ((∑ i ∈ range (2*n+1), (2^(i+1) : ℕ).primeCounting) -
        (2*n+1)*ArithmeticFunction.sigma 1 n),
      (m*n).primeCounting = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n

/-- Beyond the table, a failed short search must be rescued by a larger partner
in the explicitly bounded interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 54 ≤ n → n ≠ 85 → n ≠ 359 →
    (∀ m ∈ Icc 1 (min (n-1) (4*(Nat.log 2 n+1)^2+2)),
      (m*n).primeCounting ≠ ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n) →
    ∃ m ∈ Icc (max n (2^(Nat.sqrt (n-2)/2 - 1)))
        ((∑ i ∈ range (2*n+1), (2^(i+1) : ℕ).primeCounting) -
        (2*n+1)*ArithmeticFunction.sigma 1 n),
      (m*n).primeCounting = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247673.main := by
  intro finite tail n hn
  by_cases hseed : n ∈ ([5,6,7,8,23,25,47,53,85,359] : List ℕ)
  · exact SunSigmaPi.finite_seeds hseed
  simp at hseed
  by_cases htable : n ≤ 53
  · obtain ⟨m,hm,he⟩ := finite n (by omega) htable (by simp; tauto)
    exact ⟨m,(mem_Icc.mp hm).1,he⟩
  · apply (SunSigmaPi.admissible_intervals n (by omega)).mpr
    by_cases h : ∃ m ∈ Icc 1 (min (n-1) (4*(Nat.log 2 n+1)^2+2)),
        (m*n).primeCounting = ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 n
    · exact Or.inl h
    · exact Or.inr (tail n (by omega) (by tauto) (by tauto) (fun m hm he ↦ h ⟨m,hm,he⟩))

end OMA.R_oeis_a247673_R1
