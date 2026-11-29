import Mathlib

/-!
# An a priori bound for every integer cycle of the ordinary 5x+1 map

Every point returning after a positive number T of steps satisfies
4|z| + 1 ≤ 5^T. In particular, bounding the least periods of the integer
cycles is equivalent to the finiteness conjecture of Kontorovich–Lagarias
(§11.1(2), https://arxiv.org/abs/0910.1944; https://oeis.org/A328010).

Credit: @rautej1
-/

namespace OMA.FiveCycleHeight

def step (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else 5 * z + 1

private theorem coefficients (z : ℤ) (T : ℕ) : ∃ a b d : ℤ,
    d * step^[T] z = a*z+b ∧ 0<d ∧ 0≤b ∧ 4*b+d ≤ 5^T ∧
      (b=0 → a=1 ∧ d=2^T) := by
  induction T with
  | zero => exact ⟨1,0,1,by simp⟩
  | succ T ih =>
    obtain ⟨a,b,d,eq,hd,hb,bound,zero⟩ := ih
    let y := step^[T] z
    change d*y = a*z+b at eq
    rw [Function.iterate_succ_apply']
    change ∃ a' b' d' : ℤ, d'*step y = a'*z+b' ∧ _
    by_cases he : y%2=0
    · refine ⟨a,b,2*d,?_,by omega,hb,?_,?_⟩
      · have e : 2*(y/2)=y := by omega
        simp only [step, if_pos he]
        linear_combination eq + d*e
      · rw [pow_succ]
        omega
      · intro h
        obtain ⟨ha,hh⟩ := zero h
        exact ⟨ha,by rw [hh,pow_succ,mul_comm]⟩
    · refine ⟨5*a,5*b+d,d,?_,hd,by omega,?_,by omega⟩
      · simp only [step, if_neg he]
        linear_combination 5*eq
      · rw [pow_succ]
        omega

/-- A bound on the magnitude of every point of a cycle, uniform at a fixed return time. -/
theorem return_height {z : ℤ} {T : ℕ} (hT : 0 < T) (hit : step^[T] z = z) :
    4*|z|+1 ≤ 5^T := by
  obtain ⟨a,b,d,eq,hd,hb,bound,zero⟩ := coefficients z T
  rw [hit] at eq
  have rel : (d-a)*z=b := by rw [sub_mul]; omega
  have nonzero : d-a ≠ 0 := by
    intro h
    rw [h,zero_mul] at rel
    obtain ⟨ha,hpow⟩ := zero rel.symm
    have two : (1 : ℤ)<2^T := one_lt_pow₀ (by norm_num) hT.ne'
    omega
  have hprod : |(d-a)*z| = b := by rw [rel,abs_of_nonneg hb]
  rw [abs_mul] at hprod
  have h := le_mul_of_one_le_left (abs_nonneg z) (Int.one_le_abs nonzero)
  omega

/-- The cited integer conjecture is equivalent to the existence of a common upper bound
on the least period of every periodic point. -/
theorem finite_iff_bounded_period : (Function.periodicPts step).Finite ↔
    ∃ M : ℕ, ∀ z ∈ Function.periodicPts step, Function.minimalPeriod step z ≤ M := by
  constructor
  · intro h
    obtain ⟨M,bound⟩ := (h.image (Function.minimalPeriod step)).bddAbove
    exact ⟨M,fun z hz => bound (Set.mem_image_of_mem _ hz)⟩
  · rintro ⟨M,bound⟩
    apply (Set.finite_Icc (-(5:ℤ)^M) (5^M)).subset
    intro z hz
    have h := return_height (Function.minimalPeriod_pos_of_mem_periodicPts hz)
      (Function.isPeriodicPt_minimalPeriod step z)
    have hpow : (5:ℤ)^(Function.minimalPeriod step z) ≤ 5^M :=
      pow_le_pow_right₀ (by norm_num) (bound z hz)
    have h' : |z| ≤ (5:ℤ)^M := by have := abs_nonneg z; omega
    exact abs_le.mp h'

/-- Number of odd inputs among the first T ordinary steps, including the initial input. -/
def oddVisits (z : ℤ) : ℕ → ℕ
  | 0 => 0
  | T+1 => oddVisits z T + if (step^[T] z)%2=0 then 0 else 1

/-- Comparison of the input and output magnitudes through any number of steps. -/
theorem visit_comparison (z : ℤ) (T : ℕ) :
    8^(oddVisits z T)*|z| ≤ (2:ℤ)^T*|step^[T] z| ∧
      (2:ℤ)^T*|step^[T] z| ≤ 12^(oddVisits z T)*|z| := by
  induction T with
  | zero => simp [oddVisits]
  | succ T ih =>
    let y := step^[T] z
    change _ ≤ (2:ℤ)^T*|y| ∧ (2:ℤ)^T*|y| ≤ _ at ih
    rw [Function.iterate_succ_apply']
    change (8:ℤ)^(oddVisits z T + if y%2=0 then 0 else 1)*|z| ≤ 2^(T+1)*|step y| ∧
      2^(T+1)*|step y| ≤ 12^(oddVisits z T + if y%2=0 then 0 else 1)*|z|
    by_cases he : y%2=0
    · have e : 2*(y/2)=y := by omega
      have h : 2*|step y|=|y| := by
        have e' := congrArg abs e
        simpa only [step,if_pos he,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)] using e'
      simpa only [if_pos he,Nat.add_zero,pow_succ,mul_assoc,h] using! ih
    · have h : 8*|y| ≤ 2*|step y| ∧ 2*|step y| ≤ 12*|y| := by
        rw [step, if_neg he]
        by_cases hy : 0≤y
        · rw [abs_of_nonneg hy,abs_of_nonneg (by omega : 0 ≤ 5*y+1)]
          omega
        · rw [abs_of_nonpos (by omega : y≤0),abs_of_nonpos (by omega : 5*y+1 ≤ 0)]
          omega
      simp only [if_neg he,pow_succ]
      have den : (0:ℤ) ≤ 2^T := by positivity
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_right ih.1 (by norm_num : (0:ℤ)≤8),
          mul_le_mul_of_nonneg_left h.1 den]
      · nlinarith only [mul_le_mul_of_nonneg_right ih.2 (by norm_num : (0:ℤ)≤12),
          mul_le_mul_of_nonneg_left h.2 den]

/-- For a nonzero returning point, the number k of odd visits controls the
ordinary return time T on both sides. -/
theorem return_odd_visits {z : ℤ} {T : ℕ} (hz : z ≠ 0) (hit : step^[T] z = z) :
    3 * oddVisits z T ≤ T ∧ T ≤ 4 * oddVisits z T := by
  obtain ⟨lo,hi⟩ := visit_comparison z T
  rw [hit] at lo hi
  have habs := abs_pos.mpr hz
  have l := le_of_mul_le_mul_right lo habs
  have u := le_of_mul_le_mul_right hi habs
  constructor
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ)<2)).mp
    rw [pow_mul]
    exact l
  · apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ)<2)).mp
    rw [pow_mul]
    exact u.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

/-- Equivalently, a common bound on the number of odd inputs in a primitive
cycle suffices. The fixed point zero is included. -/
theorem finite_iff_bounded_odd_visits : (Function.periodicPts step).Finite ↔
    ∃ M : ℕ, ∀ z ∈ Function.periodicPts step, oddVisits z (Function.minimalPeriod step z) ≤ M := by
  rw [finite_iff_bounded_period]
  constructor
  · rintro ⟨M,limit⟩
    refine ⟨M,fun z hz => ?_⟩
    by_cases h : z=0
    · subst z
      have h0 : Function.minimalPeriod step 0 = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
      simp [h0,oddVisits]
    · have a := (return_odd_visits h (Function.isPeriodicPt_minimalPeriod step z)).1
      have b := limit z hz
      omega
  · rintro ⟨M,limit⟩
    refine ⟨4*M+1,fun z hz => ?_⟩
    by_cases h : z=0
    · subst z
      have h0 : Function.minimalPeriod step 0 = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
      omega
    · have a := (return_odd_visits h (Function.isPeriodicPt_minimalPeriod step z)).2
      have b := limit z hz
      omega

end OMA.FiveCycleHeight

#print axioms OMA.FiveCycleHeight.return_height
#print axioms OMA.FiveCycleHeight.finite_iff_bounded_period

#print axioms OMA.FiveCycleHeight.finite_iff_bounded_odd_visits
