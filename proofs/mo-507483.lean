import OMAStatements.S_mo_507483

/-!
Credit: @rautej1. Homogenize every polynomial at degree 25. For the five
indices in the statement, both differences from the desired bounds have
nonnegative coefficients in the two coordinates of the unit interval.
-/
open OMA.S_mo_507483 Finset

set_option maxHeartbeats 1500000 in
private theorem homogeneous (n : ℕ) (hn : n ≤ 4) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(a+b)^25 + ∑ j ∈ Icc 1 n, (k n j : ℝ) * a^(12/j) * (a+b)^(25-12/j)| ≤
      (a+b)^25 := by
  interval_cases n <;>
    norm_num [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide,
      show Icc 1 3 = ({1,2,3} : Finset ℕ) by decide,
      show Icc 1 2 = ({1,2} : Finset ℕ) by decide,
      k, Nat.choose, sum_insert, abs_le, abs_of_nonneg (add_nonneg ha hb)] <;>
    (try constructor) <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem OMA.solution : type_of% @OMA.S_mo_507483.main := by
  intro n hn x hx hx'
  let t := x ^ ((1:ℝ)/12)
  have ht := Real.rpow_nonneg hx ((1:ℝ)/12)
  have ht' : t ≤ 1 := Real.rpow_le_one hx hx' (by norm_num)
  have H := homogeneous n hn t (1-t) ht (sub_nonneg.mpr ht')
  rw [show t+(1-t)=1 by ring] at H
  simp only [one_pow, mul_one] at H
  have h (j : ℕ) (hj : j ∈ Icc 1 n) : x^(1/(j:ℝ)) = t^(12/j) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have := hu.trans hn
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    interval_cases j <;> norm_num
  have he : f n x = 1+∑ j ∈ Icc 1 n, (k n j : ℝ)*t^(12/j) := by
    unfold f
    congr 1
    exact sum_congr rfl fun j hj => by rw [h j hj]
  rwa [he]
