import Mathlib

/-!
# Integer cycles of the 5x + 1 map through 17 ordinary steps

The five lists below are cycles in iteration order. For every integer z and
every return time from 1 to 17, the theorem characterizes exactly when z
returns. Zero is fixed, the three negative points have least period 3, and
the positive cycles have least periods 7, 10 and 10.

The enumeration tracks a relation d*y = a*z + b along the possible parity
patterns. An odd step always has an even result, so it and the following
halving can be checked together. A closed pattern must solve (d-a)*z=b.
The finite certificate checks all integral solutions of those equations.

Source: https://oeis.org/A328010
Kontorovich and Lagarias, equations (1.4)–(1.5): https://arxiv.org/abs/0910.1944
Credit: @rautej1
-/

namespace OMA.FiveIntegerCycles

def step (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else 5*z + 1

def cycles : List (List ℤ) :=
  [[0], [-1,-4,-2], [1,6,3,16,8,4,2],
   [13,66,33,166,83,416,208,104,52,26], [17,86,43,216,108,54,27,136,68,34]]

def candidates (T : ℕ) : List ℤ :=
  (cycles.filter fun c => T % c.length == 0).flatten

private def leaf (T : ℕ) (a b d : ℤ) : Bool :=
  if d = a then b != 0
  else decide (b % (d - a) = 0 → b / (d-a) ∈ candidates T)

private theorem leaf_sound {T : ℕ} {a b d n : ℤ} (ok : leaf T a b d = true)
    (eq : d*n = a*n+b) : n ∈ candidates T := by
  have prod : (d-a)*n = b := by rw [sub_mul]; omega
  by_cases h : d = a
  · simp [leaf,h] at ok
    subst d
    omega
  · simp only [leaf, if_neg h, decide_eq_true_eq] at ok
    have nz : d-a ≠ 0 := sub_ne_zero.mpr h
    rw [← prod] at ok
    simpa [nz, mul_comm] using ok

/-- Test every possible parity branch with r ordinary steps still to take. -/
private def walk (T : ℕ) : ℕ → ℤ → ℤ → ℤ → Bool
  | 0,a,b,d => leaf T a b d
  | 1,a,b,d => leaf T a b (2*d) && leaf T (5*a) (5*b+d) d
  | r+2,a,b,d =>
      walk T (r+1) a b (2*d) && walk T r (5*a) (5*b+d) (2*d)

private theorem walk_sound (T r : ℕ) (n y a b d : ℤ) (eq : d*y = a*n+b)
    (ok : walk T r a b d = true) (hit : step^[r] y = n) : n ∈ candidates T := by
  induction r using Nat.strong_induction_on generalizing y a b d with
  | h r ih =>
    have evenEq (hy : y%2=0) : (2*d)*(step y) = a*n+b := by
      simp only [step, if_pos hy]
      have twice : 2*(y/2)=y := by omega
      linear_combination eq + d*twice
    have oddEq (hy : y%2≠0) : d*step y = (5*a)*n+(5*b+d) := by
      simp only [step, if_neg hy]
      linear_combination 5*eq
    cases r with
    | zero =>
      change y = n at hit
      exact leaf_sound ok (hit ▸ eq)
    | succ r =>
      cases r with
      | zero =>
        change step y = n at hit
        have both := Bool.and_eq_true_iff.mp ok
        by_cases hy : y%2=0
        · exact leaf_sound both.1 (by simpa only [hit] using evenEq hy)
        · exact leaf_sound both.2 (by simpa only [hit] using oddEq hy)
      | succ r =>
        have both := Bool.and_eq_true_iff.mp ok
        rw [Function.iterate_succ_apply] at hit
        by_cases hy : y%2=0
        · exact ih (r+1) (by omega) _ _ _ _ (evenEq hy) both.1 hit
        · rw [Function.iterate_succ_apply] at hit
          have z : step y % 2 = 0 := by simp only [step, if_neg hy]; omega
          have next : step (step y) = step y / 2 := if_pos z
          have twice : 2*step (step y) = step y := by rw [next]; omega
          apply ih r (by omega) _ _ _ _ _ both.2 hit
          linear_combination oddEq hy + d*twice

set_option maxHeartbeats 800000 in
private theorem checked : ∀ T : Fin 18, 0 < T.val →
    walk T T 1 0 1 = true ∧ ((candidates T).all fun n => decide (step^[T.val] n = n)) = true := by
  decide +kernel

theorem returns_iff (z : ℤ) (T : ℕ) (ht : 0 < T) (hT : T ≤ 17) :
    step^[T] z = z ↔ z ∈ candidates T := by
  have hc := checked ⟨T, by omega⟩ ht
  constructor
  · exact walk_sound T T z z 1 0 1 (by ring) hc.1
  · intro hz
    exact of_decide_eq_true (List.all_eq_true.mp hc.2 z hz)

end OMA.FiveIntegerCycles

#print axioms OMA.FiveIntegerCycles.returns_iff
