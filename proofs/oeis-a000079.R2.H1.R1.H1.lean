import OMAReductions.R_oeis_a000079_R2_H1_R1

/- The 241 residue classes are from @EtienneLefranc's reduction.
   The certificate below checks each whole progression by following its
   affine coefficients until both the slope and the intercept certify descent. -/
namespace CollatzProgressions

def step (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2

private def nextSlope (a b : ℕ) := if b%2=0 then a/2 else 3*(a/2)

private lemma affine_step (a b q : ℕ) (ha : a%2=0) :
    step (a*q+b) = nextSlope a b*q + step b := by
  let d := a/2
  have eq : a = 2*d := by dsimp [d]; omega
  rw [eq]
  have re : 2*d*q = 2*(d*q) := by ring
  rw [re]
  by_cases hb : b%2=0
  · simp [step,nextSlope,hb,Nat.add_mod]
    omega
  · have h : (2*(d*q)+b)%2 ≠ 0 := by omega
    simp only [step,nextSlope,if_neg hb,if_neg h,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [show 3*(2*(d*q)+b)+1 = 2*(3*d*q)+(3*b+1) by ring]
    omega

/-- Certify descent for a whole progression with one finite trajectory. -/
def cert (width start : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ width ∧ 0 < b ∧ b < start)
  | k+1, a, b => decide (a ≤ width ∧ 0 < b ∧ b < start) ||
      (decide (a%2=0) && cert width start k (nextSlope a b) (step b))

theorem cert_sound {w r : ℕ} (k a b q : ℕ) (hc : cert w r k a b = true) :
    ∃ j ≤ k, 0 < step^[j] (a*q+b) ∧ step^[j] (a*q+b) < w*q+r := by
  induction k generalizing a b with
  | zero =>
    have ⟨le,pos,lt⟩ : a ≤ w ∧ 0 < b ∧ b < r := of_decide_eq_true hc
    exact ⟨0, le_rfl, by simpa using Nat.add_pos_right (a*q) pos,
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q le) lt⟩
  | succ k ih =>
    simp only [cert,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hc
    rcases hc with ⟨le,pos,lt⟩ | ⟨even,hnext⟩
    · exact ⟨0, Nat.zero_le _, by simpa using Nat.add_pos_right (a*q) pos,
        Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q le) lt⟩
    · obtain ⟨j,hk,hj,hlt⟩ := ih _ _ hnext
      exact ⟨j+1, Nat.succ_le_succ hk, by rwa [Function.iterate_succ_apply,affine_step a b q even],
        by rwa [Function.iterate_succ_apply,affine_step a b q even]⟩

private lemma mod_three {n : ℕ} (h : n%3 ≠ 0) : step n % 3 ≠ 0 := by
  unfold step
  split <;> omega

private lemma iter_mod_three (k n : ℕ) (h : n%3 ≠ 0) : step^[k] n % 3 ≠ 0 := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih => exact ih _ (mod_three h)

private theorem merge {rs : List ℕ} {n : ℕ} (hr : n%8192 ∈ rs)
    (hc : rs.all (fun r => cert 8192 r 13 8192 r) = true) (h : n%3 ≠ 0) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ step^[k] n = step^[l] m := by
  have checked := List.all_eq_true.mp hc _ hr
  obtain ⟨j,_,pos,lt⟩ := cert_sound 13 8192 (n%8192) (n/8192) checked
  rw [Nat.div_add_mod] at pos lt
  exact ⟨_,j,0,pos,lt,iter_mod_three j n h,rfl⟩

end CollatzProgressions

theorem OMA.solution : OMA.R_oeis_a000079_R2_H1_R1.H1 := by
  intro n _ _ hmod _ _ _ hr
  exact CollatzProgressions.merge hr (by decide +kernel) (by omega)
