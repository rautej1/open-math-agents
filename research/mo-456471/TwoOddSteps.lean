import Mathlib

namespace OMA.CollatzCycleFormula

/-- Each recorded exponent counts the halvings after one odd step. -/
inductive Chain (x : ℕ) : List ℕ → ℕ → ℕ → Prop where
  | nil (n) : Chain x [] n n
  | cons {a n m z tail} : x*n+1 = 2^a*m → Chain x tail m z → Chain x (a::tail) n z

/-- Numerator x^(k-1) + 2^a₁ x^(k-2) + … in the closed-cycle identity. -/
def numerator (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::tail => x^tail.length + 2^a * numerator x tail

theorem chain_identity {x start finish : ℕ} {exps : List ℕ}
    (h : Chain x exps start finish) :
    2^exps.sum * finish = x^exps.length * start + numerator x exps := by
  induction h with
  | nil => simp [numerator]
  | @cons a n m z tail hstep _ ih =>
    simp only [List.sum_cons, List.length_cons, numerator, pow_add, pow_succ]
    calc
      2^a * 2^tail.sum * z = 2^a * (2^tail.sum * z) := by ring
      _ = 2^a * (x^tail.length * m + numerator x tail) := by rw [ih]
      _ = x^tail.length * (2^a*m) + 2^a*numerator x tail := by ring
      _ = _ := by rw [← hstep]; ring

theorem closed_quotient {x n a : ℕ} {tail : List ℕ} (hx : 0 < x)
    (h : Chain x (a::tail) n n) :
    x^(a::tail).length < 2^(a::tail).sum ∧
    let den := 2^(a::tail).sum - x^(a::tail).length
    den ∣ numerator x (a::tail) ∧ n = numerator x (a::tail) / den := by
  have eq := chain_identity h
  have hp : 0 < numerator x (a::tail) := by
    dsimp [numerator]
    exact Nat.add_pos_left (pow_pos hx _) _
  have lt : x^(a::tail).length < 2^(a::tail).sum := by
    by_contra! he
    have hh := Nat.mul_le_mul_right n he
    omega
  refine ⟨lt, ?_⟩
  dsimp only
  have prod : (2^(a::tail).sum - x^(a::tail).length)*n = numerator x (a::tail) := by
    rw [Nat.sub_mul, eq]
    omega
  exact ⟨⟨n,prod.symm⟩, by rw [← prod, Nat.mul_div_cancel_left n (Nat.sub_pos_of_lt lt)]⟩

end OMA.CollatzCycleFormula

#print axioms OMA.CollatzCycleFormula.closed_quotient

namespace OMA.CollatzCycleFormula

/-- For odd multipliers, the chain identity already guarantees integrality of
all intermediate quotients. No separate divisibility check per step is needed. -/
theorem chain_of_identity {x : ℕ} (hx : Odd x) (exps : List ℕ) (n z : ℕ)
    (eq : 2^exps.sum*z = x^exps.length*n + numerator x exps) :
    Chain x exps n z := by
  induction exps generalizing n z with
  | nil =>
    have h : z = n := by simpa [numerator] using eq
    subst z
    exact .nil n
  | cons a tail ih =>
    have rearrange : 2^a * (2^tail.sum*z) =
        x^tail.length * (x*n+1) + 2^a*numerator x tail := by
      simp only [List.sum_cons, List.length_cons, numerator, pow_add, pow_succ] at eq
      calc
        _ = 2^a * 2^tail.sum*z := by ring
        _ = _ := eq.trans (by ring)
    have dbig : 2^a ∣ x^tail.length*(x*n+1) + 2^a*numerator x tail :=
      ⟨2^tail.sum*z, rearrange.symm⟩
    have dprod : 2^a ∣ x^tail.length*(x*n+1) :=
      (Nat.dvd_add_iff_left (dvd_mul_right (2^a) (numerator x tail))).mpr dbig
    have cop : (2^a).Coprime (x^tail.length) := hx.coprime_two_left.pow a tail.length
    obtain ⟨m,hm⟩ := cop.dvd_of_dvd_mul_left dprod
    apply Chain.cons hm
    apply ih
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) a)
    calc
      _ = x^tail.length*(x*n+1) + 2^a*numerator x tail := rearrange
      _ = _ := by rw [hm]; ring

/-- A fixed word can close exactly when its positive denominator divides its
numerator. The intermediate values are recovered by the preceding lemma. -/
theorem closed_iff {x a : ℕ} (hx : Odd x) (tail : List ℕ) :
    (∃ n, Chain x (a::tail) n n) ↔
      x^(a::tail).length < 2^(a::tail).sum ∧
      (2^(a::tail).sum - x^(a::tail).length) ∣ numerator x (a::tail) := by
  constructor
  · rintro ⟨n,h⟩
    have hp : 0 < x := by obtain ⟨j,hj⟩ := hx; omega
    have q := closed_quotient hp h
    exact ⟨q.1,q.2.1⟩
  · rintro ⟨lt,n,hn⟩
    refine ⟨n,chain_of_identity hx _ _ _ ?_⟩
    rw [hn, Nat.sub_mul]
    have le := Nat.mul_le_mul_right n lt.le
    omega

end OMA.CollatzCycleFormula

#print axioms OMA.CollatzCycleFormula.closed_iff

namespace OMA.CollatzCycleFormula

/-- An affine odd step from a positive integer grows by a factor at most x+1. -/
theorem chain_upper {x n z : ℕ} {w : List ℕ} (chain : Chain x w n z) (hn : 0 < n) :
    2 ^ w.sum * z ≤ (x+1) ^ w.length * n := by
  induction chain with
  | nil => simp
  | @cons a n m z t first rest ih =>
    have hm : 0 < m := by
      by_contra! h
      have : m = 0 := by omega
      simp [this] at first
    have small : 2^a * m ≤ (x+1)*n := by
      rw [← first, Nat.add_mul, one_mul]
      omega
    simp only [List.sum_cons, List.length_cons, pow_add, pow_succ]
    calc
      2^a * 2^t.sum * z = 2^a * (2^t.sum * z) := by ring
      _ ≤ 2^a * ((x+1)^t.length*m) := Nat.mul_le_mul_left _ (ih hm)
      _ = (x+1)^t.length * (2^a*m) := by ring
      _ ≤ (x+1)^t.length * ((x+1)*n) := Nat.mul_le_mul_left _ small
      _ = _ := by ring

/-- The odd multiplier lies strictly between the two successive integer power
comparisons determined by the number of halvings and odd steps. -/
theorem closed_power_window {x n a : ℕ} {t : List ℕ} (hx : 0 < x) (hn : 1 < n)
    (chain : Chain x (a::t) n n) :
    x^(a::t).length < 2^(a::t).sum ∧ 2^(a::t).sum < (x+1)^(a::t).length := by
  refine ⟨(closed_quotient hx chain).1, ?_⟩
  cases chain with
  | @cons _ _ m _ _ first rest =>
    have hm : 0 < m := by
      by_contra! h
      have : m = 0 := by omega
      simp [this] at first
    have strict : 2^a*m < (x+1)*n := by
      rw [← first, Nat.add_mul, one_mul]
      omega
    refine Nat.lt_of_mul_lt_mul_right
      (show 2^(a::t).sum * n < (x+1)^(a::t).length * n from ?_)
    simp only [List.sum_cons, List.length_cons, pow_add, pow_succ]
    calc
      2^a * 2^t.sum * n = 2^a * (2^t.sum * n) := by ring
      _ ≤ 2^a * ((x+1)^t.length*m) := Nat.mul_le_mul_left _ (chain_upper rest hm)
      _ = (x+1)^t.length * (2^a*m) := by ring
      _ < (x+1)^t.length * ((x+1)*n) := Nat.mul_lt_mul_of_pos_left strict (pow_pos (by omega) _)
      _ = _ := by ring

/-- Two cycles with the same numbers of odd steps and halvings must have the same multiplier. -/
theorem multiplier_unique {x y n m a b : ℕ} {t u : List ℕ}
    (hx : 0 < x) (hy : 0 < y) (hn : 1 < n) (hm : 1 < m)
    (c : Chain x (a::t) n n) (d : Chain y (b::u) m m)
    (steps : (a::t).length = (b::u).length) (halves : (a::t).sum = (b::u).sum) :
    x = y := by
  obtain ⟨xl,xh⟩ := closed_power_window hx hn c
  obtain ⟨yl,yh⟩ := closed_power_window hy hm d
  rw [← steps, ← halves] at yl yh
  rcases lt_trichotomy x y with xy | e | yx
  · have := Nat.pow_le_pow_left (show x+1 ≤ y by omega) (a::t).length
    omega
  · exact e
  · have := Nat.pow_le_pow_left (show y+1 ≤ x by omega) (a::t).length
    omega

/-- A nontrivial cycle can never have an integral average number of halvings per odd step. -/
theorem length_not_dvd_sum {x n a : ℕ} {t : List ℕ} (hx : 0 < x) (hn : 1 < n)
    (c : Chain x (a::t) n n) : ¬ (a::t).length ∣ (a::t).sum := by
  obtain ⟨lo,hi⟩ := closed_power_window hx hn c
  rintro ⟨q,hq⟩
  rw [hq, Nat.mul_comm (a::t).length q, pow_mul] at lo hi
  by_cases h : 2^q ≤ x
  · have := Nat.pow_le_pow_left h (a::t).length
    omega
  · have := Nat.pow_le_pow_left (show x+1 ≤ 2^q by omega) (a::t).length
    omega

end OMA.CollatzCycleFormula

#print axioms OMA.CollatzCycleFormula.closed_power_window
#print axioms OMA.CollatzCycleFormula.multiplier_unique
#print axioms OMA.CollatzCycleFormula.length_not_dvd_sum

namespace OMA.CollatzCycleFormula

/-- For two odd steps the multiplier is the integer square root of the power of two. -/
theorem two_multiplier {x n a b : ℕ} (hx : 0 < x) (hn : 1 < n)
    (c : Chain x [a,b] n n) : x = (2^(a+b)).sqrt := by
  obtain ⟨lo, hi⟩ := closed_power_window hx hn c
  simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at lo hi
  exact le_antisymm (Nat.le_sqrt'.2 lo.le) (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 hi))

/-- The odd starting values larger than one, together with the two halving counts. -/
def recordedPair (x n a b : ℕ) : Bool :=
  (x == 5 && n == 3 && a == 4 && b == 1) ||
    (x == 181 && ((n == 27 && a == 3 && b == 12) || (n == 611 && a == 12 && b == 3) ||
      (n == 35 && a == 6 && b == 9) || (n == 99 && a == 9 && b == 6)))

def checkTwoAt (s : ℕ) : Bool :=
  let x := (2^s).sqrt
  let d := 2^s - x^2
  x % 2 != 1 || (List.range s).all (fun a =>
    let v := x + 2^a
    decide (a = 0) || v % d != 0 || decide (v / d ≤ 1) || recordedPair x (v/d) a (s-a))

private theorem checkTwoAt_sound {s x n a b : ℕ} (ok : checkTwoAt s = true)
    (odd : Odd x) (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (total : a+b = s)
    (chain : Chain x [a,b] n n) : recordedPair x n a b = true := by
  have hx : 0 < x := by obtain ⟨j,hj⟩ := odd; omega
  have xeq := two_multiplier hx hn chain
  rw [total] at xeq
  obtain ⟨_,hdvd,heq⟩ := closed_quotient hx chain
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.add_zero,
    Nat.zero_add, numerator, pow_one, pow_zero, Nat.mul_zero, Nat.mul_one] at hdvd heq
  rw [total] at hdvd heq
  change (2^s-x^2) ∣ (x+2^a) at hdvd
  change n = (x+2^a)/(2^s-x^2) at heq
  have hm := Nat.mod_eq_zero_of_dvd hdvd
  rw [checkTwoAt, ← xeq] at ok
  simp only [Nat.odd_iff.mp odd, bne_self_eq_false, Bool.false_or, List.all_eq_true] at ok
  have found := ok a (List.mem_range.mpr (by omega))
  simpa only [decide_eq_false (show a ≠ 0 by omega), hm, bne_self_eq_false,
    decide_eq_false (show ¬n ≤ 1 by omega), Bool.false_or,
    ← heq, show s-a=b by omega] using found

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem twoChecked : ∀ s : Fin 1025, checkTwoAt s = true := by decide +kernel

/-- All closed words with two positive halving counts totaling at most 1024, any odd multiplier,
and odd starting value greater than 1 are exactly the recorded cases. -/
theorem two_steps_classified {x n a b : ℕ} (odd : Odd x) (hn : 1 < n)
    (ha : 0 < a) (hb : 0 < b) (budget : a+b ≤ 1024) :
    Chain x [a,b] n n ↔ recordedPair x n a b = true := by
  constructor
  · exact checkTwoAt_sound (twoChecked ⟨a+b, by omega⟩) odd hn ha hb rfl
  · intro h
    simp only [recordedPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ | ⟨rfl,h⟩
    · apply chain_of_identity (by decide : Odd 5)
      norm_num [numerator]
    · rcases h with ((⟨⟨rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩) | ⟨⟨rfl,rfl⟩,rfl⟩ <;>
        apply chain_of_identity (by decide : Odd 181) <;> norm_num [numerator]

end OMA.CollatzCycleFormula

#print axioms OMA.CollatzCycleFormula.two_steps_classified
