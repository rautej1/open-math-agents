import Mathlib

/-!
# Positive odd starting values on short 5x + 1 cycles

For 1 ≤ T ≤ 17, the ordinary map carries a positive odd integer back to itself
at time T precisely on three cycles. The odd starting values 1 and 3 return
at times 7 and 14. The odd starting values 13, 17, 27, 33, 43 and 83 return
at time 10. The bound is on the number of steps and permits every odd start.

The proof extracts the number of halvings after each odd step, applies the
closed-cycle identity, and enumerates the possible exponent words by their
total number of ordinary steps.

OEIS A328010: https://oeis.org/A328010
Earlier generalized Collatz word lemmas: https://github.com/rautej1/open-math-agents/blob/d640d95372a5b0a1ab994381e1da1f9feec68886/research/mo-456471/ShortCycles.lean
Credit: @rautej1
-/

namespace OMA.S_mo_456471

/-- One step of the generalized Collatz map with multiplier x. -/
def step (x n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else x * n + 1

end OMA.S_mo_456471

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

namespace OMA.CollatzCycleFormula
open OMA.S_mo_456471

/-- Stop at the first odd value on a finite trajectory whose endpoint is odd. -/
private theorem first_odd (x z : ℕ) (hz : Odd z) (T y : ℕ)
    (hit : (step x)^[T] y = z) :
    ∃ a u s : ℕ, T = a+s ∧ y = 2^a*u ∧ Odd u ∧ (step x)^[s] u = z ∧
      (Even y → 0 < a) := by
  induction T generalizing y with
  | zero =>
    have e : y=z := hit
    subst y
    exact ⟨0,z,0,rfl,by simp,hz,rfl,fun he => False.elim ((Nat.not_even_iff.mpr (Nat.odd_iff.mp hz)) he)⟩
  | succ T ih =>
    by_cases hodd : Odd y
    · exact ⟨0,y,T+1,by omega,by simp,hodd,hit,fun he => False.elim ((Nat.not_even_iff.mpr (Nat.odd_iff.mp hodd)) he)⟩
    · have hy : y%2 = 0 := by have := Nat.odd_iff.not.mp hodd; omega
      rw [Function.iterate_succ_apply, step, if_pos hy] at hit
      obtain ⟨a,u,s,ht,hu,ho,hs,_⟩ := ih _ hit
      refine ⟨a+1,u,s,by omega,?_,ho,hs,fun _ => by omega⟩
      calc y = 2*(y/2) := by omega
           _ = 2*(2^a*u) := by rw [hu]
           _ = _ := by rw [pow_succ]; ring

/-- Every finite orbit segment between odd values has a word of positive
halving exponents. The recorded odd and even step counts sum to its duration. -/
theorem extract_word (x : ℕ) (hx : Odd x) (T n z : ℕ) (hn : Odd n) (hz : Odd z)
    (hit : (step x)^[T] n = z) :
    ∃ w : List ℕ, (∀ a ∈ w, 0 < a) ∧ Chain x w n z ∧ T = w.length+w.sum := by
  induction T using Nat.strong_induction_on generalizing n with
  | h T ih =>
    cases T with
    | zero =>
      have e : n=z := hit
      subst z
      exact ⟨[],by simp,.nil n,rfl⟩
    | succ T =>
      have ho := Nat.odd_iff.mp hn
      rw [Function.iterate_succ_apply, step, if_neg (by omega : n%2 ≠ 0)] at hit
      obtain ⟨a,u,s,ht,link,hu,remain,ha⟩ := first_odd x z hz T _ hit
      have evenStep : Even (x*n+1) := by
        obtain ⟨j,hj⟩ := hx
        obtain ⟨k,hk⟩ := hn
        exact ⟨2*j*k+j+k+1, by rw [hj,hk]; ring⟩
      obtain ⟨tail,hpos,chain,time⟩ := ih s (by omega) u hu remain
      refine ⟨a::tail,?_,.cons link chain,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ha evenStep
        · exact hpos b hb
      · simp only [List.length_cons, List.sum_cons]
        omega


private def incrementHead : List ℕ → Option (List ℕ)
  | [] => none
  | a :: t => some ((a + 1) :: t)

/-- Words with positive halving exponents, indexed by their number of ordinary steps. -/
private def timeWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => []
  | T + 2 => (timeWords T).map (1 :: ·) ++ (timeWords (T + 1)).filterMap incrementHead

private theorem timeWords_complete (T : ℕ) (w : List ℕ) (pos : ∀ a ∈ w, 0 < a)
    (time : T = w.length + w.sum) : w ∈ timeWords T := by
  induction T using Nat.strong_induction_on generalizing w with
  | h T ih =>
    cases w with
    | nil =>
      simp only [List.length_nil, List.sum_nil, Nat.zero_add] at time
      subst T
      simp [timeWords]
    | cons a t =>
      have ha := pos a (by simp)
      have pt : ∀ b ∈ t, 0 < b := fun b hb => pos b (by simp [hb])
      simp only [List.length_cons, List.sum_cons] at time
      obtain ⟨T, rfl⟩ : ∃ s, T = s + 2 := ⟨T - 2, by omega⟩
      simp only [timeWords, List.mem_append, List.mem_map, List.mem_filterMap]
      cases a with
      | zero => omega
      | succ b =>
        cases b with
        | zero =>
          exact Or.inl ⟨t, ih T (by omega) t pt (by omega), rfl⟩
        | succ c =>
          have pq : ∀ a ∈ (c + 1) :: t, 0 < a := by simpa using And.intro (Nat.zero_lt_succ c) pt
          refine Or.inr ⟨(c + 1) :: t, ih (T+1) (by omega) _ pq ?_, rfl⟩
          simp only [List.length_cons, List.sum_cons]
          omega

/-- Exact ordinary return times up to 17. -/
def fiveReturns (T n : ℕ) : Prop :=
  ((T = 7 ∨ T = 14) ∧ n ∈ ([1, 3] : List ℕ)) ∨
  (T = 10 ∧ n ∈ ([13, 17, 27, 33, 43, 83] : List ℕ))

instance (T n : ℕ) : Decidable (fiveReturns T n) := by unfold fiveReturns; infer_instance

private def checkFive (T : ℕ) (w : List ℕ) : Bool :=
  let d := 2 ^ w.sum - 5 ^ w.length
  let v := numerator 5 w
  decide (0 < d → d ∣ v → fiveReturns T (v / d))

set_option maxHeartbeats 800000 in
private theorem allFive : ∀ T : Fin 18, (timeWords T).all (checkFive T) = true := by
  decide +kernel

theorem five_return_iff (T n : ℕ) (ht : 0 < T) (hT : T ≤ 17) (ho : Odd n) :
    (step 5)^[T] n = n ↔ fiveReturns T n := by
  constructor
  · intro hit
    obtain ⟨w,pos,chain,tm⟩ := extract_word 5 (by decide) T n n ho ho hit
    have mem := timeWords_complete T w pos tm
    have chk : (timeWords T).all (checkFive T) = true :=
      allFive ⟨T, by omega⟩
    have hw := List.all_eq_true.mp chk w mem
    cases w with
    | nil => simp at tm; omega
    | cons a t =>
      obtain ⟨hlt,hdvd,hn⟩ := closed_quotient (by decide : 0 < 5) chain
      unfold checkFive at hw
      rw [decide_eq_true_eq] at hw
      exact hn ▸ hw (Nat.sub_pos_of_lt hlt) hdvd
  · rintro (⟨(rfl | rfl), h⟩ | ⟨rfl, h⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> decide +kernel
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> decide +kernel
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end OMA.CollatzCycleFormula

#print axioms OMA.CollatzCycleFormula.five_return_iff
