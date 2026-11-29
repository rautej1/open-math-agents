import Mathlib

/-!
# Multipliers with nontrivial positive Collatz cycles

Ivan Borisyuk asks whether 5 and 181 are the only positive multipliers for
which the generalized Collatz map has a cycle different from {1} in the list
of odd entries. In the original map this means that some odd entry greater
than 1 returns after a positive number of steps. A cycle may also contain 1,
as the example with odd entries 1 and 3 for multiplier 5 does.

Source: https://mathoverflow.net/questions/456471/extended-collatz-conjecture
Credit: @rautej1
-/

namespace OMA.S_mo_456471

/-- One step of the generalized Collatz map with multiplier x. -/
def step (x n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else x * n + 1

/-- Some odd positive integer greater than 1 belongs to a cycle. -/
def hasNontrivialCycle (x : ℕ) : Prop :=
  ∃ n : ℕ, 1 < n ∧ Odd n ∧ ∃ t : ℕ, 0 < t ∧ (step x)^[t] n = n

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

open OMA.S_mo_456471

private theorem halve_pow (x a m : ℕ) : (step x)^[a] (2^a*m) = m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have eq : 2^a*2*m = (2^a*m)*2 := by ring
    simpa [eq, step] using ih

private theorem odd_of_link {x a n m : ℕ} (ha : 0 < a) (link : x*n+1 = 2^a*m) :
    Odd n := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have eq := congrArg (· % 2) link
  simp [pow_succ, Nat.add_mod, Nat.mul_mod] at eq
  apply Nat.odd_iff.mpr
  by_contra h
  have H : n%2=0 := by omega
  norm_num [H] at eq

theorem follow_chain {x n z : ℕ} {w : List ℕ} (h : Chain x w n z)
    (pos : ∀ a ∈ w, 0 < a) : (step x)^[w.length + w.sum] n = z := by
  induction h with
  | nil => simp
  | @cons a n m z t link tail ih =>
    have ha := pos a (by simp)
    have hn := Nat.odd_iff.mp (odd_of_link ha link)
    have one : step x n = 2^a*m := by simp [step, hn, link]
    have block : (step x)^[a+1] n = m := by
      rw [Function.iterate_succ_apply, one, halve_pow]
    have lengthEq : (a::t).length + (a::t).sum = (t.length+t.sum) + (a+1) := by
      simp [List.sum_cons]; omega
    rw [lengthEq, Function.iterate_add_apply, block]
    exact ih (fun b hb => pos b (List.mem_cons_of_mem _ hb))

/-- A successful positive exponent word supplies an actual nontrivial orbit
for the unaccelerated map, with the stated number of ordinary steps. -/
theorem certifies_cycle {x a : ℕ} (hx : Odd x) (t : List ℕ)
    (pos : ∀ b ∈ a::t, 0 < b)
    (lt : x^(a::t).length < 2^(a::t).sum)
    (dvd : (2^(a::t).sum-x^(a::t).length) ∣ numerator x (a::t))
    (nontrivial : 1 < numerator x (a::t) / (2^(a::t).sum-x^(a::t).length)) :
    hasNontrivialCycle x := by
  obtain ⟨n, h⟩ := (closed_iff hx t).mpr ⟨lt,dvd⟩
  have hp : 0 < x := by obtain ⟨j,hj⟩ := hx; omega
  have hval := (closed_quotient hp h).2.2
  have hn : Odd n := by
    cases h with
    | cons link rest => exact odd_of_link (pos a (by simp)) link
  exact ⟨n, hval ▸ nontrivial, hn, _, by simp, follow_chain h pos⟩

end OMA.CollatzCycleFormula

#print axioms OMA.CollatzCycleFormula.certifies_cycle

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

/-- Equivalence between nontrivial cycles of the ordinary map and a
divisibility test on nonempty words of positive exponents. -/
theorem nontrivial_iff_word (x : ℕ) (hx : Odd x) :
    hasNontrivialCycle x ↔ ∃ a : ℕ, ∃ t : List ℕ,
      (∀ b ∈ a::t, 0 < b) ∧
      let D := 2^(a::t).sum - x^(a::t).length
      0 < D ∧ D ∣ numerator x (a::t) ∧ 1 < numerator x (a::t)/D := by
  constructor
  · rintro ⟨n,hn,ho,T,hT,hit⟩
    obtain ⟨w,positive,chain,ht⟩ := extract_word x hx T n n ho ho hit
    cases w with
    | nil => simp at ht; omega
    | cons a t =>
      have hp : 0 < x := by obtain ⟨j,hj⟩ := hx; omega
      obtain ⟨less,divides,val⟩ := closed_quotient hp chain
      exact ⟨a,t,positive,Nat.sub_pos_of_lt less,divides,val ▸ hn⟩
  · rintro ⟨a,t,hp,hD,dvd,hn⟩
    exact certifies_cycle hx t hp (Nat.lt_of_sub_pos hD) dvd hn

end OMA.CollatzCycleFormula

#print axioms OMA.CollatzCycleFormula.nontrivial_iff_word

namespace OMA.CollatzCycleFormula

/-- The word [3,12] has D=7 and numerator 189. The resulting odd start is 27. -/
example : Chain 181 [3,12] 27 27 := by
  apply chain_of_identity (by decide : Odd 181)
  norm_num [numerator]

/-- The same multiplier and total number of halvings, with a second start. -/
example : Chain 181 [6,9] 35 35 := by
  apply chain_of_identity (by decide : Odd 181)
  norm_num [numerator]

end OMA.CollatzCycleFormula

namespace OMA.S_mo_456471

theorem displayed_cycles :
    (step 5)^[7] 3 = 3 ∧ (step 5)^[10] 13 = 13 ∧ (step 5)^[10] 17 = 17 ∧
      (step 181)^[17] 27 = 27 ∧ (step 181)^[17] 35 = 35 := by decide

theorem positive_examples : hasNontrivialCycle 5 ∧ hasNontrivialCycle 181 :=
  ⟨⟨3, by decide, by decide, 7, by decide, displayed_cycles.1⟩,
   ⟨27, by decide, by decide, 17, by decide, displayed_cycles.2.2.2.1⟩⟩

theorem even_no_cycle (x : ℕ) (hx : Even x) (hp : 0 < x) : ¬ hasNontrivialCycle x := by
  rintro ⟨n, _, hn, t, ht, eq⟩
  have next (y : ℕ) (hy : Odd y) : Odd (step x y) ∧ y < step x y := by
    have hy' : y % 2 ≠ 0 := by obtain ⟨k, hk⟩ := hy; omega
    rw [step, if_neg hy']
    constructor
    · obtain ⟨k, hk⟩ := hx
      exact ⟨k*y, by rw [hk]; ring⟩
    · have lo := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
      simpa using Nat.lt_succ_of_le (by simpa using lo : y ≤ x*y)
  have all (k : ℕ) : Odd ((step x)^[k] n) ∧ n ≤ (step x)^[k] n := by
    induction k with
    | zero => exact ⟨hn, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(next _ ih.1).1, ih.2.trans (next _ ih.1).2.le⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Function.iterate_succ_apply'] at eq
  exact (ne_of_lt ((all j).2.trans_lt (next _ (all j).1).2)) eq.symm

end OMA.S_mo_456471

#print axioms OMA.S_mo_456471.positive_examples
#print axioms OMA.S_mo_456471.even_no_cycle


namespace OMA.CollatzCycleFormula

/-- Extend a composition by adding a new first part or increasing its first part. -/
def expand (w : List ℕ) : List (List ℕ) :=
  (1 :: w) :: (match w with | [] => [] | a :: t => [(a + 1) :: t])

def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | s + 1 => (words s).flatMap expand

/-- A candidate either gives a listed multiplier or fails the integer-quotient test. -/
def checkMultiplier (w : List ℕ) (bound x : ℕ) : Bool :=
  let d := bound - x ^ w.length
  let v := numerator x w
  decide (x = 5 ∨ x = 181 ∨ ¬ (d ∣ v ∧ 1 < v / d))

/-- Examine increasing odd multipliers until their common denominator is nonpositive. -/
def searchOdds (w : List ℕ) (bound start fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    if bound ≤ start ^ w.length then true
    else checkMultiplier w bound start && searchOdds w bound (start + 2) fuel

private theorem searchOdds_sound {w : List ℕ} {bound start fuel i : ℕ}
    (ok : searchOdds w bound start fuel = true) (hi : i < fuel)
    (hp : (start + 2*i)^w.length < bound) :
    checkMultiplier w bound (start + 2*i) = true := by
  induction fuel generalizing start i with
  | zero => omega
  | succ fuel ih =>
    have hle := Nat.pow_le_pow_left (show start ≤ start + 2*i by omega) w.length
    have hgo : ¬bound ≤ start^w.length := by omega
    simp only [searchOdds, if_neg hgo, Bool.and_eq_true] at ok
    cases i with
    | zero => simpa using ok.1
    | succ i =>
      have he : start + 2*(i+1) = (start+2) + 2*i := by omega
      rw [he] at hp ⊢
      exact ih ok.2 (by omega) hp

def checkWords (s : ℕ) : Bool :=
  (words s).all fun w => decide (w.length < 2) || searchOdds w (2^s) 1 91

private theorem checkWords_sound {s x : ℕ} {w : List ℕ}
    (ok : checkWords s = true) (hw : w ∈ words s) (hlen : 2 ≤ w.length)
    (hx1 : 1 ≤ x) (hx182 : x < 182) (hodd : x % 2 = 1)
    (hpos : 0 < 2^s - x^w.length)
    (hdvd : 2^s - x^w.length ∣ numerator x w)
    (hquot : 1 < numerator x w / (2^s - x^w.length)) : x = 5 ∨ x = 181 := by
  have test := List.all_eq_true.mp ok w hw
  have hgo : searchOdds w (2^s) 1 91 = true := by
    simpa only [decide_eq_false (show ¬ w.length < 2 by omega), Bool.false_or] using test
  have he : 1 + 2*(x/2) = x := by omega
  have outcome := searchOdds_sound (i := x/2) hgo (by omega) (by rw [he]; omega)
  rw [he] at outcome
  have h := of_decide_eq_true outcome
  rcases h with h | h | no
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (no ⟨hdvd,hquot⟩)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem allWordsChecked : ∀ s : Fin 16, checkWords s = true := by decide +kernel

/-- Up to fifteen total halvings only the multipliers five and 181 survive. -/
theorem classify_word {S x : ℕ} {w : List ℕ} (hS : S ≤ 15) (hw : w ∈ words S)
    (hlen : 2 ≤ w.length) (hx1 : 1 ≤ x) (hx182 : x < 182) (hodd : x % 2 = 1)
    (hpos : 0 < 2^S - x^w.length) (hdvd : 2^S - x^w.length ∣ numerator x w)
    (hquot : 1 < numerator x w / (2^S - x^w.length)) : x = 5 ∨ x = 181 :=
  checkWords_sound (allWordsChecked ⟨S, by omega⟩) hw hlen hx1 hx182 hodd hpos hdvd hquot

end OMA.CollatzCycleFormula

namespace OMA.CollatzCycleFormula

/-- A nontrivial closed word with at least two odd entries and at most 15
halvings permits no multiplier beyond 181. -/
theorem multiplier_bound_15 {x : ℕ} {w : List ℕ} (hx : 0 < x)
    (hlen : 2 ≤ w.length) (hs : w.sum ≤ 15) (h : x^w.length < 2^w.sum) :
    x < 182 := by
  have sq : x^2 ≤ x^w.length := Nat.pow_le_pow_right hx hlen
  have up := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have num : (2:ℕ)^15 = 32768 := by decide
  rw [num] at up
  by_contra! large
  have largeSq := Nat.pow_le_pow_left large 2
  norm_num at largeSq
  omega

theorem singleton_returns_one {x n e : ℕ} (h : Chain x [e] n n) : n = 1 := by
  have eq := chain_identity h
  simp [numerator] at eq
  have d : n ∣ x*n+1 := by rw [← eq]; exact dvd_mul_left n (2^e)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_left n x)).mpr d)

end OMA.CollatzCycleFormula

namespace OMA.CollatzCycleFormula

/-- Every word with positive entries is included at the index equal to its sum. -/
theorem words_complete (S : ℕ) (w : List ℕ) (pos : ∀ a ∈ w, 0 < a)
    (sumEq : w.sum = S) : w ∈ words S := by
  induction S generalizing w with
  | zero =>
    cases w with
    | nil => simp [words]
    | cons a t =>
      have ha := pos a (by simp)
      simp only [List.sum_cons] at sumEq
      omega
  | succ S ih =>
    cases w with
    | nil => simp at sumEq
    | cons a t =>
      have ha := pos a (by simp)
      have rest : ∀ b ∈ t, 0 < b := fun b hb => pos b (List.mem_cons_of_mem a hb)
      simp only [List.sum_cons] at sumEq
      simp only [words, List.mem_flatMap]
      by_cases h1 : a = 1
      · subst a
        exact ⟨t,ih t rest (by omega),by simp [expand]⟩
      · let b := a-1
        have bpos : 0 < b := by dsimp [b]; omega
        have inc : b+1 = a := by dsimp [b]; omega
        have pw : ∀ j ∈ b::t, 0 < j := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl|ht
          · exact bpos
          · exact rest j ht
        refine ⟨b::t,ih (b::t) pw (by simp only [List.sum_cons]; omega),?_⟩
        simp [expand, inc]

end OMA.CollatzCycleFormula

namespace OMA.CollatzCycleFormula
open OMA.S_mo_456471

/-- Among odd multipliers, every nontrivial cycle with at most 15 halvings
uses multiplier 5 or 181. A word of length one forces the odd start to be 1. -/
theorem classify_halvings {x n : ℕ} {w : List ℕ} (hx : Odd x)
    (nLarge : 1 < n) (nonempty : w ≠ []) (positive : ∀ a ∈ w, 0 < a)
    (chain : Chain x w n n) (budget : w.sum ≤ 15) : x = 5 ∨ x = 181 := by
  cases w with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil => have e := singleton_returns_one chain; omega
    | cons b t =>
      have hp : 0 < x := by obtain ⟨j,hj⟩ := hx; omega
      have hlen : 2 ≤ (a::b::t).length := by simp
      obtain ⟨hlt,hdvd,hn⟩ := closed_quotient hp chain
      exact classify_word budget (words_complete _ _ positive rfl) hlen hp
        (multiplier_bound_15 hp hlen budget hlt) (Nat.odd_iff.mp hx)
        (Nat.sub_pos_of_lt hlt) hdvd (hn ▸ nLarge)

/-- Exact classification for positive multipliers with a nontrivial ordinary
cycle of at most 17 steps. Both exceptional multipliers attain this bound or less. -/
theorem short_period_iff (x : ℕ) (hx : 0 < x) :
    (∃ n : ℕ, 1 < n ∧ Odd n ∧ ∃ T : ℕ, 0 < T ∧ T ≤ 17 ∧ (step x)^[T] n = n) ↔
      x = 5 ∨ x = 181 := by
  constructor
  · rintro ⟨n,hn,ho,T,hp,lim,hit⟩
    by_cases odd : Odd x
    · obtain ⟨w,hpos,chain,ht⟩ := extract_word x odd T n n ho ho hit
      cases w with
      | nil => simp at ht; omega
      | cons a t =>
        cases t with
        | nil => have e := singleton_returns_one chain; omega
        | cons b t =>
          apply classify_halvings odd hn (by simp) hpos chain
          simp only [List.length_cons] at ht
          omega
    · have even : Even x := Nat.even_iff.mpr (by have := Nat.odd_iff.not.mp odd; omega)
      exact False.elim (even_no_cycle x even hx ⟨n,hn,ho,T,hp,hit⟩)
  · rintro (rfl|rfl)
    · exact ⟨3, by decide, by decide, 7, by decide, by decide, displayed_cycles.1⟩
    · exact ⟨27, by decide, by decide, 17, by decide, by decide, displayed_cycles.2.2.2.1⟩

end OMA.CollatzCycleFormula

#print axioms OMA.CollatzCycleFormula.short_period_iff

#print axioms OMA.CollatzCycleFormula.classify_word
#print axioms OMA.CollatzCycleFormula.classify_halvings
