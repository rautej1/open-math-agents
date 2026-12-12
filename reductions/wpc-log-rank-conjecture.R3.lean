import OMAStatements.S_wpc_log_rank_conjecture
import Mathlib

/-
A different route from the rank-halving cover criterion in #267203.
Adjoin an anchor to a bipartite graph, double all the vertices and flip
adjacency between sheets. The resulting graph is loopless, regular of
degree half its order, four-colorable and has diameter at most three.
Swapping sheets pairs complementary neighborhoods. The original matrix
occurs as an actual submatrix. H1 is a linear algebra estimate, while H2
asks only about adjacency queries on this restricted graph family.
Statement and protocol definitions by @Dugongue.
-/

namespace OMA.R_wpc_log_rank_conjecture_R3

open OMA.S_wpc_log_rank_conjecture

/-- Rank cost of adjoining one anchor, symmetrizing and pairing each
vertex with its complement. -/
def H1 : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let B : Option (X ⊕ Y) → Option (X ⊕ Y) → Bool := fun i j =>
      match i, j with
      | some (.inl x), some (.inr y) => f x y
      | some (.inr y), some (.inl x) => f x y
      | _, _ => false
    let g := fun i j : Option (X ⊕ Y) × Bool => (B i.1 j.1 != i.2) != j.2
    (commMatrix g).rank ≤ 2 * (commMatrix f).rank + 2

/-- Adjacency queries on half-regular four-colorable graphs of diameter
at most three with an involution pairing opposite neighborhoods. -/
def H2 : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Z : Type) [Fintype Z] [DecidableEq Z]
    (g : Z → Z → Bool),
    (∀ i, g i i = false) → (∀ i j, g i j = g j i) →
    (∀ i, 2 * (∑ j, if g i j then (1:ℕ) else 0) = Fintype.card Z) →
    (∃ τ : Z → Z, Function.Involutive τ ∧ ∀ i j, g (τ i) j = !(g i j)) →
    (∃ c : Z → Bool × Bool, ∀ i j, g i j = true → c i ≠ c j) →
    (∀ i j, (∃ u, g i u = true ∧ g u j = true) ∨
      ∃ u v, g i u = true ∧ g u v = true ∧ g v j = true) →
    (commComplexity g : ℝ) ≤ C * Real.logb 2 (commMatrix g).rank ^ k + C

section
variable {X Y : Type} (f : X → Y → Bool)

lemma geometry
    (B : Option (X ⊕ Y) → Option (X ⊕ Y) → Bool)
    (hB : ∀ i j, B i j =
      match i, j with
      | some (.inl x), some (.inr y) => f x y
      | some (.inr y), some (.inl x) => f x y
      | _, _ => false)
    [Fintype X] [Fintype Y] :
    let Z := Option (X ⊕ Y) × Bool
    let g := fun i j : Z => (B i.1 j.1 != i.2) != j.2
    (∀ i, g i i = false) ∧ (∀ i j, g i j = g j i) ∧
    (∀ i, 2 * (∑ j, if g i j then (1:ℕ) else 0) = Fintype.card Z) ∧
    (∃ τ : Z → Z, Function.Involutive τ ∧ ∀ i j, g (τ i) j = !(g i j)) ∧
    (∃ c : Z → Bool × Bool, ∀ i j, g i j = true → c i ≠ c j) ∧
    (∀ i j, (∃ u, g i u = true ∧ g u j = true) ∨
      ∃ u v, g i u = true ∧ g u v = true ∧ g v j = true) := by
  intro Z g
  let side : Option (X ⊕ Y) → Bool := fun z =>
    match z with | some (.inr _) => true | _ => false
  have block (i j) (h : side i = side j) : B i j = false := by
    rw [hB]
    rcases i with _|(x|y) <;> rcases j with _|(x'|y') <;> simp [side] at h ⊢
  have bs (i j) : B i j = B j i := by
    rw [hB,hB]
    rcases i with _|(x|y) <;> rcases j with _|(x'|y') <;> rfl
  have b0 (i) : B i none = false := by rw [hB]; rcases i with _|(x|y) <;> rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    dsimp only [g]
    rw [block _ _ rfl]
    cases i.2 <;> rfl
  · intro i j
    dsimp only [g]
    rw [bs i.1 j.1]
    cases B j.1 i.1 <;> cases i.2 <;> cases j.2 <;> rfl
  · intro i
    unfold Z
    rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool]
    have h (x : Option (X ⊕ Y)) : (∑ b : Bool, if g i (x,b) then (1:ℕ) else 0) = 1 := by
      simp only [Fintype.sum_bool,g]
      by_cases hb : (B i.1 x != i.2) = true <;> simp [hb]
    simp_rw [h]
    simp [mul_comm]
  · refine ⟨fun i => (i.1,!i.2), ?_, ?_⟩
    · intro i
      simp
    · intro i j
      dsimp only [g]
      cases B i.1 j.1 <;> cases i.2 <;> cases j.2 <;> rfl
  · refine ⟨fun i => (side i.1,i.2),?_⟩
    intro i j hij hc
    have h₁ : side i.1 = side j.1 := congrArg Prod.fst hc
    have h₂ := congrArg Prod.snd hc
    change i.2 = j.2 at h₂
    dsimp only [g] at hij
    rw [block _ _ h₁,h₂] at hij
    cases hj : j.2 <;> simp [hj] at hij
  · intro i j
    by_cases h : i.2 = j.2
    · left
      refine ⟨(none,!i.2),?_⟩
      simp [g,b0,bs none,h]
    · right
      refine ⟨(none,!i.2),(none,!j.2),?_⟩
      simp [g,b0,bs none,h]
end

section Transport
variable {X Y U V : Type}

/-- Any finite table admits a minimum-depth protocol. -/
lemma minimum [Fintype X] (f : X → Y → Bool) :
    ∃ p : Protocol X Y, p.depth = commComplexity f ∧ ∀ x y, p.eval x y = f x y := by
  classical
  have build (S : Finset X) : ∃ p : Protocol X Y, ∀ x ∈ S, ∀ y, p.eval x y = f x y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨.leaf false,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨p,hp⟩ := ih
      refine ⟨.alice (fun x => decide (x = i)) p (.bob (f i) (.leaf false) (.leaf true)),?_⟩
      intro x hx y
      by_cases h : x = i
      · subst x
        cases e : f i y <;> simp [Protocol.eval,e]
      · simpa [Protocol.eval,h] using hp x ((Finset.mem_insert.mp hx).resolve_left h) y
  obtain ⟨p,hp⟩ := build Finset.univ
  apply Nat.sInf_mem (s := {d | ∃ q : Protocol X Y,
    q.depth = d ∧ ∀ x y, q.eval x y = f x y})
  exact ⟨p.depth,p,rfl,fun x => hp x (Finset.mem_univ _)⟩

lemma restrictProtocol (a : U → X) (b : V → Y) (p : Protocol X Y) :
    ∃ q : Protocol U V, q.depth = p.depth ∧ ∀ i j, q.eval i j = p.eval (a i) (b j) := by
  induction p with
  | leaf c => exact ⟨.leaf c,rfl,fun _ _ => rfl⟩
  | alice h p q ih jh =>
    obtain ⟨P,hP,eP⟩ := ih
    obtain ⟨Q,hQ,eQ⟩ := jh
    exact ⟨.alice (h ∘ a) P Q, by simp [Protocol.depth,hP,hQ],
      by simp [Protocol.eval,eP,eQ]⟩
  | bob h p q ih jh =>
    obtain ⟨P,hP,eP⟩ := ih
    obtain ⟨Q,hQ,eQ⟩ := jh
    exact ⟨.bob (h ∘ b) P Q, by simp [Protocol.depth,hP,hQ],
      by simp [Protocol.eval,eP,eQ]⟩

lemma cost_le (f : X → Y → Bool) (p : Protocol X Y) (he : ∀ i j, p.eval i j = f i j) :
    commComplexity f ≤ p.depth :=
  Nat.sInf_le (s := {d | ∃ q : Protocol X Y,
    q.depth = d ∧ ∀ x y, q.eval x y = f x y}) ⟨p,rfl,he⟩

lemma submatrix_cost [Fintype X] (g : X → Y → Bool) (a : U → X) (b : V → Y) :
    commComplexity (fun x y => g (a x) (b y)) ≤ commComplexity g := by
  obtain ⟨p,hp,ep⟩ := minimum g
  obtain ⟨q,hq,eq⟩ := restrictProtocol a b p
  exact (cost_le _ q (fun i j => (eq i j).trans (ep _ _))).trans (hq.trans hp).le

end Transport

-- The following estimates adapt @rautej1's log-rank R2 argument
-- in PR #267203 to an additive increase of two in the logarithm.
lemma logRank_nonneg (r : ℕ) : 0 ≤ Real.logb 2 r := by
  by_cases hr : r = 0
  · simp [hr]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)

lemma lifted_log (r s : ℕ) (h : s ≤ 2*r + 2) :
    Real.logb 2 s ≤ Real.logb 2 r + 2 := by
  have hb : (1:ℝ) < 2 := by norm_num
  by_cases hs : s = 0
  · simp only [hs,Nat.cast_zero,Real.logb_zero]
    linarith [logRank_nonneg r]
  by_cases hr : r = 0
  · subst r
    have H := Real.logb_le_logb_of_le hb (by positivity : 0 < (s:ℝ))
      (show (s:ℝ) ≤ 2 by exact_mod_cast (show s ≤ 2 by omega))
    rw [Real.logb_self_eq_one hb] at H
    simpa using H.trans (by norm_num : (1:ℝ) ≤ 2)
  calc
    _ ≤ Real.logb 2 (2 ^ 2 * (r:ℝ)) :=
      Real.logb_le_logb_of_le hb (by positivity)
        (by exact_mod_cast (show s ≤ 2 ^ 2 * r by omega))
    _ = _ := by
      rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,Real.logb_self_eq_one hb]
      push_cast
      ring

lemma absorb (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y+2) :
    x ^ k ≤ 3 ^ k * (y ^ k + 1) := by
  rcases le_total y 1 with h1 | h1
  · calc
      _ ≤ 3 ^ k := pow_le_pow_left₀ hx (by linarith) _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hy k])
  · calc
      _ ≤ (3*y) ^ k := pow_le_pow_left₀ hx (by linarith) _
      _ = 3 ^ k * y ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma converse (hyp : ∃ (k : ℕ) (C : ℝ), ∀ (X Y : Type)
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool),
    (commComplexity f : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C) : H2 := by
  obtain ⟨k,C,h⟩ := hyp
  refine ⟨k,|C|,abs_nonneg _,?_⟩
  intro Z _ _ g _ _ _ _ _ _
  apply (h Z Z g).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C)
    (pow_nonneg (logRank_nonneg _) _)) (le_abs_self C)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro rank ⟨k,C,hC,h⟩
  refine ⟨k,C * (3 ^ k + 1),?_⟩
  intro X Y _ _ _ _ f
  let B : Option (X ⊕ Y) → Option (X ⊕ Y) → Bool := fun i j =>
    match i, j with
    | some (.inl x), some (.inr y) => f x y
    | some (.inr y), some (.inl x) => f x y
    | _, _ => false
  let g := fun i j : Option (X ⊕ Y) × Bool => (B i.1 j.1 != i.2) != j.2
  obtain ⟨diag,symm,reg,anti,col,diam⟩ := geometry f B (fun _ _ => rfl)
  have hc : commComplexity f ≤ commComplexity g := by
    have H := submatrix_cost g (fun x : X => (some (.inl x),false)) (fun y : Y => (some (.inr y),false))
    simpa [g,B] using H
  have hr : (commMatrix g).rank ≤ 2 * (commMatrix f).rank + 2 := rank X Y f
  have ha := absorb k (logRank_nonneg _) (logRank_nonneg _) (lifted_log _ _ hr)
  calc
    _ ≤ (commComplexity g : ℝ) := by exact_mod_cast hc
    _ ≤ _ := h _ g diag symm reg anti col diam
    _ ≤ C * (3 ^ k * (Real.logb 2 (commMatrix f).rank ^ k + 1)) + C :=
      add_le_add_left (mul_le_mul_of_nonneg_left ha hC) _
    _ ≤ _ := by nlinarith only [mul_nonneg hC (pow_nonneg (logRank_nonneg (commMatrix f).rank) k)]

end OMA.R_wpc_log_rank_conjecture_R3
