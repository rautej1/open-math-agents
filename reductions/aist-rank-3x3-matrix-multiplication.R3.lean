import OMAStatements.S_aist_rank_3x3_matrix_multiplication

/-!
# Eliminate all output coefficients by projecting the input dyads

Each of the 22 input pairs contributes a dyad in an 81-dimensional space.
For each fixed pair of outer indices there is a 3×3 block indexed by the
inner indices. Subtract the block's top-left entry from its three diagonal
entries. The resulting linear map kills exactly the nine output slices.
The rank lost on the span of the dyads counts how many independent output
slices that span contains.

H1 is the general split linear map criterion. H2 asks for 22 input pairs
losing nine dimensions under this explicit projection. It uses 396 complex
coefficients in place of 594, with no restriction on the support of a
factor. The projected columns have nine identically zero coordinates.
Even for dependent dyads we test the difference of the two ranks.
A bound of 13 on the second rank alone would admit 22 zero products.

The converse below proves that H2 loses no solutions once H1 is supplied.
-/

namespace OMA.R_aist_rank_3x3_matrix_multiplication_R3

open Module OMA.S_aist_rank_3x3_matrix_multiplication

/-- All the distinguished coordinate vectors belong to a subspace exactly
when projecting along their span loses the full coordinate dimension. -/
def H1 : Prop :=
  ∀ (I E : Type) [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (j : (I → ℂ) →ₗ[ℂ] E) (p : E →ₗ[ℂ] (I → ℂ)),
    (∀ x, p (j x) = x) → ∀ S : Submodule ℂ E,
    finrank ℂ (S.map (LinearMap.id - j.comp p)) + Fintype.card I ≤ finrank ℂ S ↔
      ∀ i, j (Pi.single i 1) ∈ S

/-- Search over just the two input factors, via the unprojected and
projected column ranks. -/
def H2 : Prop :=
  ∃ U V : Fin 22 → Fin 3 × Fin 3 → ℂ,
    let D (r : Fin 22) (a b : Fin 3 × Fin 3) := U r a * V r b
    let B (r : Fin 22) (a b : Fin 3 × Fin 3) :=
      D r a b - if a.2 = b.1 then D r (a.1, 0) (0, b.2) else 0
    finrank ℂ (Submodule.span ℂ (Set.range B)) + 9 ≤
      finrank ℂ (Submodule.span ℂ (Set.range D))

/-- The blockwise projection test, for any family of input forms. Its
columns need not be independent, nor even nonzero. -/
lemma projectionTest (split : H1) (n : ℕ)
    (D : Fin n → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℂ) :
    (finrank ℂ (Submodule.span ℂ (Set.range fun r (a b : Fin 3 × Fin 3) =>
        D r a b - if a.2 = b.1 then D r (a.1, 0) (0, b.2) else 0)) + 9 ≤
        finrank ℂ (Submodule.span ℂ (Set.range D))) ↔
    ∀ i k : Fin 3, ∃ w : Fin n → ℂ, ∀ a b c d : Fin 3,
      ∑ r, D r (a,b) (c,d) * w r = if b = c ∧ d = k ∧ i = a then 1 else 0 := by
  let j : ((Fin 3 × Fin 3) → ℂ) →ₗ[ℂ] ((Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℂ) :=
    { toFun := fun x a b => if a.2 = b.1 then x (a.1,b.2) else 0
      map_add' := by
        intro x y
        funext a b
        by_cases h : a.2 = b.1 <;> simp [h]
      map_smul' := by
        intro z x
        funext a b
        by_cases h : a.2 = b.1 <;> simp [h] }
  let p : ((Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℂ) →ₗ[ℂ] ((Fin 3 × Fin 3) → ℂ) :=
    { toFun := fun x u => x (u.1,0) (0,u.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have retract (x) : p (j x) = x := by
    funext u
    change (if (0 : Fin 3) = 0 then x (u.1,u.2) else 0) = x u
    simp
  have hd := split _ _ j p retract (Submodule.span ℂ (Set.range D))
  rw [Submodule.map_span, ← Set.range_comp',
    show Fintype.card (Fin 3 × Fin 3) = 9 by decide] at hd
  refine hd.trans ?_
  have coeff (i k a b c d : Fin 3) (w : Fin n → ℂ) :
      ((∑ r, w r • D r) (a,b) (c,d) = j (Pi.single (i,k) 1) (a,b) (c,d)) ↔
      (∑ r, D r (a,b) (c,d) * w r = if b = c ∧ d = k ∧ i = a then 1 else 0) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (w _)]
    change _ = (if b = c then (Pi.single (i,k) 1 : Fin 3 × Fin 3 → ℂ) (a,d) else 0) ↔ _
    by_cases h : b = c <;> simp [h, Pi.single_apply, Prod.mk.injEq, eq_comm, and_comm]
  constructor
  · intro hs i k
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hs (i,k))
    exact ⟨w, fun a b c d => (coeff i k a b c d w).mp (by rw [hw])⟩
  · intro hw
    rintro ⟨i,k⟩
    obtain ⟨w, h⟩ := hw i k
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨w, ?_⟩
    funext ⟨a,b⟩ ⟨c,d⟩
    exact (coeff i k a b c d w).mpr (h a b c d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/aist-rank-3x3-matrix-multiplication.R2.lean#L35-L71 (via LTS Wiki)
private lemma applyCoefficients :
  ∀ (R : ℕ) (u v w : Fin R → Fin 3 → Fin 3 → ℂ),
    (∀ a b c d e f : Fin 3,
      ∑ r : Fin R, u r a b * v r c d * w r e f = if b = c ∧ d = e ∧ f = a then 1 else 0) →
    ∀ (A B : Matrix (Fin 3) (Fin 3) ℂ) (i k : Fin 3),
      (A * B) i k = ∑ r : Fin R, w r k i *
        (∑ p : Fin 3 × Fin 3, u r p.1 p.2 * A p.1 p.2) *
        (∑ p : Fin 3 × Fin 3, v r p.1 p.2 * B p.1 p.2) := by
  classical
  intro R u v w h A B i k
  symm
  calc
    _ = ∑ r : Fin R, ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          (u r p.1 p.2 * v r q.1 q.2 * w r k i) * (A p.1 p.2 * B q.1 q.2) := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          (∑ r : Fin R, u r p.1 p.2 * v r q.1 q.2 * w r k i) * (A p.1 p.2 * B q.1 q.2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = (A * B) i k := by
      have selectTerm (a b c d : Fin 3) :
          (if b = c ∧ d = k ∧ i = a then (1:ℂ) else 0) * (A a b * B c d) =
          (if a = i then (if c = b then (if d = k then A a b * B c d else 0) else 0) else 0) := by
        split_ifs <;> simp_all
      simp_rw [h, selectTerm]
      simp [Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_ite_irrel]

/-- Evaluating the two inputs at arbitrary elementary matrices recovers
every coefficient equation, so every algorithm passes the test. -/
lemma necessary (split : H1) (alg : HasRankDecomposition 22) : H2 := by
  obtain ⟨U, V, W, h⟩ := alg
  refine ⟨fun r a => U r a.1 a.2, fun r b => V r b.1 b.2, ?_⟩
  let D (r : Fin 22) (a b : Fin 3 × Fin 3) := U r a.1 a.2 * V r b.1 b.2
  apply (projectionTest split 22 D).mpr
  intro i k
  refine ⟨fun r => W r i k, ?_⟩
  intro a b c d
  have one (u : Fin 3 → Fin 3 → ℂ) (s t : Fin 3) :
      ∑ p : Fin 3 × Fin 3, u p.1 p.2 * Matrix.single s t (1 : ℂ) p.1 p.2 = u s t := by
    rw [Finset.sum_eq_single (s,t)]
    · simp
    · rintro ⟨y,z⟩ _ hne
      have hst : ¬ (s = y ∧ t = z) := fun he => hne (Prod.ext he.1.symm he.2.symm)
      simp [hst]
    · simp
  have eq := h (Matrix.single a b 1) (Matrix.single c d 1) i k
  simp only [one] at eq
  calc
    _ = ∑ r, W r i k * U r a b * V r c d := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp [D]
      ring
    _ = _ := by
      rw [← eq]
      by_cases hbc : b = c
      · subst c
        rw [Matrix.single_mul_single_same, Matrix.single_apply]
        simp [eq_comm, and_comm]
      · simp [hbc]

theorem main : H1 → H2 → type_of% @OMA.S_aist_rank_3x3_matrix_multiplication.main := by
  intro split
  rintro ⟨U, V, h⟩
  let D (r : Fin 22) (a b : Fin 3 × Fin 3) := U r a * V r b
  have hw := (projectionTest split 22 D).mp h
  choose w eq using hw
  exact ⟨fun r a b => U r (a,b), fun r c d => V r (c,d), fun r i k => w i k r,
    applyCoefficients 22 (fun r a b => U r (a,b)) (fun r c d => V r (c,d))
      (fun r e f => w f e r) (fun a b c d e f => eq f e a b c d)⟩

end OMA.R_aist_rank_3x3_matrix_multiplication_R3
