import OMAReductions.R_minkowski_product_linear_forms_R2

/-!
# Minkowski product bounds by simultaneous projections

An obstruction of least dimension cannot have a proper coordinate projection
onto k rows whose columns lie in the integer span of k real vectors. This
condition concerns the rows jointly. It need not appear on any one row.
We adapt the integer basis, solve the two smaller inhomogeneous problems
in reverse block order, and multiply their sharp determinant bounds.
The upper off-diagonal block is completely arbitrary.

Credit to @MBimrose for the parent reduction, its integer row reduction,
and the one-dimensional rounding lemma used below.
-/

namespace OMA.R_minkowski_product_linear_forms_R2_H2_R1
open Matrix

/-- Rectangular column reduction, with no full-rank assumption.
    This integer ingredient is established in this file. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (V : Matrix (Fin k) (Fin (m+k)) ℤ),
    ∃ U : Matrix (Fin (m+k)) (Fin (m+k)) ℤ, IsUnit U.det ∧
      ∀ (i : Fin k) (j : Fin m), (V * U) i (Fin.castAdd k j) = 0

/-- The classical binary case, needed also for two-dimensional diagonal blocks. -/
def H2 : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ), A.det ≠ 0 → ∀ c : Fin 2 → ℝ,
    ∃ x : Fin 2 → ℤ, ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ 2

/-- Only lattices whose projection on *every* nonempty proper group of
    coordinates is nondiscrete. The subgroup is the integer span of the
    projected columns. Arbitrary covolume makes the bound homogeneous. -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 →
    (∀ m k : ℕ, 0 < m → 0 < k → ∀ e : Fin m ⊕ Fin k ≃ Fin n,
      ¬ DiscreteTopology (Submodule.span ℤ
        (Set.range fun j => fun i => A (e (.inr i)) j))) →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n

/- The imported parent R2 by @MBimrose supplies MPW3.row_reduce and
MPW3.det_of_last_row. The rectangular induction allows dependent rows. -/
theorem rectangular (m k : ℕ) (V : Matrix (Fin k) (Fin (m+k)) ℤ) :
    ∃ U : Matrix (Fin (m+k)) (Fin (m+k)) ℤ, IsUnit U.det ∧
      ∀ (i : Fin k) (j : Fin m), (V * U) i (Fin.castAdd k j) = 0 := by
  induction k with
  | zero => exact ⟨1, by simp, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨A, _, hA, kill, _⟩ := MPW3.row_reduce (m+k) (V (Fin.last k))
    have hlast (j : Fin (m+k)) : (V * A) (Fin.last k) j.castSucc = 0 := kill j
    let M : Matrix (Fin k) (Fin (m+k)) ℤ :=
      Matrix.of fun i j => (V * A) i.castSucc j.castSucc
    obtain ⟨B, hB, hMB⟩ := ih M
    -- Extend B by the identity on the last coordinate.
    let W : Matrix (Fin (m+k+1)) (Fin (m+k+1)) ℤ := Matrix.of fun i j =>
      Fin.lastCases (motive := fun _ => ℤ)
        (Fin.lastCases (motive := fun _ => ℤ) 1 (fun _ => 0) j)
        (fun a => Fin.lastCases (motive := fun _ => ℤ) 0 (fun b => B a b) j) i
    have hW (i j : Fin (m+k)) : W i.castSucc j.castSucc = B i j := by simp [W]
    have hz (j : Fin (m+k)) : W (Fin.last (m+k)) j.castSucc = 0 := by simp [W]
    have hdet : W.det = B.det := by
      rw [MPW3.det_of_last_row (m+k) W 1 hz (by simp [W]), one_mul]
      congr 1
      ext i j
      exact hW i j
    refine ⟨A * W, by rw [Matrix.det_mul, hdet]; exact hA.mul hB, ?_⟩
    intro i j
    have hj : Fin.castAdd (k+1) j = (Fin.castAdd k j).castSucc := rfl
    rw [← Matrix.mul_assoc, hj, Matrix.mul_apply, Fin.sum_univ_castSucc, hz, mul_zero, add_zero]
    simp only [hW]
    induction i using Fin.lastCases with
    | last => simp [hlast]
    | cast i => exact hMB i j

/-- A discrete coordinate projection is a full lattice in the projected
space. Express its generators in an integer basis. -/
lemma factor {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0)
    (r : Fin k → Fin n) (hr : Function.Injective r)
    (hd : DiscreteTopology (Submodule.span ℤ
      (Set.range fun j => fun i => A (r i) j))) :
    ∃ (D : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℤ),
      A.submatrix r id = D * V.map (Int.castRingHom ℝ) := by
  classical
  let v (j : Fin n) (i : Fin k) := A (r i) j
  let L := Submodule.span ℤ (Set.range v)
  have hl : DiscreteTopology L := hd
  have hv (j : Fin n) : v j ∈ L := Submodule.subset_span (Set.mem_range_self j)
  have ht : IsZLattice ℝ L := by
    constructor
    apply top_unique
    intro w _
    let z := Function.extend r w (0 : Fin n → ℝ)
    let y := A⁻¹ *ᵥ z
    have H : A *ᵥ y = z := by
      rw [show y = A⁻¹ *ᵥ z from rfl, mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha),
        one_mulVec]
    have hw : w = ∑ j, y j • v j := by
      ext i
      have h := congrFun H (r i)
      rw [show z (r i) = w i from hr.extend_apply w _ i] at h
      rw [← h, Finset.sum_apply]
      change (∑ j, A (r i) j * y j) = ∑ j, y j * A (r i) j
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hw]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (show v j ∈ (L : Set (Fin k → ℝ)) from hv j)))
  let b := IsZLattice.basis L
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i t => (b t).val i
  let V : Matrix (Fin k) (Fin n) ℤ := Matrix.of fun t j => b.repr ⟨v j,hv j⟩ t
  refine ⟨D,V,?_⟩
  ext i j
  have hb : ∑ t, V t j • (b t).val = v j := by
    have h := congrArg L.subtype (b.sum_repr (⟨v j,hv j⟩ : L))
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  change v j i = (D * V.map (Int.castRingHom ℝ)) i j
  rw [← hb, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (V t j) • (b t).val i = (b t).val i * (V t j : ℝ)
  rw [zsmul_eq_mul, mul_comm]

lemma lower_zero {m k : ℕ} (A : Matrix (Fin (m+k)) (Fin (m+k)) ℝ)
    (e : Fin m ⊕ Fin k ≃ Fin (m+k)) (D : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin (m+k)) ℤ) (U : Matrix (Fin (m+k)) (Fin (m+k)) ℤ)
    (he : A.submatrix (fun i => e (.inr i)) id = D * V.map (Int.castRingHom ℝ))
    (hz : ∀ i j, (V * U) i (Fin.castAdd k j) = 0) :
    ((A * U.map (Int.castRingHom ℝ)).submatrix e finSumFinEquiv).toBlocks₂₁ = 0 := by
  ext i j
  change (A * U.map (Int.castRingHom ℝ)) (e (.inr i)) (finSumFinEquiv (.inl j)) = 0
  rw [finSumFinEquiv_apply_left]
  change ((A.submatrix (fun t => e (.inr t)) id) * U.map (Int.castRingHom ℝ)) i
    (Fin.castAdd k j) = 0
  rw [he, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun t _ => by rw [Matrix.map_apply, hz, map_zero, mul_zero]

/-- A sharp product bound passes to an arbitrary upper block extension. -/
lemma glue {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (D : Matrix (Fin k) (Fin k) ℝ)
    (ha : ∀ c : Fin m → ℝ, ∃ x : Fin m → ℤ,
      ∏ i, |(A *ᵥ fun j => (x j : ℝ)) i - c i| ≤ |A.det| / 2 ^ m)
    (hd : ∀ c : Fin k → ℝ, ∃ x : Fin k → ℤ,
      ∏ i, |(D *ᵥ fun j => (x j : ℝ)) i - c i| ≤ |D.det| / 2 ^ k)
    (c : Fin m ⊕ Fin k → ℝ) :
    ∃ x : Fin m ⊕ Fin k → ℤ,
      ∏ i, |(fromBlocks A B 0 D *ᵥ fun j => (x j : ℝ)) i - c i| ≤
        |(fromBlocks A B 0 D).det| / 2 ^ (m + k) := by
  obtain ⟨y,hy⟩ := hd (c ∘ Sum.inr)
  let t := B *ᵥ fun j => (y j : ℝ)
  obtain ⟨x,hx⟩ := ha (fun i => c (.inl i) - t i)
  refine ⟨Sum.elim x y, ?_⟩
  rw [fromBlocks_mulVec, Fintype.prod_sum_type, det_fromBlocks_zero₂₁, abs_mul,
    pow_add, ← div_mul_div_comm, zero_mulVec, zero_add]
  refine mul_le_mul ?_ hy (Finset.prod_nonneg fun i _ => abs_nonneg _) (by positivity)
  change ∏ i, |((A *ᵥ fun j => (x j : ℝ)) i + t i) - c (.inl i)| ≤ _
  simpa only [sub_sub_eq_add_sub] using hx

/-- Pull a bound back through an integer change of variables, allowing
    different orderings on the row and column coordinates. -/
lemma pull {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (e f : ι ≃ Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℤ) (hu : IsUnit U.det)
    (c : Fin n → ℝ) (y : ι → ℤ)
    (hy : ∏ i, |(((A * U.map (Int.castRingHom ℝ)).submatrix e f) *ᵥ
      fun j => (y j : ℝ)) i - c (e i)| ≤
        |((A * U.map (Int.castRingHom ℝ)).submatrix e f).det| / 2 ^ n) :
    ∃ x : Fin n → ℤ, ∏ i, |(A *ᵥ fun j => (x j : ℝ)) i - c i| ≤ |A.det| / 2 ^ n := by
  refine ⟨U *ᵥ (y ∘ f.symm), ?_⟩
  have hc : (fun j => ((U *ᵥ (y ∘ f.symm)) j : ℝ)) =
      U.map (Int.castRingHom ℝ) *ᵥ ((fun j => (y j : ℝ)) ∘ f.symm) := by
    funext j
    exact RingHom.map_mulVec (Int.castRingHom ℝ) U (y ∘ f.symm) j
  have hd : |(U.map (Int.castRingHom ℝ)).det| = 1 := by
    have h : (U.map (Int.castRingHom ℝ)).det = (U.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det U).symm
    rw [h]
    rcases Int.isUnit_iff.mp hu with H | H <;> simp [H]
  rw [abs_det_submatrix_equiv_equiv, det_mul, abs_mul, hd, mul_one, submatrix_mulVec_equiv] at hy
  rw [hc, mulVec_mulVec, ← e.prod_comp]
  exact hy

theorem h1_proved : H1 := rectangular

/-- A discrete coordinate projection forces a strict drop in dimension
    on both sides of the resulting triangular system. -/
theorem by_dimension (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0)
    (c : Fin n → ℝ) :
    ∃ x : Fin n → ℤ, ∏ i, |(A *ᵥ fun j => (x j : ℝ)) i - c i| ≤ |A.det| / 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      exact OMA.R_minkowski_product_linear_forms_R2.R2aux.round_one A ha c
    by_cases htwo : n = 2
    · subst n
      exact h2 A ha c
    by_cases hs : ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ ∃ e : Fin m ⊕ Fin k ≃ Fin n,
        DiscreteTopology (Submodule.span ℤ (Set.range fun j => fun i => A (e (.inr i)) j))
    · obtain ⟨m,k,hm,hk,e,hd⟩ := hs
      have he : m + k = n := by simpa using Fintype.card_congr e
      subst n
      obtain ⟨D,V,hv⟩ := factor A ha (fun i => e (.inr i))
        (e.injective.comp Sum.inr_injective) hd
      obtain ⟨U,hu,hz⟩ := h1 m k V
      let B := (A * U.map (Int.castRingHom ℝ)).submatrix e finSumFinEquiv
      have heq : fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ 0 B.toBlocks₂₂ = B := by
        have h0 : B.toBlocks₂₁ = 0 := lower_zero A e D V U hv hz
        rw [← h0, fromBlocks_toBlocks]
      have hB : B.det ≠ 0 := by
        apply abs_ne_zero.mp
        unfold B
        rw [abs_det_submatrix_equiv_equiv, det_mul]
        apply abs_ne_zero.mpr
        refine mul_ne_zero ha ?_
        have hcast : (U.map (Int.castRingHom ℝ)).det = (U.det : ℝ) :=
          ((Int.castRingHom ℝ).map_det U).symm
        rw [hcast]
        exact_mod_cast hu.ne_zero
      have hne : B.toBlocks₁₁.det ≠ 0 ∧ B.toBlocks₂₂.det ≠ 0 := by
        have hdet := congrArg Matrix.det heq
        rw [det_fromBlocks_zero₂₁] at hdet
        rw [← hdet] at hB
        exact mul_ne_zero_iff.mp hB
      obtain ⟨y,hy⟩ := glue B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₂
        (ih m (by omega) hm _ hne.1) (ih k (by omega) hk _ hne.2) (c ∘ e)
      rw [heq] at hy
      exact pull e finSumFinEquiv A U hu c y hy
    · exact h3 n (by omega) A ha (fun m k hm hk e hd => hs ⟨m,k,hm,hk,e,hd⟩) c

theorem main : H1 → H2 → H3 → OMA.R_minkowski_product_linear_forms_R2.H2 := by
  intro h1 h2 h3 n hn A ha _ c
  have hnz : A.det ≠ 0 := abs_ne_zero.mp (by rw [ha]; exact one_ne_zero)
  have hc := by_dimension h1 h2 h3 n (by omega) A hnz c
  rw [ha] at hc
  exact hc

end OMA.R_minkowski_product_linear_forms_R2_H2_R1

