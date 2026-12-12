import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R2

-- Credit: @rautej1
-- Statement by @Mapika. The parent dimension split is by @bigdegenenergy.
namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R2_H2_R1

open Finset Matrix

/-- Parallel lines that meet every coordinate hyperplane arrangement.
At equality the intersection parameters form a permutation of the field
on each unobstructed line. Interpolation tests the slopes even when
some of the parallel lines lie in coordinate hyperplanes. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (I : Type) [Fintype I]
    (u v w : I → F), (∀ i, u i = 0 → w i ≠ 0) →
    (∀ t s : F, ∃ i, w i + t * v i = s * u i) →
    let S := univ.filter (fun i => u i ≠ 0)
    let T := univ.filter (fun i => u i = 0 ∧ v i ≠ 0)
    Fintype.card F ≤ S.card ∧
      (S.card = Fintype.card F → ∀ r : ℕ, 0 < r → r + T.card < Fintype.card F →
        ∑ i ∈ S, (v i / u i) ^ r = 0)

open Polynomial in
theorem interpolate {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset I) (D : Finset F) (a b : I → F)
    (hs : S.card = Fintype.card F)
    (h : ∀ t ∈ D, ∀ s : F, ∃ i ∈ S, a i + b i * t = s)
    (r : ℕ) (hr : 0 < r) (hd : r < D.card) :
    ∑ i ∈ S, (b i)^r = 0 := by
  let L : I → F[X] := fun i => C (a i) + C (b i) * X
  have deg (i) : (L i).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  let P := (∑ i ∈ S, (L i)^r) - C (∑ y : F, y^r)
  have pd : P.natDegree ≤ r := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left r (deg i))
  have hz : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P D _ (pd.trans_lt hd)
    intro t ht
    let f := fun i => a i + b i * t
    have bij : S.image f = univ := eq_univ_of_forall fun s => mem_image.mpr (h t ht s)
    have inj : Set.InjOn f S := card_image_iff.mp (by rw [bij, card_univ, hs])
    unfold P
    rw [eval_sub, eval_C, eval_finsetSum, sub_eq_zero]
    simp only [L, eval_pow, eval_add, eval_C, eval_mul, eval_X]
    exact (sum_image (f := fun y : F => y^r) inj).symm.trans (by rw [bij])
  have ce (i) : ((L i)^r).coeff r = b i ^ r := by
    have p := coeff_pow_of_natDegree_le (m := r) (deg i)
    rw [mul_one] at p
    rw [p]
    simp [L]
  have htop := congrArg (fun Q : F[X] => Q.coeff r) hz
  simpa only [P, coeff_sub, finsetSum_coeff, ce, coeff_C_of_ne_zero hr.ne', sub_zero, coeff_zero] using htop

theorem affine_cover : H1 := by
  intro F _ _ _ I _ u v w hw cover S T
  let bad := T.image (fun i => -w i / v i)
  let D := univ \ bad
  have avoid (t : F) (ht : t ∈ D) (s : F) :
      ∃ i ∈ S, w i / u i + v i / u i * t = s := by
    obtain ⟨i, hi⟩ := cover t s
    have hu : u i ≠ 0 := by
      intro he
      rw [he, mul_zero] at hi
      have hv : v i ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hi
        exact hw i he hi
      apply (mem_sdiff.mp ht).2
      refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he, hv⟩, ?_⟩
      exact (div_eq_iff hv).mpr (by linear_combination -hi)
    refine ⟨i, mem_filter.mpr ⟨mem_univ _, hu⟩, ?_⟩
    field_simp
    linear_combination hi
  have zero : (0 : F) ∈ D := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hb
    obtain ⟨i, hi, he⟩ := mem_image.mp hb
    obtain ⟨_, hu, hv⟩ := mem_filter.mp hi
    exact div_ne_zero (neg_ne_zero.mpr (hw i hu)) hv he
  constructor
  · have eq : S.image (fun i => w i / u i + v i / u i * 0) = univ :=
      eq_univ_of_forall fun s => mem_image.mpr (avoid 0 zero s)
    exact (show Fintype.card F = (S.image (fun i => w i / u i + v i / u i * 0)).card by
      rw [eq, card_univ]).le.trans card_image_le
  · intro hs r hr hb
    apply interpolate S D (fun i => w i / u i) (fun i => v i / u i) hs avoid r hr
    have hbad : bad.card ≤ T.card := card_image_le
    rw [show D = univ \ bad from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    omega

open MvPolynomial

/-- A homogeneous test for an arbitrary family of directions. Keep only the
coordinates seen by some direction. An affine translate vanishing on the
entire parameter grid forces all bounded top coefficients to vanish. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (I : Type) [Fintype I]
    (k : ℕ) (u : Fin k → I → F) (w : I → F),
    let S := univ.filter (fun i => ∃ j, u j i ≠ 0)
    (∀ i, i ∉ S → w i ≠ 0) →
    (∀ t : Fin k → F, ∃ i, (∑ j, u j i * t j) + w i = 0) →
    ∀ d : Fin k →₀ ℕ, d.degree = S.card → (∀ j, d j < Fintype.card F) →
      coeff d (∏ i ∈ S, ∑ j, C (u j i) * X j) = 0

theorem product_bound {F I J : Type} [Field F] (S : Finset I)
    (L : I → MvPolynomial J F) (hL : ∀ i, (L i).totalDegree ≤ 1) :
    (∏ i ∈ S, L i).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd S L).trans ?_
  simpa using sum_le_sum (s := S) (f := fun i => (L i).totalDegree)
    (g := fun _ => 1) (fun i _ => hL i)

theorem top_shift {F I J : Type} [Field F] [DecidableEq I] (S : Finset I)
    (L : I → MvPolynomial J F) (w : I → F) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (d : J →₀ ℕ) (hd : d.degree = S.card) :
    coeff d (∏ i ∈ S, (L i + C (w i))) = coeff d (∏ i ∈ S, L i) := by
  rw [Finset.prod_add L (fun i => C (w i)), MvPolynomial.coeff_sum,
    sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))]
  · simp
  · intro T hT hn
    have hl := card_lt_card (show T ⊂ S from
      Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT, hn⟩)
    apply coeff_eq_zero_of_totalDegree_lt
    rw [← Finsupp.degree_apply, hd]
    have hc : (∏ i ∈ S \ T, (C (w i) : MvPolynomial J F)).totalDegree = 0 := by
      rw [← map_prod, totalDegree_C]
    exact lt_of_le_of_lt (totalDegree_mul _ _) (by
      rw [hc, add_zero]
      exact lt_of_le_of_lt (product_bound T L hL) hl)

theorem grid_cover : H2 := by
  intro F _ _ _ I _ k u w S hw h d hd hb
  classical
  let L : I → MvPolynomial (Fin k) F := fun i => ∑ j, C (u j i) * X j
  have hL (i) : (L i).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]
  let P := ∏ i ∈ S, (L i + C (w i))
  change coeff d (∏ i ∈ S, L i) = 0
  rw [← top_shift S L w hL d hd]
  by_contra hn
  have hdeg : P.totalDegree = d.degree := by
    refine le_antisymm ?_ (le_of_not_gt fun hlt => hn (coeff_eq_zero_of_totalDegree_lt hlt))
    rw [hd]
    apply product_bound
    intro i
    exact (totalDegree_add _ _).trans (max_le (hL i) (by rw [totalDegree_C]; decide))
  obtain ⟨t, _, ht⟩ := combinatorial_nullstellensatz_exists_eval_nonzero P d hn hdeg
    (fun _ => univ) (by simpa using hb)
  obtain ⟨i, hi⟩ := h t
  have hm : i ∈ S := by
    by_contra he
    have hzero (j) : u j i = 0 := by
      by_contra hji
      exact he (mem_filter.mpr ⟨mem_univ _, j, hji⟩)
    exact hw i he (by simpa [hzero] using hi)
  apply ht
  unfold P
  rw [map_prod]
  apply prod_eq_zero hm
  simpa only [L, map_add, map_sum, map_mul, eval_C, eval_X] using hi

/-- Given any nonzero direction u, some nonsingular minor deletes
one active input and one active output of the direction. -/
theorem pivot {F : Type} [Field F] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (hA : IsUnit A.det)
    (u : Fin (n+1) → F) (hu : u ≠ 0) :
    ∃ i j, u j ≠ 0 ∧ (A *ᵥ u) i ≠ 0 ∧
      IsUnit (A.submatrix i.succAbove j.succAbove).det := by
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hu
  have he : A.adjugate *ᵥ (A *ᵥ u) = A.det • u := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hsum : ∑ i, A.adjugate j i * (A *ᵥ u) i ≠ 0 := by
    change (A.adjugate *ᵥ (A *ᵥ u)) j ≠ 0
    rw [he]
    exact mul_ne_zero hA.ne_zero hj
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨i, j, hj, right_ne_zero_of_mul hi, isUnit_iff_ne_zero.mpr ?_⟩
  have h := left_ne_zero_of_mul hi
  rw [adjugate_fin_succ_eq_det_submatrix] at h
  exact right_ne_zero_of_mul h

/-- Solve precisely what the chosen line cannot change. -/
theorem anchor {F : Type} [Field F] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (hA : IsUnit A.det)
    (ih : ∀ B : Matrix (Fin n) (Fin n) F, IsUnit B.det →
      ∃ x : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, (B *ᵥ x) i ≠ 0))
    (u : Fin (n+1) → F) (hu : u ≠ 0) :
    ∃ w : Fin (n+1) → F, (∀ j, u j = 0 → w j ≠ 0) ∧
      (∀ i, (A *ᵥ u) i = 0 → (A *ᵥ w) i ≠ 0) := by
  obtain ⟨i,j,hj,hi,hd⟩ := pivot A hA u hu
  obtain ⟨x,hx,hy⟩ := ih _ hd
  let w : Fin (n+1) → F := j.insertNth 0 x
  refine ⟨w, ?_, ?_⟩
  · intro l hl
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show l ≠ j by rintro rfl; contradiction)
    simpa only [w, Fin.insertNth_apply_succAbove] using hx k
  · intro l hl
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show l ≠ i by rintro rfl; contradiction)
    change ∑ z, A (i.succAbove k) z * w z ≠ 0
    rw [Fin.sum_univ_succAbove _ j]
    simp only [w, Fin.insertNth_apply_same, mul_zero, zero_add, Fin.insertNth_apply_succAbove]
    exact hy k

/-- Only graphs of linear maps with large minimum Hamming weight
and constrained directional moments at every critical word, together
with a truncated polynomial test on every family of directions remain. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], 4 ≤ Fintype.card F →
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
      (∀ u : Fin n → F, u ≠ 0 → ∀ v : Fin n → F,
        let a := Sum.elim u (A *ᵥ u)
        let b := Sum.elim v (A *ᵥ v)
        let S := univ.filter (fun i => a i ≠ 0)
        let T := univ.filter (fun i => a i = 0 ∧ b i ≠ 0)
        Fintype.card F ≤ S.card ∧
          (S.card = Fintype.card F → ∀ r : ℕ, 0 < r → r + T.card < Fintype.card F →
             ∑ i ∈ S, (b i / a i) ^ r = 0)) →
      (∀ (k : ℕ) (u : Fin k → Fin n → F), (∃ j, u j ≠ 0) →
        let a := fun j => Sum.elim (u j) (A *ᵥ u j)
        let S := univ.filter (fun i => ∃ j, a j i ≠ 0)
        ∀ d : Fin k →₀ ℕ, d.degree = S.card → (∀ j, d j < Fintype.card F) →
          coeff d (∏ i ∈ S, ∑ j, C (a j i) * X j) = 0) →
      ∃ x : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, (A *ᵥ x) i ≠ 0)

theorem reduce (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : 4 ≤ Fintype.card F)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det) :
    ∃ x : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, (A *ᵥ x) i ≠ 0) := by
  induction n with
  | zero => exact ⟨0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    by_contra hbad
    apply hbad
    apply h₃ F hq _ A hA
    · intro u hu v
      obtain ⟨w, hw, hw'⟩ := anchor A hA ih u hu
      refine h₁ F (Fin (n+1) ⊕ Fin (n+1)) (Sum.elim u (A *ᵥ u))
        (Sum.elim v (A *ᵥ v)) (Sum.elim w (A *ᵥ w)) ?_ ?_
      · rintro (j|i)
        · exact hw j
        · exact hw' i
      · intro t s
        by_contra! h
        refine hbad ⟨w + t • v - s • u, ?_, ?_⟩
        · intro j
          exact sub_ne_zero.mpr (h (.inl j))
        · intro i
          rw [mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul]
          exact sub_ne_zero.mpr (h (.inr i))
    · rintro k u ⟨j,hj⟩
      obtain ⟨w, hw, hw'⟩ := anchor A hA ih (u j) hj
      refine h₂ F (Fin (n+1) ⊕ Fin (n+1)) k (fun l => Sum.elim (u l) (A *ᵥ u l))
        (Sum.elim w (A *ᵥ w)) ?_ ?_
      · rintro (p|p) hp
        · apply hw
          by_contra hn
          exact hp (mem_filter.mpr ⟨mem_univ _, j, hn⟩)
        · apply hw'
          by_contra hn
          exact hp (mem_filter.mpr ⟨mem_univ _, j, hn⟩)
      · intro t
        by_contra! h
        refine hbad ⟨(∑ l, t l • u l) + w, ?_, ?_⟩
        · intro p
          simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Sum.elim_inl, mul_comm] using h (.inl p)
        · intro p
          rw [mulVec_add, mulVec_sum]
          simpa only [mulVec_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Sum.elim_inr, mul_comm] using h (.inr p)

theorem main : H1 → H2 → H3 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R2.H2 := by
  intro h₁ h₂ h₃ F _ _ hq n _ A hA
  classical
  obtain ⟨x, hx, hy⟩ := reduce h₁ h₂ h₃ F hq n A hA
  exact ⟨x, A *ᵥ x, hx, hy, rfl⟩

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R2_H2_R1

