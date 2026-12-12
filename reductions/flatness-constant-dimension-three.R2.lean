import OMAStatements.S_flatness_constant_dimension_three

-- Reduction flatness-constant-dimension-three.R2
-- Credit: @rautej1

/-!
A finite rational test for the three-dimensional flatness bound.

Suppose a hollow body violates the bound in every lattice direction.
Pick a rational interior frame of side r. Any short direction u would
have |u k| r ≤ 4 in each coordinate, so only finitely many u need be
considered. For each one, retain two rational interior points witnessing
a strict violation.

Separate this finite sample from every lattice point in a bounding cube
by rational linear inequalities. Moving one plane outward at a time
either removes a cut or gives it an integer contact point strictly below
all other planes. Two contacts of the same parity would have a forbidden
integer midpoint. Thus at most eight cuts suffice.

H1 is the moving-plane lemma, proved here independently of dimension.
H2 is an arithmetic question on finite data. Only the slopes at the
listed contacts matter. Its final disjunction tests the exact irrational
threshold using rational arithmetic.
-/

namespace OMA.R_flatness_constant_dimension_three_R2

open Set
open OMA.S_flatness_constant_dimension_three

def H1 : Prop :=
  ∀ (α : Type) (S : Finset α) (F : α → α → ℚ),
    ∃ (I : Finset α) (w : α → α), I ⊆ S ∧
      (∀ i ∈ I, w i ∈ S ∧ F i i ≤ F i (w i)) ∧
      (∀ j ∈ I, ∀ i ∈ I, i ≠ j → F i (w j) < F i (w i)) ∧
      (∀ z ∈ S, ∃ i ∈ I, F i (w i) ≤ F i z)

/-- Move the planes indexed by T one at a time. Once chosen, a contact point
survives later moves because every remaining open halfspace can only grow. -/
theorem finite_contacts : H1 := by
  classical
  intro α S F
  have move (T : Finset α) :
      ∃ (I : Finset α) (w : α → α), I ⊆ S ∧
        (∀ i ∈ I, w i ∈ S ∧ F i i ≤ F i (w i)) ∧
        (∀ j ∈ I, j ∈ T → ∀ i ∈ I, i ≠ j → F i (w j) < F i (w i)) ∧
        (∀ z ∈ S, ∃ i ∈ I, F i (w i) ≤ F i z) := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨S, id, Finset.Subset.rfl, fun i hi => ⟨hi, le_rfl⟩,
        fun j _ hj => (Finset.notMem_empty j hj).elim, fun z hz => ⟨z, hz, le_rfl⟩⟩
    | @insert a T ha ih =>
      obtain ⟨I, w, hI, hw, hsep, hcov⟩ := ih
      by_cases haI : a ∈ I
      · let U := S.filter fun z => ∀ i ∈ I, i ≠ a → F i z < F i (w i)
        by_cases hU : U.Nonempty
        · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image U (F a) hU
          have aux (z : α) (hz : z ∈ U) : F a (w a) ≤ F a z := by
            obtain ⟨hzS, hz'⟩ := Finset.mem_filter.mp hz
            obtain ⟨i, hi, hle⟩ := hcov z hzS
            by_cases h : i = a
            · subst i
              exact hle
            · exact ((hz' i hi h).not_ge hle).elim
          let w' := Function.update w a v
          have hwa : w' a = v := Function.update_self ..
          have hother (i : α) (h : i ≠ a) : w' i = w i := Function.update_of_ne h _ _
          have grows (i : α) : F i (w i) ≤ F i (w' i) := by
            by_cases h : i = a
            · subst i
              rw [hwa]
              exact aux v hv
            · rw [hother i h]
          refine ⟨I, w', hI, ?_, ?_, ?_⟩
          · intro i hi
            refine ⟨?_, (hw i hi).2.trans (grows i)⟩
            by_cases h : i = a
            · subst i
              rw [hwa]
              exact (Finset.mem_filter.mp hv).1
            · rw [hother i h]
              exact (hw i hi).1
          · intro j hj hjT i hi hij
            by_cases h : j = a
            · subst j
              rw [hwa, hother i hij]
              exact (Finset.mem_filter.mp hv).2 i hi hij
            · rw [hother j h]
              exact (hsep j hj ((Finset.mem_insert.mp hjT).resolve_left h) i hi hij).trans_le
                (grows i)
          · intro z hz
            by_cases h : z ∈ U
            · exact ⟨a, haI, by rw [hwa]; exact hmin z h⟩
            · have neg : ¬ ∀ i ∈ I, i ≠ a → F i z < F i (w i) :=
                fun hz' => h (Finset.mem_filter.mpr ⟨hz, hz'⟩)
              push Not at neg
              obtain ⟨i, hi, hne, hle⟩ := neg
              exact ⟨i, hi, by rw [hother i hne]; exact hle⟩
        · refine ⟨I.erase a, w, (Finset.erase_subset a I).trans hI, ?_, ?_, ?_⟩
          · exact fun i hi => hw i (Finset.mem_erase.mp hi).2
          · intro j hj hjT i hi hij
            obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
            exact hsep j hj' ((Finset.mem_insert.mp hjT).resolve_left hne)
              i (Finset.mem_erase.mp hi).2 hij
          · intro z hz
            have neg : ¬ ∀ i ∈ I, i ≠ a → F i z < F i (w i) :=
              fun hz' => hU ⟨z, Finset.mem_filter.mpr ⟨hz, hz'⟩⟩
            push Not at neg
            obtain ⟨i, hi, hne, hle⟩ := neg
            exact ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩, hle⟩
      · refine ⟨I, w, hI, hw, ?_, hcov⟩
        intro j hj hjT
        have hne : j ≠ a := fun e => haI (e ▸ hj)
        exact hsep j hj ((Finset.mem_insert.mp hjT).resolve_left hne)
  obtain ⟨I, w, hI, hw, hsep, hcov⟩ := move S
  exact ⟨I, w, hI, hw, fun j hj => hsep j hj (hI hj), hcov⟩

/-- The arithmetic question left after the reduction. Each instance has a
finite search space. All input coordinates, slopes and comparisons are
rational. The final disjunction expresses the bound 2 + √2 exactly. -/
def H2 : Prop :=
  ∀ (N : ℤ), 0 < N →
  let B : Finset (Fin 3 → ℤ) := Finset.Icc (fun _ => -N) (fun _ => N)
  let Z := fun (z : Fin 3 → ℤ) (k : Fin 3) => (z k : ℚ)
  ∀ (I : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → Fin 3 → ℚ),
    I ⊆ B → I.card ≤ 8 →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → a i ⬝ᵥ Z j < a i ⬝ᵥ Z i) →
    (∀ z ∈ B, ∃ i ∈ I, a i ⬝ᵥ Z i ≤ a i ⬝ᵥ Z z) →
    ∀ (P : Finset (Fin 3 → ℚ)),
      (∀ x ∈ P, (∀ k, |x k| ≤ (N : ℚ)) ∧ ∀ i ∈ I, a i ⬝ᵥ x < a i ⬝ᵥ Z i) →
      ∀ b ∈ P, ∀ r : ℚ, 0 < r → (∀ k : Fin 3, b + Pi.single k r ∈ P) →
        ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ (∀ k, |(u k : ℚ)| * r ≤ 4) ∧
          ∀ x ∈ P, ∀ y ∈ P,
            let d := Z u ⬝ᵥ x - Z u ⬝ᵥ y
            d ≤ 2 ∨ (d - 2)^2 ≤ 2

/-- Two distinct contact points of the same parity would have a lattice
midpoint strictly below every supporting plane. -/
theorem parity_bound (N : ℤ) (I : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → Fin 3 → ℚ)
    (hI : I ⊆ Finset.Icc (fun _ => -N) (fun _ => N))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      a i ⬝ᵥ (fun k => (j k : ℚ)) < a i ⬝ᵥ (fun k => (i k : ℚ)))
    (hcov : ∀ z ∈ Finset.Icc (fun _ : Fin 3 => -N) (fun _ => N),
      ∃ i ∈ I, a i ⬝ᵥ (fun k => (i k : ℚ)) ≤ a i ⬝ᵥ (fun k => (z k : ℚ))) :
    I.card ≤ 8 := by
  let col := fun i : Fin 3 → ℤ => fun k => (⟨(i k % 2).toNat, by omega⟩ : Fin 2)
  let Z := fun (z : Fin 3 → ℤ) (k : Fin 3) => (z k : ℚ)
  have hinj : Set.InjOn col ↑I := by
    intro i hi j hj eq
    by_contra hij
    let m : Fin 3 → ℤ := fun k => (i k + j k) / 2
    have hm : m ∈ Finset.Icc (fun _ => -N) (fun _ => N) := by
      have low (k : Fin 3) : -N ≤ m k := by
        have h1 : -N ≤ i k := (Finset.mem_Icc.mp (hI hi)).1 k
        have h2 : -N ≤ j k := (Finset.mem_Icc.mp (hI hj)).1 k
        dsimp [m]
        omega
      have high (k : Fin 3) : m k ≤ N := by
        have h1 : i k ≤ N := (Finset.mem_Icc.mp (hI hi)).2 k
        have h2 : j k ≤ N := (Finset.mem_Icc.mp (hI hj)).2 k
        dsimp [m]
        omega
      exact Finset.mem_Icc.mpr ⟨low, high⟩
    have hsum : Z m + Z m = Z i + Z j := by
      ext k
      have hpar : (i k % 2).toNat = (j k % 2).toNat := congrArg Fin.val (congrFun eq k)
      have e : m k + m k = i k + j k := by dsimp [m]; omega
      simp only [Pi.add_apply, Z]
      exact_mod_cast e
    obtain ⟨t, ht, hle⟩ := hcov m hm
    change a t ⬝ᵥ Z t ≤ a t ⬝ᵥ Z m at hle
    have e := congrArg (fun x => a t ⬝ᵥ x) hsum
    rw [dotProduct_add, dotProduct_add] at e
    have hi' : a t ⬝ᵥ Z i ≤ a t ⬝ᵥ Z t := by
      by_cases h : t = i
      · subst t
        exact le_rfl
      · exact (hsep t ht i hi h).le
    by_cases h : t = j
    · subst t
      have hlt : a j ⬝ᵥ Z i < a j ⬝ᵥ Z j := hsep j ht i hi (Ne.symm hij)
      linarith
    · have hlt : a t ⬝ᵥ Z j < a t ⬝ᵥ Z t := hsep t ht j hj h
      linarith
  have hc := Finset.card_le_card_of_injOn (s := I) (t := Finset.univ) col
    (fun i _ => Finset.mem_univ _) hinj
  simpa using hc

private theorem rational_dense :
    DenseRange (fun q : Fin 3 → ℚ => fun j => (q j : ℝ)) :=
  DenseRange.piMap (X := fun _ : Fin 3 => ℚ) (Y := fun _ => ℝ)
    (f := fun _ => fun q : ℚ => (q : ℝ)) (fun _ => Rat.denseRange_cast)

/-- A finite family of strict inequalities survives rational approximation
of a separating functional. -/
private theorem rational_normal
    (P : Finset (Fin 3 → ℚ)) (z : Fin 3 → ℤ)
    (g : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hg : ∀ x ∈ P, g (fun k => (x k : ℝ)) < g (fun k => (z k : ℝ))) :
    ∃ a : Fin 3 → ℚ, ∀ x ∈ P, a ⬝ᵥ x < a ⬝ᵥ (fun k => (z k : ℚ)) := by
  let X := fun (x : Fin 3 → ℚ) (k : Fin 3) => (x k : ℝ)
  let Z := fun k => (z k : ℝ)
  let L : Fin 3 → ℝ := fun k => g (Pi.single k 1)
  have he (x : Fin 3 → ℝ) : L ⬝ᵥ x = g x := by
    calc
      _ = ∑ k, g (Pi.single k (x k) : Fin 3 → ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        have eq : (Pi.single k (x k) : Fin 3 → ℝ) = x k • (Pi.single k 1 : Fin 3 → ℝ) := by
          ext j
          by_cases h : j = k <;> simp [h]
        rw [eq, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [← map_sum, Finset.univ_sum_single]
  let U := ⋂ x ∈ P, {v : Fin 3 → ℝ | v ⬝ᵥ X x < v ⬝ᵥ Z}
  have ho : IsOpen U := by
    apply isOpen_biInter_finset
    intro x _
    unfold dotProduct
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hm : L ∈ U := by
    refine mem_iInter₂.mpr fun x hx => ?_
    change L ⬝ᵥ X x < L ⬝ᵥ Z
    rw [he, he]
    exact hg x hx
  obtain ⟨a, ha⟩ := rational_dense.exists_mem_open ho ⟨L, hm⟩
  refine ⟨a, fun x hx => ?_⟩
  have h : X a ⬝ᵥ X x < X a ⬝ᵥ Z := mem_iInter₂.mp ha x hx
  dsimp [X, Z, dotProduct] at h ⊢
  exact_mod_cast h

private theorem rational_frame {K : Set (Fin 3 → ℝ)} (h : (interior K).Nonempty) :
    ∃ (b : Fin 3 → ℚ) (r : ℚ), 0 < r ∧ (fun k => (b k : ℝ)) ∈ interior K ∧
      ∀ i : Fin 3, (fun k => ((b + Pi.single i r : Fin 3 → ℚ) k : ℝ)) ∈ interior K := by
  obtain ⟨b, hb⟩ := rational_dense.exists_mem_open isOpen_interior h
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hb
  obtain ⟨r, hr, hrd⟩ := exists_rat_btwn hd
  refine ⟨b, r, by exact_mod_cast hr, hb, fun i => hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have e : (fun k => ((b + Pi.single i r : Fin 3 → ℚ) k : ℝ)) - (fun k => (b k : ℝ)) =
      (Pi.single i (r : ℝ) : Fin 3 → ℝ) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [e, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hr]
  exact hrd

/-- Strict width violations are witnessed by rational interior pairs. -/
private theorem rational_gap {K : Set (Fin 3 → ℝ)} (hc : IsCompact K)
    (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (u : Fin 3 → ℤ) {C : ℝ} (h : C < width K u) :
    ∃ x y : Fin 3 → ℚ, (fun k => (x k : ℝ)) ∈ interior K ∧
      (fun k => (y k : ℝ)) ∈ interior K ∧
      C < pair u (fun k => (x k : ℝ)) - pair u (fun k => (y k : ℝ)) := by
  have hp : Continuous (pair u) := by unfold pair; fun_prop
  have hne := hi.mono interior_subset
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne hp.continuousOn
  obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hne hp.continuousOn
  have hu : IsGreatest (pair u '' K) (pair u x) := by
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz
  have hl : IsLeast (pair u '' K) (pair u y) := by
    refine ⟨mem_image_of_mem _ hy, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmin hz
  rw [width, hu.csSup_eq, hl.csInf_eq] at h
  have near (p : Fin 3 → ℝ) (hpK : p ∈ K) (U : Set (Fin 3 → ℝ))
      (ho : IsOpen U) (hu' : p ∈ U) :
      ∃ q : Fin 3 → ℚ, (fun k => (q k : ℝ)) ∈ U ∩ interior K := by
    have hcl : p ∈ closure (interior K) := by
      rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]
      exact subset_closure hpK
    exact rational_dense.exists_mem_open (ho.inter isOpen_interior)
      (mem_closure_iff.mp hcl U ho hu')
  obtain ⟨a, ha, haK⟩ := near x hx {q | C < pair u q - pair u y}
    (isOpen_lt continuous_const (hp.sub continuous_const)) h
  obtain ⟨b, hb, hbK⟩ := near y hy {q | C < pair u (fun k => (a k : ℝ)) - pair u q}
    (isOpen_lt continuous_const (continuous_const.sub hp)) ha
  exact ⟨a, b, haK, hbK, hb⟩

/-- For a fixed finite rational sample, move its separating planes from
integer heights to extremal contact positions. Reindexing by the contacts
removes all auxiliary indices from the resulting rational certificate. -/
private theorem envelope (h1 : H1) (N : ℤ)
    (P : Finset (Fin 3 → ℚ))
    (A : (Fin 3 → ℤ) → Fin 3 → ℚ)
    (hA : ∀ i, ∀ x ∈ P, A i ⬝ᵥ x < A i ⬝ᵥ (fun k => (i k : ℚ))) :
    let B : Finset (Fin 3 → ℤ) := Finset.Icc (fun _ => -N) (fun _ => N)
    let Z := fun (z : Fin 3 → ℤ) (k : Fin 3) => (z k : ℚ)
    ∃ (I : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → Fin 3 → ℚ),
      I ⊆ B ∧ I.card ≤ 8 ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → a i ⬝ᵥ Z j < a i ⬝ᵥ Z i) ∧
      (∀ z ∈ B, ∃ i ∈ I, a i ⬝ᵥ Z i ≤ a i ⬝ᵥ Z z) ∧
      (∀ x ∈ P, ∀ i ∈ I, a i ⬝ᵥ x < a i ⬝ᵥ Z i) := by
  classical
  intro B Z
  obtain ⟨J, w, _, hw, hs, hc⟩ := h1 _ B (fun i z => A i ⬝ᵥ Z z)
  have hinj : Set.InjOn w ↑J := by
    intro i hi j hj h
    by_contra hij
    have e : A i ⬝ᵥ Z (w j) < A i ⬝ᵥ Z (w i) := hs j hj i hi hij
    rw [h] at e
    exact e.false
  let I := J.image w
  let a := fun i => A (Function.invFunOn w (J : Set (Fin 3 → ℤ)) i)
  have ha (j) (hj : j ∈ J) : a (w j) = A j := by
    exact congrArg A (hinj.leftInvOn_invFunOn hj)
  have hI : I ⊆ B := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (hw j hj).1
  have hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → a i ⬝ᵥ Z j < a i ⬝ᵥ Z i := by
    intro i hi j hj hij
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    rw [ha s hs']
    exact hs t ht s hs' (fun h => hij (congrArg w h))
  have hcov : ∀ z ∈ B, ∃ i ∈ I, a i ⬝ᵥ Z i ≤ a i ⬝ᵥ Z z := by
    intro z hz
    obtain ⟨j, hj, hle⟩ := hc z hz
    refine ⟨w j, Finset.mem_image_of_mem w hj, ?_⟩
    rw [ha j hj]
    exact hle
  refine ⟨I, a, hI, parity_bound N I a hI hsep hcov, hsep, hcov, ?_⟩
  intro x hx i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  rw [ha j hj]
  exact (hA j x hx).trans_le (hw j hj).2

private theorem sharp_test {d : ℚ} (h : d ≤ 2 ∨ (d - 2)^2 ≤ 2) :
    (d : ℝ) ≤ 2 + Real.sqrt 2 := by
  rcases h with h | h
  · have h' : (d : ℝ) ≤ 2 := by exact_mod_cast h
    exact h'.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · have h' : ((d : ℝ) - 2)^2 ≤ 2 := by exact_mod_cast h
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- A rational frame bounds every possible short lattice direction. For the
finite list that remains, choose rational interior pairs witnessing all
strict violations at once. -/
theorem main : H1 → H2 → type_of% @OMA.S_flatness_constant_dimension_three.main := by
  classical
  intro h1 h2 K hcompact hconv hopen hhollow
  by_contra hbad
  push Not at hbad
  let X := fun (x : Fin 3 → ℚ) (k : Fin 3) => (x k : ℝ)
  let Z := fun (z : Fin 3 → ℤ) (k : Fin 3) => (z k : ℚ)
  obtain ⟨b, r, hr, hb, hframe⟩ := rational_frame hopen
  obtain ⟨M, hM⟩ := exists_int_gt (4 / r)
  let T : Finset (Fin 3 → ℤ) := Finset.Icc (fun _ => -M) (fun _ => M)
  have hT (u : Fin 3 → ℤ) (hu : ∀ k, |(u k : ℚ)| * r ≤ 4) : u ∈ T := by
    have hc (k : Fin 3) : |u k| ≤ M := by
      have e : |(u k : ℚ)| ≤ (M : ℚ) := ((le_div_iff₀ hr).mpr (hu k)).trans hM.le
      exact_mod_cast e
    exact Finset.mem_Icc.mpr ⟨fun k => (abs_le.mp (hc k)).1, fun k => (abs_le.mp (hc k)).2⟩
  have hex (u : Fin 3 → ℤ) :
      ∃ x y : Fin 3 → ℚ, X x ∈ interior K ∧ X y ∈ interior K ∧
        (u ≠ 0 → 2 + Real.sqrt 2 < pair u (X x) - pair u (X y)) := by
    by_cases h : u = 0
    · exact ⟨b, b, hb, hb, fun ne => (ne h).elim⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := rational_gap hcompact hconv hopen u (hbad u h)
    exact ⟨x, y, hx, hy, fun _ => hxy⟩
  choose x y hxy using hex
  let frame : Fin 3 → Fin 3 → ℚ := fun i => b + Pi.single i r
  let P := insert b (Finset.univ.image frame ∪ (T.image x ∪ T.image y))
  have hP (q) (hq : q ∈ P) : X q ∈ interior K := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hb
    rcases Finset.mem_union.mp hq with ha | hq
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact hframe i
    rcases Finset.mem_union.mp hq with hx | hy
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hxy i).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hxy i).2.1
  obtain ⟨D, hd⟩ := hcompact.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨N, hN⟩ := exists_int_gt (max D 0)
  have hn : 0 < N := by
    have : 0 < (N : ℝ) := (le_max_right D 0).trans_lt hN
    exact_mod_cast this
  have hbox (q) (hq : q ∈ P) (k : Fin 3) : |q k| ≤ (N : ℚ) := by
    have h : ‖X q‖ ≤ D := hd _ (interior_subset (hP q hq))
    have h' : |(q k : ℝ)| ≤ (N : ℝ) :=
      (norm_le_pi_norm (X q) k).trans (h.trans ((le_max_left D 0).trans hN.le))
    exact_mod_cast h'
  have sep (z : Fin 3 → ℤ) :
      ∃ a : Fin 3 → ℚ, ∀ q ∈ P, a ⬝ᵥ q < a ⬝ᵥ Z z := by
    obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior (hhollow z)
    exact rational_normal P z g (fun q hq => hg (X q) (hP q hq))
  choose A hA using sep
  obtain ⟨I, a, hI, hcard, hsep, hcov, hcuts⟩ := envelope h1 N P A hA
  have hbP : b ∈ P := Finset.mem_insert_self _ _
  have hfP (i : Fin 3) : frame i ∈ P :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem frame
      (Finset.mem_univ _)))
  obtain ⟨u, hu, hub, htest⟩ := h2 N hn I a hI hcard hsep hcov P
    (fun q hq => ⟨hbox q hq, hcuts q hq⟩) b hbP r hr hfP
  have huT := hT u hub
  have hx : x u ∈ P := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem x huT)))
  have hy : y u ∈ P := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem y huT)))
  have hle := sharp_test (htest (x u) hx (y u) hy)
  apply (hxy u).2.2 hu |>.not_ge
  simpa only [pair, X, dotProduct, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_intCast] using hle

end OMA.R_flatness_constant_dimension_three_R2
