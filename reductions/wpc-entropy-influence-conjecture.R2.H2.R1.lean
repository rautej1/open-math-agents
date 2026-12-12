import OMAReductions.R_wpc_entropy_influence_conjecture_R2
import Mathlib

/-!
A high-degree conditional Fourier entropy bound via sparse upward
branching and local Walsh projections on the pivotal set.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R2_H2_R1

open Classical Finset OMA.S_wpc_entropy_influence_conjecture
variable {n : ℕ}

lemma total_coord (f : (Fin n → Bool) → Bool) :
    (∑ i : Fin n, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S),
      fourier f (insert i S)^2) = totalInfluence f := by
  have hi (i : Fin n) :
      (∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S),
        fourier f (insert i S)^2) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), fourier f S^2 := by
    refine sum_nbij' (insert i) (fun S => S.erase i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · simp
    · simp
    · exact fun S h => erase_insert ((mem_filter.mp h).2)
    · exact fun S h => insert_erase ((mem_filter.mp h).2)
  simp_rw [hi,sum_filter]
  rw [sum_comm]
  unfold totalInfluence
  refine sum_congr rfl fun S _ => ?_
  rw [←sum_filter,show (univ.filter fun i => i ∈ S) = S by ext i; simp,
    sum_const,nsmul_eq_mul]

/-- Pair the two endpoints of every coordinate edge. Only pivotal
inputs contribute to the coefficient carrying that coordinate. -/
lemma pivotal (f : (Fin n → Bool) → Bool) (i : Fin n)
    (S : Finset (Fin n)) (hi : i ∉ S) :
    fourier f (insert i S) = (1/(2:ℝ)^n) *
      ∑ x ∈ univ.filter (fun x : Fin n → Bool => f x ≠ f (Function.update x i !(x i))),
        sgn (f x)*sgn (x i)*(∏ j ∈ S,sgn (x j)) := by
  let F := fun x : Fin n → Bool => Function.update x i !(x i)
  let a := fun x : Fin n → Bool => sgn (f x)*sgn (x i)*(∏ j ∈ S,sgn (x j))
  have inv (x) : F (F x) = x := by
    ext j
    by_cases h : j = i <;> simp [h,F,Function.update_of_ne]
  have hz : (∑ x ∈ univ.filter (fun x => f x = f (F x)),a x) = 0 := by
    let T := univ.filter fun x => f x = f (F x)
    have hF (x) (hx : x ∈ T) : F x ∈ T :=
      mem_filter.mpr ⟨mem_univ _,by rw [inv];exact (mem_filter.mp hx).2.symm⟩
    have ht : (∑ x ∈ T,a x) = ∑ x ∈ T,-a x := by
      refine sum_nbij' F F hF hF (fun x _ => inv x) (fun x _ => inv x) ?_
      intro x hx
      have hprod : (∏ j ∈ S, sgn (F x j)) = ∏ j ∈ S, sgn (x j) := by
        apply prod_congr rfl
        intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [F,Function.update_of_ne hji]
      have hfi : F x i = !(x i) := by simp [F]
      have hfx : f (F x) = f x := (mem_filter.mp hx).2.symm
      unfold a
      rw [hprod,hfi,hfx]
      cases x i <;> simp [sgn]
    rw [sum_neg_distrib] at ht
    change (∑ x ∈ T, a x) = 0
    linarith
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  simp_rw [prod_insert hi,←mul_assoc]
  have ht := sum_filter_add_sum_filter_not univ (fun x => f x = f (F x)) a
  rw [hz,zero_add] at ht
  exact congrArg ((1/(2:ℝ)^n) * ·) ht.symm

lemma projection (f : (Fin n → Bool) → Bool) (i : Fin n)
    (w : Finset (Fin n) → ℝ) (T : Finset (Finset (Fin n))) (h : ∀ S ∈ T, i ∉ S) :
    (∑ S ∈ T,w S * fourier f (insert i S)) = (1/(2:ℝ)^n) *
      ∑ x ∈ univ.filter (fun x : Fin n → Bool => f x ≠ f (Function.update x i !(x i))),
        sgn (f x)*sgn (x i)*(∑ S ∈ T,w S*(∏ j ∈ S,sgn (x j))) := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := univ.filter _) (t := T)]
  refine sum_congr rfl fun S hS => ?_
  rw [pivotal f i S (h S hS),Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

/-- A tangent-line estimate at a common scale. This preserves the
logarithmic dependence on the weighted upward branching parameter. -/
lemma tangent (a b M : ℝ) (hm : 0 ≤ M) :
    b^2 * Real.log ((a^2+b^2)/b^2) ≤
      b^2 * Real.log (2+M) + (a^2+b^2)/(2+M) := by
  by_cases hb : b = 0
  · simp [hb]
    positivity
  have hb' : 0 < b^2 := sq_pos_of_ne_zero hb
  have hu : 0 < 2+M := by positivity
  have hp : 0 < (a^2+b^2)/b^2 := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hp hu)
  rw [Real.log_div hp.ne' hu.ne'] at ht
  have h := mul_le_mul_of_nonneg_left ht hb'.le
  rw [mul_sub,mul_sub,←mul_div_assoc,mul_div_cancel₀ _ hb'.ne'] at h
  linarith

lemma local_bound {E : Type} (D X U : Finset E) (a b : E → ℝ)
    (hx : X ⊆ D) (hu : U ⊆ X)
    (hs : ∀ s ∈ X, s ∉ U → b s ≠ 0 → a s^2 ≤ b s^2)
    (M : ℝ) (hm : 0 ≤ M)
    (hmass : (∑ s ∈ U, a s^2) ≤ M * ∑ s ∈ D, b s^2) :
    (∑ s ∈ X,b s^2*Real.logb 2 ((a s^2+b s^2)/b s^2)) ≤
      ((Real.log (2+M)+1)/Real.log 2)*(∑ s ∈ D,b s^2) := by
  have hl := Real.log_nonneg (show 1 ≤ 2+M by linarith)
  have ht : 0 < 2+M := by positivity
  have hh (s) (h : s ∈ X) :
      b s^2*Real.log ((a s^2+b s^2)/b s^2) ≤
      b s^2*Real.log (2+M) + (2*b s^2+(if s ∈ U then a s^2 else 0))/(2+M) := by
    by_cases hz : b s = 0
    · simp [hz]
      split <;> positivity
    apply (tangent _ _ _ hm).trans
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ ht.le
    split
    · nlinarith
    · rename_i h'
      linarith [hs s h h' hz]
  have hb : (∑ s ∈ X,b s^2) ≤ ∑ s ∈ D,b s^2 :=
    sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)
  have hsum := sum_le_sum hh
  rw [sum_add_distrib,←sum_mul,←Finset.sum_div,sum_add_distrib,
      ←Finset.mul_sum,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu] at hsum
  simp only [Real.logb,←mul_div_assoc,←Finset.sum_div]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  apply hsum.trans
  rw [add_mul,one_mul,mul_comm (Real.log _)]
  exact add_le_add (mul_le_mul_of_nonneg_right hb hl)
    ((div_le_iff₀ ht).mpr (by linarith))

lemma branch_sum (f : (Fin n → Bool) → Bool) (U : Fin n → Finset (Finset (Fin n))) :
    (∑ i, ∑ S ∈ U i, fourier f S^2) =
      ∑ S : Finset (Fin n),
        ((univ.filter fun i => S ∈ U i).card:ℝ)*fourier f S^2 := by
  have h (i) : ∑ S ∈ U i, fourier f S^2 =
      ∑ S : Finset (Fin n), if S ∈ U i then fourier f S^2 else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by rw [←sum_filter,sum_const,nsmul_eq_mul]

lemma select_small (f : (Fin n → Bool) → Bool) (hf : 0 < totalInfluence f)
    (U : Fin n → Finset (Finset (Fin n))) (M : ℝ)
    (hmass : (∑ i, ∑ S ∈ U i, fourier f S^2) ≤ M * totalInfluence f) :
    ∃ i : Fin n,
      let I := ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S),fourier f (insert i S)^2
      0 < I ∧ (∑ S ∈ U i, fourier f S^2) ≤ M*I := by
  let I := fun i : Fin n =>
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S),fourier f (insert i S)^2
  have hi : ∑ i, I i = totalInfluence f := total_coord f
  have hn : ∃ i, 0 < I i := by
    by_contra! h
    exact hf.not_ge (hi ▸ sum_nonpos fun i _ => h i)
  by_contra hno
  have hh (i : Fin n) (h : 0 < I i) :
      M*I i < ∑ S ∈ U i, fourier f S^2 :=
    lt_of_not_ge (fun h' => hno ⟨i,h,h'⟩)
  obtain ⟨j,hj⟩ := hn
  have ht : M*totalInfluence f < ∑ i, ∑ S ∈ U i, fourier f S^2 := by
    rw [←hi,Finset.mul_sum]
    refine sum_lt_sum ?_ ⟨j,mem_univ _,hh j hj⟩
    intro i _
    have hi' : 0 ≤ I i := by unfold I; positivity
    rcases hi'.eq_or_lt with h|h
    · rw [←h,mul_zero]
      positivity
    · exact (hh i h).le
  exact ht.not_ge hmass

lemma level (a b : ℝ) (hb : b ≠ 0) (ha : b^2 < a^2) :
    let d := ⌊Real.logb 2 (a^2/b^2)⌋₊
    (2:ℝ)^d*b^2 ≤ a^2 ∧
    Real.logb 2 ((a^2+b^2)/b^2) ≤ 2 + (d:ℝ) := by
  have ht : (1:ℝ) < 2 := by norm_num
  have hb' : 0 < b^2 := sq_pos_of_ne_zero hb
  have h : 1 < a^2/b^2 := (one_lt_div hb').mpr ha
  have hp := zero_lt_one.trans h
  dsimp only
  constructor
  · rw [←le_div_iff₀ hb',←Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le ht hp).mp
      (Nat.floor_le (Real.logb_nonneg ht h.le))
  · have hh : (a^2+b^2)/b^2 ≤ 2*(a^2/b^2) := by
      rw [add_div,div_self hb'.ne']
      linarith
    have hu := Real.logb_le_logb_of_le ht (by positivity) hh
    rw [Real.logb_mul (by norm_num) hp.ne',Real.logb_self_eq_one ht] at hu
    linarith [Nat.lt_floor_add_one (Real.logb 2 (a^2/b^2))]

lemma dyadic {E : Type} (D X U : Finset E) (a b : E → ℝ)
    (hx : X ⊆ D)
    (hu : ∀ s, s ∈ U ↔ s ∈ X ∧ b s ≠ 0 ∧ b s^2 < a s^2)
    (C : ℝ)
    (test : ∀ d : E → ℕ, (∀ s ∈ U, (2:ℝ)^(d s)*b s^2 ≤ a s^2) →
      (∑ s ∈ U, (d s:ℝ)*b s*b s) ≤ C*(∑ s ∈ D,b s^2)) :
    (∑ s ∈ X,b s^2*Real.logb 2 ((a s^2+b s^2)/b s^2)) ≤
      (2+C)*(∑ s ∈ D,b s^2) := by
  let d := fun s => ⌊Real.logb 2 (a s^2/b s^2)⌋₊
  have hs : U ⊆ X := fun s h => ((hu s).mp h).1
  have htest := test d (by
    intro s h
    obtain ⟨_,hb,ha⟩ := (hu s).mp h
    exact (level _ _ hb ha).1)
  have hh (s) (h : s ∈ X) :
      b s^2*Real.logb 2 ((a s^2+b s^2)/b s^2) ≤
      2*b s^2 + (if s ∈ U then (d s:ℝ)*b s*b s else 0) := by
    split
    · rename_i h'
      obtain ⟨_,hb,ha⟩ := (hu s).mp h'
      have hl : Real.logb 2 ((a s^2+b s^2)/b s^2) ≤ 2+(d s:ℝ) := (level _ _ hb ha).2
      nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (b s))]
    · rename_i h'
      by_cases hz : b s = 0
      · simp [hz]
      have hp := sq_pos_of_ne_zero hz
      have ha := le_of_not_gt (fun h'' => h' ((hu s).mpr ⟨h,hz,h''⟩))
      have ht : (1:ℝ) < 2 := by norm_num
      have hl := Real.logb_le_logb_of_le ht (by positivity : 0 < (a s^2+b s^2)/b s^2)
        (show (a s^2+b s^2)/b s^2 ≤ 2 from (div_le_iff₀ hp).mpr (by linarith))
      rw [Real.logb_self_eq_one ht] at hl
      nlinarith
  have hb : (∑ s ∈ X,b s^2) ≤ ∑ s ∈ D,b s^2 :=
    sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)
  have hsum := sum_le_sum hh
  rw [sum_add_distrib,←Finset.mul_sum,←sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs] at hsum
  linarith only [hsum,hb,htest]

/-- The weighted number of active upward edges is charged against the
total influence. This covers every spectrum with at most M·|S| active
upward edges from each nonempty S. -/
def H1 : Prop :=
  ∀ (M : ℝ), 0 ≤ M → ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 0 < totalInfluence f →
    let I := fun i : Fin n =>
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S),fourier f (insert i S)^2
    let X := fun i : Fin n => univ.filter (fun S : Finset (Fin n) =>
      i ∉ S ∧ ⌊(1/8:ℝ)*Real.logb 2 (1/I i)⌋₊ < S.card)
    let U := fun i : Fin n => (X i).filter (fun S =>
      fourier f (insert i S) ≠ 0 ∧ fourier f (insert i S)^2 < fourier f S^2)
    (∑ S : Finset (Fin n),
      ((univ.filter fun i => S ∈ U i).card:ℝ)*fourier f S^2) ≤ M*totalInfluence f →
    ∃ i : Fin n, 0 < I i ∧
      (∑ S ∈ X i,fourier f (insert i S)^2 * Real.logb 2
        ((fourier f S^2+fourier f (insert i S)^2)/fourier f (insert i S)^2)) ≤
      ((Real.log (2+M)+1)/Real.log 2)*I i

theorem solved : H1 := by
  intro M hm n f hf
  let D := fun i : Fin n => univ.filter (fun S : Finset (Fin n) => i ∉ S)
  let I := fun i : Fin n =>
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S),fourier f (insert i S)^2
  let X := fun i : Fin n => univ.filter (fun S : Finset (Fin n) =>
    i ∉ S ∧ ⌊(1/8:ℝ)*Real.logb 2 (1/I i)⌋₊ < S.card)
  let U := fun i : Fin n => (X i).filter (fun S =>
    fourier f (insert i S) ≠ 0 ∧ fourier f (insert i S)^2 < fourier f S^2)
  have hx (i) : X i ⊆ D i := fun S h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have hs (i) (S) (h : S ∈ X i) (h' : S ∉ U i) (hb : fourier f (insert i S) ≠ 0) :
      fourier f S^2 ≤ fourier f (insert i S)^2 :=
    le_of_not_gt fun h'' => h' (mem_filter.mpr ⟨h,hb,h''⟩)
  intro _ _ _ hmass
  obtain ⟨i,hi,hu⟩ := select_small f hf U M ((branch_sum f U).trans_le hmass)
  exact ⟨i,hi,local_bound (D i) (X i) (U i) (fourier f)
    (fun S => fourier f (insert i S)) (hx i) (filter_subset _ _) (hs i) M hm hu⟩

/-- It remains to control a family of projections on the pivotal
inputs only. A frequency is eligible once for each full doubling
between its upper and lower masses. Only spectra with dense upward
branching and all influences small require this estimate. -/
def H2 : Prop :=
  ∃ M C : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 0 < totalInfluence f →
    let I := fun i : Fin n =>
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S),fourier f (insert i S)^2
    let X := fun i : Fin n => univ.filter (fun S : Finset (Fin n) =>
      i ∉ S ∧ ⌊(1/8:ℝ)*Real.logb 2 (1/I i)⌋₊ < S.card)
    let U := fun i : Fin n => (X i).filter (fun S =>
      fourier f (insert i S) ≠ 0 ∧ fourier f (insert i S)^2 < fourier f S^2)
    (∀ i, M*I i < 1) →
    (∀ i, 0 < I i → M*I i < ∑ S ∈ U i, fourier f S^2) →
    (∃ S : Finset (Fin n), 0 < S.card ∧ fourier f S ≠ 0 ∧
      M*S.card < ((univ.filter fun i => S ∈ U i).card:ℝ)) →
    ∃ i : Fin n, 0 < I i ∧
      ∀ d : Finset (Fin n) → ℕ,
      (∀ S ∈ U i, (2:ℝ)^(d S)*fourier f (insert i S)^2 ≤ fourier f S^2) →
      (1/(2:ℝ)^n) *
        (∑ x ∈ univ.filter (fun x : Fin n → Bool => f x ≠ f (Function.update x i !(x i))),
          sgn (f x)*sgn (x i)*(∑ S ∈ U i,
            ((d S:ℝ)*fourier f (insert i S))*(∏ j ∈ S,sgn (x j)))) ≤ C*I i

set_option maxHeartbeats 2300000 in
theorem main : H1 → H2 → OMA.R_wpc_entropy_influence_conjecture_R2.H2 := by
  rintro h1 ⟨M,C,hm,test⟩
  let L := (Real.log (2+M)+1)/Real.log 2
  refine ⟨max L (2+C),?_⟩
  intro n f hf
  let D := fun i : Fin n => univ.filter (fun S : Finset (Fin n) => i ∉ S)
  let I := fun i : Fin n =>
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∉ S),fourier f (insert i S)^2
  let X := fun i : Fin n => univ.filter (fun S : Finset (Fin n) =>
    i ∉ S ∧ ⌊(1/8:ℝ)*Real.logb 2 (1/I i)⌋₊ < S.card)
  let U := fun i : Fin n => (X i).filter (fun S =>
    fourier f (insert i S) ≠ 0 ∧ fourier f (insert i S)^2 < fourier f S^2)
  have hx (i) : X i ⊆ D i := fun S h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have hs (i) (S) (h : S ∈ X i) (h' : S ∉ U i) (hb : fourier f (insert i S) ≠ 0) :
      fourier f S^2 ≤ fourier f (insert i S)^2 :=
    le_of_not_gt fun h'' => h' (mem_filter.mpr ⟨h,hb,h''⟩)
  by_cases hmass : (∑ S : Finset (Fin n),
      ((univ.filter fun i => S ∈ U i).card:ℝ)*fourier f S^2) ≤ M*totalInfluence f
  · obtain ⟨i,hi,he⟩ := h1 M hm n f hf hmass
    exact ⟨i,hi,he.trans (mul_le_mul_of_nonneg_right (le_max_left L _) hi.le)⟩
  have hd : ∃ S : Finset (Fin n), 0 < S.card ∧ fourier f S ≠ 0 ∧
      M*S.card < ((univ.filter fun i => S ∈ U i).card:ℝ) := by
    by_contra hno
    apply hmass
    unfold totalInfluence
    rw [Finset.mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [←mul_assoc]
    by_cases hz : fourier f S = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases hc : 0 < S.card
    · exact le_of_not_gt (fun h => hno ⟨S,hc,hz,h⟩)
    have hzero : (univ.filter fun i => S ∈ U i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i h
      have hh := (mem_filter.mp (mem_filter.mp (mem_filter.mp h).2).1).2.2
      exact hc (Nat.zero_lt_of_lt hh)
    rw [hzero,card_empty,Nat.cast_zero]
    positivity
  by_cases hlarge : ∀ i, 0 < I i → M*I i < ∑ S ∈ U i, fourier f S^2
  · have hi (i) : M*I i < 1 := by
      have hnon : 0 ≤ I i := by unfold I; positivity
      rcases hnon.eq_or_lt with h|h
      · rw [←h,mul_zero]
        norm_num
      apply (hlarge i h).trans_le
      rw [← OMA.R_wpc_entropy_influence_conjecture_R2.parseval n f]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    obtain ⟨i,hp,ht⟩ := test n f hf hi hlarge hd
    refine ⟨i,hp,le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right L _) hp.le)⟩
    refine dyadic (D i) (X i) (U i) (fourier f) (fun S => fourier f (insert i S))
      (hx i) (fun S => mem_filter) C ?_
    intro d ad
    rw [projection f i (fun S => (d S:ℝ)*fourier f (insert i S)) (U i)
      (fun S h => (mem_filter.mp (mem_filter.mp h).1).2.1)]
    exact ht d ad
  · push Not at hlarge
    obtain ⟨i,hi,hu⟩ := hlarge
    have hh := local_bound (D i) (X i) (U i) (fourier f)
      (fun S => fourier f (insert i S)) (hx i) (filter_subset _ _) (hs i) M hm hu
    exact ⟨i,hi,hh.trans (mul_le_mul_of_nonneg_right (le_max_left L _) hi.le)⟩

end OMA.R_wpc_entropy_influence_conjecture_R2_H2_R1
