import OMAReductions.R_Erdos39_erdos_39_R2_H1_R1

/-!
# Weighted selection of Sidon blocks

Charge each unwanted equality of positive differences to its later block.
A forbidden set may consist of just some of the participating marks, as
long as it meets the charged block. The test H2 is a finite rational
inequality at every horizon.

H1 is proved below. Its potential consists of a squared error corrected
by Bernoulli variance and the expected cost of the forbidden sets. It is
affine in each mark probability separately. Rounding one coordinate at
a time never increases the potential. Each block then has enough extra
marks to delete an endpoint of every forbidden set charged to it.

The last step uses compact_prefix_conditions from the imported R2.
The finite-horizon compactness idea also appears in the team note by
@AllInStride. The weighted simultaneous rounding and deletion criterion
is the new ingredient.
-/

namespace OMA.R_Erdos39_erdos_39_R2_H1_R1_H1_R1
open Finset
open Function (update)

/-- Simultaneous quotas for an arbitrary finite family of disjoint blocks.
Each forbidden set is charged to a block it meets. -/
def H1 : Prop :=
  ∀ (I : Finset ℕ) (V : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (k r : ℕ → ℕ),
    (∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ V i, a ∈ V j → i = j) →
    (∀ j ∈ I, ∀ e ∈ E j, ∃ a ∈ e, a ∈ V j) →
    ∀ p : ℕ → ℚ, (∀ a, 0 ≤ p a ∧ p a ≤ 1) →
    (∑ j ∈ I, ((((∑ a ∈ V j, p a) - ((k j : ℚ) + 2 * r j)) ^ 2 +
      ∑ a ∈ V j, p a * (1 - p a)) / ((r j : ℚ) + 1)^2 +
      (∑ e ∈ E j, ∏ a ∈ e, p a) / ((r j : ℚ) + 1))) < 1 →
    ∃ B : ℕ → Finset ℕ, (∀ j ∈ I, B j ⊆ V j ∧ k j ≤ (B j).card) ∧
      ∀ j ∈ I, ∀ e ∈ E j, ¬ e ⊆ I.biUnion B

/-- The outstanding numerical certificate. No integrality of p is required. -/
def H2 : Prop :=
  ∀ N : ℕ,
    let V := fun j : ℕ => Ico (2 ^ j) (2 ^ (j+1) : ℕ)
    ∃ (E : ℕ → Finset (Finset ℕ)) (k r : ℕ → ℕ) (p : ℕ → ℚ),
      (∀ j ≤ N, 2^j ≤ k j ^ 2 * (j+2)^4) ∧
      (∀ j ≤ N, ∀ e ∈ E j, ∃ a ∈ e, a ∈ V j) ∧
      (∀ i j : ℕ, i ≤ j → j ≤ N →
        ∀ a ∈ V i, ∀ b ∈ V i, ∀ u ∈ V j, ∀ v ∈ V j,
          b < a → v < u → a-b = u-v → ¬ (a = u ∧ b = v) →
            ∃ e ∈ E j, e ⊆ {a,b,u,v}) ∧
      (∀ a, 0 ≤ p a ∧ p a ≤ 1) ∧
      (∑ j ∈ Iic N, ((((∑ a ∈ V j, p a) - ((k j : ℚ) + 2 * r j)) ^ 2 +
        ∑ a ∈ V j, p a * (1 - p a)) / ((r j : ℚ) + 1)^2 +
        (∑ e ∈ E j, ∏ a ∈ e, p a) / ((r j : ℚ) + 1))) < 1

/-- The variance correction cancels the diagonal quadratic terms. -/
lemma corrected (V : Finset ℕ) (p : ℕ → ℚ) (i : ℕ) (z : ℚ) :
    let F (q : ℕ → ℚ) := ((∑ a ∈ V, q a) - z)^2 + ∑ a ∈ V, q a * (1-q a)
    F p = (1-p i) * F (update p i 0) + p i * F (update p i 1) := by
  intro F
  have fix (S : Finset ℕ) (hn : i ∉ S) (f : ℚ → ℚ) (v : ℚ) :
      ∑ a ∈ S, f (update p i v a) = ∑ a ∈ S, f (p a) := by
    refine sum_congr rfl fun a ha => ?_
    have ne : a ≠ i := by rintro rfl; exact hn ha
    rw [Function.update_of_ne ne]
  dsimp only [F]
  by_cases hi : i ∈ V
  · have splitSum (f : ℕ → ℚ) : ∑ j ∈ V, f j = f i + ∑ j ∈ V.erase i, f j :=
      (add_sum_erase V f hi).symm
    simp only [splitSum,Function.update_self]
    have a (v : ℚ) : ∑ j ∈ V.erase i, update p i v j = ∑ j ∈ V.erase i, p j :=
      fix _ (notMem_erase _ _) id v
    have b := fix _ (notMem_erase i V) (fun u => u*(1-u))
    simp only [a,b]
    ring
  · have a (v : ℚ) : ∑ j ∈ V, update p i v j = ∑ j ∈ V, p j := fix _ hi id v
    have b := fix _ hi (fun u => u*(1-u))
    simp only [a,b]
    ring

lemma edge_affine (e : Finset ℕ) (p : ℕ → ℚ) (i : ℕ) :
    (∏ a ∈ e, p a) = (1-p i) * (∏ a ∈ e, update p i 0 a) +
      p i * (∏ a ∈ e, update p i 1 a) := by
  have fix (S : Finset ℕ) (hn : i ∉ S) (v : ℚ) :
      ∏ a ∈ S, update p i v a = ∏ a ∈ S, p a := by
    refine prod_congr rfl fun a ha => ?_
    have ne : a ≠ i := by rintro rfl; exact hn ha
    rw [Function.update_of_ne ne]
  by_cases hi : i ∈ e
  · have splitProd (f : ℕ → ℚ) : ∏ j ∈ e, f j = f i * ∏ j ∈ e.erase i, f j :=
      (mul_prod_erase e f hi).symm
    simp only [splitProd,Function.update_self,fix _ (notMem_erase i e)]
    ring
  · rw [fix e hi,fix e hi]
    ring

lemma rounding (F : (ℕ → ℚ) → ℚ)
    (h : ∀ p i, F p = (1-p i) * F (update p i 0) + p i * F (update p i 1))
    (W : Finset ℕ) (p : ℕ → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ q, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ (∀ i ∈ W, q i = 0 ∨ q i = 1) ∧ F q ≤ F p := by
  induction W using Finset.induction_on with
  | empty => exact ⟨p,hp,by simp,le_rfl⟩
  | @insert i W hi ih =>
    obtain ⟨q,hq,hb,hl⟩ := ih
    have choice : ∃ t : ℚ, (t = 0 ∨ t = 1) ∧ F (update q i t) ≤ F q := by
      by_cases a : F (update q i 0) ≤ F q
      · exact ⟨0,Or.inl rfl,a⟩
      refine ⟨1,Or.inr rfl,?_⟩
      by_contra! b
      have g := h q i
      rcases (hq i).1.eq_or_lt with hz | hz
      · rw [← hz] at g
        linarith
      · nlinarith [mul_pos hz (sub_pos.mpr b),
          mul_nonneg (sub_nonneg.mpr (hq i).2) (sub_nonneg.mpr (le_of_not_ge a))]
    obtain ⟨t,ht,he⟩ := choice
    refine ⟨update q i t,?_,?_,he.trans hl⟩
    · intro a
      by_cases eq : a = i
      · subst a; rw [Function.update_self]; rcases ht with rfl | rfl <;> norm_num
      rw [Function.update_of_ne eq]; exact hq _
    · intro a ha
      rcases mem_insert.mp ha with rfl | hm
      · rw [Function.update_self]; exact ht
      have ne : a ≠ i := fun h => hi (h ▸ hm)
      rw [Function.update_of_ne ne]; exact hb _ hm

/-- A deterministic simultaneous alteration lemma. It also works when
edges belonging to different blocks overlap. -/
theorem pack : H1 := by
  classical
  intro I V E k r sep touches p hp small
  let L (q : ℕ → ℚ) (j : ℕ) :=
    (((∑ a ∈ V j, q a) - ((k j : ℚ) + 2 * r j)) ^ 2 +
      ∑ a ∈ V j, q a * (1 - q a)) / ((r j : ℚ) + 1)^2 +
      (∑ e ∈ E j, ∏ a ∈ e, q a) / ((r j : ℚ) + 1)
  let F (q : ℕ → ℚ) := ∑ j ∈ I, L q j
  have aff (q : ℕ → ℚ) (i : ℕ) :
      F q = (1-q i) * F (update q i 0) + q i * F (update q i 1) := by
    unfold F
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have eq : (∑ e ∈ E j, ∏ a ∈ e, q a) =
        (1-q i) * (∑ e ∈ E j, ∏ a ∈ e, update q i 0 a) +
        q i * (∑ e ∈ E j, ∏ a ∈ e, update q i 1 a) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun e _ => edge_affine e q i
    have co := corrected (V j) q i ((k j : ℚ) + 2 * r j)
    dsimp only at co
    unfold L
    rw [eq,co]
    ring
  obtain ⟨q,hq,bits,le⟩ := rounding F aff (I.biUnion V) p hp
  have small' : (∑ j ∈ I, L q j) < 1 := le.trans_lt small
  have nn (j : ℕ) : 0 ≤ ∑ a ∈ V j, q a * (1-q a) :=
    sum_nonneg fun a _ => mul_nonneg (hq a).1 (sub_nonneg.mpr (hq a).2)
  have ep (e : Finset ℕ) : 0 ≤ ∏ a ∈ e, q a := prod_nonneg fun a _ => (hq a).1
  have nn' (j : ℕ) : 0 ≤ ∑ e ∈ E j, ∏ a ∈ e, q a := sum_nonneg fun e _ => ep e
  have loc (j : ℕ) (hj : j ∈ I) : L q j < 1 := by
    refine lt_of_le_of_lt (single_le_sum ?_ hj) small'
    intro i _
    exact add_nonneg (div_nonneg (add_nonneg (sq_nonneg _) (nn i)) (by positivity))
      (div_nonneg (nn' i) (by positivity))
  let A (j : ℕ) := (V j).filter (fun a => q a = 1)
  let T (j : ℕ) := (E j).filter (fun e => ∀ a ∈ e, q a = 1)
  have supply (j : ℕ) (hj : j ∈ I) : k j + r j ≤ (A j).card := by
    have eq : (∑ a ∈ V j, q a) = ((A j).card : ℚ) := by
      simp only [A,← sum_boole]
      refine sum_congr rfl fun a ha => ?_
      rcases bits a (mem_biUnion.mpr ⟨j,hj,ha⟩) with h | h <;> simp [h]
    have a := loc j hj
    unfold L at a
    have b := lt_of_le_of_lt
      (le_add_of_nonneg_right (div_nonneg (nn' j) (show (0:ℚ) ≤ r j+1 by positivity))) a
    rw [div_lt_iff₀ (by positivity),one_mul,eq] at b
    by_contra! h
    have low : ((A j).card : ℚ)+1 ≤ (k j : ℚ)+r j := by exact_mod_cast h
    have c := pow_le_pow_left₀ (by positivity : 0 ≤ (r j : ℚ)+1)
      (show (r j : ℚ)+1 ≤ (k j : ℚ)+2*r j-(A j).card by linarith) 2
    nlinarith [nn j]
  have budget (j : ℕ) (hj : j ∈ I) : (T j).card ≤ r j := by
    have a := loc j hj
    unfold L at a
    have b : (∑ e ∈ E j, ∏ x ∈ e, q x) / ((r j : ℚ)+1) < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg
        (add_nonneg (sq_nonneg _) (nn j)) (by positivity))) a
    rw [div_lt_iff₀ (by positivity),one_mul] at b
    have val : ((T j).card : ℚ) = ∑ e ∈ T j, ∏ x ∈ e, q x := by
      rw [sum_congr rfl (g := fun _ => (1 : ℚ))
        (fun e he => prod_eq_one (mem_filter.mp he).2)]
      simp [T]
    have bound : ((T j).card : ℚ) < (r j : ℚ)+1 := by
      rw [val]
      exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun e _ _ => ep e)) b
    have h : (T j).card < r j + 1 := by exact_mod_cast bound
    omega
  let pick (j : ℕ) (e : Finset ℕ) :=
    if h : ∃ a ∈ e, a ∈ V j then h.choose else 0
  let D (j : ℕ) := (T j).image (pick j)
  let B (j : ℕ) := A j \ D j
  have sub (j : ℕ) : B j ⊆ V j := sdiff_subset.trans (filter_subset _ _)
  refine ⟨B,?_,?_⟩
  · intro j hj
    refine ⟨sub j,?_⟩
    have a := supply j hj
    have b : (D j).card ≤ r j := card_image_le.trans (budget j hj)
    have c : (A j).card ≤ (B j).card + (D j).card := card_le_card_sdiff_add_card
    omega
  intro j hj e he bad
  have hit := touches j hj e he
  have spec : pick j e ∈ e ∧ pick j e ∈ V j := by
    simp only [pick,dif_pos hit]
    exact hit.choose_spec
  have inside : e ∈ T j := by
    refine mem_filter.mpr ⟨he,?_⟩
    intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (bad ha)
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp (bad spec.1)
  have eq := sep i hi j hj _ (sub i hm) spec.2
  subst i
  exact (mem_sdiff.mp hm).2 (mem_image_of_mem _ inside)

lemma dyadic_index {i j a : ℕ} (hi : a ∈ Ico (2^i) (2^(i+1)))
    (hj : a ∈ Ico (2^j) (2^(j+1))) : i = j := by
  obtain ⟨il,iu⟩ := mem_Ico.mp hi
  obtain ⟨jl,ju⟩ := mem_Ico.mp hj
  rcases lt_trichotomy i j with h | h | h
  · exact (iu.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans jl)).elim
  · exact h
  · exact (ju.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans il)).elim

lemma sidon_of_diff (B : Finset ℕ)
    (h : ∀ a ∈ B, ∀ b ∈ B, ∀ u ∈ B, ∀ v ∈ B,
      b < a → v < u → a-b = u-v → a = u ∧ b = v) :
    IsSidon (B : Set ℕ) := by
  intro a ha b hb u hu v hv e
  rcases lt_trichotomy a b with l | l | l
  · have eq := h b hb a ha u hu v hv l (by omega) (by omega)
    exact Or.inr ⟨eq.2,eq.1.symm⟩
  · exact Or.inl ⟨l,by omega⟩
  · have eq := h a ha b hb v hv u hu l (by omega) (by omega)
    exact Or.inr ⟨eq.1,eq.2.symm⟩

lemma finite_horizon (h1 : H1) (h2 : H2) (N : ℕ) :
    let V := fun j : ℕ => Ico (2^j) (2^(j+1) : ℕ)
    ∃ B : ℕ → Finset ℕ, (∀ j ≤ N, B j ⊆ V j ∧ 2^j ≤ (B j).card^2 * (j+2)^4) ∧
      ∀ i j, i ≤ j → j ≤ N → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
        b < a → v < u → a-b = u-v → a = u ∧ b = v := by
  intro V
  obtain ⟨E,k,r,p,size,touch,hit,hp,hcost⟩ := h2 N
  obtain ⟨B,hB,avoid⟩ := h1 (Iic N) V E k r
    (fun _ _ _ _ _ ha hb => dyadic_index ha hb)
    (fun j hj => touch j (mem_Iic.mp hj)) p hp hcost
  refine ⟨B,?_,?_⟩
  · intro j hj
    have d := hB j (mem_Iic.mpr hj)
    exact ⟨d.1,(size j hj).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left d.2 2))⟩
  · intro i j hij hj a ha b hb u hu v hv ab uv eq
    have hi := mem_Iic.mpr (hij.trans hj)
    have hj' := mem_Iic.mpr hj
    by_contra ne
    obtain ⟨e,he,sub⟩ := hit i j hij hj a ((hB i hi).1 ha) b ((hB i hi).1 hb)
      u ((hB j hj').1 hu) v ((hB j hj').1 hv) ab uv eq ne
    apply avoid j hj' e he
    apply sub.trans
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_biUnion.mpr ⟨i,hi,ha⟩
    · exact mem_biUnion.mpr ⟨i,hi,hb⟩
    · exact mem_biUnion.mpr ⟨j,hj',hu⟩
    · exact mem_biUnion.mpr ⟨j,hj',hv⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos39.erdos_39.R2.lean#L43-L55 (via LTS Wiki)
/-- Uniform finite certificates give one infinite packing. -/
theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R2_H1_R1.H1 := by
  classical
  intro h1 h2
  let V := fun j : ℕ => Ico (2^j) (2^(j+1) : ℕ)
  let B (f : ℕ → Bool) (j : ℕ) := (V j).filter (fun a => f a = true)
  let P (n : ℕ) (f : ℕ → Bool) :=
    ∀ j : ℕ, 2^(j+1) ≤ n →
      2^j ≤ (B f j).card^2 * (j+2)^4 ∧
        ∀ i ≤ j, ∀ a ∈ B f i, ∀ b ∈ B f i, ∀ u ∈ B f j, ∀ v ∈ B f j,
          b < a → v < u → a-b = u-v → a = u ∧ b = v
  have loc (n : ℕ) (f g : ℕ → Bool) (h : ∀ i ≤ n, f i = g i) (pf : P n f) : P n g := by
    intro j hj
    have same (i : ℕ) (hi : i ≤ j) : B g i = B f i := by
      refine filter_congr fun a ha => ?_
      have bound := (mem_Ico.mp ha).2.trans_le
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hi)).trans hj)
      rw [h a bound.le]
    rw [same j le_rfl]
    refine ⟨(pf j hj).1,?_⟩
    intro i hi
    rw [same i hi]
    exact (pf j hj).2 i hi
  have fin (N : ℕ) : ∃ f, ∀ n ≤ N, P n f := by
    obtain ⟨A,ha,sep⟩ := finite_horizon h1 h2 N
    let f (a : ℕ) := decide (a ∈ (Iic N).biUnion A)
    have same (i : ℕ) (hi : i ≤ N) : B f i = A i := by
      ext a
      rw [show B f i = (V i).filter (fun a => f a = true) from rfl,mem_filter]
      simp only [f,decide_eq_true_eq,mem_biUnion,mem_Iic]
      constructor
      · rintro ⟨mem,j,hj,haj⟩
        have eq := dyadic_index mem ((ha j hj).1 haj)
        exact eq.symm ▸ haj
      · intro h
        exact ⟨(ha i hi).1 h,i,hi,h⟩
    refine ⟨f,?_⟩
    intro n hn j hj
    have h : j ≤ N := by
      have h' : j+1 < 2^(j+1) := Nat.lt_two_pow_self
      omega
    rw [same j h]
    refine ⟨(ha j h).2,?_⟩
    intro i hi
    rw [same i (hi.trans h)]
    exact sep i j hi h
  obtain ⟨f,hf⟩ := OMA.R_Erdos39_erdos_39_R2.compact_prefix_conditions P loc fin
  have good (j : ℕ) := hf (2^(j+1)) j le_rfl
  have sub (j : ℕ) : B f j ⊆ V j := filter_subset _ _
  refine ⟨B f,sub,fun j => sidon_of_diff _ ((good j).2 j le_rfl),fun j => (good j).1,?_⟩
  intro i j hij a ha b hb u hu v hv ab uv eq
  have e := (good j).2 i hij.le a ha b hb u hu v hv ab uv eq
  have mem : a ∈ V j := e.1.symm ▸ sub j hu
  exact hij.ne (dyadic_index (sub i ha) mem)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos39.erdos_39.R2.lean#L222-L228 (via LTS Wiki)
/-- Sharpness of the test. A packing gives zero potential by using the
indicator weights, no deletion slack, and the actual cardinalities. -/
theorem necessary (h : OMA.R_Erdos39_erdos_39_R2_H1_R1.H1) : H2 := by
  classical
  obtain ⟨B,hB,sid,size,sep⟩ := h
  intro N V
  let p (a : ℕ) : ℚ := if ∃ j, a ∈ B j then 1 else 0
  let E (j : ℕ) := (Iio (2^(j+1) : ℕ)).powerset.filter (fun e =>
      (∃ x ∈ e, x ∈ V j) ∧ ∃ x ∈ e, p x = 0)
  have weight (a : ℕ) : p a = 0 ∨ p a = 1 := by unfold p; split <;> simp
  have good (j a : ℕ) (ha : a ∈ V j) : p a = 1 ↔ a ∈ B j := by
    simp only [p,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
    constructor
    · rintro ⟨i,hi⟩
      have eq := dyadic_index (hB i hi) ha
      exact eq ▸ hi
    · exact fun h => ⟨j,h⟩
  refine ⟨E,fun j => (B j).card,fun _ => 0,p,fun j _ => size j,
    fun j _ e he => (mem_filter.mp he).2.1,?_,?_,?_⟩
  · intro i j hij _ a ha b hb u hu v hv ab uv eq ne
    refine ⟨{a,b,u,v},mem_filter.mpr ⟨mem_powerset.mpr ?_,⟨u,by simp,hu⟩,?_⟩,Subset.rfl⟩
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hij)
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rw [mem_Iio]
      rcases hx with rfl | rfl | rfl | rfl
      · exact (mem_Ico.mp ha).2.trans_le le
      · exact (mem_Ico.mp hb).2.trans_le le
      · exact (mem_Ico.mp hu).2
      · exact (mem_Ico.mp hv).2
    · by_contra! h
      have ba := (good i a ha).mp ((weight a).resolve_left (h a (by simp)))
      have bb := (good i b hb).mp ((weight b).resolve_left (h b (by simp)))
      have bu := (good j u hu).mp ((weight u).resolve_left (h u (by simp)))
      have bv := (good j v hv).mp ((weight v).resolve_left (h v (by simp)))
      rcases hij.eq_or_lt with rfl | lt
      · exact ne (OMA.R_Erdos39_erdos_39_R2.sidon_positive_difference_unique
          _ (sid _) ba bb bu bv ab uv eq)
      · exact sep i j lt a ba b bb u bu v bv ab uv eq
  · intro a
    rcases weight a with h | h <;> simp [h]
  · have total (j : ℕ) : (∑ a ∈ V j, p a) = ((B j).card : ℚ) := by
      have eq : B j = (V j).filter (fun a => p a = 1) := by
        ext a
        rw [mem_filter]
        exact ⟨fun h => ⟨hB j h,(good j a (hB j h)).mpr h⟩,fun h => (good j a h.1).mp h.2⟩
      rw [eq,← sum_boole]
      refine sum_congr rfl fun a _ => ?_
      rcases weight a with h | h <;> simp [h]
    have var (j : ℕ) : (∑ a ∈ V j, p a * (1-p a)) = 0 := by
      refine sum_eq_zero fun a _ => ?_
      rcases weight a with h | h <;> simp [h]
    have cost (j : ℕ) : (∑ e ∈ E j, ∏ a ∈ e, p a) = 0 := by
      refine sum_eq_zero fun e he => ?_
      obtain ⟨x,hx,hz⟩ := (mem_filter.mp he).2.2
      exact prod_eq_zero hx hz
    simp [var,cost,total]

end OMA.R_Erdos39_erdos_39_R2_H1_R1_H1_R1
