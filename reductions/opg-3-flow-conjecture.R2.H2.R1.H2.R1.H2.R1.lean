import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1

/-!
For a fixed balanced bisection in a 5-regular multigraph, it suffices to
test bonds whose edges all go from one color to the other in the same
direction across the bond. The final test uses only counts of internal
edges in the two color classes on one shore.

Related literature on mod-three orientable equipartitions and cuts:
Tutte's 3-flow Conjecture and Matchings in Bipartite Graphs,
Electronic Notes in Discrete Mathematics 7 (2001), 114-117.
Credit: @rautej1.
-/

namespace OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H2_R1

open Finset OMA.S_opg_3_flow_conjecture

section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {t h : E → V}
  {c : Finset V → ℤ} {w : Finset V → Finset V → ℤ} {B : Finset V → Finset V → Prop}
  (hc : ∀ S, c S = ∑ e, if (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S) then 1 else 0)
  (hw : ∀ X S, w X S = ∑ v ∈ S, if v ∈ X then -1 else 1)
  (hb : ∀ X S, B X S ↔ ∀ e,
    (t e ∈ S → h e ∉ S → t e ∉ X ∧ h e ∈ X) ∧
    (h e ∈ S → t e ∉ S → h e ∉ X ∧ t e ∈ X))
  (hd : ∀ v, (univ.filter (fun e => t e = v)).card +
    (univ.filter (fun e => h e = v)).card = 5)
  (hg : EdgeConnected t h 4)

include hc in
omit [Fintype V] in
lemma cut_formula (S : Finset V) :
    c S = ((univ.filter fun e =>
      (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)).card : ℤ) := by
  rw [hc, sum_boole]

include hc hg in
lemma cut_four (S : Finset V) (hs : S.Nonempty) (ho : Sᶜ.Nonempty) :
    4 ≤ c S := by
  classical
  rw [cut_formula hc]
  let F := univ.filter fun e => (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)
  change 4 ≤ (F.card : ℤ)
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ho
  by_contra hl
  have stay (a b : V) (ha : a ∈ S) (he : AdjAvoiding t h F a b) : b ∈ S := by
    rcases he with ⟨e,he,hp⟩
    by_contra hn
    apply he
    exact mem_filter.mpr ⟨mem_univ _, by grind⟩
  apply mem_compl.mp hv
  have path (b : V) (hp : Relation.ReflTransGen (AdjAvoiding t h F) u b) : b ∈ S := by
    induction hp with
    | refl => exact hu
    | tail _ he ih => exact stay _ _ ih he
  exact path v (hg F (by omega) u v)

include hc in
lemma cut_compl (S : Finset V) : c Sᶜ = c S := by
  rw [hc, hc]
  apply sum_congr rfl
  intro e _
  simp only [mem_compl]
  split_ifs <;> grind

include hw in
omit [Fintype V] in
lemma weight (X S : Finset V) :
    w X S = (S.card : ℤ) - 2 * (S ∩ X).card := by
  rw [hw]
  calc
    _ = ∑ v ∈ S, (1 - 2 * (if v ∈ X then 1 else 0) : ℤ) := by
      apply sum_congr rfl
      intro v _
      split <;> norm_num
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter]
      simp

include hw in
lemma dual_weight (X S : Finset V) : w Xᶜ S = -w X S := by
  rw [hw, hw, ← sum_neg_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ X <;> simp [hv]

include hw in
lemma other_shore (X S : Finset V) (hz : w X univ = 0) : w X Sᶜ = -w X S := by
  rw [hw] at hz
  rw [hw, hw, eq_neg_iff_add_eq_zero, sum_compl_add_sum]
  exact hz

include hb in
omit [Fintype E] in
lemma dual_boundary (X S : Finset V) : B Xᶜ Sᶜ ↔ B X S := by
  rw [hb,hb]
  simp only [mem_compl,not_not]
  constructor <;> intro ha e <;> specialize ha e <;> tauto

include hc hd in
omit [Fintype V] in
lemma toggle (S T : Finset V) (v : V) (i : E) (hv : t i = v ∨ h i = v)
    (hi : (t i ∈ S ∧ h i ∉ S) ∨ (t i ∉ S ∧ h i ∈ S))
    (hf : t i ∈ T ↔ h i ∈ T)
    (keep : ∀ a, a ≠ v → (a ∈ T ↔ a ∈ S)) : c T ≤ c S + 3 := by
  classical
  let f (A : Finset V) (e : E) : ℤ :=
    if (t e ∈ A ∧ h e ∉ A) ∨ (t e ∉ A ∧ h e ∈ A) then 1 else 0
  have pt (e : E) :
      f T e + (if e = i then 2 else 0) ≤
      f S e + (if t e = v then 1 else 0) + (if h e = v then 1 else 0) := by
    unfold f
    by_cases he : e = i
    · subst e
      rw [if_pos hi, if_pos rfl]
      split_ifs <;> grind
    rw [if_neg he]
    have ht := keep (t e)
    have hh := keep (h e)
    split_ifs <;> grind
  have total := sum_le_sum (s := univ) (fun e _ => pt e)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_boole (fun e => t e = v), sum_boole (fun e => h e = v)] at total
  have heq : (∑ e : E, if e = i then (2:ℤ) else 0) = 2 := by simp
  rw [heq] at total
  rw [hc,hc]
  change (∑ e, f T e) ≤ (∑ e, f S e) + 3
  have := hd v
  omega

include hc hw hb hd in
lemma tighten (X : Finset V) (bad : ∃ S, c S < 3 * w X S) :
    ∃ S, B X S ∧ c S < 3 * w X S := by
  classical
  let L := univ.filter fun S => c S < 3 * w X S
  obtain ⟨S,hs,hmax⟩ := exists_max_image L (w X) (by
    obtain ⟨T,ht⟩ := bad
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)
  have hbad : c S < 3 * w X S := (mem_filter.mp hs).2
  have maximal (T) (hT : c T ≤ c S + 3) (ha : w X T = w X S + 1) : False := by
    have := hmax T (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    omega
  refine ⟨S, (hb X S).mpr ?_, hbad⟩
  intro i
  have endpts (u v : V) (hpair : (t i = u ∧ h i = v) ∨ (t i = v ∧ h i = u))
      (hu : u ∈ S) (hv : v ∉ S) : u ∉ X ∧ v ∈ X := by
    have hi : (t i ∈ S ∧ h i ∉ S) ∨ (t i ∉ S ∧ h i ∈ S) := by grind
    constructor
    · intro hx
      apply maximal (S.erase u)
      · exact toggle hc hd S _ u i (by grind) hi
          (by simp only [mem_erase]; grind)
          (fun a ha => by simp [ha])
      · have ht := sum_erase_add S (fun z => if z ∈ X then (-1:ℤ) else 1) hu
        rw [if_pos hx] at ht
        rw [hw,hw]
        omega
    · by_contra hx
      apply maximal (insert v S)
      · exact toggle hc hd S _ v i (by grind) hi
          (by simp only [mem_insert]; grind)
          (fun a ha => by simp [ha])
      · rw [hw,hw,sum_insert hv,if_neg hx]
        omega
  exact ⟨endpts _ _ (.inl ⟨rfl,rfl⟩),endpts _ _ (.inr ⟨rfl,rfl⟩)⟩

include hc hw hb hg in
lemma indivisible (X S : Finset V)
    (hs : B X S) (bad : c S < 3 * w X S)
    (least : ∀ T, B X T → c T < 3 * w X T → c S ≤ c T) :
    ∀ A D : Finset V, A ∪ D = S → Disjoint A D → A.Nonempty → D.Nonempty →
      ∃ e, (t e ∈ A ∧ h e ∈ D) ∨ (t e ∈ D ∧ h e ∈ A) := by
  intro A D hu hdj ha hD
  by_contra! hsep
  have dis := Finset.disjoint_left.mp hdj
  have boundA : 4 ≤ c A := by
    obtain ⟨v,hv⟩ := hD
    exact cut_four hc hg A ha ⟨v, mem_compl.mpr (fun hm => dis hm hv)⟩
  have boundD : 4 ≤ c D := by
    obtain ⟨v,hv⟩ := ha
    exact cut_four hc hg D hD ⟨v, mem_compl.mpr (dis hv)⟩
  have pair (v : V) : v ∈ S ↔ v ∈ A ∨ v ∈ D := by rw [← hu, mem_union]
  have bd : B X A ∧ B X D := by
    rw [hb,hb]
    constructor <;> intro e <;> have he := (hb X S).mp hs e <;>
      have ht := pair (t e) <;> have hh := pair (h e) <;> specialize hsep e <;> (clear * - he ht hh hsep) <;> grind
  have costs : c A + c D = c S := by
    rw [hc, hc, hc, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have ht := pair (t e)
    have hh := pair (h e)
    have dt := @dis (t e)
    have dh := @dis (h e)
    specialize hsep e
    clear * - ht hh dt dh hsep
    split_ifs <;> grind
  have weights : w X A + w X D = w X S := by
    rw [hw,hw,hw,← hu, sum_union hdj]
  have lA := least A bd.1
  have lD := least D bd.2
  omega

include hc hw hb hd hg in
lemma witness (X : Finset V) (hz : w X univ = 0)
    (bad : ∃ T, c T < 3 * w X T) :
    ∃ S, B X S ∧ c S < 3 * w X S ∧
      (∀ U, U = S ∨ U = Sᶜ →
        ∀ A D : Finset V, A ∪ D = U → Disjoint A D → A.Nonempty → D.Nonempty →
          ∃ e, (t e ∈ A ∧ h e ∈ D) ∨ (t e ∈ D ∧ h e ∈ A)) := by
  classical
  let L := univ.filter fun T => B X T ∧ c T < 3 * w X T
  obtain ⟨S,hs,hmin⟩ := exists_min_image L c (by
    obtain ⟨T,ht⟩ := tighten hc hw hb hd X bad
    exact ⟨T, mem_filter.mpr ⟨mem_univ _,ht⟩⟩)
  obtain ⟨hbS,hnS⟩ := (mem_filter.mp hs).2
  have least (T) (hT : B X T) (hn : c T < 3*w X T) : c S ≤ c T :=
    hmin T (mem_filter.mpr ⟨mem_univ _, hT,hn⟩)
  refine ⟨S,hbS,hnS,?_⟩
  intro U hu
  rcases hu with rfl | rfl
  · exact indivisible hc hw hb hg X _ hbS hnS least
  apply indivisible hc hw hb hg Xᶜ _ ((dual_boundary hb X S).mpr hbS)
  · rw [cut_compl hc,dual_weight hw,other_shore hw _ _ hz,neg_neg]
    exact hnS
  intro T hT hn
  rw [cut_compl hc,← cut_compl hc T]
  apply least
  · simpa only [compl_compl] using (dual_boundary hb Xᶜ T).mpr hT
  rw [cut_compl hc,other_shore hw _ _ hz]
  rw [dual_weight hw] at hn
  exact hn

lemma push_sum (f : V → ℤ) (p : E → V) :
    (∑ e, f (p e)) = ∑ v, f v * ((univ.filter fun e => p e = v).card : ℤ) := by
  calc
    _ = ∑ e, ∑ v, f v * (if p e = v then (1:ℤ) else 0) := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← mul_sum, sum_boole]

include hd in
lemma incidence (f : V → ℤ) : (∑ e, (f (t e) + f (h e))) = 5 * ∑ v, f v := by
  rw [sum_add_distrib, push_sum f t, push_sum f h, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← mul_add, ← Nat.cast_add, hd]
  ring

include hc hw hb hd in
lemma identity (X S : Finset V) (hs : B X S)
    (d : Finset V → ℤ)
    (he : ∀ A, d A = ∑ e, if t e ∈ A ∧ h e ∈ A then 1 else 0) :
    5 * w X S = c S + 2 * (d (S \ X) - d (S ∩ X)) := by
  let f (v : V) : ℤ := if v ∈ S then (if v ∈ X then -1 else 1) else 0
  have hwf : w X S = ∑ v, f v := by
    rw [hw]
    unfold f
    rw [sum_ite_mem,univ_inter]
  rw [hwf, ← incidence hd, hc, he, he, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have hedge := (hb X S).mp hs e
  unfold f
  simp only [mem_sdiff,mem_inter]
  clear * - hedge
  grind

include hc hw hb hd hg in
theorem criterion (X : Finset V) (hz : w X univ = 0)
    (d : Finset V → ℤ)
    (he : ∀ A, d A = ∑ e, if t e ∈ A ∧ h e ∈ A then 1 else 0) :
    (∀ S, B X S →
      (∀ U, U = S ∨ U = Sᶜ →
        ∀ A D : Finset V, A ∪ D = U → Disjoint A D → A.Nonempty → D.Nonempty →
          ∃ e, (t e ∈ A ∧ h e ∈ D) ∨ (t e ∈ D ∧ h e ∈ A)) →
      2 ≤ w X S → d (S \ X) - d (S ∩ X) ≤ w X S) ↔
    (∀ S, 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
      (univ.filter fun e => (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)).card) := by
  constructor
  · intro test
    have low (S) : 3 * w X S ≤ c S := by
      by_contra! h
      obtain ⟨T,bt,bad,bond⟩ := witness hc hw hb hd hg X hz ⟨S,h⟩
      have pos : 0 < w X T := by
        have nn : 0 ≤ c T := by rw [cut_formula hc]; positivity
        omega
      have ne : T.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn, hw, sum_empty] at pos
        omega
      have nco : Tᶜ.Nonempty := by
        by_contra hn
        have hnz := other_shore hw X T hz
        rw [not_nonempty_iff_eq_empty.mp hn, hw, sum_empty] at hnz
        omega
      have h4 := cut_four hc hg T ne nco
      have := test T bt bond (by omega)
      have := identity hc hw hb hd X T bt d he
      omega
    intro S
    have hl := low S
    have hr := low Sᶜ
    rw [other_shore hw X S hz, cut_compl hc] at hr
    rw [weight hw, cut_formula hc] at hl hr
    omega
  · intro hall S bd _ _
    have hi := identity hc hw hb hd X S bd d he
    have hcut := hall S
    rw [weight hw,cut_formula hc] at hi
    rw [weight hw]
    omega

end

/-- Fixed-partition characterization. The two induced shores must be
connected, and each cut edge must go from outside X on the first shore to
inside X on the second. Only positive discrepancy at least two matters. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (t h : Fin m → Fin n), EdgeConnected t h 4 →
    (∀ v, (univ.filter (fun e => t e = v)).card +
      (univ.filter (fun e => h e = v)).card = 5) →
    ∀ X : Finset (Fin n), 2 * X.card = n →
    ((let d (A : Finset (Fin n)) := ∑ e, if t e ∈ A ∧ h e ∈ A then (1:ℤ) else 0;
    ∀ S : Finset (Fin n),
      (∀ e, (t e ∈ S → h e ∉ S → t e ∉ X ∧ h e ∈ X) ∧
        (h e ∈ S → t e ∉ S → h e ∉ X ∧ t e ∈ X)) →
      (∀ U, U = S ∨ U = Sᶜ →
        ∀ A D : Finset (Fin n), A ∪ D = U → Disjoint A D → A.Nonempty → D.Nonempty →
          ∃ e, (t e ∈ A ∧ h e ∈ D) ∨ (t e ∈ D ∧ h e ∈ A)) →
      2 ≤ (S.card : ℤ) - 2 * (S ∩ X).card →
        d (S \ X) - d (S ∩ X) ≤ (S.card : ℤ) - 2 * (S ∩ X).card) ↔
    (∀ S : Finset (Fin n), 3 * Int.natAbs (2 * ((S ∩ X).card : ℤ) - (S.card : ℤ)) ≤
      (univ.filter fun e => (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S)).card))

/-- The remaining existence problem uses only internal edge counts
on the restricted family of bonds. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (t h : Fin m → Fin n), EdgeConnected t h 4 →
    (∀ v, (univ.filter (fun e => t e = v)).card +
      (univ.filter (fun e => h e = v)).card = 5) →
    ∃ X : Finset (Fin n), 2 * X.card = n ∧
    let d (A : Finset (Fin n)) := ∑ e, if t e ∈ A ∧ h e ∈ A then (1:ℤ) else 0;
    ∀ S : Finset (Fin n),
      (∀ e, (t e ∈ S → h e ∉ S → t e ∉ X ∧ h e ∈ X) ∧
        (h e ∈ S → t e ∉ S → h e ∉ X ∧ t e ∈ X)) →
      (∀ U, U = S ∨ U = Sᶜ →
        ∀ A D : Finset (Fin n), A ∪ D = U → Disjoint A D → A.Nonempty → D.Nonempty →
          ∃ e, (t e ∈ A ∧ h e ∈ D) ∨ (t e ∈ D ∧ h e ∈ A)) →
      2 ≤ (S.card : ℤ) - 2 * (S ∩ X).card →
        d (S \ X) - d (S ∩ X) ≤ (S.card : ℤ) - 2 * (S ∩ X).card

theorem bond_criterion : H1 := by
  intro n m t h hg hd X hX
  let c (S : Finset (Fin n)) : ℤ := ∑ e,
    if (t e ∈ S ∧ h e ∉ S) ∨ (t e ∉ S ∧ h e ∈ S) then 1 else 0
  let w (P S : Finset (Fin n)) : ℤ := ∑ v ∈ S, if v ∈ P then -1 else 1
  let B (P S : Finset (Fin n)) := ∀ e,
    (t e ∈ S → h e ∉ S → t e ∉ P ∧ h e ∈ P) ∧
    (h e ∈ S → t e ∉ S → h e ∉ P ∧ t e ∈ P)
  let d (A : Finset (Fin n)) := ∑ e, if t e ∈ A ∧ h e ∈ A then (1:ℤ) else 0
  have hw (P S) : w P S = (S.card : ℤ) - 2 * (S ∩ P).card :=
    weight (w := w) (fun _ _ => rfl) P S
  have hz : w X univ = 0 := by
    rw [hw,card_univ,Fintype.card_fin,univ_inter]
    omega
  have ht := criterion (t := t) (h := h) (c := c) (w := w) (B := B)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) hd hg X hz d (fun _ => rfl)
  simp_rw [hw] at ht
  exact ht

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n m t h hg hd
  obtain ⟨X,hX,test⟩ := h2 n m t h hg hd
  exact ⟨X,hX,(h1 n m t h hg hd X hX).mp test⟩

end OMA.R_opg_3_flow_conjecture_R2_H2_R1_H2_R1_H2_R1
