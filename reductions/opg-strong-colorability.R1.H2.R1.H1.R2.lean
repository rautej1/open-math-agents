import OMAReductions.R_opg_strong_colorability_R1_H2_R1
import Mathlib

/-!
Strong four-colorability via minimum monochromatic edge cuts.
A two-edge monochromatic path forces a family of alternative
centers in the same partition block.
-/

namespace OMA.R_opg_strong_colorability_R1_H2_R1_H1_R2
open Classical Finset SimpleGraph OMA.S_opg_strong_colorability
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Changing one entry changes the sum of all row weights by twice
the change in that entry's own row. -/
lemma change_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (c d : V → Bool) (x : V) (h : ∀ z, z ≠ x → d z = c z) :
    let R := fun (f : V → Bool) u =>
      ((G.neighborFinset u).filter fun v => f v = f u).card
    (∑ u,R d u) + 2*R c x = (∑ u,R c u) + 2*R d x := by
  let R := fun (f : V → Bool) u =>
    ((G.neighborFinset u).filter fun v => f v = f u).card
  let a := fun (f : V → Bool) u v => if G.Adj u v ∧ f v = f u then 1 else 0
  have ha (f u) : R f u = ∑ v,a f u v := by
    have H : ((G.neighborFinset u).filter fun v => f v = f u) =
        univ.filter (fun v => G.Adj u v ∧ f v = f u) := by ext; simp
    unfold R
    rw [H,card_filter]
  have hw (f : V → Bool) (u v) : a f u v = a f v u := by
    unfold a
    simp only [G.adj_comm,eq_comm]
  have hs (u : V) : R d u + a c x u + (if u=x then R c x else 0) =
      R c u + a d x u + (if u=x then R d x else 0) := by
    by_cases hu : u=x
    · subst u
      simp [a,add_comm]
    rw [if_neg hu,if_neg hu,add_zero,add_zero,ha,ha,hw c x u,hw d x u]
    rw [←add_sum_erase _ _ (mem_univ x),←add_sum_erase univ (a c u) (mem_univ x)]
    have he : ∑ v ∈ univ.erase x,a d u v = ∑ v ∈ univ.erase x,a c u v := by
      exact sum_congr rfl fun v hv => by simp only [a,h u hu,h v (mem_erase.mp hv).1]
    rw [he]
    omega
  have H := sum_congr (s₁ := univ) rfl (fun u _ => hs u)
  simp only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true,←ha] at H
  dsimp only
  change (∑ u,R d u) + 2*R c x = (∑ u,R c u) + 2*R d x
  omega

omit [DecidableEq V] in
lemma full_row (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (x : V) (hdeg : G.maxDegree ≤ 2) :
    2 ≤ ((G.neighborFinset x).filter fun v => c v = c x).card ↔
      G.degree x = 2 ∧ ∀ v, G.Adj x v → c v = c x := by
  have hd := G.degree_le_maxDegree x
  rw [←G.card_neighborFinset_eq_degree] at hd ⊢
  constructor
  · intro h
    have hh := eq_of_subset_of_card_le (filter_subset _ _) ((hd.trans hdeg).trans h)
    rw [hh] at h
    exact ⟨by omega,fun v hv => (mem_filter.mp
      (show v ∈ ((G.neighborFinset x).filter fun t => c t = c x) from
        hh.symm ▸ (G.mem_neighborFinset x v).mpr hv)).2⟩
  · rintro ⟨h,h'⟩
    rw [filter_true_of_mem (fun v hv => h' v ((G.mem_neighborFinset x v).mp hv)),h]

lemma balanced (p : V → V) (hp : ∀ x, (univ.filter fun v => p v = x).card ≤ 4) :
    ∃ c : V → Bool, ∀ x b, (univ.filter fun v => p v = x ∧ c v = b).card ≤ 2 := by
  let P := fun x => univ.filter fun v => p v = x
  have ht (x) : ∃ T ⊆ P x, T.card = min 2 (P x).card :=
    exists_subset_card_eq (min_le_right _ _)
  choose T h h' using ht
  refine ⟨fun v => decide (v ∈ T (p v)),?_⟩
  intro x b
  have hx : (P x).card ≤ 4 := hp x
  cases b
  · apply le_trans (b := (P x \ T x).card)
    · apply card_le_card
      intro v hv
      obtain ⟨hu,he,hv⟩ := mem_filter.mp hv
      simp only [he,decide_eq_false_iff_not] at hv
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,he⟩,hv⟩
    rw [card_sdiff_of_subset (h x),h' x]
    omega
  · apply le_trans (b := (T x).card)
    · apply card_le_card
      intro v hv
      obtain ⟨_,he,hv⟩ := mem_filter.mp hv
      simpa [he] using hv
    rw [h' x]
    exact min_le_left _ _

lemma recolor (p : V → V) (c : V → Bool)
    (h : ∀ x b, (univ.filter fun v => p v = x ∧ c v = b).card ≤ 2)
    (u : V) (hs : (univ.filter fun v => p v = p u ∧ c v = !(c u)).card < 2) :
    ∀ x b, (univ.filter fun v => p v = x ∧
      Function.update c u (!(c u)) v = b).card ≤ 2 := by
  intro x b
  by_cases hu : p u = x ∧ (!(c u)) = b
  · obtain ⟨rfl,rfl⟩ := hu
    refine le_trans (card_le_card ?_) ((card_insert_le u _).trans (Nat.succ_le_of_lt hs))
    intro v hv
    by_cases he : v = u
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (by simpa [Function.update_of_ne he] using hv)
  apply le_trans _ (h x b)
  apply card_le_card
  intro v hv
  by_cases he : v = u
  · subst v
    exact (hu (by simpa using hv)).elim
  simpa [Function.update_of_ne he] using hv

lemma exchange (p : V → V) (c : V → Bool)
    (h : ∀ x b, (univ.filter fun v => p v = x ∧ c v = b).card ≤ 2)
    (u v : V) (hp : p v = p u) :
    ∀ x b, (univ.filter fun w => p w = x ∧
      c (Equiv.swap u v w) = b).card ≤ 2 := by
  intro x b
  apply le_trans _ (h x b)
  apply card_le_card_of_injOn (Equiv.swap u v)
  · intro w hw
    have hw' : p (Equiv.swap u v w) = p w := by
      by_cases hw : w=u
      · simp [hw,hp]
      by_cases hw' : w=v
      · simp [hw',hp]
      rw [Equiv.swap_apply_of_ne_of_ne hw hw']
    obtain ⟨_,he,hc⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,hw'.trans he,hc⟩
  · exact (Equiv.swap u v).injective.injOn

/-- A family of minimum-cost balanced splits is closed under moving
any monochromatic two-edge center to either of its opposite blockmates.
All three candidate centers have degree two, and each has all its
neighbors on the same side of the original split. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree ≤ 2 → ∀ p : V → V, (∀ a, (univ.filter fun v => p v = a).card ≤ 4) →
    ∃ W : Finset (V → Bool), W.Nonempty ∧
    ∀ c ∈ W,
      (∀ a b, (univ.filter fun v => p v = a ∧ c v = b).card ≤ 2) ∧
      ∀ x, G.degree x = 2 → (∀ v, G.Adj x v → c v = c x) →
        let T := univ.filter (fun v => p v = p x ∧ c v = !(c x))
        T.card = 2 ∧ ∀ y ∈ T,
          G.degree y = 2 ∧ (∀ v, G.Adj y v → c v = c x) ∧
          (fun v => c (Equiv.swap x y v)) ∈ W

set_option maxHeartbeats 1500000 in
theorem solved : H1 := by
  intro V _ _ G _ hd p hp
  let R := fun (f : V → Bool) u =>
    ((G.neighborFinset u).filter fun v => f v = f u).card
  let L := fun f => ∑ u, R f u
  let B := fun c : V → Bool => ∀ a b, (univ.filter fun v => p v = a ∧ c v = b).card ≤ 2
  obtain ⟨f,hf⟩ := balanced p hp
  obtain ⟨g,hg,hmin⟩ := (univ.filter B).exists_min_image L
    ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  let W := (univ.filter B).filter fun c => L c = L g
  refine ⟨W,⟨g,mem_filter.mpr ⟨hg,rfl⟩⟩,?_⟩
  intro c hc
  obtain ⟨hbc,hL⟩ := mem_filter.mp hc
  have hb : B c := (mem_filter.mp hbc).2
  have opt (f) (h : B f) : L c ≤ L f :=
    hL.trans_le (hmin f (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨hb,?_⟩
  intro x hx hh
  let T := univ.filter (fun v => p v = p x ∧ c v = !(c x))
  let d := Function.update c x (!(c x))
  have hd' (z) (h : z ≠ x) : d z = c z := Function.update_of_ne h _ _
  have hx' : R c x ≥ 2 := (full_row G c x hd).mpr ⟨hx,hh⟩
  have hz : R d x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z h
    obtain ⟨hz,he⟩ := mem_filter.mp h
    have hu := (G.mem_neighborFinset x z).mp hz
    rw [hd' z hu.ne.symm,hh z hu,show d x = !(c x) by simp [d]] at he
    cases hcx : c x <;> simp [hcx] at he
  have drop : L d + 2*R c x = L c + 2*R d x := change_one G c d x hd'
  have ht : T.card = 2 := by
    have h' : T.card ≤ 2 := hb (p x) (!(c x))
    by_contra hne
    have := opt d (recolor p c hb x (show T.card < 2 by omega))
    omega
  refine ⟨ht,?_⟩
  intro y hy
  obtain ⟨hp',hy'⟩ := (mem_filter.mp hy).2
  have hxy : x ≠ y := by
    intro he
    rw [←he] at hy'
    cases hcx : c x <;> simp [hcx] at hy'
  have hna : ¬G.Adj y x := by
    intro ha
    have he := hh y ha.symm
    rw [he] at hy'
    cases hcx : c x <;> simp [hcx] at hy'
  let e := fun v => c (Equiv.swap x y v)
  have he (v) (hv : v ≠ y) : e v = d v := by
    by_cases h : v = x
    · simp [h,e,d,hy']
    rw [hd' v h]
    exact congrArg c (Equiv.swap_apply_of_ne_of_ne h hv)
  have increase : L e + 2*R d y = L d + 2*R e y := change_one G d e y he
  have hbe : B e := exchange p c hb x y hp'
  have hlo := opt e hbe
  have hup : R e y ≤ 2 :=
    (card_filter_le _ _).trans ((G.degree_le_maxDegree y).trans hd)
  obtain ⟨hydeg,hf⟩ := (full_row G e y hd).mp (show R e y ≥ 2 by omega)
  refine ⟨hydeg,?_,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hbe⟩,?_⟩⟩
  · intro v hv
    have hn : v ≠ x := fun h => hna (h ▸ hv)
    have h := hf v hv
    rw [he v hv.ne.symm,hd' v hn,show e y = c x by simp [e]] at h
    exact h
  · change L e = L g
    omega

/-- Refine the Boolean classes by independently coloring the residual
matching and enforcing the two-element subblocks via the degree-one
result of the ancestor reduction. -/
lemma refine_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree ≤ 2) (p : V → V) (c : V → Bool)
    (hc : ∀ x b, (univ.filter fun v => p v = x ∧ c v = b).card ≤ 2)
    (hs : ¬∃ x, G.degree x = 2 ∧ ∀ v, G.Adj x v → c v = c x) :
    ∃ f : V → Fin 4, (∀ u v, G.Adj u v → f u ≠ f v) ∧
      ∀ u v, p u = p v → u ≠ v → f u ≠ f v := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hdeg : H.maxDegree ≤ 1 := by
    refine H.maxDegree_le_of_forall_degree_le _ fun x => ?_
    have he : H.neighborFinset x = (G.neighborFinset x).filter (fun v => c v = c x) := by
      ext v
      rw [mem_neighborFinset,mem_filter,mem_neighborFinset]
      exact and_congr_right (fun _ => eq_comm)
    rw [←H.card_neighborFinset_eq_degree,he]
    exact Nat.le_of_not_gt fun h => hs ⟨x,(full_row G c x hd).mp h⟩
  have hr (v : V) : ∃ w, p w = p v ∧ c w = c v := ⟨v,rfl,rfl⟩
  let q := fun v => Classical.choose (hr v)
  have he (v : V) : p (q v) = p v ∧ c (q v) = c v := Classical.choose_spec (hr v)
  have hq (x : V) : (univ.filter fun v => q v = x).card ≤ 2 := by
    apply le_trans _ (hc (p x) (c x))
    refine card_le_card fun v hv => ?_
    obtain ⟨hv,rfl⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(he v).1.symm,(he v).2.symm⟩
  have aux : ∃ d : V → Fin 2, (∀ u v,H.Adj u v → d u ≠ d v) ∧
      ∀ u v, q u = q v → u ≠ v → d u ≠ d v := by
    by_cases h : H.maxDegree = 1
    · exact OMA.R_opg_strong_colorability_R1.maxDegree_one_strongly_colorable H h q hq
    have hh (u v) : ¬H.Adj u v := by
      intro huv
      have hpos := card_pos.mpr (show (H.neighborFinset u).Nonempty from
        ⟨v,(H.mem_neighborFinset u v).mpr huv⟩)
      rw [H.card_neighborFinset_eq_degree] at hpos
      have := H.degree_le_maxDegree u
      omega
    have hd' (x : V) : ∃ γ : V → Fin 2, ∀ u v, q u = x → q v = x → u ≠ v → γ u ≠ γ v := by
      let S := univ.filter fun v => q v = x
      obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card ↥S ≤ Fintype.card (Fin 2) by
          rw [Fintype.card_fin,Fintype.card_coe]
          exact hq x)
      refine ⟨fun u => if h : u ∈ S then j ⟨u,h⟩ else 0,?_⟩
      intro u v hu hv hne heq
      have hu' : u ∈ S := mem_filter.mpr ⟨mem_univ _,hu⟩
      have hv' : v ∈ S := mem_filter.mpr ⟨mem_univ _,hv⟩
      dsimp only at heq
      rw [dif_pos hu',dif_pos hv'] at heq
      exact hne (congrArg Subtype.val (j.injective heq))
    choose γ hγ using hd'
    refine ⟨fun v => γ (q v) v,fun u v huv => (hh u v huv).elim,?_⟩
    intro u v he' hne
    dsimp only
    rw [he']
    exact hγ _ u v he' rfl hne
  obtain ⟨d,h₁,h₂⟩ := aux
  let α := Fintype.equivOfCardEq (α := Bool × Fin 2) (β := Fin 4) (by decide)
  refine ⟨fun u => α (c u,d u),?_,?_⟩
  · intro u v huv h
    obtain ⟨h',h''⟩ := Prod.mk.inj (α.injective h)
    exact h₁ u v ⟨huv,h'⟩ h''
  · intro u v hp hne h
    obtain ⟨h',h''⟩ := Prod.mk.inj (α.injective h)
    have hq' : q u = q v := by simp [q,hp,h']
    exact h₂ u v hq' hne h''

/-- Defect triples of different colors do not interact by graph edges.
Exchange at the first center leaves the second center in place, so the
second center's alternatives must still have the same neighborhood color. -/
lemma separated (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V)
    (W : Finset (V → Bool)) (hW : ∀ c ∈ W, ∀ x, G.degree x = 2 →
      (∀ v, G.Adj x v → p v ≠ p x ∧ c v = c x) →
      let T := univ.filter (fun v => p v = p x ∧ c v = !(c x))
      T.card = 2 ∧ ∀ y ∈ T,
        G.degree y = 2 ∧ (∀ v, G.Adj y v → p v ≠ p x ∧ c v = c x) ∧
        (fun v => c (Equiv.swap x y v)) ∈ W)
    (c) (hc : c ∈ W) (x z) (dx : G.degree x = 2) (dz : G.degree z = 2)
    (hx : ∀ v, G.Adj x v → p v ≠ p x ∧ c v = c x)
    (hz : ∀ v, G.Adj z v → p v ≠ p z ∧ c v = c z)
    (h : c x ≠ c z) (y w : V) (hy : p y = p x) (hw : p w = p z)
    (cy : c y = !(c x)) (cw : c w = !(c z)) : ¬G.Adj y w := by
  intro ha
  have hp : p x ≠ p z := by
    intro he
    have hu := ((hW c hc x dx hx).2 y (mem_filter.mpr ⟨mem_univ _,hy,cy⟩)).2.1 w ha
    exact hu.1 (hw.trans he.symm)
  obtain ⟨_,ny,hs⟩ := (hW c hc x dx hx).2 y (mem_filter.mpr ⟨mem_univ _,hy,cy⟩)
  let d := fun v => c (Equiv.swap x y v)
  have he (v) (hpv : p v = p z) : d v = c v := by
    have hx' : v ≠ x := fun e => hp (e ▸ hpv)
    have hy' : v ≠ y := fun e => hp (hy.symm.trans (e ▸ hpv))
    unfold d
    rw [Equiv.swap_apply_of_ne_of_ne hx' hy']
  have nh (v) (hv : G.Adj z v) : p v ≠ p z ∧ d v = d z := by
    have hx' : v ≠ x := by
      rintro rfl
      exact h (hz v hv).2
    have hy' : v ≠ y := by
      rintro rfl
      exact h ((ny z hv.symm).2.symm)
    refine ⟨(hz v hv).1,?_⟩
    rw [he z rfl]
    unfold d
    rw [Equiv.swap_apply_of_ne_of_ne hx' hy']
    exact (hz v hv).2
  have hc' : d w = !(d z) := by rw [he w hw,he z rfl,cw]
  have hu := ((hW d hs z dz nh).2 w (mem_filter.mpr ⟨mem_univ _,hw,hc'⟩)).2.1 y ha.symm
  have hdy : d y = c x := by simp [d]
  exact h (hdy.symm.trans (hu.2.trans (he z rfl)))

/-- The remaining partitions admit a nonempty family of balanced splits.
Every member has a monochromatic two-edge center with both edges leaving
its block. All such centers can move to either opposite blockmate, and
triples of opposite colors are anticomplete. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 2 → 2 * G.maxDegree < Fintype.card V →
    2 * G.maxDegree < (univ.filter fun v : V => 0 < G.degree v).card →
    ¬ G.Connected → ∀ p : V → V, (∀ a, (univ.filter fun v => p v = a).card ≤ 4) →
    ∀ W : Finset (V → Bool), W.Nonempty →
    (∀ c ∈ W,
      (∀ a b, (univ.filter fun v => p v = a ∧ c v = b).card ≤ 2) ∧
      (∃ x, G.degree x = 2 ∧ ∀ v, G.Adj x v → p v ≠ p x ∧ c v = c x) ∧
      (∀ x, G.degree x = 2 → (∀ v, G.Adj x v → p v ≠ p x ∧ c v = c x) →
        let T := univ.filter (fun v => p v = p x ∧ c v = !(c x))
        T.card = 2 ∧ ∀ y ∈ T,
          G.degree y = 2 ∧ (∀ v, G.Adj y v → p v ≠ p x ∧ c v = c x) ∧
          (fun v => c (Equiv.swap x y v)) ∈ W) ∧
      (∀ x z, G.degree x = 2 → G.degree z = 2 →
        (∀ v, G.Adj x v → p v ≠ p x ∧ c v = c x) →
        (∀ v, G.Adj z v → p v ≠ p z ∧ c v = c z) →
        c x ≠ c z → ∀ y w, p y = p x → p w = p z →
          c y = !(c x) → c w = !(c z) → ¬G.Adj y w)) →
    ∃ f : V → Fin 4, (∀ u v, G.Adj u v → f u ≠ f v) ∧
      ∀ u v, p u = p v → u ≠ v → f u ≠ f v

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R1_H2_R1.H1 := by
  intro h₁ h₂ V _ _ G _ hd hn ha hnc
  rw [hd]
  intro p hp
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ p u ≠ p v
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hl : H ≤ G := fun _ _ h => h.1
  have hd' : H.maxDegree ≤ 2 := by
    refine H.maxDegree_le_of_forall_degree_le _ fun x => ?_
    exact (H.degree_le_of_le hl).trans ((G.degree_le_maxDegree x).trans hd.le)
  have hf (x) : H.degree x = 2 ↔
      G.degree x = 2 ∧ ∀ v, G.Adj x v → p v ≠ p x := by
    have hs : H.neighborFinset x ⊆ G.neighborFinset x :=
      fun v hv => (G.mem_neighborFinset x v).mpr (((H.mem_neighborFinset x v).mp hv).1)
    have hle := G.degree_le_maxDegree x
    constructor
    · intro he
      have hh : H.neighborFinset x = G.neighborFinset x :=
        eq_of_subset_of_card_le hs (by rw [G.card_neighborFinset_eq_degree,
          H.card_neighborFinset_eq_degree,he];omega)
      refine ⟨by rw [←G.card_neighborFinset_eq_degree,←hh];exact he,?_⟩
      intro v hv
      have hm := (G.mem_neighborFinset x v).mpr hv
      rw [←hh] at hm
      exact ((H.mem_neighborFinset x v).mp hm).2.symm
    · rintro ⟨he,h⟩
      have hh : H.neighborFinset x = G.neighborFinset x :=
        Subset.antisymm hs (fun v hv => (H.mem_neighborFinset x v).mpr
          ⟨(G.mem_neighborFinset x v).mp hv,(h v ((G.mem_neighborFinset x v).mp hv)).symm⟩)
      rw [←H.card_neighborFinset_eq_degree,hh]
      exact he
  obtain ⟨W,hw,hW⟩ := h₁ V H hd' p hp
  by_cases h : ∃ c ∈ W, ¬∃ x, H.degree x = 2 ∧ ∀ v, H.Adj x v → c v = c x
  · obtain ⟨c,hc,hs⟩ := h
    obtain ⟨f,hf,hg⟩ := refine_split H hd' p c (hW c hc).1 hs
    refine ⟨f,?_,hg⟩
    intro u v huv
    by_cases he : p u = p v
    · exact hg u v he huv.ne
    exact hf u v ⟨huv,he⟩
  have lift (x) (dx : H.degree x = 2) {c : V → Bool} {b : Bool}
      (hc : ∀ v, H.Adj x v → c v = b) :
      G.degree x = 2 ∧ ∀ v, G.Adj x v → p v ≠ p x ∧ c v = b := by
    obtain ⟨d,h⟩ := (hf x).mp dx
    exact ⟨d,fun v hv => ⟨h v hv,hc v ⟨hv,(h v hv).symm⟩⟩⟩
  have hs : ∀ c ∈ W, ∀ x, G.degree x = 2 →
      (∀ v, G.Adj x v → p v ≠ p x ∧ c v = c x) →
      let T := univ.filter (fun v => p v = p x ∧ c v = !(c x))
      T.card = 2 ∧ ∀ y ∈ T,
        G.degree y = 2 ∧ (∀ v, G.Adj y v → p v ≠ p x ∧ c v = c x) ∧
        (fun v => c (Equiv.swap x y v)) ∈ W := by
    intro c hc x dx hx
    have he := (hf x).mpr ⟨dx,fun v hv => (hx v hv).1⟩
    obtain ⟨ht,hh⟩ := (hW c hc).2 x he (fun v hv => (hx v hv.1).2)
    refine ⟨ht,?_⟩
    intro y hy
    obtain ⟨d,hm,hw'⟩ := hh y hy
    have hpy := (mem_filter.mp hy).2.1
    obtain ⟨d',h'⟩ := lift y d hm
    exact ⟨d',by rw [←hpy];exact h',hw'⟩
  refine h₂ V G hd hn ha hnc p hp W hw ?_
  intro c hc
  refine ⟨(hW c hc).1,?_,hs c hc,separated G p W hs c hc⟩
  have hh : ∃ x, H.degree x = 2 ∧ ∀ v, H.Adj x v → c v = c x :=
    Classical.byContradiction fun he => h ⟨c,hc,he⟩
  obtain ⟨x,dx,hx⟩ := hh
  exact ⟨x,lift x dx hx⟩

end OMA.R_opg_strong_colorability_R1_H2_R1_H1_R2
