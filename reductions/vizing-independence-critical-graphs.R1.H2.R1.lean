import OMAReductions.R_vizing_independence_critical_graphs_R1
import Mathlib

/-!
We prove Vizing's adjacency lemma (H1) by applying Hall's theorem to recolor
the star at the endpoint y of a deleted edge xy. Fix a smallest Hall obstruction.
A Kempe switch outside the component of y can repair its one-color deficit,
so missing colors are pairwise disjoint on the obstruction. Counting them gives H1.

For an independent set S, nonmaximum vertices of degree d distribute 1/(d-1)
per edge, with receipts bounded by one. Separately, distributing one unit per
vertex of S forces an overloaded neighbor if S is too large. Combining these
tests settles all S with at most two maximum-degree vertices, and gives global
and local necessary conditions on a counterexample. H2 is the case left open.
-/

namespace OMA.R_vizing_independence_critical_graphs_R1_H2_R1

open Classical SimpleGraph Finset OMA.S_vizing_independence_critical_graphs

lemma endpoints {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hF : F.Connected) (S : Finset V)
    (h : ∀ v, F.degree v + (if v ∈ S then 1 else 0) ≤ 2) : S.card ≤ 2 := by
  have he := hF.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, F.card_edgeSet] at he
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => h v)
  rw [Finset.sum_add_distrib, F.sum_degrees_eq_twice_card_edges,
    Finset.sum_boole, Finset.sum_const] at hs
  have hfil : univ.filter (fun v => v ∈ S) = S := by ext; simp
  rw [hfil, Finset.card_univ, smul_eq_mul, Nat.cast_id] at hs
  omega

variable {n : ℕ} (G : SimpleGraph (Fin n))

lemma incident {u v : Fin n} (hu : G.Adj u v) :
    s(u,v) ∈ G.incidenceFinset u := by
  rw [G.mem_incidenceFinset]
  exact ⟨hu, by simp⟩

lemma as_pair {v : Fin n} {e : Sym2 (Fin n)} (h : e ∈ G.incidenceFinset v) :
    ∃ w, G.Adj v w ∧ e = s(v,w) := by
  rw [G.mem_incidenceFinset] at h
  induction e using Sym2.ind with
  | _ u w =>
    rcases h with ⟨h, hm⟩
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact ⟨w, h, rfl⟩
    · exact ⟨u, (show G.Adj u _ from h).symm, Sym2.eq_swap⟩

lemma partial_coloring (h : IsCritical G) (hk : 0 < G.maxDegree)
    {a : Sym2 (Fin n)} (ha : a ∈ G.edgeSet) :
    ∃ c : Sym2 (Fin n) → Fin G.maxDegree,
      ∀ v, Set.InjOn c ↑((G.incidenceFinset v).erase a) := by
  obtain ⟨c, hc⟩ := h.2.2 a ha
  let F := G.deleteEdges {a}
  let col := fun e => if he : e ∈ F.edgeSet then c ⟨e,he⟩ else ⟨0, by omega⟩
  have sub (v) (e) (he : e ∈ ((G.incidenceFinset v).erase a : Finset _)) :
      e ∈ F.edgeSet ∧ v ∈ e := by
    obtain ⟨hne, hm⟩ := mem_erase.mp he
    rw [G.mem_incidenceFinset] at hm
    exact ⟨by unfold F; rw [G.edgeSet_deleteEdges]; exact ⟨hm.1,hne⟩,hm.2⟩
  refine ⟨col, fun v e he f hf hcf => ?_⟩
  obtain ⟨he',hv⟩ := sub v e he
  obtain ⟨hf',hw⟩ := sub v f hf
  by_contra hne
  apply hc ⟨e,he'⟩ ⟨f,hf'⟩ (fun h => hne (congrArg Subtype.val h)) ⟨v,hv,hw⟩
  simpa only [col, dif_pos he', dif_pos hf'] using hcf

lemma kempe_endpoints (F : SimpleGraph (Fin n)) (C : F.ConnectedComponent)
    (a : Sym2 (Fin n)) (c : Sym2 (Fin n) → Fin G.maxDegree)
    (hc : ∀ v, Set.InjOn c ↑((G.incidenceFinset v).erase a))
    (b d : Fin G.maxDegree)
    (hF : ∀ u v, F.Adj u v → s(u,v) ∈ (G.incidenceFinset u).erase a ∧
      (c s(u,v) = b ∨ c s(u,v) = d))
    (S : Finset C)
    (hs : ∀ v ∈ S, b ∉ ((G.incidenceFinset v.val).erase a).image c ∨
      d ∉ ((G.incidenceFinset v.val).erase a).image c) : S.card ≤ 2 := by
  let H := C.toSimpleGraph
  apply endpoints H C.connected_toSimpleGraph S
  intro v
  let N := H.neighborFinset v
  let g (w : C) := c s(v.val,w.val)
  have he (w) (hw : w ∈ N) := hF v.val w.val
    ((H.mem_neighborFinset _ _).mp hw)
  have inj : Set.InjOn g ↑N := by
    intro w hw z hz heq
    have hh := hc v.val (he w hw).1 (he z hz).1 heq
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hh with h|h
    · exact h.2
    · exact h.2.trans h.1
  have heq : H.degree v = (N.image g).card :=
    (H.card_neighborFinset_eq_degree v).symm.trans (card_image_of_injOn inj).symm
  rw [heq]
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    have bound : ∃ t, N.image g ⊆ {t} := by
      rcases hs v hv with hm | hm
      · refine ⟨d, ?_⟩
        intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
        apply mem_singleton.mpr
        exact (he w hw).2.resolve_left (fun H => hm (mem_image.mpr ⟨_,(he w hw).1,H⟩))
      · refine ⟨b, ?_⟩
        intro i hi
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
        apply mem_singleton.mpr
        exact (he w hw).2.resolve_right (fun H => hm (mem_image.mpr ⟨_,(he w hw).1,H⟩))
    obtain ⟨t,ht⟩ := bound
    have := card_le_card ht
    rw [card_singleton] at this
    omega
  · rw [if_neg hv, add_zero]
    have sub : N.image g ⊆ {b,d} := by
      intro i hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
      rw [mem_insert, mem_singleton]
      exact (he w hw).2
    exact (card_le_card sub).trans (Finset.card_le_two)

/- The palette at a neighbor v of y consists of its missing colors together with
its current color on yv, if present. Any transversal recolors the whole star of y. -/
set_option maxHeartbeats 500000 in
lemma star (h : IsCritical G) (x y : Fin n)
    (c : Sym2 (Fin n) → Fin G.maxDegree)
    (hc : ∀ v, Set.InjOn c ↑((G.incidenceFinset v).erase s(x,y)))
    (f : Fin n → Fin G.maxDegree) (hf : Set.InjOn f ↑(G.neighborFinset y))
    (hm : ∀ v ∈ G.neighborFinset y, (v ≠ x ∧ f v = c s(y,v)) ∨
      f v ∉ ((G.incidenceFinset v).erase s(x,y)).image c) : False := by
  let a := s(x,y)
  let t (e : Sym2 (Fin n)) := if he : ∃ v, e = s(y,v) then f he.choose else c e
  have inside (v) : t s(y,v) = f v := by
    have hex : ∃ w, s(y,v) = s(y,w) := ⟨v,rfl⟩
    rw [show t s(y,v) = f hex.choose by simp only [t,dif_pos hex]]
    apply congrArg f
    rcases Sym2.eq_iff.mp hex.choose_spec with h'|h'
    · exact h'.2.symm
    · exact h'.1.symm.trans h'.2.symm
  have outside (e) (he : y ∉ e) : t e = c e := by
    have hn : ¬∃ v, e = s(y,v) := by
      rintro ⟨v,rfl⟩
      exact he (by simp)
    exact dif_neg hn
  have off (v) (e) (he : y ∉ e) (hm : e ∈ G.incidenceFinset v) :
      e ∈ (G.incidenceFinset v).erase a := by
    refine mem_erase.mpr ⟨?_,hm⟩
    intro heq
    apply he
    rw [heq]
    simp [a]
  have crossing (v) (hv : v ≠ y) (e g : Sym2 (Fin n))
      (he : e ∈ G.incidenceFinset v) (hg : g ∈ G.incidenceFinset v)
      (hey : y ∈ e) (hgy : y ∉ g) : t e ≠ t g := by
    obtain ⟨w,hadj,rfl⟩ := as_pair G he
    have hyw := (Sym2.mem_iff.mp hey).resolve_left hv.symm
    subst w
    rw [Sym2.eq_swap, inside, outside g hgy]
    intro heq
    have hne := off v g hgy hg
    rcases hm v ((G.mem_neighborFinset _ _).mpr hadj.symm) with hkeep | hmiss
    · have hnot : s(y,v) ≠ a := by
        intro he'
        rcases Sym2.eq_iff.mp he' with h'|h'
        · exact hv h'.2
        · exact hkeep.1 h'.2
      have hyve : s(y,v) ∈ (G.incidenceFinset v).erase a :=
        mem_erase.mpr ⟨hnot, (G.mem_incidenceFinset _ _).mpr ⟨hadj.symm, by simp⟩⟩
      have he' := hc v hyve hne (hkeep.2.symm.trans heq)
      exact hgy (he' ▸ (show y ∈ s(y,v) by simp))
    exact hmiss (mem_image.mpr ⟨_,hne,heq.symm⟩)
  have at_y (e g : Sym2 (Fin n)) (he : e ∈ G.incidenceFinset y)
      (hg : g ∈ G.incidenceFinset y) (heq : t e = t g) : e = g := by
    obtain ⟨u,hu,rfl⟩ := as_pair G he
    obtain ⟨v,hv,rfl⟩ := as_pair G hg
    rw [inside, inside] at heq
    rw [hf ((G.mem_neighborFinset _ _).mpr hu) ((G.mem_neighborFinset _ _).mpr hv) heq]
  apply h.2.1
  refine ⟨fun e => t e, ?_⟩
  rintro e g hne ⟨v,hev,hgv⟩ heq
  apply hne
  apply Subtype.ext
  have he := (G.mem_incidenceFinset v e.val).mpr ⟨e.property,hev⟩
  have hg := (G.mem_incidenceFinset v g.val).mpr ⟨g.property,hgv⟩
  by_cases hv : v = y
  · subst v
    exact at_y _ _ he hg heq
  by_cases hey : y ∈ e.val
  · by_cases hgy : y ∈ g.val
    · exact at_y _ _ ((G.mem_incidenceFinset _ _).mpr ⟨e.property,hey⟩)
        ((G.mem_incidenceFinset _ _).mpr ⟨g.property,hgy⟩) heq
    exact (crossing v hv _ _ he hg hey hgy heq).elim
  by_cases hgy : y ∈ g.val
  · exact (crossing v hv _ _ hg he hgy hey heq.symm).elim
  change t e.val = t g.val at heq
  rw [outside _ hey,outside _ hgy] at heq
  exact hc v (off _ _ hey he) (off _ _ hgy hg) heq

section
variable {V K : Type} [DecidableEq V] [DecidableEq K]

lemma match_on (T : Finset V) (P : V → Finset K) (g : V → K)
    (h : ∀ R ⊆ T, R.card ≤ (R.biUnion P).card) :
    ∃ f : V → K, Set.InjOn f ↑T ∧ ∀ u ∈ T, f u ∈ P u := by
  let Q : T → Finset K := fun u => P u.val
  have hall : ∀ s : Finset T, s.card ≤ (s.biUnion Q).card := by
    intro s
    let r := s.image (fun i => i.val)
    have hsub : r ⊆ T := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact i.property
    have hu : r.biUnion P = s.biUnion Q := by
      ext k
      simp only [r, mem_biUnion, mem_image, Q]
      constructor
      · rintro ⟨v,⟨i,hi,rfl⟩,hk⟩
        exact ⟨i,hi,hk⟩
      · rintro ⟨i,hi,hk⟩
        exact ⟨_,⟨i,hi,rfl⟩,hk⟩
    rw [← hu, ← card_image_of_injective s (show Function.Injective
      (fun i : T => i.val) from Subtype.val_injective)]
    exact h r hsub
  obtain ⟨j,hj,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
  let f (v) := if hv : v ∈ T then j ⟨v,hv⟩ else g v
  refine ⟨f,?_,?_⟩
  · intro u hu v hv he
    change u ∈ T at hu
    change v ∈ T at hv
    rw [show f u = _ from dif_pos hu,show f v = _ from dif_pos hv] at he
    exact congrArg Subtype.val (hj he)
  · intro u hu
    simpa only [f,dif_pos hu,Q] using hmem ⟨u,hu⟩

end

section
variable {V K : Type} [DecidableEq V] [DecidableEq K]

/-- Every inclusion-minimal Hall obstruction is tight around the one unmatched
vertex. Its available colors are exactly those already used on its other vertices. -/
lemma obstruction (N : Finset V) (x : V) (P : V → Finset K) (g : V → K)
    (hg : Set.InjOn g ↑(N.erase x))
    (hk : ∀ v ∈ N.erase x, g v ∈ P v)
    (hn : ∀ f : V → K, Set.InjOn f ↑N → (∀ v ∈ N, f v ∈ P v) → False) :
    ∃ T ⊆ N, x ∈ T ∧ T.biUnion P = (T.erase x).image g ∧
      ∀ R ⊂ T, R.card ≤ (R.biUnion P).card := by
  have bad : ∃ T ⊆ N, (T.biUnion P).card < T.card := by
    by_contra! h
    obtain ⟨f,hf,hm⟩ := match_on N P g h
    exact hn f hf hm
  let D := N.powerset.filter fun T => (T.biUnion P).card < T.card
  have hD : D.Nonempty := by
    obtain ⟨T,ht,hb⟩ := bad
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,hb⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image D Finset.card hD
  obtain ⟨hs,hb⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hs
  have hsub : T.erase x ⊆ N.erase x := erase_subset_erase x sub
  have hi : Set.InjOn g ↑(T.erase x) := hg.mono hsub
  have hu : (T.erase x).image g ⊆ T.biUnion P := by
    intro k h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨v,(mem_erase.mp hv).2,hk v (hsub hv)⟩
  have hl := card_le_card hu
  rw [card_image_of_injOn hi] at hl
  have hx : x ∈ T := by
    by_contra hh
    rw [erase_eq_of_notMem hh] at hl
    omega
  refine ⟨T,sub,hx,?_,?_⟩
  · symm
    apply eq_of_subset_of_card_le hu
    rw [card_image_of_injOn hi,card_erase_of_mem hx]
    omega
  · intro R hr
    by_contra! h
    have hm := hmin R (mem_filter.mpr ⟨mem_powerset.mpr (hr.1.trans sub),h⟩)
    exact (not_lt_of_ge hm) (card_lt_card hr)

end

section
variable {V K : Type} [DecidableEq V] [DecidableEq K]

/-- Transferring missing colors b to the fresh color d preserves Hall's conditions
on every proper subset and repairs the unique deficit on T. The old representative
of b stays in T, since colors on the star itself have not changed. -/
lemma transfer (N T : Finset V) (x : V) (g : V → K) (P Q : V → Finset K)
    (b d : K) (hT : T ⊆ N) (hx : x ∈ T)
    (hg : Set.InjOn g ↑(N.erase x))
    (hd : d ∉ (N.erase x).image g)
    (sat : T.biUnion P = (T.erase x).image g)
    (hmin : ∀ R ⊂ T, R.card ≤ (R.biUnion P).card)
    (hout : ∀ v ∈ N.erase x, g v ∈ Q v)
    (step : ∀ v ∈ T, ∀ i ∈ P v, i ∈ Q v ∨ i = b ∧ d ∈ Q v)
    (gain : d ∈ T.biUnion Q) :
    ∃ f : V → K, Set.InjOn f ↑N ∧ ∀ v ∈ N, f v ∈ Q v := by
  let A := insert d (T.biUnion P)
  let L (v) := Q v ∩ A
  have sub : T.erase x ⊆ N.erase x := erase_subset_erase x hT
  have fresh : d ∉ T.biUnion P := by
    rw [sat]
    exact fun h => hd (image_subset_image sub h)
  have fwd (R) (hr : R ⊆ T) (i) (hi : i ∈ R.biUnion P) :
      i ∈ R.biUnion L ∨ i = b ∧ d ∈ R.biUnion L := by
    obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hi
    rcases step v (hr hv) i hm with h | ⟨he,h⟩
    · have hA : i ∈ A := mem_insert_of_mem (mem_biUnion.mpr ⟨v,hr hv,hm⟩)
      exact .inl (mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨h,hA⟩⟩)
    · exact .inr ⟨he,mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨h,mem_insert_self _ _⟩⟩⟩
  have hall (R) (hr : R ⊆ T) : R.card ≤ (R.biUnion L).card := by
    by_cases he : R = T
    · subst R
      have hA : A ⊆ T.biUnion L := by
        intro i hi
        have hQi : i ∈ T.biUnion Q := by
          rcases mem_insert.mp hi with rfl | hm
          · exact gain
          rw [sat] at hm
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
          exact mem_biUnion.mpr ⟨v,(mem_erase.mp hv).2,hout v (sub hv)⟩
        obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hQi
        exact mem_biUnion.mpr ⟨v,hv,mem_inter.mpr ⟨hm,hi⟩⟩
      apply le_trans _ (card_le_card hA)
      have hi : Set.InjOn g ↑(T.erase x) := hg.mono sub
      unfold A
      rw [card_insert_of_notMem fresh, sat,card_image_of_injOn hi,card_erase_of_mem hx]
      omega
    have hr' : R ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hr,he⟩
    apply (hmin R hr').trans
    by_cases hs : R.biUnion P ⊆ R.biUnion L
    · exact card_le_card hs
    obtain ⟨i,hi,ho⟩ := not_subset.mp hs
    obtain ⟨hib,hd'⟩ := (fwd R hr i hi).resolve_left ho
    have ha : insert d ((R.biUnion P).erase b) ⊆ R.biUnion L := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · exact hd'
      have ⟨hne,hp⟩ := mem_erase.mp hj'
      exact (fwd R hr j hp).resolve_right (fun h => hne h.1)
    have hfr : d ∉ (R.biUnion P).erase b := by
      intro h
      obtain ⟨v,hv,hm⟩ := mem_biUnion.mp (mem_erase.mp h).2
      exact fresh (mem_biUnion.mpr ⟨v,hr hv,hm⟩)
    apply le_trans _ (card_le_card ha)
    rw [card_insert_of_notMem hfr,card_erase_of_mem (show b ∈ R.biUnion P from hib ▸ hi)]
    omega
  obtain ⟨j,hj,hm⟩ := match_on T L g hall
  let f (v) := if v ∈ T then j v else g v
  have out (v) (hv : v ∈ N) (ho : v ∉ T) : v ∈ N.erase x :=
    mem_erase.mpr ⟨fun he => ho (he.symm ▸ hx), hv⟩
  have diff (u v) (hu : u ∈ T) (hv : v ∈ N) (ho : v ∉ T) : j u ≠ g v := by
    intro he
    have hA : g v ∈ A := he ▸ (mem_inter.mp (hm u hu)).2
    rcases mem_insert.mp hA with he' | hm'
    · exact hd (mem_image.mpr ⟨v,out v hv ho,he'⟩)
    rw [sat] at hm'
    obtain ⟨w,hw,heq⟩ := mem_image.mp hm'
    have hwv := hg (sub hw) (out v hv ho) heq
    exact ho (hwv ▸ (mem_erase.mp hw).2)
  refine ⟨f,?_,?_⟩
  · intro u hu v hv he
    unfold f at he
    split_ifs at he with hU hV hV
    · exact hj hU hV he
    · exact (diff u v hU hv hV he).elim
    · exact (diff v u hV hu hU he.symm).elim
    · exact hg (out u hu hU) (out v hv hV) he
  · intro v hv
    unfold f
    split_ifs with h
    · exact (mem_inter.mp (hm v h)).1
    exact hout v (out v hv h)

end

/- Swapping b,d off the component of y leaves the star fixed. A missing b at
any vertex of T outside this component would become a fresh missing d there. -/
set_option maxHeartbeats 600000 in
lemma exchange (h : IsCritical G) (x y : Fin n)
    (c : Sym2 (Fin n) → Fin G.maxDegree)
    (hc : ∀ v, Set.InjOn c ↑((G.incidenceFinset v).erase s(x,y)))
    (d : Fin G.maxDegree)
    (hg : Set.InjOn (fun v => c s(y,v)) ↑((G.neighborFinset y).erase x))
    (hd : d ∉ ((G.neighborFinset y).erase x).image (fun v => c s(y,v)))
    (T : Finset (Fin n)) (hT : T ⊆ G.neighborFinset y) (hx : x ∈ T)
    (P : Fin n → Finset (Fin G.maxDegree))
    (hP : ∀ v i, i ∈ P v ↔ (v ≠ x ∧ i = c s(y,v)) ∨
      i ∉ ((G.incidenceFinset v).erase s(x,y)).image c)
    (sat : T.biUnion P = (T.erase x).image (fun v => c s(y,v)))
    (hmin : ∀ R ⊂ T, R.card ≤ (R.biUnion P).card)
    (b : Fin G.maxDegree)
    (F : SimpleGraph (Fin n))
    (adj : ∀ u v, F.Adj u v ↔ G.Adj u v ∧ s(u,v) ≠ s(x,y) ∧
      (c s(u,v) = b ∨ c s(u,v) = d))
    (u : Fin n) (hu : u ∈ T)
    (hb : b ∉ ((G.incidenceFinset u).erase s(x,y)).image c) :
    u ∈ (F.connectedComponentMk y).supp := by
  by_contra hn
  let a := s(x,y)
  let C := F.connectedComponentMk y
  let p (v) : Equiv.Perm (Fin G.maxDegree) :=
    if v ∈ C.supp then Equiv.refl _ else Equiv.swap b d
  let t (e : Sym2 (Fin n)) :=
    if ∃ v, v ∈ e ∧ v ∈ C.supp then c e else Equiv.swap b d (c e)
  have local_eq (v) (e) (he : e ∈ (G.incidenceFinset v).erase a) :
      t e = p v (c e) := by
    obtain ⟨hne,hm⟩ := mem_erase.mp he
    have hv := ((G.mem_incidenceFinset _ _).mp hm).2
    by_cases hvc : v ∈ C.supp
    · simp only [t, p, if_pos hvc, if_pos (show ∃ w, w ∈ e ∧ w ∈ C.supp from ⟨v,hv,hvc⟩),
        Equiv.refl_apply]
    simp only [t, p, if_neg hvc]
    split_ifs with H
    · by_cases hec : c e = b ∨ c e = d
      · obtain ⟨w,hadj,rfl⟩ := as_pair G hm
        have hbw := (adj v w).mpr ⟨hadj,hne,hec⟩
        obtain ⟨i,hi,hi'⟩ := H
        rcases Sym2.mem_iff.mp hi with rfl | rfl
        · exact (hvc hi').elim
        · exact (hvc ((C.mem_supp_congr_adj hbw).mpr hi')).elim
      exact (Equiv.swap_apply_of_ne_of_ne (not_or.mp hec).1 (not_or.mp hec).2).symm
    · rfl
  have ht (v) : Set.InjOn t ↑((G.incidenceFinset v).erase a) := by
    intro e he g hg heq
    rw [local_eq _ _ he,local_eq _ _ hg] at heq
    exact hc v he hg ((p v).injective heq)
  have missing (v) (i) (hi : i ∉ ((G.incidenceFinset v).erase a).image c) :
      p v i ∉ ((G.incidenceFinset v).erase a).image t := by
    intro hmem
    obtain ⟨e,he,heq⟩ := mem_image.mp hmem
    rw [local_eq _ _ he] at heq
    exact hi (mem_image.mpr ⟨_,he,(p v).injective heq⟩)
  have yc : y ∈ C.supp := (C.mem_supp_iff y).mpr rfl
  have fixed (v) : t s(y,v) = c s(y,v) := by
    exact if_pos ⟨y,by simp,yc⟩
  let Q (v) := univ.filter (fun i => (v ≠ x ∧ i = t s(y,v)) ∨
    i ∉ ((G.incidenceFinset v).erase a).image t)
  have hQ (v i) : i ∈ Q v ↔ (v ≠ x ∧ i = t s(y,v)) ∨
      i ∉ ((G.incidenceFinset v).erase a).image t := by simp only [Q,mem_filter,mem_univ,true_and]
  have out (v) (hv : v ∈ (G.neighborFinset y).erase x) : c s(y,v) ∈ Q v :=
    (hQ _ _).mpr (.inl ⟨(mem_erase.mp hv).1,(fixed v).symm⟩)
  have fresh : d ∉ T.biUnion P := by
    rw [sat]
    exact fun h => hd (image_subset_image (erase_subset_erase x hT) h)
  have step (v) (hv : v ∈ T) (i) (hi : i ∈ P v) :
      i ∈ Q v ∨ i = b ∧ d ∈ Q v := by
    have hid : i ≠ d := fun he => fresh (mem_biUnion.mpr ⟨v,hv,he ▸ hi⟩)
    rcases (hP _ _).mp hi with ⟨hne,rfl⟩ | hm
    · exact .inl (out v (mem_erase.mpr ⟨hne,hT hv⟩))
    have moved := missing v i hm
    by_cases hvc : v ∈ C.supp
    · exact .inl ((hQ _ _).mpr (.inr (by simpa only [p,if_pos hvc,Equiv.refl_apply] using moved)))
    simp only [p,if_neg hvc] at moved
    by_cases hib : i = b
    · rw [hib, Equiv.swap_apply_left] at moved
      exact .inr ⟨hib,(hQ _ _).mpr (.inr moved)⟩
    rw [Equiv.swap_apply_of_ne_of_ne hib hid] at moved
    exact .inl ((hQ _ _).mpr (.inr moved))
  have gain : d ∈ T.biUnion Q := by
    have moved := missing u b hb
    change u ∉ C.supp at hn
    rw [show p u = Equiv.swap b d from if_neg hn, Equiv.swap_apply_left] at moved
    exact mem_biUnion.mpr ⟨u,hu,(hQ _ _).mpr (.inr moved)⟩
  obtain ⟨f,hf,hm⟩ := transfer _ T x _ P Q b d hT hx hg hd sat hmin out step gain
  exact star G h x y t ht f hf (fun v hv => (hQ _ _).mp (hm v hv))

/-- No color is missing twice in a minimal Hall obstruction. Otherwise the two
vertices that miss it and the pivot y would be three endpoints in one component. -/
lemma double (h : IsCritical G) (x y : Fin n)
    (c : Sym2 (Fin n) → Fin G.maxDegree)
    (hc : ∀ v, Set.InjOn c ↑((G.incidenceFinset v).erase s(x,y)))
    (d : Fin G.maxDegree)
    (hg : Set.InjOn (fun v => c s(y,v)) ↑((G.neighborFinset y).erase x))
    (hd : d ∉ ((G.neighborFinset y).erase x).image (fun v => c s(y,v)))
    (T : Finset (Fin n)) (hT : T ⊆ G.neighborFinset y) (hx : x ∈ T)
    (P : Fin n → Finset (Fin G.maxDegree))
    (hP : ∀ v i, i ∈ P v ↔ (v ≠ x ∧ i = c s(y,v)) ∨
      i ∉ ((G.incidenceFinset v).erase s(x,y)).image c)
    (sat : T.biUnion P = (T.erase x).image (fun v => c s(y,v)))
    (hmin : ∀ R ⊂ T, R.card ≤ (R.biUnion P).card)
    (hy : d ∉ ((G.incidenceFinset y).erase s(x,y)).image c)
    (u : Fin n) (hu : u ∈ T) (v : Fin n) (hv : v ∈ T) (hne : u ≠ v) :
    Disjoint (((G.incidenceFinset u).erase s(x,y)).image c)ᶜ
      (((G.incidenceFinset v).erase s(x,y)).image c)ᶜ := by
  refine disjoint_left.mpr ?_
  intro b hbu hbv
  have bu := mem_compl.mp hbu
  have bv := mem_compl.mp hbv
  let a := s(x,y)
  let F := G.deleteEdges {e | e = a ∨ (c e ≠ b ∧ c e ≠ d)}
  have adj (i j) : F.Adj i j ↔ G.Adj i j ∧ s(i,j) ≠ a ∧
      (c s(i,j) = b ∨ c s(i,j) = d) := by
    simp [F, deleteEdges_adj, or_iff_not_imp_left]
  let C := F.connectedComponentMk y
  have yc : y ∈ C.supp := (C.mem_supp_iff y).mpr rfl
  have reach := exchange G h x y c hc d hg hd T hT hx P hP sat hmin b F adj
  let U : C := ⟨u,reach u hu bu⟩
  let Y : C := ⟨y,yc⟩
  let V : C := ⟨v,reach v hv bv⟩
  have uy := (G.mem_neighborFinset _ _).mp (hT hu)
  have vy := (G.mem_neighborFinset _ _).mp (hT hv)
  have UnY : U ≠ Y := fun he => uy.ne.symm (congrArg Subtype.val he)
  have YnV : Y ≠ V := fun he => vy.ne (congrArg Subtype.val he)
  have UnV : U ≠ V := fun he => hne (congrArg Subtype.val he)
  have card : ({U,Y,V} : Finset C).card = 3 := by simp [UnY,UnV,YnV]
  have H := kempe_endpoints G F C a c hc b d (fun i j h => by
    obtain ⟨he,hne,hh⟩ := (adj i j).mp h
    exact ⟨mem_erase.mpr ⟨hne,incident G he⟩,hh⟩) {U,Y,V} (by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact .inl bu
      · exact .inr hy
      · exact .inl bv)
  omega

/-- The palette deficit at x uses one slot per missing color. Every other
nonmaximum vertex uses at least one further slot. -/
lemma count_omissions (x : Fin n) (T : Finset (Fin n)) (hx : x ∈ T)
    (M : Fin n → Finset (Fin G.maxDegree))
    (hM : (T : Set (Fin n)).PairwiseDisjoint M)
    (bound : (T.biUnion M).card ≤ (T.erase x).card)
    (hxM : G.maxDegree + 1 ≤ G.degree x + (M x).card)
    (huM : ∀ u, G.maxDegree ≤ G.degree u + (M u).card) :
    G.maxDegree + 1 ≤ G.degree x +
      ((T.erase x).filter (fun u => G.degree u = G.maxDegree)).card := by
  let L := (T.erase x).filter (fun u => ¬ G.degree u = G.maxDegree)
  have hl : L.card ≤ ∑ u ∈ T.erase x, (M u).card := by
    unfold L
    rw [card_filter]
    apply sum_le_sum
    intro u _
    have hle := G.degree_le_maxDegree u
    have := huM u
    split <;> omega
  rw [card_biUnion hM, ← add_sum_erase T (fun u => (M u).card) hx] at bound
  have hc := card_filter_add_card_filter_not (s := T.erase x) (fun u => G.degree u = G.maxDegree)
  unfold L at hl
  omega

/- Vizing's adjacency lemma. In the neighborhood of y outside x, at least
Δ + 1 - degree x vertices have full degree. -/
set_option maxHeartbeats 600000 in
lemma adjacency (h : IsCritical G) (hk : 0 < G.maxDegree)
    (x y : Fin n) (hxy : G.Adj x y) :
    G.maxDegree + 1 ≤ G.degree x +
      (((G.neighborFinset y).erase x).filter (fun u => G.degree u = G.maxDegree)).card := by
  let a := s(x,y)
  obtain ⟨c,hc⟩ := partial_coloring G h hk (show a ∈ G.edgeSet from hxy)
  let M (v) := (((G.incidenceFinset v).erase a).image c)ᶜ
  have cap (v) : G.maxDegree ≤ G.degree v + (M v).card := by
    unfold M
    rw [card_compl,Fintype.card_fin,card_image_of_injOn (hc v)]
    have hle := card_le_card (erase_subset a (G.incidenceFinset v))
    rw [G.card_incidenceFinset_eq_degree] at hle
    omega
  have cap' (v) (ha : a ∈ G.incidenceFinset v) :
      G.maxDegree + 1 ≤ G.degree v + (M v).card := by
    unfold M
    rw [card_compl,Fintype.card_fin,card_image_of_injOn (hc v),
      card_erase_of_mem ha, G.card_incidenceFinset_eq_degree]
    have hpos := card_pos.mpr (show (G.incidenceFinset v).Nonempty from ⟨_,ha⟩)
    rw [G.card_incidenceFinset_eq_degree] at hpos
    omega
  have hcx := cap' x (incident G hxy)
  have hcy := cap' y ((G.mem_incidenceFinset _ _).mpr ⟨hxy,by simp [a]⟩)
  have hyΔ := G.degree_le_maxDegree y
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (M y).card by omega)
  have hd' := mem_compl.mp hd
  let N := G.neighborFinset y
  let g (v) := c s(y,v)
  have mem (v) (hv : v ∈ N.erase x) : s(y,v) ∈ (G.incidenceFinset y).erase a := by
    obtain ⟨hvx,hadj⟩ := mem_erase.mp hv
    refine mem_erase.mpr ⟨?_,incident G ((G.mem_neighborFinset _ _).mp hadj)⟩
    intro he
    rcases Sym2.eq_iff.mp he with h' | h'
    · exact hxy.ne h'.1.symm
    · exact hvx h'.2
  have hg : Set.InjOn g ↑(N.erase x) := by
    intro u hu v hv he
    have hh := hc y (mem u hu) (mem v hv) he
    rcases Sym2.eq_iff.mp hh with h' | h'
    · exact h'.2
    · exact h'.2.trans h'.1
  have df : d ∉ (N.erase x).image g := by
    intro hmem
    obtain ⟨v,hv,heq⟩ := mem_image.mp hmem
    exact hd' (mem_image.mpr ⟨_,mem v hv,heq⟩)
  let P (v) := univ.filter (fun i => (v ≠ x ∧ i = c s(y,v)) ∨
    i ∉ ((G.incidenceFinset v).erase a).image c)
  have hP (v i) : i ∈ P v ↔ (v ≠ x ∧ i = c s(y,v)) ∨
      i ∉ ((G.incidenceFinset v).erase a).image c := by simp only [P,mem_filter,mem_univ,true_and]
  have hk' (v) (hv : v ∈ N.erase x) : g v ∈ P v :=
    (hP _ _).mpr (.inl ⟨(mem_erase.mp hv).1,rfl⟩)
  obtain ⟨T,hT,hx,sat,hmin⟩ := obstruction N x P g hg hk' (fun f hf hm =>
    star G h x y c hc f hf (fun v hv => (hP _ _).mp (hm v hv)))
  have hM : (T : Set (Fin n)).PairwiseDisjoint M :=
    fun u hu v hv hne => double G h x y c hc d hg df T hT hx P hP sat hmin hd' u hu v hv hne
  have sub : T.biUnion M ⊆ T.biUnion P := by
    intro i hi
    obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨v,hv,(hP _ _).mpr (.inr (mem_compl.mp hm))⟩
  have hle := card_le_card sub
  rw [sat] at hle
  have hcount := count_omissions G x T hx M hM (hle.trans card_image_le) hcx cap
  exact hcount.trans (Nat.add_le_add_left (card_le_card
    (filter_subset_filter _ (erase_subset_erase x hT))) _)

/-- An oversized independent set overloads a complementary vertex when every vertex in
the set distributes one unit uniformly among its neighbors. -/
lemma overload (hdeg : ∀ v, 2 ≤ G.degree v)
    (S : Finset (Fin n)) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hbig : n < 2 * S.card) :
    ∃ y ∈ Sᶜ, ∃ x ∈ G.neighborFinset y ∩ S,
      G.degree x < (G.neighborFinset y ∩ S).card ∧
      (∀ u ∈ G.neighborFinset y ∩ S, G.degree x ≤ G.degree u) ∧
      1 < ∑ u ∈ G.neighborFinset y ∩ S, (G.degree u : ℚ)⁻¹ := by
  let L (y) := ∑ x ∈ G.neighborFinset y ∩ S, (G.degree x : ℚ)⁻¹
  have total : ∑ y ∈ Sᶜ, L y = (S.card : ℚ) := by
    calc
      _ = ∑ y ∈ Sᶜ, ∑ x ∈ S, if G.Adj x y then (G.degree x : ℚ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro y _
        rw [← sum_filter]
        have he : G.neighborFinset y ∩ S = S.filter fun x => G.Adj x y := by
          ext x
          simp only [mem_inter, mem_filter, G.mem_neighborFinset]
          exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm,h.1⟩⟩
        unfold L
        rw [he]
      _ = ∑ _x ∈ S, (1 : ℚ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        have hne : (G.degree x : ℚ) ≠ 0 := by
          exact_mod_cast (show G.degree x ≠ 0 by have := hdeg x; omega)
        have he : Sᶜ.filter (fun y => G.Adj x y) = G.neighborFinset x := by
          ext y
          simp only [mem_filter, mem_compl, G.mem_neighborFinset]
          exact ⟨And.right, fun ha => ⟨fun hy => hs x hx y hy ha, ha⟩⟩
        rw [← sum_filter, he, sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
          mul_inv_cancel₀ hne]
      _ = _ := by simp
  have exists_y : ∃ y ∈ Sᶜ, 1 < L y := by
    by_contra! h
    have hu := sum_le_sum h
    rw [total, sum_const, nsmul_eq_mul, mul_one] at hu
    have hle : S.card ≤ Sᶜ.card := by exact_mod_cast hu
    rw [card_compl, Fintype.card_fin] at hle
    omega
  obtain ⟨y,hy,hload⟩ := exists_y
  let A := G.neighborFinset y ∩ S
  have ha : A.Nonempty := by
    by_contra hempty
    change 1 < ∑ u ∈ A, (G.degree u : ℚ)⁻¹ at hload
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hload
    norm_num at hload
  obtain ⟨x,hx,hmin⟩ := exists_min_image A (fun x => G.degree x) ha
  refine ⟨y,hy,x,hx,?_,hmin,hload⟩
  have hpos : (0 : ℚ) < G.degree x := by
    exact_mod_cast (show 0 < G.degree x by have := hdeg x; omega)
  have bound : L y ≤ (A.card : ℚ) * (G.degree x : ℚ)⁻¹ := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hmin u hu)
  have := hload.trans_le bound
  rw [← div_eq_mul_inv, lt_div_iff₀ hpos, one_mul] at this
  exact_mod_cast this

/-- Each nonmaximum vertex in S sends 1/(degree - 1) to each neighbor.
Vizing's adjacency lemma bounds the total received at every complementary
vertex by one. -/
lemma charge (hdeg : ∀ v, 2 ≤ G.degree v)
    (valem : ∀ x y, G.Adj x y →
      G.maxDegree + 1 ≤ G.degree x +
        (((G.neighborFinset y).erase x).filter (fun u => G.degree u = G.maxDegree)).card)
    (S L : Finset (Fin n)) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hL : L ⊆ S) (hlow : ∀ x ∈ L, G.degree x ≠ G.maxDegree) :
    (L.card : ℚ) + (∑ x ∈ L, ((G.degree x : ℚ) - 1)⁻¹) ≤ (Sᶜ.card : ℚ) := by
  let w (x) := ((G.degree x : ℚ) - 1)⁻¹
  let F (y) := ∑ x ∈ G.neighborFinset y ∩ L, w x
  have pos (x) : 0 < (G.degree x : ℚ) - 1 := by
    have hh : (2 : ℚ) ≤ G.degree x := by exact_mod_cast hdeg x
    linarith
  have total : ∑ y ∈ Sᶜ, F y = (L.card : ℚ) + ∑ x ∈ L, w x := by
    calc
      _ = ∑ y ∈ Sᶜ, ∑ x ∈ L, if G.Adj x y then w x else 0 := by
        apply sum_congr rfl
        intro y _
        rw [← sum_filter]
        have he : G.neighborFinset y ∩ L = L.filter fun x => G.Adj x y := by
          ext x
          simp only [mem_inter, mem_filter, G.mem_neighborFinset]
          exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩
        unfold F
        rw [he]
      _ = ∑ x ∈ L, (1 + w x) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        have he : Sᶜ.filter (fun y => G.Adj x y) = G.neighborFinset x := by
          ext y
          simp only [mem_filter, mem_compl, G.mem_neighborFinset]
          exact ⟨And.right, fun ha => ⟨fun hy => hs x (hL hx) y hy ha, ha⟩⟩
        rw [← sum_filter, he, sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
        have hne := (pos x).ne'
        unfold w
        field_simp
        ring
      _ = _ := by simp [sum_add_distrib]
  have local_bound (y) : F y ≤ 1 := by
    let A := G.neighborFinset y ∩ L
    by_cases h : A.Nonempty
    · have hp : (0 : ℚ) < A.card := by exact_mod_cast card_pos.mpr h
      calc
        _ ≤ ∑ _x ∈ A, (A.card : ℚ)⁻¹ := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hxy,hl⟩ := mem_inter.mp hx
          let U := ((G.neighborFinset y).erase x).filter fun u => G.degree u = G.maxDegree
          have hhi : G.maxDegree + 1 ≤ G.degree x + U.card :=
            valem x y ((G.mem_neighborFinset _ _).mp hxy).symm
          have hu : A ∪ U ⊆ G.neighborFinset y := union_subset inter_subset_left
            ((filter_subset _ _).trans (erase_subset _ _))
          have hdis : Disjoint A U := by
            refine disjoint_left.mpr ?_
            intro v hv hw
            exact hlow v (mem_inter.mp hv).2 (mem_filter.mp hw).2
          have hcard := card_le_card hu
          rw [card_union_of_disjoint hdis,G.card_neighborFinset_eq_degree] at hcard
          have hle := G.degree_le_maxDegree y
          have h' : (A.card : ℚ) + 1 ≤ G.degree x := by
            exact_mod_cast (show A.card + 1 ≤ G.degree x by omega)
          unfold w
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le hp (by linarith)
        _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
    · change ∑ x ∈ A, w x ≤ 1
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
      norm_num
  have hu := sum_le_sum (s := Sᶜ) (fun y _ => local_bound y)
  rw [total,sum_const,nsmul_eq_mul,mul_one] at hu
  exact hu

/-- A local overload requires a large product of the minimum degree on the
independent side and the number of maximum-degree neighbors there. -/
lemma local_test (hk : 7 ≤ G.maxDegree) (hdeg : ∀ v, 2 ≤ G.degree v)
    (x y : Fin n) (A B : Finset (Fin n)) (sub : B ⊆ A)
    (hb : ∀ v ∈ B, G.degree v = G.maxDegree)
    (hmin : ∀ v ∈ A, G.degree x ≤ G.degree v)
    (hload : 1 < ∑ u ∈ A, (G.degree u : ℚ)⁻¹)
    (hs : G.maxDegree + 1 + A.card ≤ G.degree x + G.degree y + B.card) :
    G.maxDegree * (G.maxDegree + 1 - G.degree y) < G.degree x * B.card := by
  have hp : (0 : ℚ) < G.degree x := by
    exact_mod_cast (show 0 < G.degree x by have := hdeg x; omega)
  have hD : (0 : ℚ) < G.maxDegree := by
    exact_mod_cast (show 0 < G.maxDegree by omega)
  have hsum : 1 < ((A \ B).card : ℚ) / G.degree x + (B.card : ℚ) / G.maxDegree := by
    apply hload.trans_le
    rw [← sum_sdiff sub, div_eq_mul_inv, div_eq_mul_inv, ← nsmul_eq_mul, ← nsmul_eq_mul,
      ← sum_const, ← sum_const]
    apply add_le_add
    · apply sum_le_sum
      intro v hv
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le hp (by exact_mod_cast hmin v (mem_sdiff.mp hv).1)
    · apply sum_le_sum
      intro v hv
      rw [hb v hv]
  have hle := G.degree_le_maxDegree y
  have hc := card_sdiff_add_card_eq_card sub
  have hu : ((A \ B).card : ℚ) + (G.maxDegree + 1 - G.degree y : ℕ) ≤ (G.degree x : ℚ) :=
    by exact_mod_cast (show (A \ B).card + (G.maxDegree + 1 - G.degree y) ≤ G.degree x by omega)
  have hmul := mul_le_mul_of_nonneg_right hu hD.le
  field_simp at hsum
  have hh : (G.maxDegree : ℚ) * (G.maxDegree + 1 - G.degree y : ℕ) <
      (G.degree x : ℚ) * B.card := by linarith
  exact_mod_cast hh

/- The two independent degree tests on a possible obstruction. -/
set_option maxHeartbeats 600000 in
lemma profile (hk : 7 ≤ G.maxDegree) (hdeg : ∀ v, 2 ≤ G.degree v)
    (valem : ∀ x y, G.Adj x y →
      G.maxDegree + 1 ≤ G.degree x +
        (((G.neighborFinset y).erase x).filter (fun u => G.degree u = G.maxDegree)).card)
    (S : Finset (Fin n)) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hbig : n < 2 * S.card) :
    let H := S.filter fun v => G.degree v = G.maxDegree
    3 ≤ H.card ∧
    1 + (∑ x ∈ S.filter (fun v => ¬ G.degree v = G.maxDegree),
      ((G.degree x : ℚ) - 1)⁻¹) ≤ (H.card : ℚ) ∧
    ∃ y ∈ Sᶜ, ∃ x ∈ G.neighborFinset y ∩ S,
      G.degree x < (G.neighborFinset y ∩ S).card ∧
      (∀ u ∈ G.neighborFinset y ∩ S, G.degree x ≤ G.degree u) ∧
      1 < (∑ u ∈ G.neighborFinset y ∩ S, (G.degree u : ℚ)⁻¹) ∧
      2 ≤ (G.neighborFinset y ∩ H).card ∧
      G.maxDegree + 1 + (G.neighborFinset y ∩ S).card ≤
        G.degree x + G.degree y + (G.neighborFinset y ∩ H).card ∧
      G.maxDegree * (G.maxDegree + 1 - G.degree y) < G.degree x * (G.neighborFinset y ∩ H).card := by
  let H := S.filter fun v => G.degree v = G.maxDegree
  let L := S.filter fun v => ¬ G.degree v = G.maxDegree
  have split : H.card + L.card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun u => G.degree u = G.maxDegree)
  have hlo (u) (hu : u ∈ L) : G.degree u ≠ G.maxDegree := (mem_filter.mp hu).2
  have hc := charge G hdeg valem S L hs (filter_subset _ _) hlo
  have hsc : Sᶜ.card + 1 ≤ S.card := by
    rw [card_compl,Fintype.card_fin]
    omega
  have bound : 1 + (∑ x ∈ L, ((G.degree x : ℚ) - 1)⁻¹) ≤ (H.card : ℚ) := by
    have hu : (Sᶜ.card : ℚ) + 1 ≤ (H.card : ℚ) + L.card := by
      exact_mod_cast hsc.trans_eq split.symm
    linarith
  obtain ⟨y,hy,x,hx,ht,hmin,hload⟩ := overload G hdeg S hs hbig
  let A := G.neighborFinset y ∩ S
  let U := ((G.neighborFinset y).erase x).filter fun u => G.degree u = G.maxDegree
  have hxy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  have hu : G.maxDegree + 1 ≤ G.degree x + U.card := valem x y hxy.symm
  have sub : A ∪ U ⊆ G.neighborFinset y := union_subset inter_subset_left
    ((filter_subset _ _).trans (erase_subset _ _))
  have sub' : A ∩ U ⊆ G.neighborFinset y ∩ H := by
    intro v hv
    have ⟨ha,hb⟩ := mem_inter.mp hv
    have ⟨hvy,hs⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨hvy,mem_filter.mpr ⟨hs,(mem_filter.mp hb).2⟩⟩
  have hcup := card_le_card sub
  rw [G.card_neighborFinset_eq_degree] at hcup
  have hcap := card_le_card sub'
  have he := card_union_add_card_inter A U
  have hsum : G.maxDegree + 1 + A.card ≤
      G.degree x + G.degree y + (G.neighborFinset y ∩ H).card := by omega
  have hr : 2 ≤ (G.neighborFinset y ∩ H).card := by
    change G.degree x < A.card at ht
    have := G.degree_le_maxDegree y
    omega
  have htest := local_test G hk hdeg x y A (G.neighborFinset y ∩ H)
    (inter_subset_inter_left (filter_subset _ _))
    (fun v hv => (mem_filter.mp (mem_inter.mp hv).2).2) hmin hload hsum
  refine ⟨?_,bound,y,hy,x,hx,ht,hmin,hload,hr,hsum,htest⟩
  have hpos : H.Nonempty := by
    have hle : (G.neighborFinset y ∩ H).card ≤ H.card := card_le_card inter_subset_right
    exact card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := hpos
  have ⟨hvs,hvΔ⟩ := mem_filter.mp hv
  have hn : G.neighborFinset v ⊆ Sᶜ := by
    intro u hu
    exact mem_compl.mpr (fun hm => hs v hvs u hm ((G.mem_neighborFinset _ _).mp hu))
  have hn' := card_le_card hn
  rw [G.card_neighborFinset_eq_degree,hvΔ] at hn'
  change 3 ≤ H.card
  by_contra! hsmall
  have hLarge : G.maxDegree - 2 < L.card := by omega
  have hp : (0 : ℚ) < G.maxDegree - (2 : ℚ) := by
    exact sub_pos.mpr (by exact_mod_cast (show 2 < G.maxDegree by omega))
  have hlt : 1 < ∑ x ∈ L, ((G.degree x : ℚ) - 1)⁻¹ := by
    calc
      _ < (L.card : ℚ) / (G.maxDegree - (2 : ℚ)) := by
        rw [lt_div_iff₀ hp, one_mul]
        have hle : (G.maxDegree : ℚ) < (L.card : ℚ) + 2 := by
          exact_mod_cast (show G.maxDegree < L.card + 2 by omega)
        linarith
      _ = ∑ _x ∈ L, ((G.maxDegree : ℚ) - 2)⁻¹ := by
        rw [div_eq_mul_inv, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        have hne := hlo u hu
        have hle := G.degree_le_maxDegree u
        have hd : (2 : ℚ) ≤ G.degree u := by exact_mod_cast hdeg u
        have he' : (G.degree u : ℚ) + 1 ≤ G.maxDegree := by
          exact_mod_cast (show G.degree u + 1 ≤ G.maxDegree by omega)
        rw [← one_div,← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : (H.card : ℚ) ≤ 2 := by exact_mod_cast (show H.card ≤ 2 by omega)
  linarith

/-- Vizing's adjacency lemma, established below for every positive maximum degree. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G → 0 < G.maxDegree →
    ∀ x y, G.Adj x y →
      G.maxDegree + 1 ≤ G.degree x +
        (((G.neighborFinset y).erase x).filter (fun u => G.degree u = G.maxDegree)).card

/-- The outstanding case has at least three maximum-degree vertices in S,
a global reciprocal-degree restriction, and a common neighbor of two of those
vertices where the ordinary unit distribution overloads the neighbor. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G →
    7 ≤ G.maxDegree → G.maxDegree + 1 ≤ n → (∀ v, 2 ≤ G.degree v) →
    G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card = n / 2 + 1 →
    let H := S.filter fun v => G.degree v = G.maxDegree
    3 ≤ H.card →
    1 + (∑ x ∈ S.filter (fun v => ¬ G.degree v = G.maxDegree),
      ((G.degree x : ℚ) - 1)⁻¹) ≤ (H.card : ℚ) →
    ∀ y ∈ Sᶜ, ∀ x ∈ G.neighborFinset y ∩ S,
      G.degree x < (G.neighborFinset y ∩ S).card →
      (∀ u ∈ G.neighborFinset y ∩ S, G.degree x ≤ G.degree u) →
      1 < (∑ u ∈ G.neighborFinset y ∩ S, (G.degree u : ℚ)⁻¹) →
      2 ≤ (G.neighborFinset y ∩ H).card →
      G.maxDegree + 1 + (G.neighborFinset y ∩ S).card ≤
        G.degree x + G.degree y + (G.neighborFinset y ∩ H).card →
      G.maxDegree * (G.maxDegree + 1 - G.degree y) <
        G.degree x * (G.neighborFinset y ∩ H).card → False

theorem solved : H1 := by
  intro n G h hk
  exact adjacency G h hk

theorem main : H1 → H2 → OMA.R_vizing_independence_critical_graphs_R1.H2 := by
  intro h₁ h₂ n G hc hk hn hd he S hs
  by_contra! hbig
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq
    (show n / 2 + 1 ≤ S.card by omega)
  have hi : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy => hs x (ht hx) y (ht hy)
  obtain ⟨h3,hw,y,hy,x,hx,hlt,hmin,hload,hpair,hsum,hprod⟩ :=
    profile G hk hd (h₁ n G hc (by omega)) T hi (by omega)
  exact h₂ n G hc hk hn hd he T hi htc h3 hw y hy x hx hlt hmin hload hpair hsum hprod

end OMA.R_vizing_independence_critical_graphs_R1_H2_R1
