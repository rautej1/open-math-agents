import OMAReductions.R_Erdos628_erdos_628_R3
import Mathlib

/- Credit: @rautej1. We formalize the rank-preserving module compression
suggested in @yuka30240's third reduction of Erdős 628. -/
namespace TihanyCompression
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
noncomputable abbrev rank (S : Finset V) := (G.induce (S : Set V)).chromaticNumber.toNat
def Good {α : Type} (S : Finset V) (c : V → α) := ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

theorem best (S : Finset V) : ∃ c : V → ℕ, Good G S c ∧ (S.image c).card = rank G S :=
  (OMA.R_Erdos628_erdos_628_R3.color_minimum G S).1

theorem lower {α : Type} [DecidableEq α] {S : Finset V} {c : V → α} (h : Good G S c) :
    rank G S ≤ (S.image c).card := by
  let col : (G.induce (S : Set V)).Coloring (S.image c) := SimpleGraph.Coloring.mk
    (fun x => ⟨c x,mem_image_of_mem _ x.property⟩)
    (fun {x y} adj eq => h _ x.property _ y.property adj (congrArg Subtype.val eq))
  exact ENat.toNat_le_of_le_natCast (by simpa using col.colorable.chromaticNumber_le)

theorem mono {S T : Finset V} (h : S ⊆ T) : rank G S ≤ rank G T :=
  (OMA.R_Erdos628_erdos_628_R3.join_facts G (rank G)
    (OMA.R_Erdos628_erdos_628_R3.color_minimum G)).1 h

theorem strict_card {M : Finset V} (hm : ¬ G.IsClique (M : Set V)) : rank G M < M.card := by
  let J := G.induce (M : Set V)
  have h := J.colorable_of_fintype.chromaticNumber_le
  have cardM : Fintype.card (M : Set V) = M.card := Fintype.card_of_subtype M (fun _ => Iff.rfl)
  rw [cardM] at h
  have ne : J.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  have lt := lt_of_le_of_ne h (fun eq => hm ((G.induce_eq_top).1
    (J.eq_top_of_chromaticNumber_eq_card (by rwa [cardM]))))
  change J.chromaticNumber.toNat < M.card
  have cast := ENat.coe_toNat ne
  exact_mod_cast (show (J.chromaticNumber.toNat : ℕ∞) < M.card by rwa [cast])

structure Projection (M : Finset V) where
  f : V → V
  inside : ∀ x ∈ M, f x ∈ M
  outside : ∀ x ∉ M, f x = x
  idem : ∀ x, f (f x) = f x
  proper : Good G M f
  optimal : (M.image f).card = rank G M

theorem project (M : Finset V) : Nonempty (Projection G M) := by
  classical
  obtain ⟨c,hc,size⟩ := best G M
  let colors := M.image c
  have exists_rep (i : colors) : ∃ v, v ∈ M ∧ c v = i.val := mem_image.mp i.property
  choose rep mem eq using exists_rep
  let f (x : V) := if hx : x ∈ M then rep ⟨c x,mem_image_of_mem _ hx⟩ else x
  have inside {x} (hx : x ∈ M) : f x ∈ M := by simpa [f,hx] using mem ⟨c x,mem_image_of_mem _ hx⟩
  have color {x} (hx : x ∈ M) : c (f x) = c x := by simpa [f,hx] using eq ⟨c x,mem_image_of_mem _ hx⟩
  have same {x y} (hx : x ∈ M) (hy : y ∈ M) (h : c x=c y) : f x=f y := by
    simp only [f,dif_pos hx,dif_pos hy]
    exact congrArg rep (Subtype.ext h)
  have hp : Good G M f := fun x hx y hy adj hit =>
    hc x hx y hy adj ((color hx).symm.trans ((congrArg c hit).trans (color hy)))
  refine ⟨⟨f,fun _ => inside,fun x hx => by simp [f,hx],?_,hp,?_⟩⟩
  · intro x
    by_cases h : x ∈ M
    · exact same (inside h) h (color h)
    · simp [f,h]
  · refine le_antisymm ?_ (lower G hp)
    have sub : M.image f ⊆ univ.image rep := by
      rintro _ hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨⟨c x,mem_image_of_mem _ hx⟩,mem_univ _,by simp [f,hx]⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simpa [colors] using size.le))

def fill (M : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ x ∈ M ∧ y ∈ M ∧ x ≠ y
  symm.symm x y h := h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2.1,h.1,h.2.2.symm⟩)
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) (fun h => h.2.2 rfl)⟩

variable {W M : Finset V}
def ModuleOn (W M : Finset V) := ∀ v ∈ W \ M,
  (∀ x ∈ M, G.Adj v x) ∨ (∀ x ∈ M, ¬G.Adj v x)

theorem uniform (mo : ModuleOn G W M) {v x : V} (hv : v ∈ W \ M) (hx : x ∈ M)
    (h : G.Adj v x) : ∀ y ∈ M, G.Adj v y :=
  (mo v hv).resolve_right (fun no => no x hx h)

theorem maps_edge (p : Projection G M) (mo : ModuleOn G W M)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (h : G.Adj x y) :
    (fill G M).Adj (p.f x) (p.f y) := by
  by_cases xm : x ∈ M <;> by_cases ym : y ∈ M
  · exact Or.inr ⟨p.inside _ xm,p.inside _ ym,p.proper _ xm _ ym h⟩
  · rw [p.outside _ ym]
    exact Or.inl ((uniform G mo (mem_sdiff.mpr ⟨hy,ym⟩) xm h.symm _ (p.inside _ xm)).symm)
  · rw [p.outside _ xm]
    exact Or.inl (uniform G mo (mem_sdiff.mpr ⟨hx,xm⟩) ym h _ (p.inside _ ym))
  · rw [p.outside _ xm,p.outside _ ym]
    exact Or.inl h

theorem classes (p : Projection G M) (T : Finset V) :
    ((M.image p.f) ∩ T).card ≤ rank G (M.filter fun x => p.f x ∈ T) := by
  classical
  let A := M.filter fun x => p.f x ∈ T
  have sub : A ⊆ M := filter_subset _ _
  have part := (OMA.R_Erdos628_erdos_628_R3.join_facts G (rank G)
    (OMA.R_Erdos628_erdos_628_R3.color_minimum G)).2.1 A (M \ A)
  rw [union_sdiff_of_subset sub] at part
  have hrest := lower G (S:=M \ A) (c:=p.f) (fun x hx y hy => p.proper _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1)
  have included : (M \ A).image p.f ⊆ (M.image p.f) \ T := by
    rintro _ hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xm,xa⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ xm,fun h => xa (mem_filter.mpr ⟨xm,h⟩)⟩
  have bound := card_le_card included
  have sum := card_sdiff_add_card_inter (M.image p.f) T
  rw [p.optimal] at sum
  change _ ≤ rank G A
  omega

theorem image_sub (p : Projection G M) (mw : M ⊆ W) : W.image p.f ⊆ W := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  by_cases xm : x ∈ M
  · exact mw (p.inside _ xm)
  · simpa only [p.outside _ xm] using hx

theorem fixed_image (p : Projection G M) {x : V} (hx : x ∈ W.image p.f) : p.f x = x := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact p.idem y

theorem transport (p : Projection G M) (mw : M ⊆ W) (mo : ModuleOn G W M)
    {T : Finset V} (tu : T ⊆ W.image p.f) :
    rank (fill G M) T = rank G (W.filter fun x => p.f x ∈ T) := by
  classical
  let P := W.filter fun x => p.f x ∈ T
  let A := M.filter fun x => p.f x ∈ T
  let Y := (M.image p.f) ∩ T
  have ap : A ⊆ P := fun _ h => mem_filter.mpr ⟨mw (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have orig {x} (hx : x ∈ T) : x ∈ P :=
    mem_filter.mpr ⟨image_sub G p mw (tu hx),by simpa only [fixed_image G p (tu hx)] using hx⟩
  have ym {x} (hx : x ∈ Y) : x ∈ M := by
    obtain ⟨v,hv,h⟩ := mem_image.mp (mem_inter.mp hx).1
    exact h ▸ p.inside v hv
  have iny {x} (ht : x ∈ T) (hm : x ∈ M) : x ∈ Y :=
    mem_inter.mpr ⟨mem_image.mpr ⟨x,hm,fixed_image G p (tu ht)⟩,ht⟩
  apply le_antisymm
  · obtain ⟨c,hc,sz⟩ := best G P
    have enough : Y.card ≤ (A.image c).card := (classes G p T).trans
      (lower G (S:=A) (c:=c) (fun x hx y hy => hc _ (ap hx) _ (ap hy)))
    obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α:=Y) (s:=A.image c) (by simpa using enough)
    let g (x : V) := if hx : x ∈ Y then e ⟨x,hx⟩ else c x
    have cross {x y : V} (xy : x ∈ Y) (yt : y ∈ T) (yn : y ∉ M) (ad : (fill G M).Adj x y) :
        e ⟨x,xy⟩ ≠ c y := by
      obtain ⟨z,hz,hv⟩ := mem_image.mp (he ⟨⟨x,xy⟩,rfl⟩)
      have adj : G.Adj x y := ad.resolve_right (fun h => yn h.2.1)
      have all := uniform G mo (mem_sdiff.mpr ⟨image_sub G p mw (tu yt),yn⟩) (ym xy) adj.symm
      rw [←hv]
      exact hc _ (ap hz) _ (orig yt) (all _ (mem_filter.mp hz).1).symm
    have safe : Good (fill G M) T g := by
      intro x hx y hy adj
      by_cases xx : x ∈ Y <;> by_cases yy : y ∈ Y
      · simp only [g,dif_pos xx,dif_pos yy]
        exact fun eq => adj.ne (congrArg Subtype.val (e.injective eq))
      · simpa only [g,dif_pos xx,dif_neg yy] using cross xx hy (fun h => yy (iny hy h)) adj
      · simpa only [g,dif_neg xx,dif_pos yy] using (cross yy hx (fun h => xx (iny hx h)) adj.symm).symm
      · exact (show g x ≠ g y by
          simp only [g,dif_neg xx,dif_neg yy]
          exact hc _ (orig hx) _ (orig hy) (adj.resolve_right (fun h => xx (iny hx h.1))))
    have inc : T.image g ⊆ P.image c := by
      rintro _ h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      by_cases xy : x ∈ Y
      · simpa only [g,dif_pos xy] using (image_subset_image ap (he ⟨⟨x,xy⟩,rfl⟩))
      · simpa only [g,dif_neg xy] using mem_image_of_mem c (orig hx)
    exact (lower _ safe).trans ((card_le_card inc).trans sz.le)
  · obtain ⟨c,hc,sz⟩ := best (fill G M) T
    have good : Good G P (fun x => c (p.f x)) := by
      intro x hx y hy h
      exact hc _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (maps_edge G p mo (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)
    have inc : P.image (fun x => c (p.f x)) ⊆ T.image c := by
      rintro _ h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem c (mem_filter.mp hx).2
    exact (lower G good).trans ((card_le_card inc).trans sz.le)

theorem clique_join {M K : Finset V} (cl : G.IsClique (K : Set V))
    (join : ∀ x ∈ K, ∀ y ∈ M, G.Adj x y) : K.card + rank G M ≤ rank G (K ∪ M) := by
  obtain ⟨c,hc,size⟩ := best G (K ∪ M)
  have dc : Disjoint (K.image c) (M.image c) := by
    rw [disjoint_left]
    rintro _ k m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp k
    obtain ⟨y,hy,eq⟩ := mem_image.mp m
    exact hc _ (mem_union_left _ hx) _ (mem_union_right _ hy) (join _ hx _ hy) eq.symm
  have inj : Set.InjOn c (K : Set V) := by
    intro x hx y hy eq
    by_contra ne
    exact hc _ (mem_union_left _ hx) _ (mem_union_left _ hy) (cl hx hy ne) eq
  have lo := lower G (S:=M) (c:=c) (fun x hx y hy => hc _ (mem_union_right _ hx) _ (mem_union_right _ hy))
  rw [←size,image_union,card_union_of_disjoint dc,card_image_iff.mpr inj]
  omega

theorem clique_bound (p : Projection G M) (mw : M ⊂ W) (mo : ModuleOn G W M)
    (mn : M.Nonempty) (crit : ∀ x ∈ W, rank G (W.erase x) < rank G W)
    (indecomp : ∀ B ⊆ W, B.Nonempty → (W \ B).Nonempty →
      ¬ (∀ x ∈ W \ B, ∀ y ∈ B, G.Adj x y))
    (small : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < rank G W)
    {Q : Finset V} (qu : Q ⊆ W.image p.f) (cl : (fill G M).IsClique (Q : Set V)) :
    Q.card < rank G W := by
  have qw := qu.trans (image_sub G p mw.1)
  by_cases some : ∃ t ∈ Q, t ∈ M
  · obtain ⟨t,tq,tm⟩ := some
    let K := Q \ M
    have km {x} (h : x ∈ K) : x ∈ W \ M :=
      mem_sdiff.mpr ⟨qw (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    have kg : G.IsClique (K : Set V) := by
      intro x hx y hy ne
      exact (cl (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ne).resolve_right (fun h => (mem_sdiff.mp hx).2 h.1)
    have join : ∀ x ∈ K, ∀ y ∈ M, G.Adj x y := by
      intro x hx
      have ne : x ≠ t := fun h => (mem_sdiff.mp hx).2 (h ▸ tm)
      have adj := cl (mem_sdiff.mp hx).1 tq ne
      exact uniform G mo (km hx) tm (adj.resolve_right (fun h => (mem_sdiff.mp hx).2 h.1))
    have sub : K ∪ M ⊆ W := union_subset (fun x hx => (mem_sdiff.mp (km hx)).1) mw.1
    have wn : (W \ M).Nonempty := sdiff_nonempty.mpr mw.2
    have gap : ¬ W ⊆ K ∪ M := by
      intro cover
      apply indecomp M mw.1 mn wn
      intro x hx
      exact join x ((mem_union.mp (cover (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2)
    obtain ⟨z,zw,zo⟩ := not_subset.mp gap
    have erase : K ∪ M ⊆ W.erase z := fun x hx =>
      mem_erase.mpr ⟨fun h => zo (h ▸ hx),sub hx⟩
    have bound := (clique_join G kg join).trans_lt ((mono G erase).trans_lt (crit z zw))
    have contain : Q ∩ M ⊆ M.image p.f := by
      intro x hx
      exact mem_image.mpr ⟨x,(mem_inter.mp hx).2,fixed_image G p (qu (mem_inter.mp hx).1)⟩
    have card := card_le_card contain
    rw [p.optimal] at card
    have split : K.card + (Q ∩ M).card = Q.card := card_sdiff_add_card_inter Q M
    omega
  · apply small Q qw
    intro x hx y hy ne
    exact (cl hx hy ne).resolve_right (fun h => some ⟨x,hx,h.1⟩)

end TihanyCompression

open Finset TihanyCompression in
theorem OMA.solution : OMA.R_Erdos628_erdos_628_R3.H1 := by
  intro V _ _ G W M
  dsimp only
  intro crit indecomp small mw mo notcl
  classical
  obtain ⟨p⟩ := project G M
  let U := W.image p.f
  have mn : M.Nonempty := by
    by_contra! h
    apply notcl
    simp [h]
  have uw := image_sub G p mw.1
  have strict : U ⊂ W := by
    refine ⟨uw,?_⟩
    intro cover
    have inc : M ⊆ M.image p.f := fun x hx =>
      mem_image.mpr ⟨x,hx,fixed_image G p (cover (mw.1 hx))⟩
    have h := card_le_card inc
    rw [p.optimal] at h
    exact (strict_card G notcl).not_ge h
  have eqU : rank (fill G M) U = rank G W := by
    have h := transport G p mw.1 mo (T:=U) (by rfl)
    have all : (W.filter fun x => p.f x ∈ U) = W :=
      filter_eq_self.mpr fun x hx => mem_image_of_mem _ hx
    rwa [all] at h
  refine ⟨fill G M,U,p.f,strict,fun x hx => mem_image_of_mem _ hx,eqU,?_,?_⟩
  · intro Q qu clique
    change Q.card < rank (fill G M) U
    rw [eqU]
    exact clique_bound G p mw mo mn crit indecomp small qu clique
  · intro T ht
    exact transport G p mw.1 mo ht
