import OMAReductions.R_Erdos628_erdos_628_R3
import Mathlib

/- Credit: @rautej1. The separator strategy is from the reduction by @yuka30240.
Colour each proper side with one fewer colour. A repeated colour on the
separator leaves extra colours for the opposite side. Two rainbow colourings
agree after relabelling. A side with sufficiently small chromatic number
can be made rainbow by giving fresh colours to all but one boundary vertex. -/

namespace TihanySeparator
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable abbrev rank (S : Finset V) := (G.induce (S : Set V)).chromaticNumber.toNat

def Proper {α : Type} (S : Finset V) (f : V → α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

omit [Fintype V] [DecidableEq V] in
theorem restrict {α : Type} {S T : Finset V} {f : V → α}
    (h : Proper G T f) (s : S ⊆ T) : Proper G S f :=
  fun x hx y hy => h x (s hx) y (s hy)

theorem mono {S T : Finset V} (s : S ⊆ T) : rank G S ≤ rank G T := by
  obtain ⟨f,h,c⟩ := (OMA.R_Erdos628_erdos_628_R3.color_minimum G T).1
  exact (OMA.R_Erdos628_erdos_628_R3.color_minimum G S).2
    ⟨f,restrict G h s,rfl⟩ |>.trans ((card_le_card (image_subset_image s)).trans c.le)

omit [DecidableEq V] in
theorem rank_pos {S : Finset V} (hs : S.Nonempty) : 0 < rank G S := by
  obtain ⟨f,_,h⟩ := (OMA.R_Erdos628_erdos_628_R3.color_minimum G S).1
  change (S.image f).card = rank G S at h
  rw [← h]
  exact card_pos.mpr (hs.image f)

omit [Fintype V] [DecidableEq V] in
theorem lower {S : Finset V} {k : ℕ} {f : V → Fin k} (h : Proper G S f) :
    rank G S ≤ k := by
  let col : (G.induce (S : Set V)).Coloring (Fin k) := SimpleGraph.Coloring.mk
    (fun x => f x.val) (fun {x y} adj => h _ x.property _ y.property adj)
  exact ENat.toNat_le_of_le_natCast (by simpa using col.colorable.chromaticNumber_le)

theorem paint {S : Finset V} {k : ℕ} (hk : 0 < k) (P : Finset (Fin k))
    (h : rank G S ≤ P.card) :
    ∃ f : V → Fin k, Proper G S f ∧ S.image f ⊆ P ∧ (S.image f).card ≤ rank G S := by
  classical
  obtain ⟨col⟩ := (G.induce (S : Set V)).colorable_chromaticNumber_of_fintype
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α:=Fin (rank G S))
    (s:=P) (by simpa using h)
  let f (x : V) : Fin k := if hx : x ∈ S then e (col ⟨x,hx⟩) else ⟨0,hk⟩
  have ran : S.image f ⊆ univ.image e := by
    rintro _ hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨col ⟨x,hx⟩,mem_univ _,by simp [f,hx]⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy hadj
    simpa [f,hx,hy] using col.valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hadj
  · intro v hv
    obtain ⟨x,_,hx⟩ := mem_image.mp (ran hv)
    exact he ⟨x,hx⟩
  · exact (card_le_card ran).trans (by simpa using (card_image_le (s:=univ) (f:=e)))

def Rainbow {α : Type} (C : Finset V) (f : V → α) := Set.InjOn f (C : Set V)

theorem glue {k : ℕ} {W A B : Finset V} {f g : V → Fin k}
    (ha : Proper G (W \ B) f) (hb : Proper G (W \ A) g)
    (dis : Disjoint A B) (anti : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (eqC : ∀ x ∈ W \ (A ∪ B), f x = g x) : rank G W ≤ k := by
  apply lower G (f:=fun x => if x ∈ A then f x else g x)
  intro x hx y hy adj
  have hd := Finset.disjoint_left.mp dis
  have rev := adj.symm
  by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
  · simp only [if_pos xa,if_pos ya]
    exact ha _ (mem_sdiff.mpr ⟨hx,hd xa⟩) _ (mem_sdiff.mpr ⟨hy,hd ya⟩) adj
  · have yb : y ∉ B := fun h => anti _ xa _ h adj
    simp only [if_pos xa,if_neg ya]
    rw [← eqC y (by simp [hy,ya,yb])]
    exact ha _ (mem_sdiff.mpr ⟨hx,hd xa⟩) _ (mem_sdiff.mpr ⟨hy,yb⟩) adj
  · have xb : x ∉ B := fun h => anti _ ya _ h rev
    simp only [if_neg xa,if_pos ya]
    rw [← eqC x (by simp [hx,xa,xb])]
    exact ha _ (mem_sdiff.mpr ⟨hx,xb⟩) _ (mem_sdiff.mpr ⟨hy,hd ya⟩) adj
  · simp only [if_neg xa,if_neg ya]
    exact hb _ (mem_sdiff.mpr ⟨hx,xa⟩) _ (mem_sdiff.mpr ⟨hy,ya⟩) adj

theorem align {k : ℕ} {W A B : Finset V} {f g : V → Fin k}
    (ha : Proper G (W \ B) f) (hb : Proper G (W \ A) g)
    (dis : Disjoint A B) (anti : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (rf : Rainbow (W \ (A ∪ B)) f) (rg : Rainbow (W \ (A ∪ B)) g) :
    rank G W ≤ k := by
  let C := W \ (A ∪ B)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : C => f x) (fun x : C => g x)
    (fun x y h => Subtype.ext (rf x.property y.property h))
    (fun x y h => Subtype.ext (rg x.property y.property h))
  exact glue G (f:=fun x => σ (f x)) (g:=g)
    (fun x hx y hy adj => σ.injective.ne (ha x hx y hy adj)) hb dis anti
    (fun x hx => hσ ⟨x,hx⟩)

theorem fresh_boundary {k : ℕ} (hk : 0 < k) {W A B : Finset V} {g : V → Fin k}
    (hb : Proper G (W \ A) g) (anti : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (room : rank G A + ((W \ (A ∪ B)).image g).card ≤ k) : rank G W ≤ k := by
  classical
  let C := W \ (A ∪ B)
  let P := (univ : Finset (Fin k)) \ C.image g
  change rank G A + (C.image g).card ≤ k at room
  have size : rank G A ≤ P.card := by
    rw [show P.card = k - (C.image g).card by simp [P,card_sdiff_of_subset]]
    omega
  obtain ⟨f,hf,used,_⟩ := paint G hk P size
  have avoid {x y : V} (hx : x ∈ A) (hy : y ∈ C) : f x ≠ g y := by
    intro eq
    exact (mem_sdiff.mp (used (mem_image_of_mem f hx))).2 (eq ▸ mem_image_of_mem g hy)
  apply lower G (f:=fun x => if x ∈ A then f x else g x)
  intro x hx y hy adj
  by_cases xa : x ∈ A <;> by_cases ya : y ∈ A
  · simpa only [if_pos xa,if_pos ya] using hf _ xa _ ya adj
  · have yb : y ∉ B := fun h => anti _ xa _ h adj
    simpa only [if_pos xa,if_neg ya] using avoid xa (by simp [C,hy,ya,yb] : y ∈ C)
  · have xb : x ∉ B := fun h => anti _ ya _ h adj.symm
    simpa only [if_neg xa,if_pos ya] using (avoid ya (by simp [C,hx,xa,xb] : x ∈ C)).symm
  · simpa only [if_neg xa,if_neg ya] using hb _ (mem_sdiff.mpr ⟨hx,xa⟩) _ (mem_sdiff.mpr ⟨hy,ya⟩) adj

theorem make_rainbow {k : ℕ} (hk : 0 < k) {T C : Finset V} (sub : C ⊆ T)
    (fit : rank G T ≤ k) (space : rank G T + C.card ≤ k+1) :
    ∃ f : V → Fin k, Proper G T f ∧ Rainbow C f := by
  classical
  obtain ⟨f,hf,_,used⟩ := paint G hk (univ : Finset (Fin k)) (by simpa using fit)
  by_cases empty : C = ∅
  · exact ⟨f,hf,by simp [Rainbow,empty]⟩
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  let D := C.erase a
  let P := (univ : Finset (Fin k)) \ T.image f
  have size : D.card ≤ P.card := by
    have h₁ : D.card = C.card-1 := card_erase_of_mem ha
    have h₂ : P.card = k - (T.image f).card := by simp [P,card_sdiff_of_subset]
    omega
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α:=D) (s:=P) (by simpa using size)
  let g (x : V) := if h : x ∈ D then e ⟨x,h⟩ else f x
  have diff {x y : V} (hx : x ∈ D) (hy : y ∈ T) : e ⟨x,hx⟩ ≠ f y := by
    intro eq
    exact (mem_sdiff.mp (he ⟨⟨x,hx⟩,rfl⟩)).2 (eq ▸ mem_image_of_mem _ hy)
  have eins {x y : V} (hx : x ∈ D) (hy : y ∈ D) (h : e ⟨x,hx⟩ = e ⟨y,hy⟩) : x=y :=
    congrArg Subtype.val (e.injective h)
  refine ⟨g,?_,?_⟩
  · intro x hx y hy adj
    by_cases xd : x ∈ D <;> by_cases yd : y ∈ D
    · simpa only [g,dif_pos xd,dif_pos yd] using fun eq => adj.ne (eins xd yd eq)
    · simpa only [g,dif_pos xd,dif_neg yd] using diff xd hy
    · simpa only [g,dif_neg xd,dif_pos yd] using (diff yd hx).symm
    · simpa only [g,dif_neg xd,dif_neg yd] using hf _ hx _ hy adj
  · intro x hx y hy eq
    by_cases xd : x ∈ D <;> by_cases yd : y ∈ D
    · exact eins xd yd (by simpa only [g,dif_pos xd,dif_pos yd] using eq)
    · exact False.elim (diff xd (sub hy) (by simpa only [g,dif_pos xd,dif_neg yd] using eq))
    · exact False.elim (diff yd (sub hx) (by simpa only [g,dif_neg xd,dif_pos yd] using eq.symm))
    · have h₁ : x = a := by by_contra h; exact xd (mem_erase.mpr ⟨h,hx⟩)
      have h₂ : y = a := by by_contra h; exact yd (mem_erase.mpr ⟨h,hy⟩)
      exact h₁.trans h₂.symm

theorem forced {k : ℕ} (hk : 0 < k) {W A B : Finset V} {g : V → Fin k}
    (hard : k < rank G W) (hb : Proper G (W \ A) g)
    (anti : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (low : rank G A + (W \ (A ∪ B)).card ≤ k+1) : Rainbow (W \ (A ∪ B)) g := by
  by_contra fail
  have lt : ((W \ (A ∪ B)).image g).card < (W \ (A ∪ B)).card :=
    lt_of_le_of_ne card_image_le (fun eq => fail (card_image_iff.mp eq))
  exact hard.not_ge (fresh_boundary G hk hb anti (by omega))

theorem obstruction {k : ℕ} (hk : 0 < k) {W A B : Finset V} (hard : k < rank G W)
    (aw : A ⊆ W) (bw : B ⊆ W) (d : Disjoint A B)
    (anti : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (left : rank G (W \ B) ≤ k) (right : rank G (W \ A) ≤ k) :
    let c := (W \ (A ∪ B)).card
    (k+2 ≤ rank G A + c ∧ k+2 ≤ rank G (W \ A) + c) ∨
    (k+2 ≤ rank G B + c ∧ k+2 ≤ rank G (W \ B) + c) := by
  classical
  let C := W \ (A ∪ B)
  change (k+2 ≤ rank G A + C.card ∧ k+2 ≤ rank G (W \ A) + C.card) ∨
    (k+2 ≤ rank G B + C.card ∧ k+2 ≤ rank G (W \ B) + C.card)
  have reverse : ∀ y ∈ B, ∀ x ∈ A, ¬G.Adj y x := fun y hy x hx h => anti x hx y hy h.symm
  have sides {X Y : Finset V} (h : X ⊆ W) (dis : Disjoint X Y) : X ⊆ W \ Y :=
    fun _ hx => mem_sdiff.mpr ⟨h hx,Finset.disjoint_left.mp dis hx⟩
  obtain ⟨f,hf,_,_⟩ := paint G hk (univ : Finset (Fin k)) (by simpa using left)
  obtain ⟨g,hg,_,_⟩ := paint G hk (univ : Finset (Fin k)) (by simpa using right)
  have forceA (s : rank G A + C.card ≤ k+1) := forced G hk hard hg anti s
  have forceB (s : rank G B + C.card ≤ k+1) : Rainbow C f := by
    simpa [C,union_comm B A] using forced G hk hard hf reverse (by simpa [C,union_comm B A] using s)
  have forbid (r : Rainbow C f) (s : Rainbow C g) := hard.not_ge (align G hf hg d anti r s)
  have sA : C ⊆ W \ A := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)⟩
  have sB : C ⊆ W \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)⟩
  have bigA : k+2 ≤ rank G (W \ A) + C.card := by
    by_contra! h
    have b := mono G (sides bw d.symm)
    obtain ⟨g',hg',rg'⟩ := make_rainbow G hk sA right (by omega)
    exact hard.not_ge (align G hf hg' d anti (forceB (by omega)) rg')
  have bigB : k+2 ≤ rank G (W \ B) + C.card := by
    by_contra! h
    have a := mono G (sides aw d)
    obtain ⟨f',hf',rf'⟩ := make_rainbow G hk sB left (by omega)
    exact hard.not_ge (align G hf' hg d anti rf' (forceA (by omega)))
  by_cases a : k+2 ≤ rank G A + C.card
  · exact Or.inl ⟨a,bigA⟩
  have b : k+2 ≤ rank G B + C.card := by
    by_contra! h
    exact forbid (forceB (by omega)) (forceA (by omega))
  exact Or.inr ⟨b,bigB⟩

end TihanySeparator

open Finset TihanySeparator in
theorem OMA.solution : OMA.R_Erdos628_erdos_628_R3.H2 := by
  intro V _ _ G W A B
  dsimp only
  intro crit aw bw an bn dis anti
  let k := rank G W - 1
  have strict {S : Finset V} (ne : S.Nonempty) (sub : S ⊆ W) : rank G (W \ S) < rank G W := by
    obtain ⟨x,hx⟩ := ne
    have contain : W \ S ⊆ W.erase x := by
      intro y hy
      obtain ⟨yw,ys⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun h => ys (h ▸ hx),yw⟩
    exact lt_of_le_of_lt (mono G contain) (crit x (sub hx))
  have la := strict bn bw
  have rb := strict an aw
  have posa : 0 < rank G (W \ B) := rank_pos G (by
    obtain ⟨x,hx⟩ := an
    exact ⟨x,mem_sdiff.mpr ⟨aw hx,Finset.disjoint_left.mp dis hx⟩⟩)
  have e : rank G W = k+1 := by dsimp [k]; omega
  have hh := obstruction G (k:=k) (by omega) (by omega : k < rank G W)
    aw bw dis anti (by omega) (by omega)
  change (rank G W+1 ≤ _ ∧ rank G W+1 ≤ _) ∨ (rank G W+1 ≤ _ ∧ rank G W+1 ≤ _)
  rw [e]
  exact hh
