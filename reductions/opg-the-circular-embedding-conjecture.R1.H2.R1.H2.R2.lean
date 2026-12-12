import OMAReductions.R_opg_the_circular_embedding_conjecture_R1_H2_R1
import Mathlib

/-!
The circular embedding conjecture, after the finite reduction by @Oceanswave.
We use the cycle double cover and link conventions of the statement by @Dugongue.

At a vertex of a double cover, a nonempty set of neighbours closed under turns has
at least two elements. If no pair of faces repeats a turn there, it has at least
three elements. Applying both bounds to the two sides of a separation eliminates
all link conditions at degree at most three and all but the repeated-turn obstruction
at degrees four and five. At higher degree only cuts with both sides of size at
least three remain to be checked, in addition to the repeated-turn obstruction.
-/

namespace OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R2

open SimpleGraph Relation OMA.S_opg_the_circular_embedding_conjecture

section Links
variable {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (face : Fin k → Σ u : V, G.Walk u u)
    (cycles : ∀ i, (face i).2.IsCycle)
    (twice : ∀ e ∈ G.edgeSet, {i : Fin k | e ∈ (face i).2.edges}.ncard = 2)
include cycles

omit [Finite V] in
/-- A face that uses one edge at a vertex must turn through another edge there. -/
theorem turn {v x : V} {i : Fin k} (h : s(v,x) ∈ (face i).2.edges) :
    ∃ y ∈ G.neighborSet v, y ≠ x ∧ s(v,y) ∈ (face i).2.edges := by
  let p := (face i).2
  have hx : p.toSubgraph.Adj v x := p.mem_edges_toSubgraph.mpr h
  have hv : v ∈ p.support := p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts x hx.symm)
  have hc : (p.toSubgraph.neighborSet v).ncard = 2 :=
    (cycles i).ncard_neighborSet_toSubgraph_eq_two hv
  obtain ⟨y,hy,ne⟩ := (p.toSubgraph.neighborSet v).exists_ne_of_one_lt_ncard (by omega) x
  exact ⟨y,p.toSubgraph.neighborSet_subset v hy,ne,p.mem_edges_toSubgraph.mp hy⟩

include twice

/-- Two distinct face indices yield two partners, distinct unless a turn repeats. -/
theorem closed_size (v : V) (A : Set V) (sub : A ⊆ G.neighborSet v)
    (nonempty : A.Nonempty)
    (closed : ∀ x ∈ A, ∀ y ∈ G.neighborSet v, ∀ i : Fin k,
      s(v,x) ∈ (face i).2.edges → s(v,y) ∈ (face i).2.edges → y ∈ A) :
    2 ≤ A.ncard ∧ (A.ncard < 3 →
      ∃ x y : V, x ≠ y ∧ ∃ i j : Fin k, i ≠ j ∧
        s(v,x) ∈ (face i).2.edges ∧ s(v,y) ∈ (face i).2.edges ∧
        s(v,x) ∈ (face j).2.edges ∧ s(v,y) ∈ (face j).2.edges) := by
  obtain ⟨x,hx⟩ := nonempty
  have hx' : s(v,x) ∈ G.edgeSet := sub hx
  obtain ⟨i,j,ne,h⟩ := Set.ncard_eq_two.mp (twice _ hx')
  have hi : s(v,x) ∈ (face i).2.edges :=
    show i ∈ {t : Fin k | s(v,x) ∈ (face t).2.edges} by rw [h]; simp
  have hj : s(v,x) ∈ (face j).2.edges :=
    show j ∈ {t : Fin k | s(v,x) ∈ (face t).2.edges} by rw [h]; simp
  obtain ⟨y,hy,yx,hiy⟩ := turn face cycles hi
  obtain ⟨z,hz,zx,hjz⟩ := turn face cycles hj
  have ya := closed x hx y hy i hi hiy
  have za := closed x hx z hz j hj hjz
  have pair : ({y,x} : Set V) ⊆ A := Set.insert_subset ya (Set.singleton_subset_iff.mpr hx)
  constructor
  · simpa only [Set.ncard_pair yx] using Set.ncard_mono pair
  intro small
  have eq : z = y := by
    by_contra hne
    have out : z ∉ ({y,x} : Set V) := by simp [hne,zx]
    have big := Set.ncard_mono (Set.insert_subset za pair)
    rw [Set.ncard_insert_of_notMem out,Set.ncard_pair yx] at big
    omega
  subst z
  exact ⟨x,y,yx.symm,i,j,ne,hi,hiy,hj,hjz⟩

/-- A disconnected link gives a closed cut. Every side has size at least two,
and a side of size two forces a repeated turn. -/
theorem link_cut (v : V)
    (broken : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, v ∈ e → v ∈ f →
      ReflTransGen (CornerAdj face v) e f) :
    4 ≤ (G.neighborSet v).ncard ∧
    ((∃ x y : V, x ≠ y ∧ ∃ i j : Fin k, i ≠ j ∧
        s(v,x) ∈ (face i).2.edges ∧ s(v,y) ∈ (face i).2.edges ∧
        s(v,x) ∈ (face j).2.edges ∧ s(v,y) ∈ (face j).2.edges) ∨
     (6 ≤ (G.neighborSet v).ncard ∧
      ∃ A ⊆ G.neighborSet v, 3 ≤ A.ncard ∧ 3 ≤ (G.neighborSet v \ A).ncard ∧
        ∀ x ∈ A, ∀ y ∈ G.neighborSet v \ A, ∀ i : Fin k,
          s(v,x) ∈ (face i).2.edges → s(v,y) ∉ (face i).2.edges)) := by
  classical
  push Not at broken
  obtain ⟨e,he,f,hf,ve,vf,bad⟩ := broken
  obtain ⟨a,rfl⟩ := Sym2.mem_iff_exists.mp ve
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp vf
  let A := {x ∈ G.neighborSet v | ReflTransGen (CornerAdj face v) s(v,a) s(v,x)}
  have sub : A ⊆ G.neighborSet v := fun _ h => h.1
  have ha : a ∈ A := ⟨he,.refl⟩
  have hb : b ∈ G.neighborSet v \ A := ⟨hf,fun h => bad h.2⟩
  have step : ∀ x ∈ A, ∀ y ∈ G.neighborSet v, ∀ i : Fin k,
      s(v,x) ∈ (face i).2.edges → s(v,y) ∈ (face i).2.edges → y ∈ A := by
    intro x hx y hy i hix hiy
    by_cases h : s(v,x) = s(v,y)
    · exact ⟨hy,h ▸ hx.2⟩
    exact ⟨hy,hx.2.tail ⟨i,h,by simp,by simp,hix,hiy⟩⟩
  have back : ∀ x ∈ G.neighborSet v \ A, ∀ y ∈ G.neighborSet v, ∀ i : Fin k,
      s(v,x) ∈ (face i).2.edges → s(v,y) ∈ (face i).2.edges → y ∈ G.neighborSet v \ A :=
    fun x hx y hy i hix hiy => ⟨hy,fun h => hx.2 (step y h x hx.1 i hiy hix)⟩
  obtain ⟨left,small⟩ := closed_size face cycles twice v A sub ⟨a,ha⟩ step
  obtain ⟨right,little⟩ := closed_size face cycles twice v _ Set.sdiff_subset ⟨b,hb⟩ back
  have sum := Set.ncard_sdiff_add_ncard_of_subset sub
  refine ⟨by omega,?_⟩
  by_cases hA : A.ncard < 3
  · exact Or.inl (small hA)
  by_cases hB : (G.neighborSet v \ A).ncard < 3
  · exact Or.inl (little hB)
  exact Or.inr ⟨by omega,A,sub,by omega,by omega,
    fun x hx y hy i hix hiy => hy.2 (step x hx y hy.1 i hix hiy)⟩

/-- A certificate using pairs of edges and cuts with three neighbours on each side.
At vertices of degree at most three both checks are vacuous. -/
theorem of_cut_certificate
    (uniqueTurn : ∀ v, 4 ≤ (G.neighborSet v).ncard →
      ∀ x y : V, x ≠ y → ∀ i j : Fin k,
        s(v,x) ∈ (face i).2.edges → s(v,y) ∈ (face i).2.edges →
        s(v,x) ∈ (face j).2.edges → s(v,y) ∈ (face j).2.edges → i = j)
    (crossing : ∀ v, 6 ≤ (G.neighborSet v).ncard →
      ∀ A ⊆ G.neighborSet v, 3 ≤ A.ncard → 3 ≤ (G.neighborSet v \ A).ncard →
        ∃ x ∈ A, ∃ y ∈ G.neighborSet v \ A, ∃ i : Fin k,
          s(v,x) ∈ (face i).2.edges ∧ s(v,y) ∈ (face i).2.edges) :
    HasCircularEmbedding G := by
  refine ⟨k,face,cycles,twice,?_⟩
  intro v
  by_contra fail
  obtain ⟨four,duplicate|cut⟩ := link_cut face cycles twice v fail
  · obtain ⟨x,y,hxy,i,j,hij,a,b,c,d⟩ := duplicate
    exact hij (uniqueTurn v four x y hxy i j a b c d)
  · obtain ⟨six,A,sub,ha,hb,avoid⟩ := cut
    obtain ⟨x,hx,y,hy,i,hix,hiy⟩ := crossing v six A sub ha hb
    exact avoid x hx y hy i hix hiy

end Links

/-- A purely local statement for an arbitrary cycle double cover, with no global
connectivity assumptions on the graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (k : ℕ)
    (face : Fin k → Σ u : V, G.Walk u u),
    (∀ i, (face i).2.IsCycle) →
    (∀ e ∈ G.edgeSet, {i : Fin k | e ∈ (face i).2.edges}.ncard = 2) →
    (∀ v, 4 ≤ (G.neighborSet v).ncard →
      ∀ x y : V, x ≠ y → ∀ i j : Fin k,
        s(v,x) ∈ (face i).2.edges → s(v,y) ∈ (face i).2.edges →
        s(v,x) ∈ (face j).2.edges → s(v,y) ∈ (face j).2.edges → i = j) →
    (∀ v, 6 ≤ (G.neighborSet v).ncard →
      ∀ A ⊆ G.neighborSet v, 3 ≤ A.ncard → 3 ≤ (G.neighborSet v \ A).ncard →
        ∃ x ∈ A, ∃ y ∈ G.neighborSet v \ A, ∃ i : Fin k,
          s(v,x) ∈ (face i).2.edges ∧ s(v,y) ∈ (face i).2.edges) →
    HasCircularEmbedding G

theorem H1_holds : H1 := by
  intro V _ G k face cycles twice
  exact of_cut_certificate face cycles twice

/-- Subcubic graphs only need a cycle double cover. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    4 ≤ n → TwoConnected H →
    (∀ v, 2 ≤ (H.neighborSet v).ncard) →
    (∃ v, 3 ≤ (H.neighborSet v).ncard) →
    (∀ v, (H.neighborSet v).ncard ≤ 3) →
    ∃ (k : ℕ) (face : Fin k → Σ u, H.Walk u u),
      (∀ i, (face i).2.IsCycle) ∧
      (∀ e ∈ H.edgeSet, {i : Fin k | e ∈ (face i).2.edges}.ncard = 2)

/-- At maximum degree four or five, ask for a double cover without repeated turns
at vertices of degree at least four. -/
def H3 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    4 ≤ n → TwoConnected H →
    (∀ v, 2 ≤ (H.neighborSet v).ncard) →
    (∃ v, 4 ≤ (H.neighborSet v).ncard) →
    (∀ v, (H.neighborSet v).ncard ≤ 5) →
    ∃ (k : ℕ) (face : Fin k → Σ u, H.Walk u u),
      (∀ i, (face i).2.IsCycle) ∧
      (∀ e ∈ H.edgeSet, {i : Fin k | e ∈ (face i).2.edges}.ncard = 2) ∧
      (∀ v, 4 ≤ (H.neighborSet v).ncard →
        ∀ x y : Fin n, x ≠ y → ∀ i j : Fin k,
          s(v,x) ∈ (face i).2.edges → s(v,y) ∈ (face i).2.edges →
          s(v,x) ∈ (face j).2.edges → s(v,y) ∈ (face j).2.edges → i = j)

/-- In larger degrees add the crossing test only for cuts with at least three
neighbours on both sides. -/
def H4 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    4 ≤ n → TwoConnected H →
    (∀ v, 2 ≤ (H.neighborSet v).ncard) →
    (∃ v, 6 ≤ (H.neighborSet v).ncard) →
    ∃ (k : ℕ) (face : Fin k → Σ u, H.Walk u u),
      (∀ i, (face i).2.IsCycle) ∧
      (∀ e ∈ H.edgeSet, {i : Fin k | e ∈ (face i).2.edges}.ncard = 2) ∧
      (∀ v, 4 ≤ (H.neighborSet v).ncard →
        ∀ x y : Fin n, x ≠ y → ∀ i j : Fin k,
          s(v,x) ∈ (face i).2.edges → s(v,y) ∈ (face i).2.edges →
          s(v,x) ∈ (face j).2.edges → s(v,y) ∈ (face j).2.edges → i = j) ∧
      (∀ v, 6 ≤ (H.neighborSet v).ncard →
        ∀ A ⊆ H.neighborSet v, 3 ≤ A.ncard → 3 ≤ (H.neighborSet v \ A).ncard →
          ∃ x ∈ A, ∃ y ∈ H.neighborSet v \ A, ∃ i : Fin k,
            s(v,x) ∈ (face i).2.edges ∧ s(v,y) ∈ (face i).2.edges)

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1.H2 := by
  classical
  intro localTest low middle high n G hn conn lower branch
  by_cases six : ∃ v, 6 ≤ (G.neighborSet v).ncard
  · obtain ⟨k,face,cycles,twice,uniqueTurn,cross⟩ := high n G hn conn lower six
    exact localTest _ G k face cycles twice uniqueTurn cross
  push Not at six
  by_cases four : ∃ v, 4 ≤ (G.neighborSet v).ncard
  · obtain ⟨k,face,cycles,twice,uniqueTurn⟩ :=
      middle n G hn conn lower four (fun v => Nat.le_of_lt_succ (six v))
    exact localTest _ G k face cycles twice uniqueTurn (fun v h => ((six v).not_ge h).elim)
  push Not at four
  obtain ⟨k,face,cycles,twice⟩ :=
    low n G hn conn lower branch (fun v => Nat.le_of_lt_succ (four v))
  exact localTest _ G k face cycles twice (fun v h => ((four v).not_ge h).elim)
    (fun v h => ((six v).not_ge h).elim)

end OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1_H2_R2
