import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1
import Mathlib.Combinatorics.SimpleGraph.Sum

/- Closed-neighborhood replacement, finite-field incidence graphs,
and a cubic vertex degree bound for near-extremal graphs with few four-cycles.
The rectangle characterization is credited inline to its project contributor. -/

namespace SquareBoundary
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem codeg_eq (w x : V) :
    ((G.neighborFinset w) ∩ G.neighborFinset x).card = Fintype.card (G.commonNeighbors w x) := by
  classical
  rw [← Set.toFinset_card]
  apply congrArg Finset.card
  ext z
  simp [mem_commonNeighbors]

theorem column_sum (w : V) :
    (∑ x ∈ G.neighborFinset w, G.degree x) = ∑ y, ((G.neighborFinset w) ∩ G.neighborFinset y).card := by
  classical
  have count (s : Finset V) (x : V) :
      (∑ y ∈ s, if G.Adj x y then 1 else 0 : ℕ) = (s ∩ G.neighborFinset x).card := by
    rw [sum_boole]
    apply congrArg Finset.card
    ext y
    simp
  calc
    _ = ∑ x ∈ G.neighborFinset w, ∑ y : V, if G.Adj x y then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      simp [count]
    _ = ∑ y : V, ∑ x ∈ G.neighborFinset w, if G.Adj x y then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      simp_rw [show ∀ x, G.Adj x y ↔ G.Adj y x from fun x => G.adj_comm x y]
      exact count _ _

end SquareBoundary

namespace SquareExchange
open SimpleGraph Finset

-- Four-cycle characterization from @ordinarybob's R4.H2.R1.H1.R1 reduction.
theorem contains_square {V : Type*} (G : SimpleGraph V) :
    (cycleGraph 4) ⊑ G ↔ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0,f 1,f 2,f 3,
      fun h => (by decide : (0:Fin 4)≠2) (f.injective h),
      fun h => (by decide : (1:Fin 4)≠3) (f.injective h),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)⟩
  · rintro ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩
    let q : Fin 4 → V := ![a,b,c,d]
    refine ⟨⟨⟨q,?_⟩,?_⟩⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | exact hab | exact hab.symm | exact hbc | exact hbc.symm
              | exact hcd | exact hcd.symm | exact hda | exact hda.symm
              | exact absurd h (by decide)
    · have hab' := hab.ne
      have hbc' := hbc.ne
      have hcd' := hcd.ne
      have hda' := hda.ne
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [q]



private theorem free_sum {A B : Type*} (F : SimpleGraph A) (H : SimpleGraph B)
    (hf : (cycleGraph 4).Free F) (hh : (cycleGraph 4).Free H) :
    (cycleGraph 4).Free (F ⊕g H) := by
  intro copy
  obtain ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩ := (contains_square _).mp copy
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all only [SimpleGraph.sum_adj]
  · exact hf ((contains_square _).mpr ⟨_,_,_,_,fun e => hac (congrArg Sum.inl e),
        fun e => hbd (congrArg Sum.inl e),hab,hbc,hcd,hda⟩)
  · exact hh ((contains_square _).mpr ⟨_,_,_,_,fun e => hac (congrArg Sum.inr e),
        fun e => hbd (congrArg Sum.inr e),hab,hbc,hcd,hda⟩)

private theorem dn {T : Type*} (G : SimpleGraph T) (w : T) [Fintype (G.neighborSet w)] :
    G.degree w = (G.neighborSet w).ncard := by
  rw [← G.card_neighborSet_eq_degree, ← Set.toFinset_card, Set.ncard_eq_toFinset_card']

theorem edge_sum {A B : Type*} [Fintype A] [Fintype B] (F : SimpleGraph A) (H : SimpleGraph B)
    [DecidableRel F.Adj] [DecidableRel H.Adj] [DecidableRel (F ⊕g H).Adj] :
    (F ⊕g H).edgeFinset.card = F.edgeFinset.card + H.edgeFinset.card := by
  classical
  have left (a : A) : ((F ⊕g H).neighborSet (.inl a)).ncard = (F.neighborSet a).ncard := by
    rw [neighborSet_sum_inl,Set.ncard_image_of_injective _ Sum.inl_injective]
  have right (b : B) : ((F ⊕g H).neighborSet (.inr b)).ncard = (H.neighborSet b).ncard := by
    rw [neighborSet_sum_inr,Set.ncard_image_of_injective _ Sum.inr_injective]
  have h := (F ⊕g H).sum_degrees_eq_twice_card_edges
  have hF := F.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  simp_rw [dn] at h hF hH
  rw [Fintype.sum_sum_type] at h
  simp_rw [left,right] at h
  omega

theorem add_lower {A B : Type*} [Fintype A] [Fintype B]
    (F : SimpleGraph A) (H : SimpleGraph B) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hf : (cycleGraph 4).Free F) (hh : (cycleGraph 4).Free H) :
    F.edgeFinset.card+H.edgeFinset.card ≤ extremalNumber (Fintype.card A + Fintype.card B) (cycleGraph 4) := by
  classical
  have e := card_edgeFinset_le_extremalNumber (free_sum F H hf hh)
  simpa only [edge_sum,Fintype.card_sum] using e

private theorem extremizer (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, (cycleGraph 4).Free G ∧
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) := by
  classical
  have nonzero : cycleGraph 4 ≠ ⊥ := fun h =>
    (show ¬(⊥ : SimpleGraph (Fin 4)).Adj 0 1 by decide) (h ▸ (by decide : (cycleGraph 4).Adj 0 1))
  obtain ⟨G,di,he⟩ := exists_isExtremal_free (V := Fin n) nonzero
  exact ⟨G,di, by simpa using isExtremal_free_iff.mp he⟩

theorem superadditive (m n : ℕ) : extremalNumber m (cycleGraph 4) + extremalNumber n (cycleGraph 4) ≤
    extremalNumber (m+n) (cycleGraph 4) := by
  obtain ⟨F,di,hf,ef⟩ := extremizer m
  obtain ⟨H,dj,hh,eh⟩ := extremizer n
  simpa [ef,eh] using add_lower F H hf hh

theorem mono {m n : ℕ} (hmn : m ≤ n) : extremalNumber m (cycleGraph 4) ≤ extremalNumber n (cycleGraph 4) := by
  have h := superadditive m (n-m)
  rw [Nat.add_sub_of_le hmn] at h
  omega

end SquareExchange

namespace SquareNeighborhood
open SimpleGraph Finset SquareBoundary
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem thin (hf : (cycleGraph 4).Free G) {w v : V} (hne : v ≠ w) :
    ((G.neighborFinset w) ∩ G.neighborFinset v).card ≤ 1 := by
  rw [codeg_eq]
  apply Fintype.card_le_one_iff.mpr
  intro x y
  by_contra hxy
  exact hf ((SquareExchange.contains_square G).mpr ⟨w,x.1,v,y.1,hne.symm,
    fun e => hxy (Subtype.ext e),x.2.1,x.2.2.symm,y.2.2,y.2.1.symm⟩)

private theorem degree_instance {T : Type*} (F : SimpleGraph T) (x : T)
    (a b : Fintype (F.neighborSet x)) : @SimpleGraph.degree T F x a = @SimpleGraph.degree T F x b := by
  rw [Subsingleton.elim a b]

/-- Local replacement, with an explicit edge deficit from extremality. -/
theorem replacement (w : V) (hf : (cycleGraph 4).Free G) {t : ℕ}
    (he : extremalNumber (Fintype.card V) (cycleGraph 4) ≤ G.edgeFinset.card + t) :
    2*extremalNumber (G.degree w+1) (cycleGraph 4) ≤ 2*(Fintype.card V-1) + G.degree w + 2*t := by
  classical
  let d := G.degree w
  let N := G.neighborFinset w
  let O := (univ : Finset V).erase w
  let R := O \ N
  let D := G.induce (R : Set V)
  have hN : N ⊆ O := by
    intro x h
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp h).ne.symm,mem_univ _⟩
  have hR : R ⊆ O := sdiff_subset
  have cardO : O.card = Fintype.card V-1 := by simp [O]
  have hcard : R.card + d + 1 = Fintype.card V := by
    have hn := card_sdiff_add_card_eq_card hN
    have hw := G.degree_lt_card_verts w
    change R.card + d = O.card at hn
    omega
  have cap (S : Finset V) (hs : S ⊆ O) : (∑ x ∈ S, ((G.neighborFinset w) ∩ G.neighborFinset x).card) ≤ S.card := by
    simpa using sum_le_sum (s := S) (g := fun _ => 1)
      (fun x hx => thin G hf (mem_erase.mp (hs hx)).1)
  have ncap : (∑ x ∈ N, G.degree x) ≤ d + O.card := by
    have split := sum_erase_add univ (fun y => ((G.neighborFinset w) ∩ G.neighborFinset y).card) (mem_univ w)
    have self : ((G.neighborFinset w) ∩ G.neighborFinset w).card = d := by simp [d]
    have col := column_sum G w
    have co := cap O (Subset.rfl)
    change (∑ x ∈ O, ((G.neighborFinset w) ∩ G.neighborFinset x).card) + ((G.neighborFinset w) ∩ G.neighborFinset w).card = _ at split
    change (∑ x ∈ N, G.degree x) = _ at col
    omega
  have out (y : V) (hy : y ∈ R) :
      G.degree y = ((G.neighborFinset w) ∩ G.neighborFinset y).card + ((G.neighborFinset y) ∩ R).card := by
    have eq : G.neighborFinset y \ N = G.neighborFinset y ∩ R := by
      ext x
      constructor
      · intro hx
        obtain ⟨hadj,hn⟩ := mem_sdiff.mp hx
        refine mem_inter.mpr ⟨hadj,mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,hn⟩⟩
        rintro rfl
        exact (mem_sdiff.mp hy).2 ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hadj).symm)
      · intro hx
        obtain ⟨adj,hr⟩ := mem_inter.mp hx
        exact mem_sdiff.mpr ⟨adj,(mem_sdiff.mp hr).2⟩
    have h := card_sdiff_add_card_inter (G.neighborFinset y) N
    rw [eq,inter_comm (G.neighborFinset y) N] at h
    change _ + ((G.neighborFinset w) ∩ G.neighborFinset y).card = G.degree y at h
    omega
  have internal (v : (R : Set V)) : D.degree v = (G.neighborFinset v.1 ∩ R).card := by
    have e := congrArg Finset.card (G.map_neighborFinset_induce (s := (R : Set V)) v)
    simp only [card_map,Finset.toFinset_coe] at e
    convert! e using 1
    exact degree_instance D v _ _
  have handR := D.sum_degrees_eq_twice_card_edges
  simp_rw [internal] at handR
  have rcap : (∑ y ∈ R, G.degree y) ≤ 2*D.edgeFinset.card+R.card := by
    rw [sum_congr rfl out,sum_add_distrib]
    have hx : (∑ x ∈ R, (G.neighborFinset x ∩ R).card) = 2*D.edgeFinset.card := by
      rw [sum_subtype (p := fun v => v ∈ (R : Set V)) R (by simp)]
      exact handR
    have hr := cap R hR
    omega
  have partition := sum_sdiff (f := fun v => G.degree v) hN
  change (∑ y ∈ R, G.degree y) + (∑ x ∈ N, G.degree x) = _ at partition
  have hand := univ.sum_erase_add (fun v => G.degree v) (mem_univ w)
  rw [G.sum_degrees_eq_twice_card_edges] at hand
  change (∑ x ∈ O, G.degree x) + d = _ at hand
  have freeD : (cycleGraph 4).Free D := by
    intro h
    exact hf (h.trans ⟨(SimpleGraph.Embedding.induce (G := G) (R : Set V)).toCopy⟩)
  have upper := card_edgeFinset_le_extremalNumber freeD
  change D.edgeFinset.card ≤ extremalNumber (Fintype.card (R : Set V)) _ at upper
  simp only [Finset.coe_sort_coe,Fintype.card_coe] at upper
  have exchange := SquareExchange.superadditive R.card (d+1)
  rw [show R.card+(d+1) = Fintype.card V by omega] at exchange
  change 2*extremalNumber (d+1) _ ≤ _
  omega

end SquareNeighborhood

namespace SquareAffine
open SimpleGraph Finset

private theorem rectangle {K : Type*} [Field K] {u v l r : K × K}
    (h₁ : u.2 = l.1*u.1+l.2) (h₂ : v.2 = l.1*v.1+l.2)
    (h₃ : v.2 = r.1*v.1+r.2) (h₄ : u.2 = r.1*u.1+r.2) : u=v ∨ l=r := by
  by_cases hx : u.1 = v.1
  · exact Or.inl (Prod.ext hx (by rwa [hx,← h₂] at h₁))
  · have eq : (l.1-r.1)*(u.1-v.1)=0 := by linear_combination h₄ - h₁ + h₂ - h₃
    have slope := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hx))
    exact Or.inr (Prod.ext slope (by rw [slope] at h₁; linear_combination h₄-h₁))

/-- Incidences between q² affine points and q² nonvertical lines give q³ edges. -/
theorem field_lower (K : Type*) [Field K] [Fintype K] :
    (Fintype.card K)^3 ≤ extremalNumber (2*(Fintype.card K)^2) (cycleGraph 4) := by
  classical
  let G : SimpleGraph ((K × K) ⊕ (K × K)) := {
    Adj := fun x y => match x,y with
      | .inl p,.inr l | .inr l,.inl p => p.2=l.1*p.1+l.2
      | _,_ => False
    symm := ⟨by rintro (a|a) (b|b) <;> exact id⟩
    loopless := ⟨by rintro (a|a) <;> exact id⟩ }
  have free : (cycleGraph 4).Free G := by
    intro copy
    obtain ⟨a,b,c,d,hac,hbd,ab,bc,cd,da⟩ := (SquareExchange.contains_square _).mp copy
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [G] at ab bc cd da <;> try contradiction
    · exact (rectangle ab bc cd da).elim (fun e => hac (congrArg Sum.inl e)) (fun e => hbd (congrArg Sum.inr e))
    · exact (rectangle ab da cd bc).elim (fun e => hbd (congrArg Sum.inl e)) (fun e => hac (congrArg Sum.inr e))
  let e (z : K × K × K) : G.edgeFinset := ⟨s(.inl (z.1,z.2.1*z.1+z.2.2),.inr z.2),
    G.mem_edgeFinset.mpr rfl⟩
  have inj : Function.Injective e := by
    intro x y he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨h₁,h₂⟩ | ⟨h,_⟩
    · have h' : (x.1,x.2.1*x.1+x.2.2) = (y.1,y.2.1*y.1+y.2.2) := Sum.inl.inj h₁
      exact Prod.ext (congrArg (fun z : K × K => z.1) h') (Sum.inr.inj h₂)
    · cases h
  have count := Fintype.card_le_of_injective e inj
  simp only [Fintype.card_prod,Fintype.card_coe] at count
  have extremal := count.trans (card_edgeFinset_le_extremalNumber free)
  simpa only [Fintype.card_sum,Fintype.card_prod,two_mul,pow_succ,pow_zero,one_mul,Nat.mul_assoc] using extremal

theorem dyadic_lower {k : ℕ} (hk : k ≠ 0) :
    (2^k)^3 ≤ extremalNumber (2*(2^k)^2) (cycleGraph 4) := by
  classical
  let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  simpa only [← Nat.card_eq_fintype_card,GaloisField.card 2 k hk] using field_lower (GaloisField 2 k)

end SquareAffine

namespace SquareDegree
open SimpleGraph Finset

private theorem invert {d L : ℕ} (hL : d ≤ L)
    (h : 2*extremalNumber (d+1) (cycleGraph 4) ≤ L) : d^3 ≤ 128*L^2 := by
  by_cases hd : d < 7
  · calc
      d^3 = d*d^2 := by ring
      _ ≤ 128*L^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hL _)
  let k := Nat.log 4 ((d+1)/2)
  let q := 2^k
  have zero : (d+1)/2 ≠ 0 := by omega
  have lower := Nat.pow_log_le_self 4 zero
  have upper := Nat.lt_pow_succ_log_self (by decide : 1<4) ((d+1)/2)
  change 4^k ≤ _ at lower
  change _ < 4^(k+1) at upper
  have hk : k ≠ 0 := by
    rintro eq
    rw [eq] at upper
    norm_num at upper
    omega
  have qsq : 4^k = q^2 := by
    change (2^2)^k = (2^k)^2
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [qsq] at lower
  rw [pow_succ,qsq] at upper
  have fits : 2*q^2 ≤ d+1 := by omega
  have next : d ≤ 8*q^2 := by omega
  have lo : q^3 ≤ extremalNumber (d+1) (cycleGraph 4) :=
    (SquareAffine.dyadic_lower hk).trans (SquareExchange.mono fits)
  have qL : 2*q^3 ≤ L := by omega
  calc
    d^3 ≤ (8*q^2)^3 := Nat.pow_le_pow_left next _
    _ = 128*(2*q^3)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qL _)

theorem square_free_degree {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (w : V) {t : ℕ}
    (hf : (cycleGraph 4).Free F)
    (he : extremalNumber (Fintype.card V) (cycleGraph 4) ≤ F.edgeFinset.card + t) :
    (F.degree w)^3 ≤ 128*(2*(Fintype.card V-1)+F.degree w+2*t)^2 :=
  invert (by omega) (SquareNeighborhood.replacement F w hf he)

private theorem degree_loss {V : Type*} [Fintype V] [DecidableEq V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (sub : F ≤ G) (w : V) :
    G.degree w - F.degree w ≤ G.edgeFinset.card-F.edgeFinset.card := by
  classical
  let N := G.neighborFinset w \ F.neighborFinset w
  let E := G.edgeFinset \ F.edgeFinset
  let f (x : N) : E := ⟨s(w,x.1),by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp x.2
    exact mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp hx),
      fun h => hx' ((F.mem_neighborFinset _ _).mpr (F.mem_edgeFinset.mp h))⟩⟩
  have inj : Function.Injective f := by
    intro x y he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨_,e⟩ | ⟨e,e'⟩
    · exact Subtype.ext e
    · exact Subtype.ext (e'.trans e)
  have hn : F.neighborFinset w ⊆ G.neighborFinset w := by
    intro x hx
    exact (G.mem_neighborFinset _ _).mpr (sub ((F.mem_neighborFinset _ _).mp hx))
  have bound := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe,N,E,card_sdiff_of_subset hn,
    card_sdiff_of_subset (edgeFinset_subset_edgeFinset.mpr sub),card_neighborFinset_eq_degree] using bound

private theorem ec {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm

/-- Every vertex in any graph with edge excess and few squares has small degree.
Here C is the actual count of unlabelled four-cycles and t is the edge deficit. -/
theorem degree_stability {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) {t : ℕ}
    (he : extremalNumber (Fintype.card V) (cycleGraph 4) ≤ G.edgeFinset.card+t) :
    let C := G.copyCount (cycleGraph 4)
    (G.degree w-C)^3 ≤ 128*(3*(Fintype.card V-1)+2*(t+C))^2 := by
  classical
  let F := G.killCopies (cycleGraph 4)
  let C := G.copyCount (cycleGraph 4)
  have H : cycleGraph 4 ≠ ⊥ := fun h =>
    (show ¬(⊥ : SimpleGraph (Fin 4)).Adj 0 1 by decide) (h ▸ (by decide : (cycleGraph 4).Adj 0 1))
  have free : (cycleGraph 4).Free F := free_killCopies H
  have sub : F ≤ G := killCopies_le_left
  have m : G.edgeFinset.card ≤ F.edgeFinset.card+C := le_card_edgeFinset_killCopies_add_copyCount
  have deg := degree_loss F G sub w
  simp_rw [ec] at m deg he
  have ex : extremalNumber (Fintype.card V) (cycleGraph 4) ≤ F.edgeSet.ncard+(t+C) := by omega
  have deg' : G.degree w-C ≤ F.degree w := by omega
  have small := square_free_degree F w (t := t+C) free (by rw [ec]; exact ex)
  have dv := F.degree_lt_card_verts w
  calc
    _ ≤ (F.degree w)^3 := Nat.pow_le_pow_left deg' _
    _ ≤ _ := small
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end SquareDegree

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R3
open SimpleGraph Filter Finset

/-- For a nonedge with no common neighbor, find two edges between its disjoint
neighborhoods. Only the degree range allowed by neighborhood replacement remains. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
    (∀ x, (F.degree x)^3 ≤ 1152*(n-1)^2) →
    ∀ u v, u ≠ v → ¬ F.Adj u v → (∀ w, F.Adj u w → ¬ F.Adj v w) →
    ∃ a b c d, F.Adj u a ∧ F.Adj a b ∧ F.Adj b v ∧
      F.Adj u c ∧ F.Adj c d ∧ F.Adj d v ∧ (a,b) ≠ (c,d)

/-- For a wedge, only the pentagons needed after counting the triangles on
the two spokes remain. With a triangle on each spoke this inequality is automatic. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
    (∀ x, (F.degree x)^3 ≤ 1152*(n-1)^2) →
    ∀ u w v, u ≠ v → ¬ F.Adj u v → F.Adj u w → F.Adj v w →
    2 - (Fintype.card (F.commonNeighbors u w) + Fintype.card (F.commonNeighbors w v)) ≤
      (univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ w ∧ p.2 ≠ w ∧ F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card

/-- Decompose the three-edge paths across a wedge into the two triangles and
the genuine pentagons. Adjacent pairs in a square-free graph have at most
one common neighbor, so each spoke contributes either zero or one triangle. -/
theorem wedge_count {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {u v w : V} (hu : F.Adj u w) (hv : F.Adj v w) :
    (univ.filter fun p : V × V => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card =
    Fintype.card (F.commonNeighbors u w) + Fintype.card (F.commonNeighbors w v) +
    (univ.filter fun p : V × V => p.1 ≠ w ∧ p.2 ≠ w ∧ F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card := by
  classical
  let P := univ.filter fun p : V × V => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v
  let A := ({w} : Finset V) ×ˢ (F.neighborFinset w ∩ F.neighborFinset v)
  let B := (F.neighborFinset u ∩ F.neighborFinset w) ×ˢ ({w} : Finset V)
  let C := univ.filter fun p : V × V => p.1 ≠ w ∧ p.2 ≠ w ∧ F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v
  have eq : A ∪ B ∪ C = P := by
    ext ⟨x,y⟩
    by_cases ex : x=w <;> by_cases ey : y=w <;> simp [A,B,C,P,ex,ey,hu,hv,F.adj_comm]
    tauto
  have disAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ ha hb
    simp only [A,B,mem_product,mem_singleton,mem_inter,mem_neighborFinset] at ha hb
    exact hb.1.2.ne (ha.1.symm)
  have disC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hab hc
    have h := (mem_filter.mp hc).2
    rcases mem_union.mp hab with h' | h'
    · exact h.1 (mem_singleton.mp (mem_product.mp h').1)
    · exact h.2.1 (mem_singleton.mp (mem_product.mp h').2)
  have ae : A.card = Fintype.card (F.commonNeighbors w v) := by
    simpa [A] using SquareBoundary.codeg_eq F w v
  have be : B.card = Fintype.card (F.commonNeighbors u w) := by
    simpa [B] using SquareBoundary.codeg_eq F u w
  change P.card = _ + _ + C.card
  rw [← eq,card_union_of_disjoint disC,card_union_of_disjoint disAB,ae,be]
  omega

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R1.H1 := by
  intro h₁ h₂
  filter_upwards [h₁,h₂] with n first second
  intro F di hf he u v hne hn
  classical
  have he' : extremalNumber (Fintype.card (Fin n)) (cycleGraph 4) ≤ F.edgeFinset.card+0 := by
    rw [Fintype.card_fin,Nat.add_zero,← he,Set.ncard_eq_toFinset_card']; rfl
  have degrees (x : Fin n) : (F.degree x)^3 ≤ 1152*(n-1)^2 := by
    have h := SquareDegree.square_free_degree F x hf he'
    simp only [Fintype.card_fin,mul_zero,Nat.add_zero] at h
    have d := F.degree_lt_card_verts x
    rw [Fintype.card_fin] at d
    calc
      _ ≤ _ := h
      _ ≤ 128*(3*(n-1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  by_cases common : ∃ w, F.Adj u w ∧ F.Adj v w
  · obtain ⟨w,uw,vw⟩ := common
    have hp := second F hf he degrees u w v hne hn uw vw
    rw [wedge_count F uw vw]
    omega
  · obtain ⟨a,b,c,d,ua,ab,bv,uc,cd,dv,distinct⟩ :=
      first F hf he degrees u v hne hn (by simpa only [not_exists,not_and] using common)
    apply Finset.one_lt_card.mpr
    exact ⟨(a,b),by simp [ua,ab,bv],(c,d),by simp [uc,cd,dv],distinct⟩

end OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R3
