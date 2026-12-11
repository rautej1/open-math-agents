import OMAReductions.R_mo_153208_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6b63ff491391f5766003099561a83cfd7cee0c6/proofs/mo-153208.R1.H1.lean (via LTS Wiki)
-- The edge-count invariance theorem is due to @ppleskov (PR #20732).
open OMA.S_mo_153208 SimpleGraph

namespace MO153208

variable {n : ℕ}

lemma sub_le {G H : SimpleGraph (Fin n)} (h : Sub G H) : G.edgeSet.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨f, hf⟩ := h
  calc G.edgeSet.ncard = ((Sym2.map f) '' G.edgeSet).ncard :=
        (Set.ncard_image_of_injective _ (Sym2.map.injective hf)).symm
    _ ≤ H.edgeSet.ncard := Set.ncard_le_ncard f.image_edgeSet_subset (Set.toFinite _)

lemma sub_of_eq {G H : SimpleGraph (Fin n)} (h : Sub G H)
    (he : G.edgeSet.ncard = H.edgeSet.ncard) : Sub H G := by
  obtain ⟨f, hf⟩ := h
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  let g := (Equiv.ofBijective f hb).symm
  have hfg : ∀ x, f (g x) = x := fun x => (Equiv.ofBijective f hb).apply_symm_apply x
  have himg : (Sym2.map f) '' G.edgeSet = H.edgeSet :=
    Set.eq_of_subset_of_ncard_le f.image_edgeSet_subset
      (by rw [Set.ncard_image_of_injective _ (Sym2.map.injective hf)]; omega) (Set.toFinite _)
  refine ⟨⟨g, fun {u v} huv => ?_⟩, (Equiv.ofBijective f hb).symm.injective⟩
  have : s(u, v) ∈ (Sym2.map f) '' G.edgeSet := by rw [himg]; exact huv
  obtain ⟨e, he, hfe⟩ := this
  induction e using Sym2.ind with
  | h a b =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at hfe
    have ga : ∀ x, g (f x) = x := fun x => (Equiv.ofBijective f hb).symm_apply_apply x
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, ga, ga]; exact he
    · rw [← h1, ← h2, ga, ga]; exact he.symm

/-- Strict `Sub`-steps raise the edge count. -/
lemma lt_of_strict {G H : SimpleGraph (Fin n)} (h : Sub G H) (hn : ¬ Sub H G) :
    G.edgeSet.ncard < H.edgeSet.ncard :=
  lt_of_le_of_ne (sub_le h) fun he => hn (sub_of_eq h he)

lemma sub_of_le {G H : SimpleGraph (Fin n)} (h : G ≤ H) : Sub G H :=
  ⟨⟨id, fun huv => h huv⟩, Function.injective_id⟩

end MO153208

open MO153208 in
theorem graphRankInvariant : ∀ n : ℕ, ∀ φ : SimpleGraph (Fin n) → SimpleGraph (Fin n),
    (∀ G H : SimpleGraph (Fin n), Sub G H ↔ Sub (φ G) (φ H)) →
    ∀ G, (φ G).edgeSet.ncard = G.edgeSet.ncard := by
  intro n φ hφ
  classical
  -- lower bound by induction on the number of edges
  have lower : ∀ m, ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
      m ≤ (φ G).edgeSet.ncard := by
    intro m
    induction m with
    | zero => intros; exact Nat.zero_le _
    | succ m ih =>
      intro G hG
      obtain ⟨e, he⟩ : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      let G' := G.deleteEdges {e}
      have hG' : G'.edgeSet.ncard = m := by
        rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he]; omega
      have hle : G' ≤ G := deleteEdges_le _
      have hstrict : ¬ Sub G G' := fun h => by have := sub_le h; omega
      have := lt_of_strict ((hφ _ _).mp (sub_of_le hle)) (fun h => hstrict ((hφ _ _).mpr h))
      have := ih G' hG'
      omega
  -- upper bound by induction on the number of missing edges
  have upper : ∀ m, ∀ G : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin n)).edgeSet.ncard -
      G.edgeSet.ncard = m → (φ G).edgeSet.ncard ≤ G.edgeSet.ncard := by
    intro m
    induction m with
    | zero =>
      intro G hG
      have h1 : (φ G).edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)
      have h2 : G.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)
      omega
    | succ m ih =>
      intro G hG
      have hlt : G.edgeSet.ncard < (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by omega
      obtain ⟨e, heT, heG⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
      induction e using Sym2.ind with
      | h u v =>
        have huv : u ≠ v := by simpa using heT
        let G' := G ⊔ SimpleGraph.edge u v
        have hG'e : G'.edgeSet = insert s(u, v) G.edgeSet := by
          simp [G', edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_comm]
        have hG' : G'.edgeSet.ncard = G.edgeSet.ncard + 1 := by
          rw [hG'e, Set.ncard_insert_of_notMem heG]
        have hle : G ≤ G' := le_sup_left
        have hstrict : ¬ Sub G' G := fun h => by have := sub_le h; omega
        have := lt_of_strict ((hφ _ _).mp (sub_of_le hle)) (fun h => hstrict ((hφ _ _).mpr h))
        have := ih G' (by omega)
        omega
  intro G
  exact le_antisymm (upper _ G rfl) (lower _ G rfl)

namespace GraphShapes
open OMA.S_mo_153208 SimpleGraph
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6b63ff491391f5766003099561a83cfd7cee0c6/proofs/mo-153208.R1.H2.R2.H1.lean#L8-L32 (via LTS Wiki)
private lemma iso_of_sub_eq_ncard {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hsub : Sub G H) (hcard : G.edgeSet.ncard = H.edgeSet.ncard) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨f, hf⟩ := hsub
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hf.bijective_of_finite
  have hmap_sub : G.edgeSet.image (Sym2.map e) ⊆ H.edgeSet := by
    rintro _ ⟨x, hx, rfl⟩
    induction x using Sym2.ind with
    | _ u v => exact f.map_rel' hx
  have hinj_map : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  have hncard_eq : (G.edgeSet.image (Sym2.map e)).ncard = H.edgeSet.ncard := by
    rw [Set.ncard_image_of_injective _ hinj_map, hcard]
  have heq_set : G.edgeSet.image (Sym2.map e) = H.edgeSet :=
    Set.eq_of_subset_of_ncard_le hmap_sub hncard_eq.ge (Set.toFinite _)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  constructor
  · intro huv
    have hmem : s(e u, e v) ∈ G.edgeSet.image (Sym2.map e) := heq_set.symm ▸ huv
    rcases hmem with ⟨x, hx, hx_eq⟩
    have hx_uv : x = s(u, v) := hinj_map hx_eq
    have hmemG : s(u, v) ∈ G.edgeSet := hx_uv ▸ hx
    exact hmemG
  · intro huv
    exact f.map_rel' huv

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
abbrev Matching (G : SimpleGraph (Fin n)) := ∀ v u w, G.Adj v u → G.Adj v w → u = w
abbrev StarAt (G : SimpleGraph (Fin n)) (c : Fin n) := ∀ u v, G.Adj u v → u = c ∨ v = c
abbrev Star (G : SimpleGraph (Fin n)) := ∃ c, StarAt G c

theorem match_of_sub (sub : Sub G H) (h : Matching H) : Matching G := by
  obtain ⟨f,inj⟩ := sub
  exact fun v u w a b ↦ inj (h (f v) (f u) (f w) (f.map_adj a) (f.map_adj b))

theorem star_of_sub (sub : Sub G H) (h : Star H) : Star G := by
  obtain ⟨f,inj⟩ := sub
  obtain ⟨d,hd⟩ := h
  obtain ⟨c,hc⟩ := inj.bijective_of_finite.surjective d
  exact ⟨c,fun a b hab ↦ (hd _ _ (f.map_adj hab)).imp
    (fun e ↦ inj (e.trans hc.symm)) (fun e ↦ inj (e.trans hc.symm))⟩

theorem extend_two {A V : Type*} [Finite V] (f g : A → V)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm V, ∀ a, π (f a) = g a := by
  classical
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun a ↦ ?_⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨a,rfl⟩]
  change ((Equiv.ofInjective g hg) ((Equiv.ofInjective f hf).symm ((Equiv.ofInjective f hf) a))).val = _
  simp

theorem edge_out (e : G.edgeSet) : s(e.1.out.1,e.1.out.2) = e.1 := e.1.out_eq

theorem out_adj (e : G.edgeSet) : G.Adj e.1.out.1 e.1.out.2 := by
  change s(e.1.out.1,e.1.out.2) ∈ G.edgeSet
  rw [edge_out]; exact e.property

noncomputable def endpoint (G : SimpleGraph (Fin n)) (i : G.edgeSet × Bool) : Fin n :=
  if i.2 then i.1.1.out.1 else i.1.1.out.2

theorem edge_end (e : G.edgeSet) (b : Bool) :
    s(endpoint G (e,b),endpoint G (e,!b)) = e.1 := by
  cases b <;> simp only [endpoint,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    if_false,if_true]
  · rw [Sym2.eq_swap]; exact edge_out e
  · exact edge_out e

theorem end_adj (e : G.edgeSet) (b : Bool) : G.Adj (endpoint G (e,b)) (endpoint G (e,!b)) := by
  have h : s(endpoint G (e,b),endpoint G (e,!b)) ∈ G.edgeSet := by
    rw [edge_end e b]; exact e.property
  exact h

theorem end_inj (h : Matching G) : Function.Injective (endpoint G) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ he
  have ho : endpoint G (e,!b) = endpoint G (f,!c) :=
    h _ _ _ (end_adj e b) (he ▸ end_adj f c)
  have ef : e = f := Subtype.ext (by rw [←edge_end e b,←edge_end f c,he,ho])
  subst f
  congr 1
  cases b <;> cases c <;> simp_all [endpoint, (out_adj e).ne,(out_adj e).ne.symm]

theorem match_bound (h : Matching G) : 2*G.edgeSet.ncard ≤ n := by
  classical
  have e := Fintype.card_le_of_injective _ (end_inj h)
  simpa [Fintype.card_prod,Set.ncard_eq_toFinset_card',mul_comm,Set.toFinset_card] using e

theorem matching_sub_of_rank (hG : Matching G) (hH : Matching H)
    (rank : G.edgeSet.ncard ≤ H.edgeSet.ncard) : Sub G H := by
  classical
  have hc : Nonempty (G.edgeSet ↪ H.edgeSet) := by
    apply Function.Embedding.nonempty_of_card_le
    rwa [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]
  let j := hc.some
  let g (x : G.edgeSet × Bool) := endpoint H (j x.1,x.2)
  have gi : Function.Injective g := fun x y h ↦
    let eq := end_inj hH h
    Prod.ext (j.injective (congrArg Prod.fst eq)) (congrArg (fun z : H.edgeSet × Bool ↦ z.2) eq)
  obtain ⟨π,hπ⟩ := extend_two (endpoint G) g (end_inj hG) gi
  refine ⟨{ toFun := π, map_rel' := ?_ },π.injective⟩
  intro u v huv
  let e : G.edgeSet := ⟨s(u,v),huv⟩
  have x : s(endpoint G (e,true),endpoint G (e,false)) = s(u,v) := edge_end e true
  have ha := end_adj (j e) true
  change H.Adj (g (e,true)) (g (e,false)) at ha
  rw [←hπ,←hπ] at ha
  rcases Sym2.eq_iff.mp x with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · simpa only [h₁,h₂] using ha
  · simpa only [h₁,h₂] using ha.symm

open scoped Classical in
theorem leaf_count {c : Fin n} (s : StarAt G c) :
    Fintype.card (G.neighborSet c) = G.edgeSet.ncard := by
  classical
  let f (x : G.neighborSet c) : G.edgeSet := ⟨s(c,x.1), x.2⟩
  have inj : Function.Injective f := by
    intro x y he
    have h : s(c,x.val) = s(c,y.val) := congrArg Subtype.val he
    apply Subtype.ext
    rcases Sym2.eq_iff.mp h with ⟨_,e⟩|⟨e₁,e₂⟩
    · exact e
    · exact e₂.trans e₁
  have sur : Function.Surjective f := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h a b =>
      have adj : G.Adj a b := he
      rcases s a b adj with rfl|rfl
      · exact ⟨⟨b,adj⟩,rfl⟩
      · exact ⟨⟨a,adj.symm⟩,Subtype.ext (Sym2.eq_swap ..)⟩
  rw [←Set.fintypeCard_eq_ncard]
  exact Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)

theorem opt_inj {A V : Type*} (d : V) (f : A → V) (hf : Function.Injective f)
    (hd : ∀ a, d ≠ f a) : Function.Injective (fun x : Option A ↦ x.elim d f) := by
  intro a b
  cases a <;> cases b <;> simp [hf.eq_iff, hd, fun x ↦ (hd x).symm]

theorem star_sub_of_rank (hG : Star G) (hH : Star H)
    (rank : G.edgeSet.ncard ≤ H.edgeSet.ncard) : Sub G H := by
  classical
  obtain ⟨c,hc⟩ := hG
  obtain ⟨d,hd⟩ := hH
  let j : G.neighborSet c ↪ H.neighborSet d := (Function.Embedding.nonempty_of_card_le
    (by simpa only [leaf_count hc,leaf_count hd] using rank : Fintype.card (G.neighborSet c) ≤ _)).some
  let f (x : Option (G.neighborSet c)) : Fin n := x.elim c Subtype.val
  let g (x : Option (G.neighborSet c)) : Fin n := x.elim d (fun v ↦ (j v).1)
  have fi : Function.Injective f := opt_inj c _ Subtype.val_injective fun x ↦
    (show G.Adj c x.val from x.property).ne
  have gi : Function.Injective g := opt_inj d _ (Subtype.val_injective.comp j.injective)
    fun x ↦ (show H.Adj d (j x).val from (j x).property).ne
  obtain ⟨π,hπ⟩ := extend_two f g fi gi
  have center : π c = d := hπ none
  have edge {v : Fin n} (hv : G.Adj c v) : H.Adj (π c) (π v) := by
    have leaf : π v = (j ⟨v,hv⟩).val := hπ (some ⟨v,hv⟩)
    rw [center,leaf]; exact (j ⟨v,hv⟩).property
  exact ⟨⟨π,fun {a b} ab ↦ by
    rcases hc a b ab with rfl|rfl
    · exact edge ab
    · exact (edge ab.symm).symm⟩,π.injective⟩

abbrev Chain (G : SimpleGraph (Fin n)) := ∀ A B, Sub A G → Sub B G → Sub A B ∨ Sub B A

theorem star_chain (star : Star G) : Chain G := by
  intro A B ha hb
  rcases le_total A.edgeSet.ncard B.edgeSet.ncard with h|h
  · exact Or.inl (star_sub_of_rank (star_of_sub ha star) (star_of_sub hb star) h)
  · exact Or.inr (star_sub_of_rank (star_of_sub hb star) (star_of_sub ha star) h)

theorem le_three_of_intersect {v a b : Fin n} (va : G.Adj v a) (vb : G.Adj v b)
    (ab : a ≠ b) (no : ¬ StarAt G v)
    (inter : ∀ x y z w, G.Adj x y → G.Adj z w → x=z ∨ x=w ∨ y=z ∨ y=w) :
    G.edgeSet.ncard ≤ 3 := by
  classical
  obtain ⟨x,y,hxy,hx,hy⟩ : ∃ x y, G.Adj x y ∧ x ≠ v ∧ y ≠ v := by
    by_contra! h
    exact no (fun x y xy ↦ by have hh := h x y xy; tauto)
  have abE : G.Adj a b := by
    have h₁ := inter x y v a hxy va
    have h₂ := inter x y v b hxy vb
    rcases h₁ with e|e|e|e <;> rcases h₂ with f|f|f|f <;> grind [SimpleGraph.adj_comm]
  have sub : G.edgeSet ⊆ ({s(v,a),s(v,b),s(a,b)} : Set (Sym2 (Fin n))) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have ex : G.Adj x y := he
      have h₁ := inter x y v a ex va
      have h₂ := inter x y v b ex vb
      have h₃ := inter x y a b ex abE
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Sym2.eq_iff]
      grind [ne_of_adj]
  have h₁ := Set.ncard_insert_le s(v,a) ({s(v,b), s(a,b)} : Set (Sym2 (Fin n)))
  have h₂ := Set.ncard_insert_le s(v,b) ({s(a,b)} : Set (Sym2 (Fin n)))
  have h₃ := Set.ncard_le_ncard sub
  simp only [Set.ncard_singleton] at h₂
  omega

theorem disjoint_pair {v a b : Fin n} (va : G.Adj v a) (vb : G.Adj v b)
    (ab : a ≠ b) (no : ¬ Star G) (large : 3 < G.edgeSet.ncard) :
    ∃ x y z w, G.Adj x y ∧ G.Adj z w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w := by
  by_contra! h
  apply large.not_ge
  apply le_three_of_intersect va vb ab (fun hs ↦ no ⟨v,hs⟩)
  intro x y z w hxy hzw
  specialize h x y z w hxy hzw
  tauto

def pairGraph (a b c d : Fin n) : SimpleGraph (Fin n) := edge a b ⊔ edge c d

theorem pair_sub {a b c d : Fin n} (hab : G.Adj a b) (hcd : G.Adj c d) :
    Sub (pairGraph a b c d) G :=
  MO153208.sub_of_le (sup_le ((edge_le_iff G).mpr (Or.inr hab)) ((edge_le_iff G).mpr (Or.inr hcd)))

theorem pair_first {a b c d : Fin n} (h : a ≠ b) : (pairGraph a b c d).Adj a b := by
  simp [pairGraph,edge_adj,h]

theorem pair_last {a b c d : Fin n} (h : c ≠ d) : (pairGraph a b c d).Adj c d := by
  simp [pairGraph,edge_adj,h]

theorem fork_star (v a b : Fin n) : Star (pairGraph v a v b) := by
  refine ⟨v,fun x y h ↦ ?_⟩
  simp only [pairGraph,sup_adj,edge_adj] at h
  tauto

theorem fork_not_match {v a b : Fin n} (va : G.Adj v a) (vb : G.Adj v b) (ab : a ≠ b) :
    ¬ Matching (pairGraph v a v b) :=
  fun h ↦ ab (h v a b (pair_first va.ne) (pair_last vb.ne))

theorem independent_pair {x y z w : Fin n} (xy : x ≠ y) (zw : z ≠ w)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) :
    Matching (pairGraph x y z w) ∧ ¬ Star (pairGraph x y z w) := by
  constructor
  · intro a b c h₁ h₂
    simp only [pairGraph,sup_adj,edge_adj] at h₁ h₂
    grind
  · rintro ⟨k,hk⟩
    have a := hk x y (pair_first xy)
    have b := hk z w (pair_last zw)
    grind

theorem chain_big (chain : Chain G) (large : 3 < G.edgeSet.ncard) : Matching G ∨ Star G := by
  classical
  by_contra! h
  obtain ⟨v,a,b,hva,hvb,hab⟩ : ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b := by
    by_contra! hh
    exact h.1 hh
  obtain ⟨x,y,z,w,xy,zw,xz,xw,yz,yw⟩ :=
    disjoint_pair hva hvb hab (fun ⟨c,hc⟩ ↦ h.2 c hc) large
  obtain ⟨ind,ns⟩ := independent_pair xy.ne zw.ne xz xw yz yw
  rcases chain _ _ (pair_sub hva hvb) (pair_sub xy zw) with sub|sub
  · exact fork_not_match hva hvb hab (match_of_sub sub ind)
  · exact ns (star_of_sub sub (fork_star v a b))

theorem trans_sub {A B C : SimpleGraph (Fin n)} (s : Sub A B) (t : Sub B C) : Sub A C := by
  obtain ⟨a,ha⟩ := s
  obtain ⟨b,hb⟩ := t
  exact ⟨b.comp a,hb.comp ha⟩

theorem iso_sub {A B : SimpleGraph (Fin n)} (e : A ≃g B) : Sub A B :=
  ⟨e.toHom,e.injective⟩

theorem image_chain (φ : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (rel : ∀ A B, Sub A B ↔ Sub (φ A) (φ B))
    (onto : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H)) {G} (chain : Chain G) : Chain (φ G) := by
  intro A B ha hb
  obtain ⟨X,⟨i⟩⟩ := onto A
  obtain ⟨Y,⟨j⟩⟩ := onto B
  rcases chain X Y ((rel _ _).mpr (trans_sub (iso_sub i) ha))
      ((rel _ _).mpr (trans_sub (iso_sub j) hb)) with h|h
  · exact Or.inl (trans_sub (iso_sub i.symm) (trans_sub ((rel _ _).mp h) (iso_sub j)))
  · exact Or.inr (trans_sub (iso_sub j.symm) (trans_sub ((rel _ _).mp h) (iso_sub i)))

theorem full_rank (c : Fin n) : (starGraph c).edgeSet.ncard + 1 = n := by
  classical
  have hs : StarAt (starGraph c) c := fun _ _ h ↦ (starGraph_adj.mp h).2
  rw [←leaf_count hs]
  have he : (starGraph c).neighborSet c = {c}ᶜ := by
    ext v; simp [mem_neighborSet, ne_comm]
  rw [Set.fintypeCard_eq_ncard,he]
  have h := Set.ncard_add_ncard_compl ({c} : Set (Fin n))
  simpa [add_comm] using h

theorem fix_shapes (hn : 5 ≤ n) (φ : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (rel : ∀ A B, Sub A B ↔ Sub (φ A) (φ B))
    (onto : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H)) (G) (shape : Matching G ∨ Star G) :
    Nonempty (φ G ≃g G) := by
  classical
  have rank := graphRankInvariant n φ rel
  have stars (S : SimpleGraph (Fin n)) (hs : Star S) : Star (φ S) := by
    obtain ⟨c,hc⟩ := hs
    have le : S ≤ starGraph c := fun _ _ adj ↦ starGraph_adj.mpr ⟨adj.ne,hc _ _ adj⟩
    have sf : Star (starGraph c) := ⟨c,fun _ _ h ↦ (starGraph_adj.mp h).2⟩
    have ct := image_chain φ rel onto (star_chain sf)
    have len := full_rank c
    have sz := rank (starGraph c)
    have big : 3 < (φ (starGraph c)).edgeSet.ncard := by omega
    rcases chain_big ct big with hm|hs
    · have low := match_bound hm
      omega
    · exact star_of_sub ((rel _ _).mp (MO153208.sub_of_le le)) hs
  have fixStar {S} (hs : Star S) : Nonempty (φ S ≃g S) :=
    iso_of_sub_eq_ncard (star_sub_of_rank (stars _ hs) hs (rank S).le) (rank S)
  rcases shape with hm|hs
  · have m : Matching (φ G) := by
      intro v a b hva hvb
      by_contra ab
      let P := pairGraph v a v b
      obtain ⟨e⟩ := fixStar (fork_star v a b)
      have sub : Sub P G := (rel _ _).mpr (trans_sub (iso_sub e) (pair_sub hva hvb))
      exact fork_not_match hva hvb ab (match_of_sub sub hm)
    exact iso_of_sub_eq_ncard (matching_sub_of_rank m hm (rank G).le) (rank G)
  · exact fixStar hs

/-- Every fixed shape tests subgraph containment in a graph and its image in exactly the same way. -/
theorem shape_test (hn : 5 ≤ n) (φ : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (rel : ∀ A B, Sub A B ↔ Sub (φ A) (φ B))
    (onto : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H))
    {S} (shape : Matching S ∨ Star S) (G) : Sub S G ↔ Sub S (φ G) := by
  obtain ⟨e⟩ := fix_shapes hn φ rel onto S shape
  exact ⟨fun h ↦ trans_sub (iso_sub e.symm) ((rel _ _).mp h),
    fun h ↦ (rel _ _).mpr (trans_sub (iso_sub e) h)⟩

open scoped Classical in
theorem degree_bound_of_star_tests {A B : SimpleGraph (Fin n)}
    (h : ∀ S : SimpleGraph (Fin n), Star S → Sub S A → Sub S B) :
    A.maxDegree ≤ B.maxDegree := by
  classical
  apply A.maxDegree_le_of_forall_degree_le
  intro v
  let S := A ⊓ starGraph v
  have hs : Star S := ⟨v,fun _ _ h ↦ (starGraph_adj.mp h.2).2⟩
  obtain ⟨f,inj⟩ := h S hs (MO153208.sub_of_le inf_le_left)
  let embed (u : A.neighborSet v) : B.neighborSet (f v) :=
    ⟨f u.val, f.map_adj (show S.Adj v u.val from
      ⟨u.property,starGraph_center_adj (show A.Adj v u.val from u.property).ne⟩)⟩
  have ei : Function.Injective embed := fun a b eq ↦ Subtype.ext (inj (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective embed ei
  have at_v : A.degree v ≤ B.degree (f v) := by simpa only [card_neighborSet_eq_degree] using bound
  exact at_v.trans (B.degree_le_maxDegree _)

/- In particular, maximum degree is an invariant for every graph in the poset. -/
open scoped Classical in
theorem max_degree_invariant (hn : 5 ≤ n) (φ : SimpleGraph (Fin n) → SimpleGraph (Fin n))
    (rel : ∀ A B, Sub A B ↔ Sub (φ A) (φ B))
    (onto : ∀ H : SimpleGraph (Fin n), ∃ G, Nonempty (φ G ≃g H)) (G) :
    (φ G).maxDegree = G.maxDegree := by
  apply le_antisymm
  · exact degree_bound_of_star_tests fun S hs ↦ (shape_test hn φ rel onto (S:=S) (.inr hs) G).mpr
  · exact degree_bound_of_star_tests fun S hs ↦ (shape_test hn φ rel onto (S:=S) (.inr hs) G).mp

end GraphShapes

theorem OMA.solution : OMA.R_mo_153208_R2.H1 := by
  intro n hn φ rel onto G shape
  exact GraphShapes.fix_shapes hn φ rel onto G shape
