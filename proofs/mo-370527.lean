import OMAStatements.S_mo_370527

/-! A connected dominating set with many spare vertices gives a large
external boundary even when the boundary is taken in a smaller graph. -/
namespace OMA.LargeBoundary
open SimpleGraph Finset
variable {V : Type} [Fintype V]

noncomputable def closedNb (H : SimpleGraph V) (A : Finset V) : Finset V :=
  @Finset.filter V (fun v => v ∈ A ∨ ∃ u ∈ A, H.Adj u v) (Classical.decPred _) univ

private lemma mem_nb {H : SimpleGraph V} {A : Finset V} {v : V} :
    v ∈ closedNb H A ↔ v ∈ A ∨ ∃ u ∈ A, H.Adj u v := by
  classical
  simp [closedNb]

private lemma in_nb (H : SimpleGraph V) (A : Finset V) : A ⊆ closedNb H A :=
  fun _ hv => mem_nb.mpr (.inl hv)

private lemma nb_mono (H : SimpleGraph V) {A B : Finset V} (hab : A ⊆ B) :
    closedNb H A ⊆ closedNb H B := by
  intro v hv
  apply mem_nb.mpr
  rcases mem_nb.mp hv with h | ⟨u,hu,ha⟩
  · exact .inl (hab h)
  · exact .inr ⟨u, hab hu, ha⟩

private lemma nb_single (H : SimpleGraph V) (v : V) :
    (closedNb H {v}).card = (H.neighborSet v).ncard + 1 := by
  classical
  have eq : closedNb H {v} = insert v (H.neighborSet v).toFinset := by
    ext u
    simp [mem_nb]
  have hv : v ∉ (H.neighborSet v).toFinset := by simp
  rw [eq, card_insert_of_notMem hv, Set.ncard_eq_toFinset_card']

omit [Fintype V] in
private lemma connected_single (H : SimpleGraph V) (v : V) :
    (H.induce (({v} : Finset V) : Set V)).Connected := by
  classical
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨v, by simp⟩, ?_⟩
  rintro ⟨w, hw⟩
  obtain rfl : w = v := Finset.mem_singleton.mp hw
  exact .refl _

private lemma connected_grow {H : SimpleGraph V} {A B : Finset V}
    (hA : (H.induce (A : Set V)).Connected) (ab : A ⊆ B) (bn : B ⊆ closedNb H A) :
    (H.induce (B : Set V)).Connected := by
  classical
  obtain ⟨⟨r, hr⟩, hreach⟩ := (SimpleGraph.connected_iff_exists_forall_reachable _).mp hA
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨r, ab hr⟩, ?_⟩
  rintro ⟨v,hv⟩
  have lift (x : V) (hx : x ∈ A) :
      (H.induce (B : Set V)).Reachable ⟨r, ab hr⟩ ⟨x, ab hx⟩ :=
    (hreach ⟨x,hx⟩).map (SimpleGraph.induceHomOfLE H (show (A : Set V) ⊆ (B : Set V) from ab)).toHom
  rcases mem_nb.mp (bn hv) with h | ⟨u,hu,ha⟩
  · exact lift _ h
  · exact (lift _ hu).trans (show (H.induce (B : Set V)).Adj ⟨u,ab hu⟩ ⟨v,hv⟩ from ha).reachable

private lemma cut {H : SimpleGraph V} (hH : H.Connected) {B : Finset V} {r z : V}
    (hr : r ∈ B) (hz : z ∉ B) : ∃ u ∈ B, ∃ v ∉ B, H.Adj u v := by
  classical
  by_contra! h
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hH.preconnected r z)
  apply hz
  clear hz
  induction path with
  | refl => exact hr
  | tail _ adj ih => by_contra hn; exact h _ ih _ hn adj

private lemma connected_insert {H : SimpleGraph V} {A : Finset V} {v : V}
    [DecidableEq V] (hA : (H.induce (A : Set V)).Connected) (hv : v ∈ closedNb H A) :
    (H.induce (insert v A : Finset V)).Connected := by
  apply connected_grow hA (subset_insert _ _)
  exact insert_subset hv (in_nb H A)

/- Choose a connected A with five times its size bounded by three times
the size of its closed neighbourhood. Maximality gives two-step domination. -/
private lemma two_step {H : SimpleGraph V} (hH : H.Connected)
    (deg : ∀ v, 4 ≤ (H.neighborSet v).ncard) :
    ∃ A : Finset V, (H.induce (A : Set V)).Connected ∧
      5*A.card ≤ 3*(closedNb H A).card ∧ closedNb H (closedNb H A) = univ := by
  classical
  let good (A : Finset V) := (H.induce (A : Set V)).Connected ∧
    5*A.card ≤ 3*(closedNb H A).card
  let family := univ.filter good
  have iffmem (A : Finset V) : A ∈ family ↔ good A := by simp [family]
  obtain ⟨r⟩ := hH.nonempty
  have hsingle : good {r} := by
    refine ⟨connected_single H r, ?_⟩
    rw [nb_single, card_singleton]
    have := deg r
    omega
  obtain ⟨A, hAf, maximal⟩ := family.exists_max_image Finset.card ⟨{r}, (iffmem _).mpr hsingle⟩
  obtain ⟨ha, heff⟩ := (iffmem A).mp hAf
  refine ⟨A, ha, heff, ?_⟩
  apply eq_univ_of_forall
  intro w
  by_contra hw
  obtain ⟨⟨a, hA⟩⟩ := ha.nonempty
  obtain ⟨u,hu,z,hz,huz⟩ := cut hH (in_nb H _ (in_nb H A hA)) hw
  have hun : u ∉ closedNb H A := fun h => hz (mem_nb.mpr (.inr ⟨u, h, huz⟩))
  obtain ⟨y,hy,hyu⟩ := (mem_nb.mp hu).resolve_left hun
  let C := insert z (insert u (insert y A))
  have hA1 : A ⊆ insert y A := subset_insert _ _
  have hA2 : insert y A ⊆ insert u (insert y A) := subset_insert _ _
  have hA3 : insert u (insert y A) ⊆ C := subset_insert _ _
  have hAC := (hA1.trans hA2).trans hA3
  have conn1 := connected_insert ha hy
  have conn2 := connected_insert conn1 (v := u) (mem_nb.mpr (.inr ⟨y, mem_insert_self .., hyu⟩))
  have conn3 := connected_insert conn2 (v := z) (mem_nb.mpr (.inr ⟨u, mem_insert_self .., huz⟩))
  have znew : z ∉ A := fun h => hz (in_nb H _ (in_nb H _ h))
  have larger : A.card < C.card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hAC, fun eq => znew (eq ▸ (mem_insert_self .. : z ∈ C))⟩
  have upper : C.card ≤ A.card + 3 := by
    have p := card_insert_le y A
    have q := card_insert_le u (insert y A)
    have s := card_insert_le z (insert u (insert y A))
    dsimp [C]
    omega
  have dis : Disjoint (closedNb H A) (closedNb H {z}) := by
    apply Finset.disjoint_left.mpr
    intro x hx hzx
    rcases mem_nb.mp hzx with he | ⟨v,hv,hadj⟩
    · obtain rfl : x = z := mem_singleton.mp he
      exact hz (in_nb H _ hx)
    · obtain rfl : v = z := mem_singleton.mp hv
      exact hz (mem_nb.mpr (.inr ⟨x,hx,hadj.symm⟩))
  have cover : closedNb H A ∪ closedNb H {z} ⊆ closedNb H C :=
    union_subset (nb_mono H hAC) (nb_mono H (singleton_subset_iff.mpr (mem_insert_self ..)))
  have growth := card_le_card cover
  rw [card_union_of_disjoint dis, nb_single] at growth
  have dz := deg z
  have cg : good C := ⟨conn3, by omega⟩
  exact (not_lt_of_ge (maximal C ((iffmem _).mpr cg))) larger

theorem small_connected_dominating {H : SimpleGraph V} (hH : H.Connected)
    (deg : ∀ v, 4 ≤ (H.neighborSet v).ncard) :
    ∃ D : Finset V, (H.induce (D : Set V)).Connected ∧ closedNb H D = univ ∧
      7*D.card ≤ 5*Fintype.card V := by
  classical
  obtain ⟨A, ha, eff, two⟩ := two_step hH deg
  let N := closedNb H A
  change 5*A.card ≤ 3*N.card at eff
  change closedNb H N = univ at two
  have an : A ⊆ N := in_nb H A
  by_cases small : 7*N.card ≤ 5*Fintype.card V
  · exact ⟨N, connected_grow ha an (fun _ hx => hx), two, small⟩
  obtain ⟨⟨a, hA⟩⟩ := ha.nonempty
  have mid (v : V) : ∃ y ∈ N, v ∈ N ∨ H.Adj y v := by
    by_cases h : v ∈ N
    · exact ⟨a, an hA, .inl h⟩
    have hv : v ∈ closedNb H N := two ▸ mem_univ _
    obtain ⟨y,hy,hyv⟩ := (mem_nb.mp hv).resolve_left h
    exact ⟨y,hy,.inr hyv⟩
  choose f hf hedge using mid
  let D := A ∪ Nᶜ.image f
  have ad : A ⊆ D := subset_union_left
  have dn : D ⊆ N := by
    apply union_subset an
    rintro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact hf v
  refine ⟨D, connected_grow ha ad dn, eq_univ_of_forall (fun v => ?_), ?_⟩
  · by_cases hv : v ∈ N
    · exact nb_mono H ad hv
    · have hfd : f v ∈ D := mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr hv))
      exact mem_nb.mpr (.inr ⟨_,hfd,(hedge v).resolve_left hv⟩)
  · have domCard : D.card ≤ A.card + Nᶜ.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    rw [card_compl] at domCard
    have hn := card_le_univ N
    omega

/- The two color classes of a spanning tree give two ways to keep D
connected; every omitted vertex then has a neighbour in the smaller graph. -/
omit [Fintype V] in
private lemma spare {G : SimpleGraph V} [Nontrivial V] (hG : G.Connected) (L : Finset V) :
    ∃ E : Finset V, E ⊆ L ∧ L.card ≤ 2*E.card ∧ ∀ v ∈ E, ∃ u ∉ E, G.Adj u v := by
  classical
  obtain ⟨T, tG, ht⟩ := hG.exists_isTree_le
  obtain ⟨c⟩ := ht.isAcyclic.colorable_two
  let Z := L.filter (fun v => c v = 0)
  let O := L.filter (fun v => c v ≠ 0)
  have counts : Z.card + O.card = L.card := card_filter_add_card_filter_not ..
  by_cases large : L.card ≤ 2*Z.card
  · refine ⟨Z, filter_subset .., large, ?_⟩
    intro v hv
    obtain ⟨u, adj⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
    refine ⟨u, ?_, tG adj.symm⟩
    intro hu
    exact c.valid adj ((mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm)
  · refine ⟨O, filter_subset .., by omega, ?_⟩
    intro v hv
    obtain ⟨u, adj⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
    refine ⟨u, ?_, tG adj.symm⟩
    intro hu
    have hv' : c v ≠ 0 := (mem_filter.mp hv).2
    have hu' : c u ≠ 0 := (mem_filter.mp hu).2
    exact c.valid adj (by omega)

theorem boundary_seventh : ∃ ε : ℝ, 0 < ε ∧ ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
    G ≤ H → G.Connected → (∀ v, 2 ≤ (G.neighborSet v).ncard) →
    (∀ v, 4 ≤ (H.neighborSet v).ncard) →
    ∃ W : Set V, (H.induce W).Connected ∧
      ε * (Fintype.card V : ℝ) ≤ ({v | v ∉ W ∧ ∃ u ∈ W, G.Adj u v} : Set V).ncard := by
  classical
  refine ⟨1/7, by norm_num, ?_⟩
  intro V _ G H leGH connG _ degH
  obtain ⟨r⟩ := connG.nonempty
  have lower := degH r
  have upper := card_le_univ (closedNb H {r})
  rw [nb_single] at upper
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D, connD, dom, boundD⟩ := small_connected_dominating (connG.mono leGH) degH
  obtain ⟨E, ed, boundE, edge⟩ := spare connG Dᶜ
  have de : D ⊆ Eᶜ := by
    intro x hx
    exact mem_compl.mpr (fun he => mem_compl.mp (ed he) hx)
  refine ⟨(Eᶜ : Finset V), connected_grow connD de (dom ▸ subset_univ _), ?_⟩
  let boundary : Set V := {v | v ∉ (Eᶜ : Finset V) ∧ ∃ u ∈ (Eᶜ : Finset V), G.Adj u v}
  have inside : (E : Set V) ⊆ boundary := by
    intro v hv
    obtain ⟨u, hu, ha⟩ := edge v hv
    exact ⟨fun h => mem_compl.mp h hv, u, mem_compl.mpr hu, ha⟩
  have bc := Set.ncard_le_ncard inside
  rw [Set.ncard_coe_finset] at bc
  rw [card_compl] at boundE
  have hd := card_le_univ D
  have finalBound : Fintype.card V ≤ 7 * boundary.ncard := by omega
  change (1/7 : ℝ) * (Fintype.card V : ℝ) ≤ (boundary.ncard : ℝ)
  have realBound : (Fintype.card V : ℝ) ≤ 7 * (boundary.ncard : ℝ) := by exact_mod_cast finalBound
  linarith

end OMA.LargeBoundary

theorem OMA.solution : type_of% @OMA.S_mo_370527.main := OMA.LargeBoundary.boundary_seventh
