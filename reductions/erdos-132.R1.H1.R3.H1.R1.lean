import OMAReductions.R_erdos_132_R1_H1_R3
import Mathlib

/-!
For a planar diameter graph, peeling leaves reduces the bound to a local
circle-contact lemma. The same proof bounds the multiplicity of the second
distance by n+1 if the diameter is unique. In the exact-half case of
Erdős 132, equality is forced. All points have a second-distance neighbor,
so removing both poles of the diameter leaves a convex configuration.
The remaining ingredients concern small sets, convex polygons and two
extensions of a circle.
-/

-- Credit: @rautej1. Statement by @YourFriendPollux, parent by @factory-ahmet-demirbas.
-- The tight multiplicity observation also appears in the desk notes of @pRizz.
-- The convex polygon step is suggested by P. Fishburn, Convex polygons with
-- few intervertex distances (1995), and Altman's distinct distance bound.
namespace OMA.R_erdos_132_R1_H1_R3_H1_R1

open Finset Function
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

open scoped InnerProductSpace


lemma contact_functional (p a y : (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (ha : dist p a = d) (hy : y ≠ p) (hay : dist a y = d) :
    ∃ u : (EuclideanSpace ℝ (Fin 2)), ⟪a-p,u⟫_ℝ = 0 ∧
      ∀ b : (EuclideanSpace ℝ (Fin 2)), b ≠ a → dist p b = d → dist b y ≤ d → 0 < ⟪b-p,u⟫_ℝ := by
  have ha' : ‖a-p‖ = d := by rw [← dist_eq_norm,dist_comm,ha]
  have h1 : ‖(a-p)-(y-p)‖ = d := by rw [sub_sub_sub_cancel_right,← dist_eq_norm,hay]
  have h2 := norm_sub_sq_real (a-p) (y-p)
  rw [h1,ha'] at h2
  have hpos : 0 < ⟪a-p,y-p⟫_ℝ := by
    have hn : 0 < ‖y-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    nlinarith only [h2, sq_pos_of_pos hn]
  refine ⟨d^2 • (y-p) - ⟪a-p,y-p⟫_ℝ • (a-p), ?_, ?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,ha',mul_comm,sub_self]
  intro b hba hb hby
  have hb' : ‖b-p‖ = d := by rw [← dist_eq_norm,dist_comm,hb]
  have h3 := norm_sub_sq_real (b-p) (y-p)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,hb'] at h3
  have hbound : ⟪a-p,y-p⟫_ℝ ≤ ⟪b-p,y-p⟫_ℝ := by
    nlinarith only [h2,h3,pow_le_pow_left₀ (dist_nonneg : 0 ≤ dist b y) hby 2]
  have h4 := norm_sub_sq_real (b-p) (a-p)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,hb',ha'] at h4
  have hstrict : ⟪b-p,a-p⟫_ℝ < d^2 := by
    nlinarith only [h4,sq_pos_of_pos (dist_pos.mpr hba)]
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,sub_pos]
  exact (mul_lt_mul_of_pos_left hstrict hpos).trans_le
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hbound (sq_nonneg d))

set_option maxHeartbeats 600000 in
lemma planar_pairing (a b c u v w : (EuclideanSpace ℝ (Fin 2))) :
    ⟪a,u⟫_ℝ * ⟪b,v⟫_ℝ * ⟪c,w⟫_ℝ +
      ⟪a,v⟫_ℝ * ⟪b,w⟫_ℝ * ⟪c,u⟫_ℝ +
      ⟪a,w⟫_ℝ * ⟪b,u⟫_ℝ * ⟪c,v⟫_ℝ =
    ⟪a,u⟫_ℝ * ⟪b,w⟫_ℝ * ⟪c,v⟫_ℝ +
      ⟪a,v⟫_ℝ * ⟪b,u⟫_ℝ * ⟪c,w⟫_ℝ +
      ⟪a,w⟫_ℝ * ⟪b,v⟫_ℝ * ⟪c,u⟫_ℝ := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply]
  ring

theorem three_contacts (p a b c : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (ha : dist p a = d) (hb : dist p b = d) (hc : dist p c = d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (wa : ∃ y ≠ p, dist a y = d ∧ dist b y ≤ d ∧ dist c y ≤ d)
    (wb : ∃ y ≠ p, dist b y = d ∧ dist a y ≤ d ∧ dist c y ≤ d)
    (wc : ∃ y ≠ p, dist c y = d ∧ dist a y ≤ d ∧ dist b y ≤ d) : False := by
  obtain ⟨x,hx,hax,hbx,hcx⟩ := wa
  obtain ⟨y,hy,hby,hay,hcy⟩ := wb
  obtain ⟨z,hz,hcz,haz,hbz⟩ := wc
  obtain ⟨u,hau,hu⟩ := contact_functional p a x d ha hx hax
  obtain ⟨v,hbv,hv⟩ := contact_functional p b y d hb hy hby
  obtain ⟨w,hcw,hw⟩ := contact_functional p c z d hc hz hcz
  have det := planar_pairing (a-p) (b-p) (c-p) u v w
  simp only [hau,hbv,hcw,zero_mul,mul_zero,zero_add,add_zero] at det
  exact (add_pos
    (mul_pos (mul_pos (hv a hab ha hay) (hw b hbc hb hbz)) (hu c hac.symm hc hcx))
    (mul_pos (mul_pos (hw a hac ha haz) (hu b hab.symm hb hbx)) (hv c hbc.symm hc hcy))).ne' det

/-- Deleting a point removes the two orientations of each incident edge. -/
lemma erase_edges (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) {x : (EuclideanSpace ℝ (Fin 2))} (hx : x ∈ A) :
    e A = e (A.erase x) + 2 * (A.filter fun y => dist x y = r).card := by
  let G := (A.erase x).offDiag.filter (fun z => dist z.1 z.2 = r)
  let N := A.filter fun y => dist x y = r
  have hn : x ∉ N := by simp [N, hr.ne]
  have hu : A.offDiag.filter (fun z => dist z.1 z.2 = r) =
      (G ∪ ({x} ×ˢ N)) ∪ (N ×ˢ {x}) := by
    ext ⟨a,b⟩
    simp only [G, N, mem_filter, mem_offDiag, mem_erase, mem_union, mem_product, mem_singleton]
    have hxa : dist x a = dist a x := dist_comm _ _
    have hxx : dist x x ≠ r := by simp [hr.ne]
    by_cases h : a = x
    · subst a
      by_cases hh : b = x
      · subst b; simp [hr.ne]
      · simp [hx, Ne.symm hh, hh, hr.ne]
    · by_cases hh : b = x
      · subst b; simp [h, hx, hxa]
      · simp [h, hh]
  have hd : Disjoint G ({x} ×ˢ N) := by
    rw [disjoint_left]
    intro z hz h
    exact (mem_erase.mp (mem_offDiag.mp (mem_filter.mp hz).1).1).1
      (mem_singleton.mp (mem_product.mp h).1)
  have hd' : Disjoint (G ∪ ({x} ×ˢ N)) (N ×ˢ {x}) := by
    rw [disjoint_left]
    intro z hz h
    have hz' := mem_singleton.mp (mem_product.mp h).2
    rcases mem_union.mp hz with hg | hg
    · exact (mem_erase.mp (mem_offDiag.mp (mem_filter.mp hg).1).2.1).1 hz'
    · exact hn (hz' ▸ (mem_product.mp hg).2)
  rw [he, he, hu, card_union_of_disjoint hd', card_union_of_disjoint hd,
      card_product, card_product, card_singleton, one_mul, mul_one]
  change G.card + N.card + N.card = G.card + 2 * N.card
  omega

lemma sum_edges (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    e A = ∑ x ∈ A, (A.filter fun y => dist x y = r).card := by
  let G := A.offDiag.filter (fun z => dist z.1 z.2 = r)
  rw [he]
  change G.card = _
  have ht : G.filter (fun z => z.1 ∈ A) = G :=
    filter_true_of_mem (fun z hz => (mem_offDiag.mp (mem_filter.mp hz).1).1)
  have hc := sum_card_fiberwise_eq_card_filter G A Prod.fst
  rw [ht] at hc
  rw [← hc]
  refine sum_congr rfl ?_
  intro x hx
  have h : G.filter (fun z => z.1 = x) = {x} ×ˢ (A.filter fun y => dist x y = r) := by
    ext ⟨a,b⟩
    simp only [G, mem_filter, mem_offDiag, mem_product, mem_singleton]
    have hxx : dist x x ≠ r := by simp [hr.ne]
    by_cases hax : a = x
    · subst a
      by_cases hh : b = x
      · subst b; simp [hr.ne]
      · simp [hx, Ne.symm hh]
    · simp [hax]
  rw [h, card_product, card_singleton, one_mul]

/-- In a subgraph of minimum degree two, a center sees at most two
neighbors if all its neighbors lie within range of every vertex. -/
lemma core_degree (A : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (p : (EuclideanSpace ℝ (Fin 2)))
    (hmin : ∀ a ∈ A, 1 < (A.filter fun b => dist a b = r).card)
    (hbound : ∀ a ∈ A, dist p a = r → ∀ y ∈ A, dist a y ≤ r) :
    (A.filter fun b => dist p b = r).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h
  have hw (x y z : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A.filter fun b => dist p b = r)
      (hy : y ∈ A.filter fun b => dist p b = r) (hz : z ∈ A.filter fun b => dist p b = r) :
      ∃ u ≠ p, dist x u = r ∧ dist y u ≤ r ∧ dist z u ≤ r := by
    obtain ⟨u, hu, hne⟩ := exists_mem_ne (hmin x (mem_filter.mp hx).1) p
    obtain ⟨huA, hxu⟩ := mem_filter.mp hu
    exact ⟨u, hne, hxu, hbound y (mem_filter.mp hy).1 (mem_filter.mp hy).2 u huA,
      hbound z (mem_filter.mp hz).1 (mem_filter.mp hz).2 u huA⟩
  exact three_contacts p a b c r (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (mem_filter.mp hc).2 hab hac hbc (hw a b c ha hb hc) (hw b a c hb ha hc) (hw c a b hc ha hb)

/-- The planar diameter bound, counting directed edges. -/
lemma diameter_edges (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hh : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r) : e A ≤ 2 * A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∀ a ∈ A, 1 < (A.filter fun b => dist a b = r).card
    · rw [sum_edges r hr e he]
      have hsum := sum_le_card_nsmul A (fun a => (A.filter fun b => dist a b = r).card) 2
        (fun a _ => core_degree A r a h fun x hx _ => hh x hx)
      simpa only [smul_eq_mul, mul_comm] using hsum
    · push Not at h
      obtain ⟨x, hx, hd⟩ := h
      have h' := ih _ (erase_ssubset hx) (fun u hu v hv =>
        hh u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
      rw [erase_edges r hr e he A hx]
      rw [card_erase_of_mem hx] at h'
      have hn := card_pos.mpr (show A.Nonempty from ⟨x, hx⟩)
      omega

/-- With one exceptional longer pair, the edge budget increases by one.
After peeling leaves, a pole of that pair still has degree at most two.
Deleting that pole puts the remaining graph under the diameter bound. -/
lemma second_edges (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card)
    (p q : (EuclideanSpace ℝ (Fin 2))) (hpq : r < dist p q) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hh : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p)) :
    e A ≤ 2 * (A.card + 1) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hp : p ∈ A
    · by_cases h : ∀ a ∈ A, 1 < (A.filter fun b => dist a b = r).card
      · have hd := core_degree A r p h (by
          intro a ha heq y hy
          rcases hh a ha y hy with h' | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h'
          · rw [dist_self] at heq; linarith
          · linarith)
        have h' := diameter_edges r hr e he (A.erase p) (by
          intro x hx y hy
          rcases hh x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) with h' | h' | h'
          · exact h'
          · exact ((mem_erase.mp hx).1 h'.1).elim
          · exact ((mem_erase.mp hy).1 h'.2).elim)
        rw [erase_edges r hr e he A hp]
        rw [card_erase_of_mem hp] at h'
        have hn := card_pos.mpr (show A.Nonempty from ⟨p, hp⟩)
        omega
      · push Not at h
        obtain ⟨x, hx, hd⟩ := h
        have h' := ih _ (erase_ssubset hx) (fun u hu v hv =>
          hh u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
        rw [erase_edges r hr e he A hx]
        rw [card_erase_of_mem hx] at h'
        have hn := card_pos.mpr (show A.Nonempty from ⟨x, hx⟩)
        omega
    · have h' := diameter_edges r hr e he A (by
        intro x hx y hy
        rcases hh x hx y hy with ht | ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact ht
        · exact (hp hx).elim
        · exact (hp hy).elim)
      omega

/-- Equality in the second diameter bound forbids isolated points. -/
lemma contacts_all (r : ℝ) (hr : 0 < r) (e : Finset (EuclideanSpace ℝ (Fin 2)) → ℕ)
    (he : ∀ A, e A = (A.offDiag.filter (fun z => dist z.1 z.2 = r)).card)
    (p q : (EuclideanSpace ℝ (Fin 2))) (hpq : r < dist p q) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hh : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p))
    (hcount : 2 * (A.card + 1) ≤ e A) (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) :
    ∃ y ∈ A, dist x y = r := by
  have h' := second_edges r hr e he p q hpq (A.erase x)
    (fun u hu v hv => hh u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
  rw [card_erase_of_mem hx] at h'
  rw [erase_edges r hr e he A hx] at hcount
  have hn := card_pos.mpr (show A.Nonempty from ⟨x, hx⟩)
  have hc : 0 < (A.filter fun y => dist x y = r).card := by omega
  obtain ⟨y, hy⟩ := card_pos.mp hc
  exact ⟨y, mem_filter.mp hy⟩

/-- A ball containing B and touching it at x exposes x in B. -/
lemma exposed (B : Finset (EuclideanSpace ℝ (Fin 2))) (x y : (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (hx : dist x y = r)
    (h : ∀ z ∈ B, dist z y ≤ r) :
    x ∉ convexHull ℝ (↑(B.erase x) : Set (EuclideanSpace ℝ (Fin 2))) := by
  let f := innerₛₗ ℝ (x - y)
  have hsub : (↑(B.erase x) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {z | f z < f x} := by
    intro z hz
    obtain ⟨hne, hz'⟩ := mem_erase.mp hz
    have hu := norm_sub_sq_real (x - y) (z - y)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hx] at hu
    have hm : f (z-y) < f (x-y) := by
      change inner ℝ (x-y) (z-y) < inner ℝ (x-y) (x-y)
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hx]
      nlinarith only [hu, sq_pos_of_pos (dist_pos.mpr hne.symm),
        pow_le_pow_left₀ (dist_nonneg : 0 ≤ dist z y) (h z hz') 2]
    rw [map_sub, map_sub, sub_lt_sub_iff_right] at hm
    exact hm
  intro hi
  exact lt_irrefl _ (show f x < f x from
    convexHull_min hsub (convex_halfSpace_lt f.isLinear (f x)) hi)

/-- Tightness of the counting bound singles out one unordered diameter. -/
lemma unique_maximum (A : Finset (EuclideanSpace ℝ (Fin 2))) (ha : 6 ≤ A.card)
    (S : Finset ℝ) (hs : S = A.offDiag.image (fun z => dist z.1 z.2))
    (hsize : 2 * S.card = A.card) (hrare : (rareDistances A).card < 2)
    (D : ℝ) (hd : D ∈ S) (hmax : ∀ t ∈ S, t ≤ D)
    (p q : (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ A) (hq : q ∈ A) (hne : p ≠ q) (hpq : dist p q = D) :
    (∀ t ∈ S.erase D, 2 * (A.card + 1) ≤
      (A.offDiag.filter (fun z => dist z.1 z.2 = t)).card) ∧
    ∀ x ∈ A, ∀ y ∈ A, dist x y = D → (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  let f := fun z : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) => dist z.1 z.2
  let g := fun t : ℝ => (A.offDiag.filter (fun z => f z = t)).card
  have hdpos : 0 < D := hpq ▸ dist_pos.mpr hne
  have hfull (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ A) : dist x y ≤ D := by
    by_cases h : x = y
    · rw [h, dist_self]; exact hdpos.le
    · exact hmax _ (hs.symm ▸ (show dist x y ∈ A.offDiag.image f from
        mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,h⟩,rfl⟩))
  have hb : g D ≤ 2 * A.card :=
    diameter_edges D hdpos (fun B => (B.offDiag.filter fun z => f z = D).card)
      (fun _ => rfl) A hfull
  have hd' : D ∈ rareDistances A := by
    rw [hs] at hd
    exact mem_filter.mpr ⟨hd, OMA.R_erdos_132_R1.multiplicity_pos hd, by
      change g D / 2 ≤ A.card
      omega⟩
  have heavy (t : ℝ) (ht : t ∈ S.erase D) : 2 * (A.card + 1) ≤ g t := by
    obtain ⟨htn, htS⟩ := mem_erase.mp ht
    rw [hs] at htS
    have hh : A.card < pairMultiplicity A t := by
      by_contra! h
      have ht' : t ∈ rareDistances A := mem_filter.mpr
        ⟨htS, OMA.R_erdos_132_R1.multiplicity_pos htS, h⟩
      exact htn (card_le_one.mp (by omega : (rareDistances A).card ≤ 1) _ ht' _ hd')
    change A.card < g t / 2 at hh
    omega
  refine ⟨heavy, ?_⟩
  have hsum : ∑ t ∈ S, g t = A.card * A.card - A.card := by
    have hu : A.offDiag.filter (fun z => f z ∈ S) = A.offDiag :=
      filter_true_of_mem (by intro z hz; rw [hs]; exact mem_image_of_mem f hz)
    change ∑ t ∈ S, (A.offDiag.filter fun z => f z = t).card = _
    rw [sum_card_fiberwise_eq_card_filter, hu, offDiag_card]
  have hi := sum_le_sum heavy
  rw [sum_const, smul_eq_mul,card_erase_of_mem hd] at hi
  rw [← sum_erase_add _ _ hd] at hsum
  have he : g D ≤ 2 := by
    have hc : S.card - 1 + 1 = S.card := by omega
    have hr : A.card * A.card - A.card + A.card = A.card * A.card := by
      have := Nat.le_mul_of_pos_left A.card (show 0 < A.card by omega)
      omega
    have hform : (S.card-1) * (2*(A.card+1)) + 2 + A.card = A.card * A.card := by
      have ht : 2 * (S.card-1) + 2 = A.card := by omega
      nlinarith only [congrArg (fun z : ℕ => z * (A.card+1)) ht]
    omega
  let F := A.offDiag.filter (fun z => f z = D)
  have heq : ({(p,q),(q,p)} : Finset ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))) = F := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,hq,hne⟩,hpq⟩
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq,hp,hne.symm⟩, (dist_comm _ _).trans hpq⟩
    · have ht : (p,q) ≠ (q,p) := fun h => hne (congrArg Prod.fst h)
      simpa only [card_insert_of_notMem (show (p,q) ∉ ({(q,p)} : Finset ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))) by
        simpa only [mem_singleton] using ht),card_singleton] using he
  intro x hx y hy hxy
  have h : x ≠ y := by rintro rfl; rw [dist_self] at hxy; linarith
  have hh : (x,y) ∈ F := mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,h⟩,hxy⟩
  rw [← heq] at hh
  simpa only [mem_insert, mem_singleton, Prod.mk.injEq] using hh

/-- The two small sizes left by the convex classification threshold. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), (A.card = 6 ∨ A.card = 8) →
    2 * (A.offDiag.image (fun z => dist z.1 z.2)).card = A.card →
    2 ≤ (rareDistances A).card

/-- Only the concyclicity consequence of the extremal convex polygon
classification is needed. The regular and punctured regular cases agree here. -/
def H2 : Prop :=
  ∀ B : Finset (EuclideanSpace ℝ (Fin 2)), 8 ≤ B.card → Even B.card →
    (∀ x ∈ B, x ∉ convexHull ℝ (↑(B.erase x) : Set (EuclideanSpace ℝ (Fin 2)))) →
    2 * (B.offDiag.image (fun z => dist z.1 z.2)).card ≤ B.card →
    ∃ O : (EuclideanSpace ℝ (Fin 2)), ∃ R : ℝ, ∀ x ∈ B, dist O x = R

/-- Two extra centers cannot supply enough incidences at all the radii.
The set S is a palette of positive distances for B. It can include unused radii. -/
def H3 : Prop :=
  ∀ (B : Finset (EuclideanSpace ℝ (Fin 2))) (O : (EuclideanSpace ℝ (Fin 2))) (R : ℝ) (S : Finset ℝ) (p q : (EuclideanSpace ℝ (Fin 2))),
    8 ≤ B.card → (∀ x ∈ B, dist O x = R) → 2 * S.card = B.card →
    (∀ t ∈ S, 0 < t) → B.offDiag.image (fun z => dist z.1 z.2) ⊆ S →
    p ≠ q → (∀ t ∈ S,
      2 * (B.card + 3) ≤ (B.offDiag.filter (fun z => dist z.1 z.2 = t)).card +
        2 * (B.filter fun x => dist p x = t).card +
        2 * (B.filter fun x => dist q x = t).card) → False

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R1_H1_R3.H1 := by
  intro small polygon extension A hn hsize
  let S := A.offDiag.image (fun z => dist z.1 z.2)
  change 2 * S.card = A.card at hsize
  by_cases h : A.card = 6 ∨ A.card = 8
  · exact small A h hsize
  have hn' : 10 ≤ A.card := by omega
  by_contra! hrare
  have hpos (t : ℝ) (ht : t ∈ S) : 0 < t := by
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp ht
    exact dist_pos.mpr (mem_offDiag.mp hxy).2.2
  obtain ⟨D, hd, hmax⟩ := S.exists_max_image id (card_pos.mp (by omega))
  obtain ⟨⟨p,q⟩, he, hpq⟩ := mem_image.mp hd
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp he
  change dist p q = D at hpq
  change p ∈ A at hp
  change q ∈ A at hq
  change p ≠ q at hne
  obtain ⟨heavy, unique⟩ := unique_maximum A hn S rfl hsize hrare D hd hmax p q hp hq hne hpq
  let T := S.erase D
  have ht : T.card = S.card - 1 := card_erase_of_mem hd
  obtain ⟨r, hr, htop⟩ := T.exists_max_image id (card_pos.mp (by omega))
  have hr' := hpos r (mem_of_mem_erase hr)
  have hrD : r < D := lt_of_le_of_ne (hmax _ (mem_of_mem_erase hr)) (mem_erase.mp hr).1
  have hcases (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ A) :
      dist x y ≤ r ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    by_cases hxy : x = y
    · left; rw [hxy, dist_self]; exact hr'.le
    by_cases hD : dist x y = D
    · exact Or.inr (unique x hx y hy hD)
    exact Or.inl (htop (dist x y) (mem_erase.mpr
      ⟨hD, mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩⟩))
  let B := (A.erase p).erase q
  have hB (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ B) : x ≠ p ∧ x ≠ q ∧ x ∈ A := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hx
    exact ⟨(mem_erase.mp h2).1,h1,(mem_erase.mp h2).2⟩
  have hq' := mem_erase.mpr ⟨hne.symm,hq⟩
  have hc : B.card = A.card - 2 := by
    dsimp [B]
    rw [card_erase_of_mem hq', card_erase_of_mem hp]
    omega
  have hsub : B.offDiag.image (fun z => dist z.1 z.2) ⊆ T := by
    intro t hmem
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hmem
    obtain ⟨hx,hy,hne'⟩ := mem_offDiag.mp hxy
    obtain ⟨hxp,hxq,hxa⟩ := hB x hx
    have hya := (hB y hy).2.2
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hxa,hya,hne'⟩,rfl⟩⟩
    intro heq
    exact (unique x hxa y hya heq).elim (fun hh => hxp hh.1) (fun hh => hxq hh.1)
  have hconv (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ B) : x ∉ convexHull ℝ (↑(B.erase x) : Set (EuclideanSpace ℝ (Fin 2))) := by
    obtain ⟨y,hy,hxy⟩ := contacts_all r hr'
      (fun C => (C.offDiag.filter (fun z => dist z.1 z.2 = r)).card) (fun _ => rfl)
      p q (hpq.symm ▸ hrD) A hcases (heavy _ hr) x (hB x hx).2.2
    apply exposed B x y r hxy
    intro z hz
    obtain ⟨hzp,hzq,hza⟩ := hB z hz
    rcases hcases z hza y hy with h' | h' | h'
    · exact h'
    · exact (hzp h'.1).elim
    · exact (hzq h'.1).elim
  have hk : 2 * T.card = B.card := by omega
  obtain ⟨O,R,hR⟩ := polygon B (by omega) ⟨T.card,by omega⟩ hconv
    ((Nat.mul_le_mul_left 2 (card_le_card hsub)).trans hk.le)
  refine extension B O R T p q (by omega) hR hk
    (fun t ht' => hpos t (mem_of_mem_erase ht')) hsub hne ?_
  intro t ht'
  have htpos := hpos t (mem_of_mem_erase ht')
  have htD := (mem_erase.mp ht').1
  let e := fun C : Finset (EuclideanSpace ℝ (Fin 2)) => (C.offDiag.filter (fun z => dist z.1 z.2 = t)).card
  have hh : 2 * (A.card+1) ≤ e A := heavy t ht'
  have he1 := erase_edges t htpos e (fun _ => rfl) A hp
  have he2 := erase_edges t htpos e (fun _ => rfl) (A.erase p) hq'
  have he3 : A.filter (fun x => dist p x = t) = B.filter (fun x => dist p x = t) := by
    ext x
    simp only [B, mem_filter, mem_erase]
    constructor
    · rintro ⟨hxa,hxt⟩
      refine ⟨⟨?_,?_,hxa⟩,hxt⟩
      · rintro rfl; exact htD (hxt.symm.trans hpq)
      · rintro rfl; rw [dist_self] at hxt; linarith
    · exact fun h => ⟨h.1.2.2,h.2⟩
  have he4 : (A.erase p).filter (fun x => dist q x = t) = B.filter (fun x => dist q x = t) := by
    ext x
    simp only [B, mem_filter, mem_erase]
    constructor
    · rintro ⟨hxa,hxt⟩
      refine ⟨⟨?_,hxa⟩,hxt⟩
      rintro rfl; rw [dist_self] at hxt; linarith
    · exact fun h => ⟨h.1.2,h.2⟩
  rw [he3] at he1
  rw [he4] at he2
  change e (A.erase p) = e B + _ at he2
  change 2 * (B.card+3) ≤ e B + _ + _
  omega
end OMA.R_erdos_132_R1_H1_R3_H1_R1

