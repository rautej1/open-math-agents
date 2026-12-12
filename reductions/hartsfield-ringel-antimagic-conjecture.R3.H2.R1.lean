import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R3
import Mathlib

/-!
The double star and sliding center label are inspired by Z. B. Yilma,
Antimagic Properties of Graphs with Large Maximum Degree,
Journal of Graph Theory 72 (2013), doi 10.1002/jgt.21664.
Here an explicit margin for each vertex allows the first center to have
less than maximum degree.
-/

namespace OMA.R_hartsfield_ringel_antimagic_conjecture_R3_H2_R1
open Classical Finset SimpleGraph OMA.S_hartsfield_ringel_antimagic_conjecture
variable {α : Type} {n : ℕ}

/-- Minimum sum of distinct labels larger than b. -/
lemma lower (S : Finset α) (f : α → ℕ) (b : ℕ)
    (inj : Set.InjOn f S) (lo : ∀ a ∈ S, b < f a) :
    S.card * (2*b + S.card + 1) ≤ 2 * ∑ a ∈ S, f a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,hmax⟩ := S.exists_max_image f hn
      have sub : S.image f ⊆ Icc (b+1) (f x) := by
        intro y hy
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
        exact mem_Icc.mpr ⟨lo a ha,hmax a ha⟩
      have h := card_le_card sub
      rw [card_image_of_injOn inj,Nat.card_Icc] at h
      have hx' := lo x hx
      have sm := ih (S.erase x) (erase_ssubset hx)
        (fun _ hu _ hv => inj (mem_of_mem_erase hu) (mem_of_mem_erase hv))
        (fun _ hu => lo _ (mem_of_mem_erase hu))
      rw [← add_sum_erase S f hx,← card_erase_add_one hx]
      have hcard := card_erase_add_one hx
      have hm : b + (S.erase x).card + 1 ≤ f x := by omega
      nlinarith only [hm,sm]
    · simp [not_nonempty_iff_eq_empty.mp hn]

lemma full (S : Finset α) (f : α → ℕ)
    (inj : Set.InjOn f S) (bound : ∀ a ∈ S, 1 ≤ f a ∧ f a ≤ S.card) :
    Set.BijOn f (↑S : Set α) (Set.Icc 1 S.card) := by
  have eq : S.image f = Icc 1 S.card := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact mem_Icc.mpr (bound a ha)
    · simp [card_image_of_injOn inj]
  refine ⟨fun a ha => bound a ha,inj,?_⟩
  intro y hy
  have h : y ∈ S.image f := eq.symm ▸ (mem_Icc.mpr hy : y ∈ Icc 1 S.card)
  exact mem_image.mp h

lemma ranks (S : Finset (Fin n)) (w : Fin n → ℕ) :
    ∃ r : Fin n → ℕ, (∀ a ∈ S, r a < S.card) ∧ Set.InjOn r S ∧
      ∀ a ∈ S, ∀ b ∈ S, r a < r b → w a ≤ w b := by
  let k : Fin n → ℕ ×ₗ Fin n := fun a => toLex (w a, a)
  let r := fun a => (S.filter fun z => k z < k a).card
  have inc (a b) (ha : a ∈ S) (hab : k a < k b) : r a < r b := by
    apply card_lt_card
    constructor
    · exact fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hab⟩
    · intro h
      have hu := h (mem_filter.mpr ⟨ha,hab⟩)
      exact lt_irrefl _ (mem_filter.mp hu).2
  refine ⟨r,?_,?_,?_⟩
  · intro a ha
    exact card_lt_card ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h ha)).2⟩
  · intro a ha b hb he
    rcases lt_trichotomy (k a) (k b) with h|h|h
    · exact ((inc a b ha h).ne he).elim
    · exact congrArg (fun p => (ofLex p).2) h
    · exact ((inc b a hb h).ne he.symm).elim
  · intro a ha b hb hr
    by_contra! h
    exact (inc b a hb (Prod.Lex.left _ _ h)).not_ge hr.le

/-- The extra center weight is nondecreasing. Insert its label at the first
position where that weight lies below all leaves on the right. -/
lemma cross (S : Finset α) (r w : α → ℕ) (Y : ℕ → ℕ)
    (inj : Set.InjOn r S) (hr : ∀ a ∈ S, r a < S.card) (inc : ∀ a ∈ S, ∀ b ∈ S, r a < r b → w a ≤ w b)
    (mono : ∀ i j, i ≤ j → j ≤ S.card → Y i ≤ Y j) :
    ∃ i ≤ S.card, ∀ a ∈ S, Y i ≠ w a + (r a + if i ≤ r a then 1 else 0) := by
  let P := fun i => ∀ a ∈ S, i ≤ r a → Y i < w a + (r a + if i ≤ r a then 1 else 0)
  have last : P S.card := fun a ha h => ((hr a ha).not_ge h).elim
  have ex : ∃ i, P i := ⟨_,last⟩
  let i := Nat.find ex
  have hi : P i := Nat.find_spec ex
  have hle : i ≤ S.card := Nat.find_min' ex last
  refine ⟨i,hle,?_⟩
  intro a ha
  by_cases h : i ≤ r a
  · exact (hi a ha h).ne
  have hprior : ¬ P (i-1) := Nat.find_min ex (show i-1 < i by omega)
  unfold P at hprior
  push Not at hprior
  obtain ⟨b,hb,hb',hb''⟩ := hprior
  have hm := mono (i-1) i (by omega) hle
  have hx : w a ≤ w b := by
    by_cases hlt : r a < r b
    · exact inc a ha b hb hlt
    · have hEq : a = b := by
        apply inj ha hb
        omega
      exact hEq ▸ le_rfl
  rw [if_pos hb'] at hb''
  rw [if_neg h]
  omega

lemma small (B : Finset α) :
    ∃ f : α → ℕ, Set.InjOn f B ∧ ∀ e ∈ B, 1 ≤ f e ∧ f e ≤ B.card := by
  let g := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let f := fun e => if he : e ∈ B then (g ⟨e,he⟩).val+1 else 0
  refine ⟨f,?_,?_⟩
  · intro e he z hz heq
    have he' : e ∈ B := he
    have hz' : z ∈ B := hz
    simp only [f,dif_pos he',dif_pos hz',Nat.add_right_cancel_iff] at heq
    exact congrArg Subtype.val (g.injective (Fin.ext heq))
  · intro e he
    simp only [f,dif_pos he]
    exact ⟨Nat.succ_pos _,(g ⟨e,he⟩).isLt⟩

lemma labels [DecidableEq α] (A : Finset α) (S : Finset (Fin n)) (E : Fin n → α) (p : α)
    (inj : Set.InjOn E S) (ne : ∀ a ∈ S, E a ≠ p) (sub : insert p (S.image E) ⊆ A)
    (B : Finset α) (hb : B = A \ insert p (S.image E))
    (f : α → ℕ) (hin : Set.InjOn f B) (hf : ∀ a ∈ B, 1 ≤ f a ∧ f a ≤ B.card)
    (r : Fin n → ℕ) (hr : ∀ a ∈ S, r a < S.card) (ri : Set.InjOn r S) :
    ∃ l : ℕ → α → ℕ, ∀ i ≤ S.card,
      Set.BijOn (l i) (↑A : Set α) (Set.Icc 1 A.card) ∧
      (∀ a ∈ B, l i a = f a) ∧ l i p = B.card + 1 + i ∧
      (∀ a ∈ S, l i (E a) = B.card + 1 + (r a + if i ≤ r a then 1 else 0)) := by
  have hp : p ∉ S.image E := by
    intro h
    obtain ⟨a,ha,ha'⟩ := mem_image.mp h
    exact ne a ha ha'
  have hc : B.card + (S.card+1) = A.card := by
    have h := card_sdiff_add_card_eq_card sub
    rw [card_insert_of_notMem hp,card_image_of_injOn inj] at h
    exact hb.symm ▸ h
  let l := fun i e =>
    if e = p then B.card+1+i else if h : ∃ a ∈ S, E a = e then
      B.card+1+(r h.choose + if i ≤ r h.choose then 1 else 0) else f e
  refine ⟨l,?_⟩
  intro i hi
  have lo (e) (he : e ∈ B) : l i e = f e := by
    rw [hb] at he
    have h := mem_sdiff.mp he |>.2
    have he' : e ≠ p := fun h' => h (mem_insert.mpr (.inl h'))
    have h' : ¬∃ a ∈ S, E a = e := fun g => h (mem_insert.mpr (.inr (mem_image.mpr g)))
    simp only [l,if_neg he',dif_neg h']
  have mid : l i p = B.card+1+i := by simp [l]
  have high (a) (ha : a ∈ S) : l i (E a) = B.card+1+(r a + if i ≤ r a then 1 else 0) := by
    have h : ∃ z ∈ S, E z = E a := ⟨a,ha,rfl⟩
    have heq : h.choose = a := inj h.choose_spec.1 ha h.choose_spec.2
    simp only [l,if_neg (ne a ha),dif_pos h,heq]
  have cases (e) (he : e ∈ A) :
      (e ∈ B ∧ 1 ≤ l i e ∧ l i e ≤ B.card) ∨ e = p ∨ ∃ a ∈ S, E a = e := by
    by_cases h : e ∈ insert p (S.image E)
    · exact .inr ((mem_insert.mp h).imp_right mem_image.mp)
    have h' : e ∈ B := by rw [hb]; exact mem_sdiff.mpr ⟨he,h⟩
    exact .inl ⟨h',by rw [lo e h']; exact hf e h'⟩
  refine ⟨full A (l i) ?_ ?_,lo,mid,high⟩
  · intro a ha b hb' heq
    rcases cases a ha with ⟨ha',_,hle⟩|rfl|⟨u,hu,rfl⟩ <;>
      rcases cases b hb' with ⟨hb'',_,hle'⟩|rfl|⟨v,hv,rfl⟩
    · rw [lo _ ha',lo _ hb''] at heq
      exact hin ha' hb'' heq
    · omega
    · rw [high _ hv] at heq; omega
    · omega
    · rfl
    · rw [high _ hv] at heq; split at heq <;> omega
    · rw [high _ hu] at heq; omega
    · rw [high _ hu] at heq; split at heq <;> omega
    · rw [high _ hu, high _ hv] at heq
      apply congrArg E
      apply ri hu hv
      split_ifs at heq <;> omega
  · intro e he
    rcases cases e he with ⟨_,h,h'⟩|rfl|⟨a,ha,rfl⟩
    · omega
    · omega
    · rw [high a ha]
      have h := hr a ha
      split <;> omega

/-- As the special label increases, every label off its edge weakly
decreases. The sum over any family containing the edge is nondecreasing. -/
lemma weight (A B : Finset α) (f g : α → ℕ) (sub : B ⊆ A)
    (hf : Set.BijOn f (↑A : Set α) (Set.Icc 1 A.card))
    (hg : Set.BijOn g (↑A : Set α) (Set.Icc 1 A.card))
    (h : ∀ a ∈ A, a ∉ B → g a ≤ f a) : ∑ a ∈ B, f a ≤ ∑ a ∈ B, g a := by
  have eq : A.image f = A.image g := by
    apply coe_injective
    rw [coe_image,coe_image,hf.image_eq,hg.image_eq]
  have total := congrArg (fun T : Finset ℕ => ∑ e ∈ T, e) eq
  simp only [sum_image hf.injOn,sum_image hg.injOn] at total
  have rest : ∑ a ∈ A \ B, g a ≤ ∑ a ∈ A \ B, f a := by
    exact sum_le_sum (fun a ha => h a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2)
  have he := sum_sdiff sub (f := f)
  have he' := sum_sdiff sub (f := g)
  omega

lemma upper (S : Finset α) (f : α → ℕ) (u : ℕ)
    (inj : Set.InjOn f S) (hi : ∀ a ∈ S, f a ≤ u) :
    2 * (∑ a ∈ S, f a) + S.card * (S.card+1) ≤ 2 * S.card * (u+1) := by
  let g := fun a => u+1-f a
  have ig : Set.InjOn g S := by
    intro a ha b hb he
    have h := hi a ha
    have h' := hi b hb
    apply inj ha hb
    unfold g at he
    omega
  have sm := lower S g 0 ig (by
    intro a ha
    have h := hi a ha
    unfold g
    omega)
  have eq : (∑ a ∈ S, f a) + (∑ a ∈ S, g a) = S.card * (u+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _a ∈ S, (u+1) := by
        apply sum_congr rfl
        intro a ha
        have h := hi a ha
        unfold g
        omega
      _ = _ := by simp
  nlinarith only [eq,sm]

/-- Compare the root with a vertex meeting q of the t large labels. -/
lemma margin [DecidableEq α] (A X Z T : Finset α) (sx : X ⊆ T) (st : T ⊆ A) (sz : Z ⊆ A)
    (f : α → ℕ) (bij : Set.BijOn f (↑A : Set α) (Set.Icc 1 A.card))
    (b : ℕ) (hb : b + T.card = A.card)
    (low : ∀ e ∈ A, e ∉ T → f e ≤ b) (hi : ∀ e ∈ T, b < f e)
    (q : ℕ) (hq : (Z ∩ T).card = q)
    (gap : 2 * Z.card * (b+1) + 2*q*T.card <
      X.card * (2*b+X.card+1) + (Z.card-q)*(Z.card-q+1) + q*(q+1)) :
    ∑ e ∈ Z, f e < ∑ e ∈ X, f e := by
  have lx := lower X f b
    (fun _ hu _ hv => bij.injOn (st (sx hu)) (st (sx hv))) (fun _ he => hi _ (sx he))
  have uz := upper (Z \ T) f b
    (fun _ hu _ hv => bij.injOn (sz (mem_sdiff.mp hu).1) (sz (mem_sdiff.mp hv).1))
    (fun _ he => low _ (sz (mem_sdiff.mp he).1) (mem_sdiff.mp he).2)
  have ut := upper (Z ∩ T) f (b+T.card)
    (fun _ hu _ hv => bij.injOn (sz (mem_inter.mp hu).1) (sz (mem_inter.mp hv).1))
    (fun _ he => hb.symm ▸ (bij.mapsTo (sz (mem_inter.mp he).1)).2)
  have hcard : (Z \ T).card + q = Z.card := by
    rw [← hq,add_comm]
    exact card_inter_add_card_sdiff _ _
  have hs := sum_inter_add_sum_sdiff Z T f
  rw [hq] at ut
  rw [show Z.card - q = (Z \ T).card by omega] at gap
  have aux := congrArg (fun k : ℕ => k*(b+1)) hcard
  nlinarith only [lx,uz,ut,hs,gap,aux]

lemma data (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) (xy : G.Adj x y)
    (dom : ∀ a, G.Adj x a ∨ G.Adj y a) :
    ∃ (S : Finset (Fin n)) (E : Fin n → Sym2 (Fin n)),
    let T := insert s(x,y) (S.image E)
    (∀ a, a ∈ S ↔ a ≠ x ∧ a ≠ y) ∧ Set.InjOn E S ∧ (∀ a ∈ S, E a ≠ s(x,y)) ∧
    T ⊆ G.edgeFinset ∧ G.incidenceFinset x ⊆ T ∧ T.card = n-1 ∧
    (∀ a ∈ S, G.incidenceFinset a ∩ T = {E a}) ∧
    (G.incidenceFinset y ∩ T).card = n - G.degree x := by
  let S := (univ.erase x).erase y
  let m := fun a => if G.Adj x a then x else y
  let E := fun a => s(a,m a)
  let T := insert s(x,y) (S.image E)
  have hc : S.card + 2 = n := by
    have hu := card_erase_add_one (mem_univ x)
    have hv := card_erase_add_one (mem_erase.mpr ⟨xy.ne.symm,mem_univ y⟩)
    simp only [card_univ,Fintype.card_fin] at hu
    unfold S
    omega
  have sm (a) : a ∈ S ↔ a ≠ x ∧ a ≠ y := by simp [S,and_comm]
  have mm (a) : m a = x ∨ m a = y := by unfold m; split <;> simp
  have adj (a) : G.Adj a (m a) := by
    unfold m
    split
    · exact (by assumption : G.Adj x a).symm
    · exact ((dom a).resolve_left (by assumption)).symm
  have inj : Set.InjOn E S := by
    intro a ha b hb heq
    have ha' := (sm a).mp ha
    have hm := mm b
    change s(a,m a) = s(b,m b) at heq
    rcases Sym2.eq_iff.mp heq with h|h
    · exact h.1
    · exact ((hm.elim (fun h' => ha'.1 (h.1.trans h')) (fun h' => ha'.2 (h.1.trans h')))).elim
  have ne (a) (ha : a ∈ S) : E a ≠ s(x,y) := by
    intro eq
    exact (Sym2.eq_iff.mp eq).elim (fun h => (sm a).mp ha |>.1 <| h.1)
      (fun h => ((sm a).mp ha).2 h.1)
  have hp : s(x,y) ∉ S.image E := by
    intro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    exact ne a ha e
  have ht : T.card = n-1 := by
    unfold T
    rw [card_insert_of_notMem hp,card_image_of_injOn inj]
    omega
  have sub : T ⊆ G.edgeFinset := by
    intro e he
    rcases mem_insert.mp he with rfl|h
    · exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr xy)
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (adj a))
  have sx : G.incidenceFinset x ⊆ T := by
    intro e he
    have hv := (G.mem_incidenceFinset x e).mp he
    let a := G.otherVertexOfIncident hv
    have hx : G.Adj x a := G.incidence_other_prop hv
    have eq : s(x,a) = e := Sym2.other_spec' hv.2
    rw [← eq]
    by_cases h : a = y
    · rw [h]; exact mem_insert_self _ _
    have ha := (sm a).mpr ⟨hx.ne.symm,h⟩
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨a,ha,by simp [E,m,hx,Sym2.eq_swap]⟩))
  refine ⟨S,E,sm,inj,ne,sub,sx,ht,?_,?_⟩
  · intro a ha
    have han := (sm a).mp ha
    ext e
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hea,het⟩
      rcases mem_insert.mp het with h|h
      · subst e
        have h' := (G.mk'_mem_incidenceSet_iff.mp ((G.mem_incidenceFinset a _).mp hea)).2
        exact (h'.elim han.1 han.2).elim
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have h' : a = b ∨ a = m b :=
        (G.mk'_mem_incidenceSet_iff.mp ((G.mem_incidenceFinset a _).mp hea)).2
      have heq : a = b := h'.resolve_right (fun he =>
        (mm b).elim (fun h => han.1 (he.trans h)) (fun h => han.2 (he.trans h)))
      exact congrArg E heq.symm
    · rintro rfl
      exact ⟨(G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_iff.mpr ⟨adj a,.inl rfl⟩),
        mem_insert.mpr (.inr (mem_image.mpr ⟨a,ha,rfl⟩))⟩
  · have eq : G.incidenceFinset x ∪ (G.incidenceFinset y ∩ T) = T := by
      apply Subset.antisymm
      · exact union_subset sx (fun _ he => (mem_inter.mp he).2)
      intro e he
      have ht' := he
      rcases mem_insert.mp he with h|h
      · subst e
        exact mem_union_left _ ((G.mem_incidenceFinset _ _).mpr (G.mem_incidenceSet x y |>.mpr xy))
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      rcases mm a with h|h
      · exact mem_union_left _ ((G.mem_incidenceFinset _ _).mpr
          (G.mk'_mem_incidenceSet_iff.mpr ⟨adj a,.inr h.symm⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨(G.mem_incidenceFinset _ _).mpr
          (G.mk'_mem_incidenceSet_iff.mpr ⟨adj a,.inr h.symm⟩),ht'⟩)
    have eq' : G.incidenceFinset x ∩ (G.incidenceFinset y ∩ T) = {s(x,y)} := by
      rw [← inter_assoc,inter_eq_left.mpr ((inter_subset_left).trans sx)]
      apply coe_injective
      simp only [coe_inter,coe_singleton]
      ext e
      rw [Set.mem_inter_iff,mem_coe,mem_coe,G.mem_incidenceFinset,G.mem_incidenceFinset]
      exact Set.ext_iff.mp (G.incidenceSet_inter_incidenceSet_of_adj xy) e
    have h := card_union_add_card_inter (G.incidenceFinset x) (G.incidenceFinset y ∩ T)
    rw [eq,eq',card_singleton,G.card_incidenceFinset_eq_degree] at h
    change (G.incidenceFinset y ∩ T).card = n - G.degree x
    rw [ht] at h
    omega

set_option maxHeartbeats 1300000 in
/-- A spanning double star with quantitative slack suffices. Here b is
the number of edges outside the double star and q is the number of large
labels incident with z. Both low and high labels are distinct. -/
theorem star (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) (xy : G.Adj x y)
    (dom : ∀ a, G.Adj x a ∨ G.Adj y a)
    (gap : let b := G.edgeFinset.card - (n-1)
      let d := G.degree x
      ∀ z, z ≠ x →
        let a := G.degree z
        let q := if z = y then n - d else 1
        2*a*(b+1)+2*q*(n-1) < d*(2*b+d+1)+(a-q)*(a-q+1)+q*(q+1)) : Antimagic G := by
  obtain ⟨S,E,sm,inj,ne,sub,sx,ht,leaf,hy⟩ := data G x y xy dom
  let T := insert s(x,y) (S.image E)
  let A := G.edgeFinset
  let B := A \ T
  have hb : B.card + T.card = A.card := card_sdiff_add_card_eq_card sub
  have hb' : B.card = G.edgeFinset.card - (n-1) := by
    change T.card = _ at ht
    change B.card + T.card = G.edgeFinset.card at hb
    omega
  obtain ⟨f,fi,fb⟩ := small B
  let w := fun a => (∑ e ∈ G.incidenceFinset a \ T, f e) + B.card + 1
  obtain ⟨r,hr,ri,inc⟩ := ranks S w
  obtain ⟨l,hl⟩ := labels A S E s(x,y) inj ne sub B rfl f fi fb r hr ri
  let W := fun i a => ∑ e ∈ G.incidenceFinset a, l i e
  have mono (i j) (hij : i ≤ j) (hj : j ≤ S.card) : W i y ≤ W j y := by
    have hi := hij.trans hj
    obtain ⟨bi,li,_,ui⟩ := hl i hi
    obtain ⟨bj,lj,_,uj⟩ := hl j hj
    apply weight A _ _ _ (G.incidenceFinset_subset y) bi bj
    intro e he he'
    by_cases h : e ∈ T
    · rcases mem_insert.mp h with h|h
      · subst e
        exact (he' ((G.mem_incidenceFinset _ _).mpr
          (G.mk'_mem_incidenceSet_iff.mpr ⟨xy,Or.inr rfl⟩))).elim
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      rw [ui a ha,uj a ha]
      split_ifs <;> omega
    · have h' : e ∈ B := mem_sdiff.mpr ⟨he,h⟩
      rw [li e h',lj e h']
  obtain ⟨i,hi,miss⟩ := cross S r w (fun i => W i y) ri hr inc mono
  obtain ⟨bij,lo,mid,high⟩ := hl i hi
  have leafsum (a) (ha : a ∈ S) :
      W i a = w a + (r a + if i ≤ r a then 1 else 0) := by
    have eq : ∑ e ∈ G.incidenceFinset a \ T, l i e =
        ∑ e ∈ G.incidenceFinset a \ T, f e := by
      refine sum_congr rfl ?_
      intro e he
      exact lo e (mem_sdiff.mpr ⟨G.incidenceFinset_subset a (mem_sdiff.mp he).1,
        (mem_sdiff.mp he).2⟩)
    have h := sum_inter_add_sum_sdiff (G.incidenceFinset a) T (l i)
    rw [eq,show G.incidenceFinset a ∩ T = _ from leaf a ha,sum_singleton,high a ha] at h
    unfold W w
    omega
  have different (a) (ha : a ∈ S) : W i y ≠ W i a := by
    rw [leafsum a ha]
    exact miss a ha
  have strict (a) (ha : a ∈ S) (z) (hz : z ∈ S) (hra : r a < r z) :
      W i a < W i z := by
    rw [leafsum a ha,leafsum z hz]
    have h := inc a ha z hz hra
    split_ifs <;> omega
  have largest (z) (hz : z ≠ x) : W i z < W i x := by
    let q := if z = y then n - G.degree x else 1
    have hq : (G.incidenceFinset z ∩ T).card = q := by
      unfold q
      split
      · subst z; exact hy
      · have hm := (sm z).mpr ⟨hz,by assumption⟩
        rw [show G.incidenceFinset z ∩ T = _ from leaf z hm,card_singleton]
    apply margin A _ _ T sx sub (G.incidenceFinset_subset z) (l i) bij B.card hb _ _ q hq
    · rw [G.card_incidenceFinset_eq_degree,G.card_incidenceFinset_eq_degree,
        hb',show T.card = n-1 from ht]
      exact gap z hz
    · intro e he he'
      have h : e ∈ B := mem_sdiff.mpr ⟨he,he'⟩
      rw [lo e h]
      exact (fb e h).2
    · intro e he
      rcases mem_insert.mp he with h|h
      · subst e; rw [mid]; omega
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      rw [high a ha]
      omega
  refine ⟨l i,?_,?_⟩
  · have eq : (↑G.edgeFinset : Set (Sym2 (Fin n))) = G.edgeSet := by ext; simp
    rw [← eq]
    convert! bij using 1
    unfold A
    congr!
  intro u v huv
  suffices hh : W i u ≠ W i v by
    unfold W at hh
    convert! hh using 1 <;> congr!
  by_cases hu : u = x
  · subst u; exact (largest v huv.symm).ne'
  by_cases hv : v = x
  · subst v; exact (largest u huv).ne
  by_cases hu' : u = y
  · subst u; exact different v ((sm v).mpr ⟨hv,huv.symm⟩)
  by_cases hv' : v = y
  · subst v; exact (different u ((sm u).mpr ⟨hu,huv⟩)).symm
  have hau := (sm u).mpr ⟨hu,hu'⟩
  have hav := (sm v).mpr ⟨hv,hv'⟩
  rcases lt_trichotomy (r u) (r v) with h|h|h
  · exact (strict u hau v hav h).ne
  · exact (huv (ri hau hav h)).elim
  · exact (strict v hav u hau h).ne'

/-- An arithmetic sufficient condition for arbitrary finite simple graphs. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n), G.Adj x y → (∀ a, G.Adj x a ∨ G.Adj y a) →
    (let b := G.edgeFinset.card - (n-1)
      let d := G.degree x
      ∀ z, z ≠ x →
        let a := G.degree z
        let q := if z = y then n - d else 1
        2*a*(b+1)+2*q*(n-1) < d*(2*b+d+1)+(a-q)*(a-q+1)+q*(q+1)) → Antimagic G

/-- Every dominating edge must have a vertex with insufficient margin for
the first center. Graphs without dominating edges are included. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    (∀ v, G.degree v + 3 < n) →
    (∀ x y, G.Adj x y → (∀ a, G.Adj x a ∨ G.Adj y a) →
        let b := G.edgeFinset.card - (n-1)
        let d := G.degree x
        ∃ z, z ≠ x ∧
          let a := G.degree z
          let q := if z = y then n - d else 1
          d*(2*b+d+1)+(a-q)*(a-q+1)+q*(q+1) ≤ 2*a*(b+1)+2*q*(n-1)) →
    Antimagic G

theorem solved : H1 := by
  intro n G _ x y
  exact star G x y

theorem main : H1 → H2 → OMA.R_hartsfield_ringel_antimagic_conjecture_R3.H2 := by
  intro h₁ h₂ n G _ hc hn hd
  by_contra ha
  apply ha
  apply h₂ n G hc hn hd
  intro x y he dom
  by_contra h
  apply ha
  apply h₁ n G x y he dom
  intro b d z hz a q
  exact lt_of_not_ge (fun hbad => h ⟨z,hz,hbad⟩)

end OMA.R_hartsfield_ringel_antimagic_conjecture_R3_H2_R1
