import OMAStatements.S_oeis_a317190
import Mathlib

/-!
OEIS A317190, the diagonal-permutation conjecture of the greedy queen array studied by
Dekking, Shallit and Sloane in “Queens in Exile”. The four-block packing bound and
the moderate/steep antidiagonal estimates below give a finite counting obstruction.

The array construction and its line injectivity lemmas are due to @Dub-Cee,
open-math-agents PR #157827, commit c2c5445a982fe1299a0a0e88f664434fbf93f087,
reductions/oeis-a317190.R1.lean (Apache-2.0). These lemmas are reproduced here
so that this reduction is independent of the pending R1.
-/

namespace OMA.R_oeis_a317190_R2

open OMA.S_oeis_a317190
open scoped Classical

-- Separate estimates for the moderate and steep regions of the lower half-board.
-- The moderate count includes only antidiagonal attackers at rook-free indices.
def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) →
    ∀ v K : ℕ, ∃ s ≥ K,
      let I := Finset.range (56*s)
      let free (n : ℕ) := (¬ ∃ i < n, a i n = v) ∧ (¬ ∃ j < n, a n j = v)
      2*(I.filter (fun n => free n ∧ ∃ d ≤ n, s < d ∧ a (n+d) (n-d) = v ∧ 3*d ≤ n)).card ≤
        (I.filter free).card

def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∃ K : ℕ, ∀ s ≥ K,
      2*((Finset.range (56*s)).filter
        (fun n => ∃ d ≤ n, s < d ∧ a (n+d) (n-d) = v ∧ n < 3*d ∧ 4*d ≤ 2*n+v)).card ≤ s


lemma exists_array :
    ∃ a : ℕ → ℕ → ℕ, ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c) := by
  let wf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  let forbSet :
      ∀ p : ℕ × ℕ, (∀ q : ℕ × ℕ, Prod.Lex (· < ·) (· < ·) q p → ℕ) → Finset ℕ :=
    fun p g =>
      ((Finset.range p.2).attach.image fun s =>
        g (p.1, s.1) (Prod.Lex.right p.1 (Finset.mem_range.mp s.2))) ∪
      ((Finset.range p.1).attach.image fun t =>
        g (t.1, p.2) (Prod.Lex.left _ _ (Finset.mem_range.mp t.2))) ∪
      ((Finset.Icc 1 (min p.2 p.1)).attach.image fun d =>
        g (p.1 - d.1, p.2 - d.1)
          (Prod.Lex.left _ _ (by have hd := Finset.mem_Icc.mp d.2; omega))) ∪
      ((Finset.Icc 1 p.1).attach.image fun d =>
        g (p.1 - d.1, p.2 + d.1)
          (Prod.Lex.left _ _ (by have hd := Finset.mem_Icc.mp d.2; omega)))
  let aFix : ℕ × ℕ → ℕ :=
    wf.fix fun p g => sInf {v : ℕ | v ∉ forbSet p g}
  let a : ℕ → ℕ → ℕ := fun r c => aFix (c, r)
  refine ⟨a, fun r c => ?_⟩
  have ha : a r c = sInf {v : ℕ | v ∉ forbSet (c, r) (fun q _ => aFix q)} :=
    WellFounded.fix_eq wf _ (c, r)
  have hmem : ∀ v, v ∈ forbSet (c, r) (fun q _ => aFix q) ↔
      OMA.S_oeis_a317190.Forbidden a r c v := by
    intro v
    simp only [forbSet, OMA.S_oeis_a317190.Forbidden, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro (((⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
      · exact Or.inl ⟨s, hs, rfl⟩
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨d, by omega, by omega, by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨d, by omega, by omega, rfl⟩))
    · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨d, hd0, hdr, hdc, rfl⟩ | ⟨d, hd0, hdc, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨s, hs, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
      · exact Or.inl (Or.inr ⟨d, by omega, rfl⟩)
      · exact Or.inr ⟨d, by omega, rfl⟩
  have hset : {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} =
      {v : ℕ | v ∉ forbSet (c, r) (fun q _ => aFix q)} := by
    ext v
    exact (hmem v).not.symm
  have hne : {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v}.Nonempty := by
    rw [hset]
    exact Infinite.exists_notMem_finset _
  rw [hset] at hne
  rw [ha, hset]
  exact ⟨Nat.sInf_mem hne, fun _ hv => Nat.sInf_le hv⟩

private def inside (P : Finset (ℕ × ℕ)) (k : ℕ) :=
  P.filter (fun z => z.1 < k ∧ z.2 < k)

private def cross (P : Finset (ℕ × ℕ)) (k : ℕ) :=
  P.filter (fun z => (z.1 < k ∧ k ≤ z.2) ∨ (z.2 < k ∧ k ≤ z.1))

private def unused (P : Finset (ℕ × ℕ)) (N : ℕ) :=
  Finset.range N \ P.image (fun z => max z.1 z.2)

private lemma cover (P : Finset (ℕ × ℕ)) {k N : ℕ} (hk : k ≤ N) :
    k ≤ (unused P N).card + (inside P k).card := by
  classical
  have hsub : Finset.range k ⊆ unused P N ∪ (inside P k).image (fun z => max z.1 z.2) := by
    intro n hn
    have hn' := Finset.mem_range.mp hn
    by_cases h : n ∈ P.image (fun z => max z.1 z.2)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨z, Finset.mem_filter.mpr ⟨hz, max_lt_iff.mp hn'⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
  simpa only [Finset.card_range] using
    (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left Finset.card_image_le _))

private lemma cross_bound (P : Finset (ℕ × ℕ)) {k N : ℕ} (hk : k ≤ N)
    (hrow : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)))
    (hcol : Set.InjOn Prod.snd (P : Set (ℕ × ℕ))) :
    (cross P k).card ≤ 2 * (unused P N).card := by
  classical
  let A := P.filter (fun z => z.1 < k)
  let B := P.filter (fun z => z.2 < k)
  have ha : A.card ≤ k := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card_of_injOn Prod.fst (t := Finset.range k)
        (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
        (hrow.mono (Finset.filter_subset _ _)) : A.card ≤ _)
  have hb : B.card ≤ k := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card_of_injOn Prod.snd (t := Finset.range k)
        (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
        (hcol.mono (Finset.filter_subset _ _)) : B.card ≤ _)
  have hi : A ∩ B = inside P k := by ext z; simp [A,B,inside]; tauto
  have hu : cross P k ∪ inside P k = A ∪ B := by
    ext z
    simp only [A,B,cross,inside,Finset.mem_union,Finset.mem_filter]
    by_cases hz : z ∈ P
    · simp only [hz,true_and]; omega
    · simp [hz]
  have hd : Disjoint (cross P k) (inside P k) := by
    rw [Finset.disjoint_left]
    intro z hz hi'
    have hc := (Finset.mem_filter.mp hz).2
    have h := (Finset.mem_filter.mp hi').2
    omega
  have hu' := Finset.card_union_of_disjoint hd
  rw [hu] at hu'
  have hab := Finset.card_union_add_card_inter A B
  rw [hi] at hab
  have hc := cover P hk
  omega

/-- Among the first 4h indices at least 2h/7 are missed by the endpoints
max(r,c) of a nonattacking set of queens in the square. -/
theorem quarter_bound (P : Finset (ℕ × ℕ)) (h : ℕ)
    (hs : ∀ z ∈ P, z.1 < 4*h ∧ z.2 < 4*h)
    (hr : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)))
    (hc : Set.InjOn Prod.snd (P : Set (ℕ × ℕ)))
    (hd : Set.InjOn (fun z : ℕ × ℕ => (z.1 : ℤ) - z.2) (P : Set (ℕ × ℕ))) :
    2*h ≤ 7 * (unused P (4*h)).card := by
  classical
  let short := P.filter (fun z => z.1 < z.2+h ∧ z.2 < z.1+h)
  have hshort : short.card ≤ 2*h := by
    have hmap : ∀ z ∈ short, (z.1 : ℤ) - z.2 ∈ Finset.Ico (-(h:ℤ)) (h:ℤ) := by
      intro z hz
      have hh := (Finset.mem_filter.mp hz).2
      exact Finset.mem_Ico.mpr (by omega)
    have hcard := Finset.card_le_card_of_injOn _ hmap (hd.mono (Finset.filter_subset _ _))
    simp [Int.card_Ico] at hcard
    omega
  have hsub : P ⊆ short ∪ cross P h ∪ cross P (2*h) ∪ cross P (3*h) := by
    intro z hz
    obtain ⟨hx,hy⟩ := hs z hz
    simp only [short,cross,Finset.mem_union,Finset.mem_filter,hz,true_and]
    omega
  have hcap : P.card ≤ short.card + (cross P h).card +
      (cross P (2*h)).card + (cross P (3*h)).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right
      ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)) _))
  have c1 := cross_bound P (N := 4*h) (k := h) (by omega) hr hc
  have c2 := cross_bound P (N := 4*h) (k := 2*h) (by omega) hr hc
  have c3 := cross_bound P (N := 4*h) (k := 3*h) (by omega) hr hc
  have hcover := cover P (Nat.le_refl (4*h))
  have hinside : (inside P (4*h)).card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega


private def rookFree (a : ℕ → ℕ → ℕ) (v n : ℕ) : Prop :=
  ¬ (∃ i < n, a i n = v) ∧ ¬ (∃ j < n, a n j = v)

private def hit (a : ℕ → ℕ → ℕ) (v N : ℕ) : Prop := ∃ n < N, a n n = v

private def wing (a : ℕ → ℕ → ℕ) (v s n : ℕ) (moderate : Bool) : Prop :=
  rookFree a v n ∧ ∃ d ≤ n, s < d ∧ a (n+d) (n-d) = v ∧
    (if moderate then 3*d ≤ n else n < 3*d)

private noncomputable def countWing (a : ℕ → ℕ → ℕ) (v s : ℕ) (moderate : Bool) : ℕ := by
  classical
  exact ((Finset.range (56*s)).filter (fun n => wing a v s n moderate)).card

lemma col_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    {r₁ r₂ c : ℕ} (h : a r₁ c = a r₂ c) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hlt
  · exfalso
    exact (ha r₂ c).1 (Or.inl ⟨r₁, hlt, h⟩)
  · exact heq
  · exfalso
    exact (ha r₁ c).1 (Or.inl ⟨r₂, hlt, h.symm⟩)

lemma row_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    {r c₁ c₂ : ℕ} (h : a r c₁ = a r c₂) : c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | heq | hlt
  · exfalso
    exact (ha r c₂).1 (Or.inr (Or.inl ⟨c₁, hlt, h⟩))
  · exact heq
  · exfalso
    exact (ha r c₁).1 (Or.inr (Or.inl ⟨c₂, hlt, h.symm⟩))

lemma diag_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c))
    {r₁ c₁ r₂ c₂ : ℕ} (hd : r₁ + c₂ = r₂ + c₁) (h : a r₁ c₁ = a r₂ c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hlt
  · exfalso
    refine (ha r₂ c₂).1 (Or.inr (Or.inr (Or.inl ⟨r₂ - r₁, by omega, by omega, by omega, ?_⟩)))
    have hr : r₂ - (r₂ - r₁) = r₁ := by omega
    have hc : c₂ - (r₂ - r₁) = c₁ := by omega
    rw [hr, hc, h]
  · exact ⟨heq, by omega⟩
  · exfalso
    refine (ha r₁ c₁).1 (Or.inr (Or.inr (Or.inl ⟨r₁ - r₂, by omega, by omega, by omega, ?_⟩)))
    have hr : r₁ - (r₁ - r₂) = r₂ := by omega
    have hc : c₁ - (r₁ - r₂) = c₂ := by omega
    rw [hr, hc, h]

lemma main_diag_inj
    {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ OMA.S_oeis_a317190.Forbidden a r c v} (a r c)) :
    Function.Injective (fun n : ℕ => a n n) :=
  fun x y h => (diag_inj ha (add_comm x y) h).1

private def nearAttack (a : ℕ → ℕ → ℕ) (v s n : ℕ) : Prop :=
  ∃ d ∈ Finset.Icc 1 s, d ≤ n ∧ a (n+d) (n-d) = v

private lemma rook_free_count {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) (v h : ℕ) :
    2*h ≤ 7*((Finset.range (4*h)).filter (fun n => rookFree a v n)).card := by
  classical
  let I := Finset.range (4*h)
  let P := (I ×ˢ I).filter (fun z => z.1 ≠ z.2 ∧ a z.1 z.2 = v)
  have spec {z : ℕ × ℕ} : z ∈ P ↔ z.1 < 4*h ∧ z.2 < 4*h ∧ z.1 ≠ z.2 ∧ a z.1 z.2 = v := by
    simp [P,I,and_assoc]
  have hr : Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
    rintro ⟨r,c⟩ hp ⟨r',c'⟩ hq he
    change r = r' at he
    subst r'
    exact Prod.ext rfl (row_inj ha ((spec.mp hp).2.2.2.trans (spec.mp hq).2.2.2.symm))
  have hc : Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) := by
    rintro ⟨r,c⟩ hp ⟨r',c'⟩ hq he
    change c = c' at he
    subst c'
    exact Prod.ext (col_inj ha ((spec.mp hp).2.2.2.trans (spec.mp hq).2.2.2.symm)) rfl
  have hd : Set.InjOn (fun z : ℕ × ℕ => (z.1:ℤ)-z.2) (P : Set (ℕ × ℕ)) := by
    rintro ⟨r,c⟩ hp ⟨r',c'⟩ hq he
    change (r:ℤ)-c = (r':ℤ)-c' at he
    obtain ⟨hf,hs⟩ := diag_inj ha (r₁:=r) (c₁:=c) (r₂:=r') (c₂:=c') (by omega)
      ((spec.mp hp).2.2.2.trans (spec.mp hq).2.2.2.symm)
    exact Prod.ext hf hs
  have hout := quarter_bound P h (fun z hz => ⟨(spec.mp hz).1,(spec.mp hz).2.1⟩) hr hc hd
  change 2*h ≤ 7 * (I \ P.image (fun z => max z.1 z.2)).card at hout
  apply hout.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn,hnot⟩ := Finset.mem_sdiff.mp hn
  have hnr := Finset.mem_range.mp hn
  refine Finset.mem_filter.mpr ⟨hn, ?_, ?_⟩
  · rintro ⟨r,hrn,he⟩
    exact hnot (Finset.mem_image.mpr ⟨(r,n),spec.mpr ⟨by omega,hnr,by omega,he⟩,max_eq_right (by omega)⟩)
  · rintro ⟨c,hcn,he⟩
    exact hnot (Finset.mem_image.mpr ⟨(n,c),spec.mpr ⟨hnr,by omega,by omega,he⟩,max_eq_left (by omega)⟩)

/-- Count the four alternatives for an unblocked diagonal before its color appears. -/
private theorem count_obstruction {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) (v s : ℕ)
    (miss : ¬hit a v (56*s)) :
    let f := ((Finset.range (56*s)).filter (fun n => rookFree a v n)).card
    4*s ≤ f ∧ f ≤ v + s + countWing a v s true + countWing a v s false := by
  classical
  let I := Finset.range (56*s)
  let F := I.filter (fun n => rookFree a v n)
  let L := I.filter (fun n => a n n < v)
  let S := I.filter (fun n => nearAttack a v s n)
  let U := I.filter (fun n => wing a v s n true)
  let V := I.filter (fun n => wing a v s n false)
  have hF : 4*s ≤ F.card := by
    have hh := rook_free_count ha v (14*s)
    have hmul : 4*(14*s) = 56*s := by omega
    rw [hmul] at hh
    change 4*s ≤ ((Finset.range (56*s)).filter (fun n => rookFree a v n)).card
    omega
  have hL : L.card ≤ v := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card_of_injOn (fun n => a n n) (t := Finset.range v)
        (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
        (fun _ _ _ _ h => main_diag_inj ha h) : L.card ≤ _)
  have hw (n : ℕ) (hn : n ∈ S) : ∃ d ∈ Finset.Icc 1 s, d ≤ n ∧ a (n+d) (n-d) = v :=
    (Finset.mem_filter.mp hn).2
  choose d hd he using hw
  have hS : S.card ≤ s := by
    let dist (n : ℕ) : ℕ := if hn : n ∈ S then d n hn else 0
    have hmap (n : ℕ) (hn : n ∈ S) : dist n ∈ Finset.Icc 1 s := by simpa [dist,hn] using hd n hn
    have hinj : Set.InjOn dist (S : Set ℕ) := by
      intro n hn m hm hh
      change n ∈ S at hn
      change m ∈ S at hm
      simp only [dist,dif_pos hn,dif_pos hm] at hh
      obtain ⟨h₁,e₁⟩ := he n hn
      obtain ⟨h₂,e₂⟩ := he m hm
      obtain ⟨hr,_⟩ := diag_inj ha (by omega) (e₁.trans e₂.symm)
      omega
    simpa using Finset.card_le_card_of_injOn dist hmap hinj
  have hsub : F ⊆ L ∪ S ∪ U ∪ V := by
    intro n hn
    obtain ⟨hn,hfree⟩ := Finset.mem_filter.mp hn
    have hnr := Finset.mem_range.mp hn
    by_cases hlt : a n n < v
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hlt⟩)))
    have hne : a n n ≠ v := fun eq => miss ⟨n,hnr,eq⟩
    have hf : Forbidden a n n v := by by_contra ht; have := (ha n n).2 ht; omega
    rcases hf with ⟨i,hi,he⟩ | ⟨j,hj,he⟩ | ⟨d,hd,_,_,he⟩ | ⟨d,hd,hnd,he⟩
    · exact (hfree.1 ⟨i,hi,he⟩).elim
    · exact (hfree.2 ⟨j,hj,he⟩).elim
    · exact (miss ⟨n-d,by omega,he⟩).elim
    · by_cases hs : d ≤ s
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hn,d,Finset.mem_Icc.mpr ⟨hd,hs⟩,hnd,he⟩)))
      · by_cases hangle : 3*d ≤ n
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hn,hfree,d,hnd,by omega,he,hangle⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,hfree,d,hnd,by omega,he,by simpa using hangle⟩)
  have hcap : F.card ≤ L.card + S.card + U.card + V.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right
      ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)) _))
  change 4*s ≤ F.card ∧ F.card ≤ v + s + U.card + V.card
  omega


/-- A color-v queen in column c has row at most v+3c: each smaller
column contains at most one v-queen, which attacks at most three rows. -/
theorem row_ceiling {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c))
    {v r c : ℕ} (hval : a r c = v) : r ≤ v+3*c := by
  classical
  let g (j : ℕ) := if h : ∃ t, a t j = v then h.choose else 0
  have hg {t j : ℕ} (ht : a t j = v) : g j = t := by
    have hex : ∃ z, a z j = v := ⟨t,ht⟩
    simp only [g,dif_pos hex]
    exact col_inj ha (hex.choose_spec.trans ht.symm)
  let L := (Finset.range r).filter (fun i => a i c < v)
  let I := Finset.range c
  let A := I.image g
  let B := I.image (fun j => g j+(c-j))
  let C := I.image (fun j => g j-(c-j))
  have hl : L.card ≤ v := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card_of_injOn (fun i => a i c) (t := Finset.range v)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => col_inj ha h) : L.card ≤ _)
  have hsub : Finset.range r ⊆ L ∪ A ∪ B ∪ C := by
    intro i hi
    have hir := Finset.mem_range.mp hi
    by_cases hlt : a i c < v
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hlt⟩)))
    have hne : a i c ≠ v := fun eq => (Nat.ne_of_lt hir) (col_inj ha (eq.trans hval.symm))
    have hf : Forbidden a i c v := by by_contra ht; have := (ha i c).2 ht; omega
    rcases hf with ⟨t,hti,ht⟩ | ⟨j,hj,hjv⟩ | ⟨d,hd,hdi,hdc,hv⟩ | ⟨d,hd,hdc,hv⟩
    · have he := col_inj ha (ht.trans hval.symm)
      omega
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,hg hjv⟩)))
    · have he := hg hv
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c-d,Finset.mem_range.mpr (by omega),by omega⟩))
    · have he := hg hv
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨c-d,Finset.mem_range.mpr (by omega),by omega⟩)
  have ha' : A.card ≤ c := by simpa [A,I] using (Finset.card_image_le (s:=I) (f:=g))
  have hb : B.card ≤ c := by simpa [B,I] using (Finset.card_image_le (s:=I) (f:=fun j => g j+(c-j)))
  have hc : C.card ≤ c := by simpa [C,I] using (Finset.card_image_le (s:=I) (f:=fun j => g j-(c-j)))
  have hcap : (Finset.range r).card ≤ L.card + A.card + B.card + C.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right
      ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)) _))
  rw [Finset.card_range] at hcap
  omega


/-- A color missing from an initial diagonal must have this many distant
antidiagonal attackers at rook-free indices. -/
theorem long_attacks {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) (v s : ℕ)
    (miss : ¬hit a v (56*s)) :
    3*s ≤ v + countWing a v s true + countWing a v s false := by
  obtain ⟨hl,hu⟩ := count_obstruction ha v s miss
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317190.main := by
  classical
  intro h₁ h₂
  obtain ⟨a,ha⟩ := exists_array
  refine ⟨a,ha,main_diag_inj ha,?_⟩
  intro v
  by_contra miss
  obtain ⟨K,hK⟩ := h₂ a ha v
  obtain ⟨s,hs,hm⟩ := h₁ a ha v (max K (2*v+1))
  have hsK : K ≤ s := (le_max_left ..).trans hs
  have hsv : 2*v+1 ≤ s := (le_max_right ..).trans hs
  have hno : ¬hit a v (56*s) := fun ⟨n,_,h⟩ => miss ⟨n,h⟩
  obtain ⟨hl,hu⟩ := count_obstruction ha v s hno
  let I := Finset.range (56*s)
  let F := (I.filter (fun n => rookFree a v n)).card
  let W := (I.filter (fun n => ∃ d ≤ n, s < d ∧ a (n+d) (n-d) = v ∧ n < 3*d ∧ 4*d ≤ 2*n+v)).card
  have hmod : 2 * countWing a v s true ≤ F := by
    simpa [countWing, wing, rookFree, F, I] using hm
  have hw : countWing a v s false ≤ W := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn,_,d,hd,hs,he,hangle⟩ := Finset.mem_filter.mp hn
    have hb := row_ceiling ha he
    exact Finset.mem_filter.mpr ⟨hn,d,hd,hs,he,hangle,by omega⟩
  have hsteep : 2*W ≤ s := hK s hsK
  change 4*s ≤ F at hl
  change F ≤ v + s + countWing a v s true + countWing a v s false at hu
  omega

end OMA.R_oeis_a317190_R2
