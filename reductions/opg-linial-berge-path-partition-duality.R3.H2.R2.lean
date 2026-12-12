import OMAReductions.R_opg_linial_berge_path_partition_duality_R3
import Mathlib

/-!
Use the assignment matrix with weight one on arcs, zero on the diagonal,
and 1-k on all other pairs. Minimizing integral dual potentials and applying
Hall gives a tight permutation. Zero-slack vertices on the diagonal can be
colored using k colors. A tight assignment whose selected arcs admit a
strict ranking gives a path partition paid for by these vertices.
-/

namespace OMA.R_opg_linial_berge_path_partition_duality_R3_H2_R2

open Classical Finset OMA.S_opg_linial_berge_path_partition_duality

variable {V : Type}

/-- Integer assignment duality for a bounded-above weight matrix with zero
diagonal. If Hall fails in the tight graph, lowering the potentials on the
deficient rows and raising them on their neighbors strictly improves the dual. -/
lemma dual [Fintype V] (W : V → V → ℤ) (hd : ∀ u, W u u = 0)
    (hu : ∀ u v, W u v ≤ 1) :
    ∃ (a b : V → ℤ) (f : Equiv.Perm V),
      (∀ u v, W u v ≤ a u + b v) ∧ (∀ u, W u (f u) = a u + b (f u)) := by
  let P (n : ℕ) := ∃ a b : V → ℤ, (∀ u v, W u v ≤ a u + b v) ∧
    ∑ u, (a u + b u) = (n : ℤ)
  have he : ∃ n, P n := by
    refine ⟨Fintype.card V,fun _ => 1,fun _ => 0,?_,?_⟩
    · simpa only [add_zero] using hu
    · simp
  obtain ⟨a,b,hab,hsum⟩ := Nat.find_spec he
  let T (u) := univ.filter fun v => W u v = a u + b v
  have tight (u v) : v ∈ T u ↔ W u v = a u + b v := by simp [T]
  have hall (A : Finset V) : A.card ≤ (A.biUnion T).card := by
    by_contra! h
    let B := A.biUnion T
    let l (u) := a u - if u ∈ A then 1 else 0
    let r (v) := b v + if v ∈ B then 1 else 0
    have feas (u v) : W u v ≤ l u + r v := by
      have hle := hab u v
      have ht (hu : u ∈ A) (hv : v ∉ B) : W u v ≠ a u + b v :=
        fun heq => hv (mem_biUnion.mpr ⟨u,hu,(tight u v).mpr heq⟩)
      unfold l r
      split_ifs with h₁ h₂ h₂
      · omega
      · have := ht h₁ h₂
        omega
      · omega
      · omega
    let c := ∑ u, (l u + r u)
    have hpos : 0 ≤ c := sum_nonneg (fun u _ => (hd u).symm.le.trans (feas u u))
    have hc : P c.toNat := ⟨l,r,feas,(Int.toNat_of_nonneg hpos).symm⟩
    have hmin := Nat.find_min' he hc
    have heq : c = ∑ u, (a u + b u) - (A.card : ℤ) + B.card := by
      calc
        _ = ∑ u, ((a u + b u) - (if u ∈ A then 1 else 0) +
              (if u ∈ B then 1 else 0)) := by
              apply sum_congr rfl
              intro u _
              unfold l r
              ring
        _ = _ := by
          have ha : univ.filter (fun u => u ∈ A) = A := by ext; simp
          have hb : univ.filter (fun u => u ∈ B) = B := by ext; simp
          rw [sum_add_distrib,sum_sub_distrib,sum_boole,sum_boole,ha,hb]
    change B.card < A.card at h
    omega
  obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  exact ⟨a,b,e,hab,fun u => (tight _ _).mp (ht u)⟩

/-- The nonarc floor controls the range of column potentials on tight diagonal
vertices. Every arc between two such vertices strictly increases the potential. -/
lemma proper [Fintype V] [Nonempty V] (D : Digraph V) (k : ℕ) (hk : 0 < k)
    (a b : V → ℤ) (hd : ∀ u, 0 ≤ a u + b u)
    (floorBound : ∀ u v, 1 - (k : ℤ) ≤ a u + b v)
    (ha : ∀ u v, D.Adj u v → 1 ≤ a u + b v) :
    ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
      (Fintype.card V : ℤ) - ∑ u, (a u + b u) ≤ S.card := by
  let S := univ.filter (fun v => a v + b v = 0)
  have mem (v) : v ∈ S ↔ a v + b v = 0 := by simp [S]
  obtain ⟨x,_,hx⟩ := exists_min_image (univ : Finset V) b univ_nonempty
  have hr (v) (hv : v ∈ S) : (b v - b x).toNat < k := by
    have := floorBound v x
    have := (mem v).mp hv
    omega
  let c (v) : Fin k := if hv : v ∈ S then ⟨(b v - b x).toNat,hr v hv⟩ else ⟨0,hk⟩
  refine ⟨S,c,?_,?_⟩
  · intro u hu v hv huv heq
    have h := congrArg Fin.val heq
    simp only [c,dif_pos hu,dif_pos hv] at h
    have := hx u (mem_univ _)
    have := hx v (mem_univ _)
    have := ha u v huv
    have := (mem u).mp hu
    omega
  · have hl (u) (_ : u ∈ (univ : Finset V)) :
        1 ≤ a u + b u + (if u ∈ S then (1:ℤ) else 0) := by
      have := hd u
      split_ifs with h
      · omega
      · have : a u + b u ≠ 0 := fun h' => h ((mem u).mpr h')
        omega
    have h := sum_le_sum hl
    have hs : univ.filter (fun v => v ∈ S) = S := by ext; simp
    rw [sum_add_distrib,sum_boole,hs,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    omega

/-- Start at a least-ranked vertex of the remaining set and follow the
permutation until the first break. No edge from outside this path can enter
its first vertex, and injectivity excludes entry at all later positions. -/
lemma orbit (D : Digraph V) (f : Equiv.Perm V) (h : V → ℕ)
    (rank : ∀ u, D.Adj u (f u) → h u < h (f u))
    (A : Finset V) (ha : A.Nonempty)
    (closed : ∀ u ∈ A, D.Adj u (f u) → f u ∈ A) :
    ∃ (l : ℕ) (p : Fin (l+1) → V), IsDirectedPath D p ∧
      (∀ i : Fin l, f (p i.castSucc) = p i.succ) ∧
      (¬ D.Adj (p (Fin.last l)) (f (p (Fin.last l)))) ∧
      univ.image p ⊆ A ∧
      ∀ u ∈ A, D.Adj u (f u) → f u ∈ univ.image p → u ∈ univ.image p := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image A h ha
  let g (i : ℕ) := (f : V → V)^[i] x
  have step (i : ℕ) : g (i+1) = f (g i) := Function.iterate_succ_apply' _ _ _
  have bad : ∃ i, ¬ D.Adj (g i) (f (g i)) := by
    by_contra! hgood
    have grow (i : ℕ) : g i ∈ A ∧ i ≤ h (g i) := by
      induction i with
      | zero => exact ⟨hx,Nat.zero_le _⟩
      | succ i ih =>
        rw [step]
        have := rank _ (hgood i)
        exact ⟨closed _ ih.1 (hgood i),by omega⟩
    obtain ⟨z,_,hz⟩ := exists_max_image A h ha
    have ⟨hin,hb⟩ := grow (h z + 1)
    have := hz _ hin
    omega
  let l := Nat.find bad
  let p (i : Fin (l+1)) := g i.val
  have good (i : ℕ) (hi : i < l) : D.Adj (g i) (f (g i)) :=
    of_not_not (Nat.find_min bad hi)
  have link (i : Fin l) : f (p i.castSucc) = p i.succ := (step i.val).symm
  have hadj (i : Fin l) : D.Adj (p i.castSucc) (p i.succ) := by
    rw [← link]
    exact good i.val i.isLt
  have inc : StrictMono (fun i => h (p i)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    rw [← link]
    exact rank _ (good i.val i.isLt)
  have inj : Function.Injective p := fun i j he => inc.injective (congrArg h he)
  refine ⟨l,p,⟨inj,hadj⟩,link,Nat.find_spec bad,?_,?_⟩
  · have hin (i : ℕ) (hi : i ≤ l) : g i ∈ A := by
      induction i with
      | zero => exact hx
      | succ i ih =>
        rw [step]
        exact closed _ (ih (by omega)) (good i (by omega))
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact hin i.val (by omega)
  · intro u hu he hmem
    obtain ⟨i,_,hi⟩ := mem_image.mp hmem
    induction i using Fin.cases with
    | zero =>
      have heq : x = f u := hi
      exact ((rank u he).not_ge (heq ▸ hmin u hu)).elim
    | succ i =>
      have heq : p i.castSucc = u := f.injective ((link i).trans hi)
      exact mem_image.mpr ⟨_,mem_univ _,heq⟩

lemma remove_path (D : Digraph V) (f : Equiv.Perm V) (k : ℕ) (_hk : 0 < k)
    (C : V → ℤ) (hc : ∀ u, 0 ≤ C u)
    (tail : ∀ u, ¬ D.Adj u (f u) → C u = if f u = u then 1 else (k : ℤ))
    (l : ℕ) (p : Fin (l+1) → V) (hp : IsDirectedPath D p)
    (link : ∀ i : Fin l, f (p i.castSucc) = p i.succ)
    (hend : ¬ D.Adj (p (Fin.last l)) (f (p (Fin.last l)))) :
    (min (l+1) k : ℕ) ≤ ∑ v ∈ univ.image p, C v := by
  let z := p (Fin.last l)
  have hz : z ∈ univ.image p := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have he := tail z hend
  apply le_trans _ (single_le_sum (f := C) (fun u _ => hc u) hz)
  rw [he]
  split_ifs with h
  · have hl : l = 0 := by
      by_contra hn
      let i : Fin l := ⟨l-1,by omega⟩
      have hi : i.succ = Fin.last l := by
        apply Fin.ext
        simp only [i,Fin.val_succ,Fin.val_last]
        omega
      have heq : p i.castSucc = p (Fin.last l) := by
        apply f.injective
        rw [link,hi]
        exact h.symm
      have hh := hp.1 heq
      have := congrArg Fin.val hh
      simp only [i,Fin.val_castSucc,Fin.val_last] at this
      omega
    omega
  · omega

/-- Repeatedly remove a path from a forward-closed set. The cost of the
path is bounded by the charge on its last vertex. -/
lemma partition (D : Digraph V) (f : Equiv.Perm V) (h : V → ℕ)
    (rank : ∀ u, D.Adj u (f u) → h u < h (f u))
    (k : ℕ) (hk : 0 < k)
    (C : V → ℤ) (hc : ∀ u, 0 ≤ C u)
    (tail : ∀ u, ¬ D.Adj u (f u) → C u = if f u = u then 1 else (k : ℤ))
    (A : Finset V) (closed : ∀ u ∈ A, D.Adj u (f u) → f u ∈ A) :
    ∃ P : Finset (Σ l : ℕ, Fin (l+1) → V),
      (∀ q ∈ P, IsDirectedPath D q.2 ∧ univ.image q.2 ⊆ A) ∧
      (∀ u ∈ A, ∃! q, q ∈ P ∧ u ∈ univ.image q.2) ∧
      (∑ q ∈ P, ((min (q.1+1) k : ℕ) : ℤ)) ≤ ∑ u ∈ A, C u := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨l,p,hp,link,hend,sub,ent⟩ := orbit D f h rank A ha closed
      let T := univ.image p
      let q : Σ l : ℕ, Fin (l+1) → V := ⟨l,p⟩
      have ht : p 0 ∈ T := mem_image.mpr ⟨0,mem_univ _,rfl⟩
      have hlt : A \ T ⊂ A := by
        refine ⟨sdiff_subset,?_⟩
        intro hs
        exact (mem_sdiff.mp (hs (sub ht))).2 ht
      have hcl (u) (hu : u ∈ A \ T) (he : D.Adj u (f u)) : f u ∈ A \ T := by
        obtain ⟨hua,hut⟩ := mem_sdiff.mp hu
        exact mem_sdiff.mpr ⟨closed u hua he,fun hh => hut (ent u hua he hh)⟩
      obtain ⟨P,hP,hcover,hcost⟩ := ih _ hlt hcl
      have hn : q ∉ P := by
        intro hq
        exact (mem_sdiff.mp ((hP q hq).2 ht)).2 ht
      refine ⟨insert q P,?_,?_,?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl | hm
        · exact ⟨hp,sub⟩
        · exact ⟨(hP w hm).1,(hP w hm).2.trans sdiff_subset⟩
      · intro u hu
        by_cases hut : u ∈ T
        · refine ⟨q,⟨mem_insert_self _ _,hut⟩,?_⟩
          rintro w ⟨hw,hw'⟩
          exact (mem_insert.mp hw).resolve_right (fun hm =>
            (mem_sdiff.mp ((hP w hm).2 hw')).2 hut)
        · obtain ⟨w,⟨hw,hw'⟩,hwuniq⟩ := hcover u (mem_sdiff.mpr ⟨hu,hut⟩)
          refine ⟨w,⟨mem_insert_of_mem hw,hw'⟩,?_⟩
          rintro z ⟨hz,hz'⟩
          rcases mem_insert.mp hz with he|hm
          · subst z
            exact (hut hz').elim
          exact hwuniq z ⟨hm,hz'⟩
      · rw [sum_insert hn]
        have hpath := remove_path D f k hk C hc tail l p hp link hend
        have hsum : ∑ u ∈ A \ T, C u + ∑ u ∈ T, C u = ∑ u ∈ A, C u :=
          sum_sdiff (show T ⊆ A from sub)
        rw [← hsum,add_comm]
        exact add_le_add hcost hpath
    · rw [not_nonempty_iff_eq_empty.mp ha]
      exact ⟨∅,by simp⟩

lemma convert_paths [Fintype V] (D : Digraph V) (f : Equiv.Perm V) (h : V → ℕ)
    (rank : ∀ u, D.Adj u (f u) → h u < h (f u))
    (k : ℕ) (hk : 0 < k)
    (C : V → ℤ) (hc : ∀ u, 0 ≤ C u)
    (tail : ∀ u, ¬ D.Adj u (f u) → C u = if f u = u then 1 else (k : ℤ)) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ((∑ j, min (len j + 1) k : ℕ) : ℤ) ≤ ∑ v, C v := by
  obtain ⟨P,hP,hcover,hcost⟩ :=
    partition D f h rank k hk C hc tail univ (fun _ _ _ => mem_univ _)
  let N := Fintype.card P
  let e : Fin N ≃ P := (Fintype.equivFin P).symm
  let len (j : Fin N) := (e j).val.1
  let p (j : Fin N) : Fin (len j + 1) → V := (e j).val.2
  have hp (j) : IsDirectedPath D (p j) := (hP _ (e j).property).1
  refine ⟨N,len,p,hp,?_,?_⟩
  · intro v
    obtain ⟨q,⟨hq,hv⟩,huniq⟩ := hcover v (mem_univ _)
    obtain ⟨j,hj⟩ := e.surjective ⟨q,hq⟩
    have lift_mem (z : P) (h : z = ⟨q,hq⟩) : v ∈ univ.image z.val.2 := by
      subst z
      exact hv
    have hm : v ∈ univ.image (p j) := lift_mem (e j) hj
    obtain ⟨i,_,hi⟩ := mem_image.mp hm
    refine ⟨⟨j,i⟩,hi,?_⟩
    rintro ⟨j',i'⟩ heq
    have eq : (e j').val = q :=
      huniq _ ⟨(e j').property,mem_image.mpr ⟨i',mem_univ _,heq⟩⟩
    have hj' : j' = j := e.injective (by rw [hj]; exact Subtype.ext eq)
    subst j'
    have hi' : i' = i := (hp j).1 ((show p j i' = v from heq).trans hi.symm)
    subst i'
    rfl
  · rw [Nat.cast_sum]
    apply le_trans _ hcost
    apply le_of_eq
    refine sum_bij (fun j _ => (e j).val) (fun j _ => (e j).property)
      (fun i _ j _ he => e.injective (Subtype.ext he)) ?_ (fun _ _ => rfl)
    intro q hq
    obtain ⟨j,hj⟩ := e.surjective ⟨q,hq⟩
    exact ⟨j,mem_univ _,congrArg Subtype.val hj⟩

lemma assignment [Fintype V] (D : Digraph V) (hl : ∀ u, ¬ D.Adj u u)
    (k : ℕ) (hk : 0 < k) :
    ∃ (a b : V → ℤ) (f : Equiv.Perm V),
      (∀ u, 0 ≤ a u + b u) ∧
      (∀ u v, 1 - (k : ℤ) ≤ a u + b v) ∧
      (∀ u v, D.Adj u v → 1 ≤ a u + b v) ∧
      (∀ u, (if D.Adj u (f u) then (1:ℤ) else if f u = u then 0 else 1 - (k : ℤ)) =
        a u + b (f u)) := by
  let W (u v) := (if D.Adj u v then (1:ℤ) else if v = u then 0 else 1 - (k : ℤ))
  have hd (u) : W u u = 0 := by simp [W,hl u]
  have hu (u v) : W u v ≤ 1 := by unfold W; split_ifs <;> omega
  obtain ⟨a,b,f,hfeas,ht⟩ := dual W hd hu
  refine ⟨a,b,f,fun u => (hd u).symm.le.trans (hfeas u u),?_,?_,ht⟩
  · intro u v
    apply le_trans _ (hfeas u v)
    unfold W
    split_ifs <;> omega
  · intro u v huv
    simpa only [W,if_pos huv] using hfeas u v

lemma cost_bound [Fintype V] (D : Digraph V) (k : ℕ) (hk : 0 < k)
    (a b : V → ℤ) (f : Equiv.Perm V)
    (ht : (∀ u, (if D.Adj u (f u) then (1:ℤ) else if f u = u then 0 else 1 - (k : ℤ)) =
        a u + b (f u)))
    (h : V → ℕ) (rank : ∀ u, D.Adj u (f u) → h u < h (f u)) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ((∑ j, min (len j + 1) k : ℕ) : ℤ) ≤
        (Fintype.card V : ℤ) - ∑ u, (a u + b u) := by
  let C (u) := 1 - (a u + b (f u))
  have hc (u) : 0 ≤ C u := by
    unfold C
    rw [← ht]
    split_ifs <;> omega
  have tail (u) (hu : ¬ D.Adj u (f u)) :
      C u = if f u = u then 1 else (k : ℤ) := by
    unfold C
    rw [← ht,if_neg hu]
    split_ifs <;> omega
  have he : ∑ u, C u = (Fintype.card V : ℤ) - ∑ u, (a u + b u) := by
    unfold C
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib,
      sum_add_distrib,Equiv.sum_comp f b]
  rw [← he]
  exact convert_paths D f h rank k hk C hc tail

/-- Along a path the forward inequalities telescope. The nonarc floor
closes the sum from its last vertex to its first. -/
lemma path_sum (k l : ℕ) (a b : Fin (l+1) → ℤ)
    (hd : ∀ i, 0 ≤ a i + b i)
    (hf : 1 - (k : ℤ) ≤ a (Fin.last l) + b 0)
    (ha : ∀ i : Fin l, 1 ≤ a i.castSucc + b i.succ) :
    ((l+1 : ℕ) : ℤ) ≤ ((min (l+1) k : ℕ) : ℤ) + ∑ i, (a i + b i) := by
  have hn : 0 ≤ ∑ i, (a i + b i) := sum_nonneg (fun i _ => hd i)
  have he := sum_le_sum (s := univ) (fun i _ => ha i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_add_distrib] at he
  have hs : ((l : ℤ) + 1 - k) ≤ ∑ i, (a i + b i) := by
    rw [sum_add_distrib, Fin.sum_univ_castSucc a, Fin.sum_univ_succ b]
    linarith
  omega

/-- Converse to the ranking test. Every path partition provides a ranking
for which all feasible integral potentials certify its k-norm as an upper
bound on the number of vertices minus the total potential. -/
lemma combine [Fintype V] (D : Digraph V) (k N : ℕ)
    (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V)
    (hp : ∀ j, IsDirectedPath D (p j))
    (hcov : ∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) :
    ∃ h : V → ℕ, ∀ a b : V → ℤ, (∀ u, 0 ≤ a u + b u) →
      (∀ u v, 1 - (k : ℤ) ≤ a u + b v) →
      (∀ u v, D.Adj u v → h u < h v → 1 ≤ a u + b v) →
      (Fintype.card V : ℤ) - ∑ u, (a u + b u) ≤
        ((∑ j, min (len j + 1) k : ℕ) : ℤ) := by
  let X := Σ j, Fin (len j + 1)
  let g (x : X) := p x.1 x.2
  have hbij : Function.Bijective g := by
    constructor
    · intro x y heq
      obtain ⟨z,_,hz⟩ := hcov (g y)
      exact (hz x heq).trans (hz y rfl).symm
    · intro v
      exact (hcov v).exists
  let e : X ≃ V := Equiv.ofBijective g hbij
  let h (v) := (e.symm v).2.val
  have hpos (j) (i : Fin (len j + 1)) : h (p j i) = i.val := by
    change (e.symm (e ⟨j,i⟩)).2.val = i.val
    rw [e.symm_apply_apply]
  refine ⟨h,?_⟩
  intro a b hd hf ha
  have local_bound (j) :
      ((len j + 1 : ℕ) : ℤ) ≤ ((min (len j + 1) k : ℕ) : ℤ) +
      ∑ i, (a (p j i) + b (p j i)) := by
    apply path_sum k (len j) (fun i => a (p j i)) (fun i => b (p j i))
      (fun i => hd _) (hf _ _)
    intro i
    apply ha _ _ ((hp j).2 i)
    rw [hpos,hpos]
    exact Nat.lt_succ_self _
  have he := sum_le_sum (s := univ) (fun j _ => local_bound j)
  rw [sum_add_distrib] at he
  have hs : ∑ j, ∑ i, (a (p j i) + b (p j i)) = ∑ u, (a u + b u) := by
    rw [← Equiv.sum_comp e (fun v => a v + b v)]
    exact (Fintype.sum_sigma (fun x : X => a (g x) + b (g x))).symm
  have hc : ∑ j, (len j + 1) = Fintype.card V := by
    rw [← Fintype.card_congr e]
    unfold X
    rw [Fintype.card_sigma]
    simp
  rw [hs,← Nat.cast_sum,← Nat.cast_sum,hc] at he
  omega

/-- For any ranking, integer potentials for the forward arcs certify a
partition of the graph with bounded k-norm. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V) (k : ℕ), 0 < k → ∀ h : V → ℕ,
    ∃ a b : V → ℤ,
      (∀ u, 0 ≤ a u + b u) ∧
      (∀ u v, 1 - (k : ℤ) ≤ a u + b v) ∧
      (∀ u v, D.Adj u v → h u < h v → 1 ≤ a u + b v) ∧
      ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ((∑ j, min (len j + 1) k : ℕ) : ℤ) ≤
        (Fintype.card V : ℤ) - ∑ u, (a u + b u)

/-- Remaining rank and coloring problem. Every tight permutation for the
full graph must have a directed cycle among its selected arcs. Find a
ranking whose forward-arc potentials all cover the omitted vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V), (∀ v, ¬ D.Adj v v) →
    (∀ u v, D.Adj u v → ¬ D.Adj v u) → ∀ k : ℕ, 2 ≤ k → k < Fintype.card V →
    (¬ ∃ (l : ℕ) (q : Fin (l + 1) → V), IsDirectedPath D q ∧ l + 1 = Fintype.card V) →
    (¬ ∃ c : V → Fin k, ∀ u v, (D.Adj u v ∨ D.Adj v u) → c u ≠ c v) →
    (∀ (a b : V → ℤ) (f : Equiv.Perm V),
      (∀ u, 0 ≤ a u + b u) →
      (∀ u v, 1 - (k : ℤ) ≤ a u + b v) →
      (∀ u v, D.Adj u v → 1 ≤ a u + b v) →
      (∀ u, (if D.Adj u (f u) then (1:ℤ) else if f u = u then 0 else 1 - (k : ℤ)) =
        a u + b (f u)) →
      ∀ h : V → ℕ, ∃ u, D.Adj u (f u) ∧ h (f u) ≤ h u) →
    ∃ (h : V → ℕ) (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
      ∀ a b : V → ℤ, (∀ u, 0 ≤ a u + b u) →
        (∀ u v, 1 - (k : ℤ) ≤ a u + b v) →
        (∀ u v, D.Adj u v → h u < h v → 1 ≤ a u + b v) →
        (Fintype.card V : ℤ) - ∑ u, (a u + b u) ≤ S.card

theorem solved : H1 := by
  intro V _ D k hk h
  let G : Digraph V := ⟨fun u v => D.Adj u v ∧ h u < h v⟩
  have hl (u) : ¬ G.Adj u u := fun hu => (lt_irrefl _ hu.2)
  obtain ⟨a,b,f,hd,hf,ha,ht⟩ := assignment G hl k hk
  obtain ⟨N,len,p,hp,hcov,hcost⟩ := cost_bound G k hk a b f ht h (fun _ hu => hu.2)
  refine ⟨a,b,hd,hf,fun u v huv hu => ha u v ⟨huv,hu⟩,N,len,p,?_,hcov,hcost⟩
  exact fun j => ⟨(hp j).1,fun i => ((hp j).2 i).1⟩

/-- The order test is an exact characterization, including for digraphs
that have directed cycles. The reverse implication uses the path extraction
statement proved above, the forward implication only needs telescoping. -/
theorem rank_iff [Fintype V] (D : Digraph V) (k : ℕ) (hk : 0 < k) :
    (∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card) ↔
    (∃ (h : V → ℕ) (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
      ∀ a b : V → ℤ, (∀ u, 0 ≤ a u + b u) →
        (∀ u v, 1 - (k : ℤ) ≤ a u + b v) →
        (∀ u v, D.Adj u v → h u < h v → 1 ≤ a u + b v) →
        (Fintype.card V : ℤ) - ∑ u, (a u + b u) ≤ S.card) := by
  constructor
  · rintro ⟨N,len,p,hp,hcov,S,c,hc,hsize⟩
    obtain ⟨h,hpot⟩ := combine D k N len p hp hcov
    refine ⟨h,S,c,hc,?_⟩
    intro a b hd hf ha
    exact (hpot a b hd hf ha).trans (by exact_mod_cast hsize)
  · rintro ⟨h,S,c,hc,hpot⟩
    obtain ⟨a,b,hd,hf,ha,N,len,p,hp,hcov,hcost⟩ := solved V D k hk h
    refine ⟨N,len,p,hp,hcov,S,c,hc,?_⟩
    exact_mod_cast hcost.trans (hpot a b hd hf ha)

/-- Linial's inequality for digraphs with a topological numbering. -/
theorem acyclic [Fintype V] [Nonempty V] (D : Digraph V) (k : ℕ) (hk : 0 < k)
    (h : V → ℕ) (rank : ∀ u v, D.Adj u v → h u < h v) :
    ∃ (N : ℕ) (len : Fin N → ℕ) (p : ∀ j, Fin (len j + 1) → V),
      (∀ j, IsDirectedPath D (p j)) ∧
      (∀ v, ∃! x : (Σ j, Fin (len j + 1)), p x.1 x.2 = v) ∧
      ∃ (S : Finset V) (c : V → Fin k), IsProperOn D S c ∧
        ∑ j, min (len j + 1) k ≤ S.card := by
  obtain ⟨a,b,hd,hf,ha,N,len,p,hp,hcov,hcost⟩ := solved V D k hk h
  obtain ⟨S,c,hc,hsize⟩ := proper D k hk a b hd hf
    (fun u v huv => ha u v huv (rank u v huv))
  refine ⟨N,len,p,hp,hcov,S,c,hc,?_⟩
  exact_mod_cast hcost.trans hsize

theorem main : H1 → H2 → OMA.R_opg_linial_berge_path_partition_duality_R3.H2 := by
  intro h₁ h₂ V _ D hl hor k hk hn hh hc
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases easy : ∃ (a b : V → ℤ) (f : Equiv.Perm V),
      (∀ u, 0 ≤ a u + b u) ∧
      (∀ u v, 1 - (k : ℤ) ≤ a u + b v) ∧
      (∀ u v, D.Adj u v → 1 ≤ a u + b v) ∧
      (∀ u, (if D.Adj u (f u) then (1:ℤ) else if f u = u then 0 else 1 - (k : ℤ)) =
        a u + b (f u)) ∧
      ∃ h : V → ℕ, ∀ u, D.Adj u (f u) → h u < h (f u)
  · obtain ⟨a,b,f,hd,hf,ha,ht,h,rank⟩ := easy
    obtain ⟨N,len,p,hp,hcov,hcost⟩ := cost_bound D k (by omega) a b f ht h rank
    obtain ⟨S,c,hc,hsize⟩ := proper D k (by omega) a b hd hf ha
    refine ⟨N,len,p,hp,hcov,S,c,hc,?_⟩
    exact_mod_cast hcost.trans hsize
  · have obstruct (a b : V → ℤ) (f : Equiv.Perm V)
        (hd : ∀ u, 0 ≤ a u + b u)
        (hf : ∀ u v, 1 - (k : ℤ) ≤ a u + b v)
        (ha : ∀ u v, D.Adj u v → 1 ≤ a u + b v)
        (ht : (∀ u, (if D.Adj u (f u) then (1:ℤ) else if f u = u then 0 else 1 - (k : ℤ)) =
        a u + b (f u)))
        (h : V → ℕ) : ∃ u, D.Adj u (f u) ∧ h (f u) ≤ h u := by
      by_contra! hcon
      exact easy ⟨a,b,f,hd,hf,ha,ht,h,hcon⟩
    obtain ⟨h,S,c,hc',hpot⟩ := h₂ V D hl hor k hk hn hh hc obstruct
    obtain ⟨a,b,hd,hf,ha,N,len,p,hp,hcov,hcost⟩ := h₁ V D k (by omega) h
    refine ⟨N,len,p,hp,hcov,S,c,hc',?_⟩
    exact_mod_cast hcost.trans (hpot a b hd hf ha)

end OMA.R_opg_linial_berge_path_partition_duality_R3_H2_R2
