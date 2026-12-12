import OMAReductions.R_gillibert_fair_traversal_R1_H2_R2
import Mathlib

/-!
Quantitative integer separation by coordinate elimination.
This turns the search for a multiset into a finite family of
single-path questions with integer weights.
-/

namespace OMA.R_gillibert_fair_traversal_R1_H2_R2_H2_R1
open Classical Finset SimpleGraph OMA.S_gillibert_fair_traversal

variable {E : Type}

/-- Lift a strict separator through one eliminated coordinate. Choose a
positive row with maximal ratio and move one integer step beyond it. -/
lemma pivot (S : Finset E) (x u : E → ℤ) (B D : ℤ)
    (hb : 1 ≤ B) (hd : 0 ≤ D)
    (bx : ∀ i ∈ S, |x i| ≤ B) (bu : ∀ i ∈ S, |u i| ≤ D)
    (hz : ∀ i ∈ S, x i = 0 → u i < 0)
    (pair : ∀ p ∈ S, ∀ q ∈ S, 0 < x p → x q < 0 →
      (-x q) * u p + x p * u q < 0) :
    ∃ a b : ℤ, 1 ≤ a ∧ a ≤ (B+1)*B ∧ |b| ≤ (B+1)*(D+1) ∧
      ∀ i ∈ S, a*u i + b*x i < 0 := by
  let T := S.filter fun p => 0 < x p
  by_cases hn : T.Nonempty
  · obtain ⟨p,hp,best⟩ := T.exists_max_image (fun i => (u i : ℚ) / x i) hn
    obtain ⟨hs,hp⟩ := mem_filter.mp hp
    have hu := abs_le.mp (bu p hs)
    have hxp := abs_le.mp (bx p hs)
    refine ⟨(B+1)*x p,-((B+1)*u p)-1,?_,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    · rw [abs_le]
      constructor <;> nlinarith
    intro i hi
    have hx := abs_le.mp (bx i hi)
    rcases lt_trichotomy (x i) 0 with h|h|h
    · have h' : (-x i)*u p + x p*u i ≤ -1 := by
        have := pair p hs i hi hp h
        omega
      nlinarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ B+1 by omega),hx.1]
    · rw [h,mul_zero,add_zero]
      exact mul_neg_of_pos_of_neg (by positivity) (hz i hi h)
    · have hr : u i*x p ≤ u p*x i := by
        have hh := best i (mem_filter.mpr ⟨hi,h⟩)
        rw [div_le_div_iff₀ (by exact_mod_cast h) (by exact_mod_cast hp)] at hh
        exact_mod_cast hh
      nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ B+1 by omega),h]
  · refine ⟨1,D+1,le_rfl,by nlinarith,?_,?_⟩
    · rw [abs_of_nonneg (by omega : 0 ≤ D+1)]
      nlinarith
    intro i hi
    have h : x i ≤ 0 := le_of_not_gt (fun h => hn ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
    rcases h.eq_or_lt with h|h
    · simpa [h] using hz i hi h
    · have hu := abs_le.mp (bu i hi)
      have hi' : x i ≤ -1 := by omega
      nlinarith

lemma bound (n : ℕ) (B : ℤ) (hb : 1 ≤ B) :
    (((n:ℤ)+3)*(B+1))^2 * ((((n:ℤ)+2)*(2*B*B+1))^(4^n:ℕ)) ≤
    (((n:ℤ)+3)*(B+1))^(4^(n+1):ℕ) := by
  let K := ((n:ℤ)+3)*(B+1)
  have h : ((n:ℤ)+2)*(2*B*B+1) ≤ K^2 := by
    calc
      _ ≤ ((n:ℤ)+2)*(2*(B+1)^2) := by gcongr; nlinarith
      _ = (2*((n:ℤ)+2))*(B+1)^2 := by ring
      _ ≤ ((n:ℤ)+3)^2*(B+1)^2 := by gcongr; nlinarith
      _ = _ := by unfold K; ring
  calc
    _ ≤ K^2*(K^2)^(4^n:ℕ) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (sq_nonneg _)
    _ = K^(2+2*(4^n):ℕ) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (show 1 ≤ K by unfold K; nlinarith)
      rw [pow_succ]
      have h' : 0 < 4^n := by positivity
      omega

lemma scale {P : (E → ℤ) → Prop}
    (add : ∀ x y, P x → P y → P (fun e => x e+y e))
    (x : E → ℤ) (hx : P x) (m : ℤ) (hm : 0 < m) :
    P (fun e => m*x e) := by
  lift m to ℕ using hm.le
  induction m with
  | zero => simp at hm
  | succ n ih =>
    cases n with
    | zero => simpa using hx
    | succ k =>
      have h := add _ _ (ih (by positivity)) hx
      simpa only [Nat.cast_succ,add_mul,one_mul] using h

/- Eliminate an edge by taking all opposite-sign pairs. The new
coordinates grow at most quadratically at each projection. -/
set_option maxHeartbeats 1800000 in
lemma separate (T : Finset E) (P : (E → ℤ) → Prop)
    (add : ∀ x y, P x → P y → P (fun e => x e+y e))
    (no : ∀ x, P x → (∀ e ∈ T, x e = 0) → False)
    (S : Finset (E → ℤ)) (rows : ∀ x ∈ S, P x)
    (B : ℤ) (hb : 1 ≤ B) (bx : ∀ x ∈ S, ∀ e ∈ T, |x e| ≤ B) :
    ∃ w : E → ℤ, (∀ e ∈ T, |w e| ≤ (((T.card:ℤ)+2)*(B+1))^(4^T.card:ℕ)) ∧
      ∀ x ∈ S, (∑ e ∈ T, w e * x e) < 0 := by
  induction T using Finset.induction_on generalizing P S B with
  | empty =>
    exact ⟨fun _ => 0,by simp,fun x hx => (no x (rows x hx) (by simp)).elim⟩
  | @insert c T hc ih =>
    let mix := fun p : (E → ℤ) × (E → ℤ) => fun e =>
      (-p.2 c)*p.1 e + p.1 c*p.2 e
    let pair := (S.filter fun x => 0 < x c) ×ˢ (S.filter fun x => x c < 0)
    let R := (S.filter fun x => x c = 0) ∪ pair.image mix
    let Q := fun x => P x ∧ x c = 0
    have r : ∀ x ∈ R, Q x ∧ ∀ e ∈ T, |x e| ≤ 2*B*B := by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨hx,hz⟩ := mem_filter.mp hx
        exact ⟨⟨rows x hx,hz⟩,fun e he =>
          le_trans (bx x hx e (mem_insert_of_mem he)) (by nlinarith)⟩
      obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hx
      obtain ⟨hp,hq⟩ := mem_product.mp h
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨hq,hq'⟩ := mem_filter.mp hq
      refine ⟨⟨add _ _ (scale add p (rows p hp) (-q c) (by simpa using hq'))
        (scale add q (rows q hq) (p c) hp'),by dsimp [mix];ring⟩,?_⟩
      intro e he
      dsimp [mix]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul,abs_mul,abs_neg]
      calc
        _ ≤ B*B+B*B := add_le_add
          (mul_le_mul (bx _ hq c (mem_insert_self ..)) (bx _ hp e (mem_insert_of_mem he))
            (abs_nonneg _) (by omega))
          (mul_le_mul (bx _ hp c (mem_insert_self ..)) (bx _ hq e (mem_insert_of_mem he))
            (abs_nonneg _) (by omega))
        _ = _ := by ring
    obtain ⟨w,hw,sw⟩ := ih Q (fun x y hx hy =>
      ⟨add x y hx.1 hy.1,by simp only [hx.2,hy.2,add_zero]⟩)
      (fun x hx h => no x hx.1 (by simpa [hx.2] using And.intro hx.2 h))
      R (fun x hx => (r x hx).1) (2*B*B) (by nlinarith) (fun x hx => (r x hx).2)
    let L := (((T.card:ℤ)+2)*(2*B*B+1))^(4^T.card:ℕ)
    let K := ((T.card:ℤ)+3)*(B+1)
    have hL : 1 ≤ L := one_le_pow₀ (by nlinarith [show 0 ≤ (T.card:ℤ)*(2*B*B) by positivity])
    let u := fun x : E → ℤ => ∑ e ∈ T, w e*x e
    have hu : ∀ x ∈ S, |u x| ≤ (T.card:ℤ)*L*B := by
      intro x hx
      refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
      calc
        _ ≤ ∑ _e ∈ T, L*B := by
          refine sum_le_sum fun e he => ?_
          rw [abs_mul]
          exact mul_le_mul (hw e he) (bx x hx e (mem_insert_of_mem he))
            (abs_nonneg _) (by omega)
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    have hn : ∀ p ∈ S, ∀ q ∈ S, 0 < p c → q c < 0 →
        (-q c)*u p + p c*u q < 0 := by
      intro p hp q hq ap aq
      have hh := sw (mix (p,q)) (mem_union_right _ (mem_image.mpr
        ⟨(p,q),mem_product.mpr ⟨mem_filter.mpr ⟨hp,ap⟩,mem_filter.mpr ⟨hq,aq⟩⟩,rfl⟩))
      unfold u
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      refine lt_of_eq_of_lt (sum_congr rfl ?_) hh
      intro e _
      dsimp [mix]
      ring
    obtain ⟨a,b,ha,ha',hb',hs⟩ := pivot S (fun x => x c) u B ((T.card:ℤ)*L*B)
      hb (by positivity) (fun x hx => bx x hx c (mem_insert_self ..)) hu
      (fun x hx hz => sw x (mem_union_left _ (mem_filter.mpr ⟨hx,hz⟩))) hn
    refine ⟨fun e => if e = c then b else a*w e,?_,?_⟩
    · intro e he
      rw [card_insert_of_notMem hc,Nat.cast_succ,show (T.card:ℤ)+1+2=T.card+3 by ring]
      refine le_trans ?_ (bound T.card B hb)
      have hcap : (B+1)*((T.card:ℤ)+1)* (B+1) ≤ K^2 := by
        unfold K
        nlinarith only [mul_le_mul_of_nonneg_right
          (show (T.card:ℤ)+1 ≤ (T.card+3:ℤ)^2 by nlinarith) (sq_nonneg (B+1))]
      dsimp only
      split
      · apply le_trans hb'
        calc
          _ ≤ (B+1)*(((T.card:ℤ)+1)*(B+1)*L) := by
            gcongr
            nlinarith only [hL,show 0 ≤ (T.card:ℤ)*L by positivity,show 0 ≤ B*L by positivity]
          _ ≤ K^2*L := by
            rw [←mul_assoc,←mul_assoc]
            exact mul_le_mul_of_nonneg_right hcap (by omega)
      · rename_i h
        rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ a)]
        exact mul_le_mul (ha'.trans (le_trans (by nlinarith [show 0 ≤ (T.card:ℤ)*(B+1)^2 by positivity]) hcap))
          (hw e ((mem_insert.mp he).resolve_left h)) (abs_nonneg _) (sq_nonneg K)
    · intro x hx
      dsimp only
      rw [sum_insert hc,if_pos rfl,add_comm]
      refine lt_of_eq_of_lt ?_ (hs x hx)
      unfold u
      rw [Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun e he => ?_
      rw [if_neg (show e ≠ c from fun h => hc (h ▸ he)),mul_assoc]



/-- Edge incidence vectors and the negative all-ones vector generate
a nonempty zero sum whenever there is no short strict integer separator. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → 2 ≤ Fintype.card V →
    (∀ w : Sym2 V → ℤ,
      (∀ e ∈ G.edgeSet, |w e| ≤ (((G.edgeFinset.card:ℤ)+2)*2)^(4^G.edgeFinset.card:ℕ)) →
      0 < ∑ e ∈ G.edgeFinset, w e →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian ∧
        0 ≤ ∑ e ∈ G.edgeFinset, if e ∈ p.edges then w e else 0) →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

set_option maxHeartbeats 1600000 in
theorem dual : H1 := by
  intro V _ _ G hc hn hw
  have hedge : G.edgeSet.Nonempty := by
    have hh := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at hh
    have : 0 < Nat.card G.edgeSet := by omega
    exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp this).1
  let Path := {p : Σ a b : V, G.Walk a b // p.2.2.IsHamiltonian}
  let P := fun x : Sym2 V → ℤ => ∃ r k : ℕ, 0 < r+k ∧ ∃ f : Fin r → Path,
    ∀ e ∈ G.edgeSet, x e =
      ((univ.filter fun i => e ∈ (f i).val.2.2.edges).card:ℤ) - k
  have add : ∀ x y, P x → P y → P (fun e => x e+y e) := by
    rintro x y ⟨r,k,h,f,hf⟩ ⟨s,j,h',g,hg⟩
    refine ⟨r+s,k+j,by omega,Fin.append f g,?_⟩
    intro e he
    dsimp only
    let mark : Path → ℕ := fun p => if e ∈ p.val.2.2.edges then 1 else 0
    have H {n : ℕ} (u : Fin n → Path) :
        (univ.filter fun i => e ∈ (u i).val.2.2.edges).card = ∑ i, mark (u i) := by
      rw [card_filter]
    rw [hf e he,hg e he,H f,H g,H (Fin.append f g),Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Nat.cast_add]
    ring
  by_contra hf
  have no : ∀ x, P x → (∀ e ∈ G.edgeFinset, x e = 0) → False := by
    rintro x ⟨r,k,h,f,he⟩ hx
    have hd (e) (ha : e ∈ G.edgeSet) :
        (univ.filter fun i => e ∈ (f i).val.2.2.edges).card = k := by
      have hh := he e ha
      rw [hx e (mem_edgeFinset.mpr ha)] at hh
      omega
    have hr : 0 < r := by
      obtain ⟨e,ha⟩ := hedge
      have hu := hd e ha
      have hle := card_le_univ (univ.filter fun i => e ∈ (f i).val.2.2.edges)
      rw [Fintype.card_fin] at hle
      omega
    have hk : 0 < k := by
      let i := (⟨0,hr⟩ : Fin r)
      have hl : 0 < (f i).val.2.2.edges.length := by
        rw [Walk.length_edges,(f i).property.length_eq]
        omega
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hl)
      rw [←hd e ((f i).val.2.2.edges_subset_edgeSet he)]
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    exact hf ⟨r,k,hr,hk,fun i => (f i).val.1,fun i => (f i).val.2.1,
      fun i => (f i).val.2.2,fun i => (f i).property,hd⟩
  let U := (univ : Finset (Finset (Sym2 V))).filter
    (fun t => ∃ p : Path, p.val.2.2.edges.toFinset = t)
  let inc := fun (t : Finset (Sym2 V)) e => if e ∈ t then (1:ℤ) else 0
  let S := insert (fun _ => (-1:ℤ)) (U.image inc)
  have rows : ∀ x ∈ S, P x := by
    intro x h
    rcases mem_insert.mp h with rfl|hs
    · exact ⟨0,1,by decide,Fin.elim0,by simp⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨p,rfl⟩ := (mem_filter.mp ht).2
    refine ⟨1,0,by decide,fun _ => p,?_⟩
    intro e _
    by_cases h : e ∈ p.val.2.2.edges <;> simp [inc,h]
  have bx : ∀ x ∈ S, ∀ e ∈ G.edgeFinset, |x e| ≤ 1 := by
    intro x h e _
    rcases mem_insert.mp h with rfl|hs
    · simp
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    unfold inc
    split <;> simp
  obtain ⟨w,hw',hs⟩ := separate G.edgeFinset P add no S rows 1 le_rfl bx
  have ht := hs _ (mem_insert_self ..)
  simp only [mul_neg,mul_one,sum_neg_distrib,neg_neg_iff_pos] at ht
  obtain ⟨a,b,p,hp,h⟩ := hw w (fun e he => hw' e (mem_edgeFinset.mpr he)) ht
  have hm : p.edges.toFinset ∈ U :=
    mem_filter.mpr ⟨mem_univ _,⟨⟨⟨a,b,p⟩,hp⟩,rfl⟩⟩
  have hh := hs (inc p.edges.toFinset) (mem_insert_of_mem (mem_image_of_mem _ hm))
  exact h.not_gt (by simpa only [inc,List.mem_toFinset,mul_ite,mul_one,mul_zero] using hh)

/-- Reindex an edge sum by a graph automorphism. -/
lemma sum_auto {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (φ : G ≃g G) (f : Sym2 V → ℤ) :
    (∑ e ∈ G.edgeFinset, f (Sym2.map φ e)) = ∑ e ∈ G.edgeFinset, f e := by
  refine sum_nbij' (Sym2.map φ) (Sym2.map φ.symm) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    exact mem_edgeFinset.mpr (φ.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp he))
  · intro e he
    exact mem_edgeFinset.mpr (φ.symm.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp he))
  · intro e _
    rw [Sym2.map_map,show ⇑φ.symm ∘ ⇑φ = id from funext φ.left_inv,Sym2.map_id]
    rfl
  · intro e _
    rw [Sym2.map_map,show ⇑φ ∘ ⇑φ.symm = id from funext φ.right_inv,Sym2.map_id]
    rfl

lemma weight_auto {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (φ : G ≃g G) (w : Sym2 V → ℤ) {a b : V} (p : G.Walk a b) :
    (∑ e ∈ G.edgeFinset, if e ∈ p.edges then w (Sym2.map φ e) else 0) =
    ∑ e ∈ G.edgeFinset, if e ∈ (p.map φ.toHom).edges then w e else 0 := by
  rw [← sum_auto G φ (fun e => if e ∈ (p.map φ.toHom).edges then w e else 0)]
  refine sum_congr rfl fun e _ => ?_
  have h : Sym2.map φ e ∈ (p.map φ.toHom).edges ↔ e ∈ p.edges := by
    rw [Walk.edges_map,List.mem_map]
    exact ⟨fun ⟨x,hx,h⟩ => (Sym2.map.injective φ.injective h) ▸ hx,fun h => ⟨e,h,rfl⟩⟩
  simp only [h]

set_option maxHeartbeats 1500000 in
lemma invariant {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℤ) (B : ℤ)
    (hw : ∀ e ∈ G.edgeSet, |w e| ≤ B)
    (ht : 0 < ∑ e ∈ G.edgeFinset, w e)
    (bad : ∀ (a b : V) (p : G.Walk a b), p.IsHamiltonian →
      (∑ e ∈ G.edgeFinset, if e ∈ p.edges then w e else 0) < 0) :
    ∃ z : Sym2 V → ℤ,
      (∀ φ : G ≃g G, ∀ e, z (Sym2.map φ e) = z e) ∧
      (∀ e ∈ G.edgeSet, |z e| ≤ 2*G.edgeFinset.card*Nat.card (G ≃g G)*B) ∧
      (∑ e ∈ G.edgeFinset, z e) = 0 ∧
      ∀ (a b : V) (p : G.Walk a b), p.IsHamiltonian →
        (∑ e ∈ G.edgeFinset, if e ∈ p.edges then z e else 0) < 0 := by
  let _ : Fintype (G ≃g G) := Fintype.ofInjective
    (fun φ : G ≃g G => (φ : V → V)) (fun _ _ h => RelIso.ext (congrFun h))
  let A := fun e => ∑ φ : G ≃g G, w (Sym2.map φ e)
  let m := (G.edgeFinset.card : ℤ)
  let d := ∑ e ∈ G.edgeFinset, A e
  have hn : (univ : Finset (G ≃g G)).Nonempty := ⟨Iso.refl,mem_univ _⟩
  have hd : 0 < d := by
    unfold d A
    rw [sum_comm]
    exact sum_pos (fun φ _ => by rw [sum_auto G φ w]; exact ht) hn
  have hA (e) (he : e ∈ G.edgeSet) : |A e| ≤ (Nat.card (G ≃g G):ℤ)*B := by
    refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
    calc
      _ ≤ ∑ _φ : G ≃g G, B := sum_le_sum fun φ _ => hw _ (φ.map_mem_edgeSet_iff.mpr he)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card]
  refine ⟨fun e => m*A e-d,?_,?_,?_,?_⟩
  · intro φ e
    have q : A (Sym2.map φ e) = A e := by
      unfold A
      refine sum_nbij' (fun ψ : G ≃g G => ψ.comp φ) (fun ψ : G ≃g G => ψ.comp φ.symm)
        (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro ψ _
        apply RelIso.ext
        intro x
        exact congrArg ψ (φ.right_inv x)
      · intro ψ _
        apply RelIso.ext
        intro x
        exact congrArg ψ (φ.left_inv x)
      · intro ψ _
        rw [Sym2.map_map]
        rfl
    simp only [q]
  · intro e he
    have hm : 0 ≤ m := by unfold m; positivity
    have hb : |d| ≤ m*((Nat.card (G ≃g G):ℤ)*B) := by
      refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
      calc
        _ ≤ ∑ _e ∈ G.edgeFinset, (Nat.card (G ≃g G):ℤ)*B :=
          sum_le_sum fun f hf => hA f (mem_edgeFinset.mp hf)
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul,abs_of_nonneg hm]
    change _ ≤ 2*m*_*B
    nlinarith only [hb,mul_le_mul_of_nonneg_left (hA e he) hm]
  · rw [sum_sub_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul]
    exact sub_self _
  · intro a b p hp
    have hneg : (∑ e ∈ G.edgeFinset, if e ∈ p.edges then A e else 0) < 0 := by
      have he (e) : (if e ∈ p.edges then A e else 0) =
          ∑ φ : G ≃g G, if e ∈ p.edges then w (Sym2.map φ e) else 0 := by
        by_cases h : e ∈ p.edges <;> simp [h,A]
      simp_rw [he]
      rw [sum_comm]
      refine sum_neg (fun φ _ => ?_) hn
      rw [weight_auto G φ w p]
      exact bad _ _ _ (hp.map φ.toHom φ.bijective)
    have hm : 0 < m := by
      have hh : G.edgeFinset.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at ht
        exact lt_irrefl _ ht
      unfold m
      exact_mod_cast card_pos.mpr hh
    refine lt_of_le_of_lt ?_ (mul_neg_of_pos_of_neg hm hneg)
    rw [Finset.mul_sum]
    refine sum_le_sum fun e _ => ?_
    split <;> simp [hd.le]

/-- It remains to handle zero-sum weights constant on edge orbits.
For each graph this is a finite collection of single-path tests. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
    ¬ ((∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ : G ≃g G, Sym2.map φ e = e') ∧
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian) →
    ¬ (∃ (_ : Group V) (S : Set V),
      (∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) ∧
      (∀ s ∈ S, ∀ g h : V, Commute (g * s * g⁻¹) (h * s * h⁻¹)) ∧
      (∀ a b, G.Adj a b ↔ a⁻¹ * b ∈ S)) →
    ∀ z : Sym2 V → ℤ,
      (∀ φ : G ≃g G, ∀ e, z (Sym2.map φ e) = z e) →
      (∀ e ∈ G.edgeSet, |z e| ≤ 2*G.edgeFinset.card*Nat.card (G ≃g G)*
        (((G.edgeFinset.card:ℤ)+2)*2)^(4^G.edgeFinset.card:ℕ)) →
      (∑ e ∈ G.edgeFinset, z e) = 0 →
      ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian ∧
        0 ≤ ∑ e ∈ G.edgeFinset, if e ∈ p.edges then z e else 0

theorem main : H1 → H2 → OMA.R_gillibert_fair_traversal_R1_H2_R2.H2 := by
  intro h1 h2 V _ _ G hc ht hn he hg
  refine h1 G hc hn ?_
  intro w hw hw'
  by_contra h
  have bad (a b : V) (p : G.Walk a b) (hp : p.IsHamiltonian) :
      (∑ e ∈ G.edgeFinset, if e ∈ p.edges then w e else 0) < 0 :=
    lt_of_not_ge (fun h' => h ⟨a,b,p,hp,h'⟩)
  obtain ⟨z,hi,hb,hz,hp⟩ := invariant G w _ hw hw' bad
  obtain ⟨a,b,p,h,h'⟩ := h2 G hc ht hn he hg z hi hb hz
  exact h'.not_gt (hp a b p h)

end OMA.R_gillibert_fair_traversal_R1_H2_R2_H2_R1
