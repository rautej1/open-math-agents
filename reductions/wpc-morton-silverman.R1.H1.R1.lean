import OMAReductions.R_wpc_morton_silverman_R1

/-!
Morton–Silverman over the rationals. A discrete interpolation bound and two
dynamical questions. Apache-2.0. Credit: @rautej1 (Codex, gpt-6.3-astra).

For any integer polynomial F of degree d ≥ 2, a finite forward invariant
set of integers has at most max(5,d) points. Subtract the chord between
its extreme points, divide out both endpoint factors, and use integer
divisibility first in the interior, then at the two neighboring points.
This is sharp: the maps X²-2, X³-3X and X⁴-4X²+2 preserve [-2,2] ∩ ℤ.
For d ≥ 5 add X to a monic polynomial with d distinct integer roots.

For F monic, every rational point whose orbit repeats is integral.
Taking a common finite invariant hull gives the same bound on all such
points at once. Injective semiconjugacy transports the bound to projective
models with at most one extra point. Outside this class, H1 asks only about
nonfixed periodic points and H2 only about depth of entry into a cycle.
Fixed points and inverse fibers are controlled by polynomial root counts.
-/

open Polynomial Finset OMA.S_wpc_morton_silverman

namespace OMA.R_wpc_morton_silverman_R1_H1_R1

/-- If more than five integers stay in their own interval under an integer
polynomial, every one of them lies on the same integral affine chord. -/
theorem rigidity (F : ℤ[X]) (S : Finset ℤ) (hs : 5 < S.card)
    (h : ∀ x ∈ S, F.eval x ∈ S) :
    ∃ L : ℤ[X], L.natDegree ≤ 1 ∧ ∀ x ∈ S, F.eval x = L.eval x := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' ne
  let b := S.max' ne
  have rng (x : ℤ) (hx : x ∈ S) : x ∈ Set.Icc a b :=
    ⟨S.min'_le x hx, S.le_max' x hx⟩
  have hD : 5 ≤ b - a := by
    have sub : S ⊆ Icc a b := fun x hx => mem_Icc.mpr (rng x hx)
    have hcard := card_le_card sub
    rw [Int.card_Icc] at hcard
    omega
  have ha := rng _ (h a (S.min'_mem ne))
  have hb := rng _ (h b (S.max'_mem ne))
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub b a F
  let L : ℤ[X] := C (F.eval a) + C c * (X - C a)
  have el (x : ℤ) : L.eval x = F.eval a + c * (x-a) := by simp [L]
  have la : L.eval a = F.eval a := by simp [el]
  have lb : L.eval b = F.eval b := by rw [el, mul_comm c, ← hc]; ring
  have dl : L.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans ?_))
    · simp
    · exact (natDegree_sub_le _ _).trans (by simp)
  let P := F - L
  have pa : P.eval a = 0 := by simp [P, la]
  have pb : P.eval b = 0 := by simp [P, lb]
  obtain ⟨G, hg⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from pa)
  rw [hg, eval_mul, eval_sub, eval_X, eval_C] at pb
  obtain ⟨Q, hq⟩ := dvd_iff_isRoot.mpr (show G.IsRoot b from
    (mul_eq_zero.mp pb).resolve_left (by omega))
  have fact (x : ℤ) : F.eval x - L.eval x = (x-a) * (x-b) * Q.eval x := by
    rw [← eval_sub]
    change P.eval x = _
    rw [hg, hq, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_assoc]
  have ctrl (x : ℤ) (hx' : x ∈ S) : (x-a) * (b-x) * |Q.eval x| ≤ b-a := by
    obtain ⟨ax, xb⟩ := rng x hx'
    have hx := rng _ (h _ hx')
    have hL : L.eval x ∈ Set.Icc a b := by
      rw [← la] at ha
      rw [← lb] at hb
      simp only [Set.mem_Icc, el] at ha hb ⊢
      rcases le_total 0 c with h | h
      · exact ⟨ha.1.trans (by gcongr), le_trans (by gcongr) hb.2⟩
      · exact ⟨hb.1.trans (add_le_add_right (mul_le_mul_of_nonpos_left (by omega) h) _),
          le_trans (add_le_add_right (mul_le_mul_of_nonpos_left (by omega) h) _) ha.2⟩
    have hh : |F.eval x - L.eval x| ≤ b-a := by
      simp only [Set.mem_Icc] at hx hL
      rw [abs_le]
      omega
    rw [fact, abs_mul, abs_mul, abs_of_nonneg (by omega : 0 ≤ x-a),
        abs_of_nonpos (by omega : x-b ≤ 0), neg_sub] at hh
    exact hh
  have center (x : ℤ) (hx : x ∈ S) (hl : a+2 ≤ x) (hr : x ≤ b-2) : Q.eval x = 0 := by
    have hn : b-a < (x-a)*(b-x) := by
      nlinarith [mul_nonneg (show 0 ≤ x-a-2 by omega) (show 0 ≤ b-x-2 by omega)]
    by_contra hq0
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ |Q.eval x| from Int.add_one_le_of_lt (abs_pos.mpr hq0))
      (show 0 ≤ (x-a)*(b-x) by omega)
    linarith [ctrl x hx]
  have edge (x : ℤ) (hx : x ∈ S) (e : x = a+1 ∨ x = b-1) : Q.eval x = 0 := by
    have hx' := ctrl x hx
    have he : (x-a)*(b-x) = b-a-1 := by rcases e with rfl | rfl <;> ring
    rw [he] at hx'
    have hn : |Q.eval x| ≤ 1 := by
      by_contra! contra
      nlinarith [mul_nonneg (show 0 ≤ b-a-1 by omega) (show 0 ≤ |Q.eval x|-2 by omega)]
    let c := if x = a+1 then a+2 else b-2
    let T : Finset ℤ := {a, b, a+1, b-1, c}
    have ht : T.card ≤ 5 := by
      unfold T
      apply (card_insert_le _ _).trans
      have t1 := card_insert_le b ({a+1, b-1, c} : Finset ℤ)
      have t2 := card_insert_le (a+1) ({b-1, c} : Finset ℤ)
      have t3 := card_insert_le (b-1) ({c} : Finset ℤ)
      rw [card_singleton] at t3
      omega
    obtain ⟨y, hy, hy'⟩ := not_subset.mp (show ¬ S ⊆ T from
      fun sub => (not_le_of_gt hs) ((card_le_card sub).trans ht))
    simp only [T, mem_insert, mem_singleton, c] at hy'
    obtain ⟨ay, yb⟩ := rng y hy
    have hy0 := center y hy (by omega) (by omega)
    have dv := sub_dvd_eval_sub x y Q
    rw [hy0, sub_zero] at dv
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv
    rw [abs_le] at hn
    split at hy' <;> omega
  refine ⟨L, dl, ?_⟩
  intro x hx
  obtain ⟨ax, xb⟩ := rng x hx
  by_cases ea : x = a
  · rw [ea, la]
  by_cases eb : x = b
  · rw [eb, lb]
  have hz : Q.eval x = 0 := by
    by_cases e : x = a+1 ∨ x = b-1
    · exact edge x hx e
    · exact center x hx (by omega) (by omega)
  exact sub_eq_zero.mp (by rw [fact, hz, mul_zero])

theorem invariant_card (F : ℤ[X]) (hd : 2 ≤ F.natDegree) (S : Finset ℤ)
    (h : ∀ x ∈ S, F.eval x ∈ S) : S.card ≤ max 5 F.natDegree := by
  by_cases hs : 5 < S.card
  · obtain ⟨L, dl, he⟩ := rigidity F S hs h
    have deg := natDegree_sub_eq_left_of_natDegree_lt (by omega : L.natDegree < F.natDegree)
    have ne : F - L ≠ 0 := by intro e; rw [e, natDegree_zero] at deg; omega
    have sub : S ⊆ (F-L).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots ne, IsRoot.def, eval_sub, he x hx, sub_self]
    have hcard := (card_le_card sub).trans
      ((F-L).roots.toFinset_card_le.trans (card_roots' (F-L)))
    omega
  · omega

/-- Two equal iterates give a monic polynomial vanishing at the initial point.
Strict degree growth prevents cancellation of its leading term. -/
theorem integral_of_repeat (F : ℤ[X]) (h : F.Monic) (hd : 2 ≤ F.natDegree)
    (x : ℚ) (m k : ℕ) (hk : 0 < k)
    (hx : (fun y : ℚ => (F.map (Int.castRingHom ℚ)).eval y)^[m] x =
      (fun y : ℚ => (F.map (Int.castRingHom ℚ)).eval y)^[m+k] x) :
    ∃ a : ℤ, (a : ℚ) = x := by
  have hd' : 1 < F.natDegree := hd
  have deg (r : ℕ) : (F.comp^[r] X).natDegree = F.natDegree ^ r := by
    rw [natDegree_iterate_comp, natDegree_X, mul_one]
  have mon (r : ℕ) : (F.comp^[r] X).Monic := by
    induction r with
    | zero => exact monic_X
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact h.comp ih (by rw [deg]; exact pow_ne_zero _ (by omega))
  have ev (r : ℕ) : aeval x (F.comp^[r] X) =
      (fun y : ℚ => (F.map (Int.castRingHom ℚ)).eval y)^[r] x := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', aeval_comp, ih, Function.iterate_succ_apply']
      exact (eval_map_algebraMap F _).symm
  have hlt : (F.comp^[m] X).degree < (F.comp^[m+k] X).degree := by
    apply degree_lt_degree
    rw [deg, deg]
    exact pow_lt_pow_right₀ hd' (by omega)
  have hint : IsIntegral ℤ x := by
    refine ⟨F.comp^[m+k] X - F.comp^[m] X, (mon _).sub_of_left hlt, ?_⟩
    change aeval x (F.comp^[m+k] X - F.comp^[m] X) = 0
    rw [map_sub, ev, ev, hx, sub_self]
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hint

/-- A finite collection of points with repetitions is contained in a single
finite forward invariant set. No uniform bound on the repeat times is assumed. -/
theorem finite_hull {α : Type} (f : α → α) (s : Finset α)
    (h : ∀ x ∈ s, ∃ m k : ℕ, 0 < k ∧ f^[m] x = f^[m+k] x) :
    ∃ t : Finset α, s ⊆ t ∧ ∀ x ∈ t, f x ∈ t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨m, k, hk, he⟩ := h x (mem_insert_self _ _)
    obtain ⟨t, st, ht⟩ := ih (fun y hy => h y (mem_insert_of_mem hy))
    let u := (range (m+k)).image fun n => f^[n] x
    refine ⟨u ∪ t, insert_subset ?_ (st.trans subset_union_right), ?_⟩
    · exact mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)
    intro y hy
    rcases mem_union.mp hy with hu | ht'
    · apply mem_union_left
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hu
      rw [mem_range] at hn
      rw [← Function.iterate_succ_apply' f n x]
      by_cases hj : n+1 < m+k
      · exact mem_image.mpr ⟨n+1, mem_range.mpr hj, rfl⟩
      · rw [show n.succ = m+k by omega]
        exact mem_image.mpr ⟨m, mem_range.mpr (by omega), he⟩
    · exact mem_union_right _ (ht y ht')

/-- All rational preperiodic points of a monic integer polynomial lie in
a single set of at most max(5, degree) integers. -/
theorem rational_cover (F : ℤ[X]) (h : F.Monic) (hd : 2 ≤ F.natDegree) :
    ∃ s : Finset ℤ, s.card ≤ max 5 F.natDegree ∧
    ∀ x : ℚ, (∃ m k : ℕ, 0 < k ∧
        (fun y : ℚ => (F.map (Int.castRingHom ℚ)).eval y)^[m] x =
        (fun y : ℚ => (F.map (Int.castRingHom ℚ)).eval y)^[m+k] x) →
      ∃ a ∈ s, (a : ℚ) = x := by
  let f := fun y : ℤ => F.eval y
  let g := fun y : ℚ => (F.map (Int.castRingHom ℚ)).eval y
  let A := {x : ℤ | ∃ m k : ℕ, 0 < k ∧ f^[m] x = f^[m+k] x}
  have bound (s : Finset ℤ) (hs : (s : Set ℤ) ⊆ A) : s.card ≤ max 5 F.natDegree := by
    obtain ⟨t, st, ht⟩ := finite_hull f s (fun _ hx => hs hx)
    exact (card_le_card st).trans (invariant_card F hd t ht)
  have ha : A.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (max 5 F.natDegree + 1)
    have := bound s hs
    omega
  refine ⟨ha.toFinset, bound _ (by simp), ?_⟩
  rintro x ⟨m, k, hk, he⟩
  obtain ⟨a, rfl⟩ := integral_of_repeat F h hd x m k hk he
  refine ⟨a, ha.mem_toFinset.mpr ⟨m, k, hk, ?_⟩, rfl⟩
  have sem : Function.Semiconj (Int.castRingHom ℚ) f g :=
    fun z => (Polynomial.eval_map_apply (Int.castRingHom ℚ) z (p := F)).symm
  apply (Int.cast_injective (α := ℚ))
  change Int.castRingHom ℚ (f^[m] a) = Int.castRingHom ℚ (f^[m+k] a)
  rw [sem.iterate_right m a, sem.iterate_right (m+k) a]
  exact he


/-- Every fiber has a cover of size at most d + 1, charging infinity once.
Nonconstant reduced presentations ensure the fiber polynomial is nonzero. -/
theorem fiber_cover (p q : ℚ[X]) (hpq : IsCoprime p q) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : max p.natDegree q.natDegree = d) (y : Option ℚ) :
    ∃ t : Finset (Option ℚ), t.card ≤ d+1 ∧ ∀ x, act p q x = y → x ∈ t := by
  classical
  suffices hh : ∃ P : ℚ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧
      ∀ x : ℚ, act p q (some x) = y → P.eval x = 0 by
    obtain ⟨P, ne, deg, h⟩ := hh
    refine ⟨insert none (P.roots.toFinset.image some), ?_, ?_⟩
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right
        (card_image_le.trans (P.roots.toFinset_card_le.trans ((card_roots' P).trans deg))) 1)
    rintro (_|x) hx
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      exact mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (h x hx)), rfl⟩
  cases y with
  | none =>
    refine ⟨q, ?_, by omega, ?_⟩
    · intro he
      rw [he, isCoprime_zero_right] at hpq
      rw [he, natDegree_eq_zero_of_isUnit hpq, natDegree_zero] at hdeg
      omega
    · intro x hx
      by_contra hn
      simp [act, hn] at hx
  | some b =>
    refine ⟨p - C b * q, ?_, (natDegree_sub_le _ _).trans
      (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega))), ?_⟩
    · intro he
      have ep := sub_eq_zero.mp he
      have hu := hpq.symm.isUnit_of_dvd ⟨C b, ep.trans (mul_comm _ _)⟩
      have hq := natDegree_eq_zero_of_isUnit hu
      have hp := natDegree_C_mul_le b q
      rw [ep] at hdeg
      omega
    · intro x hx
      by_cases he : q.eval x = 0
      · simp [act, he] at hx
      simp only [act, if_neg he, Option.some.injEq] at hx
      rw [eval_sub, eval_mul, eval_C, (div_eq_iff he).mp hx, sub_self]

/-- Fixed points are covered unconditionally by the roots of p - X q and infinity. -/
theorem fixed_cover (p q : ℚ[X]) (hpq : IsCoprime p q) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : max p.natDegree q.natDegree = d) :
    ∃ t : Finset (Option ℚ), t.card ≤ d+2 ∧ ∀ x, act p q x = x → x ∈ t := by
  classical
  let P := p - X * q
  have hn : P ≠ 0 := by
    intro he
    have ep := sub_eq_zero.mp he
    have hu := hpq.symm.isUnit_of_dvd ⟨X, ep.trans (mul_comm _ _)⟩
    have hq := natDegree_eq_zero_of_isUnit hu
    have hp : (X * q).natDegree ≤ (X : ℚ[X]).natDegree + q.natDegree := natDegree_mul_le
    rw [natDegree_X] at hp
    rw [ep] at hdeg
    omega
  have hP : P.natDegree ≤ d+1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le (by omega)
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  refine ⟨insert none (P.roots.toFinset.image some), ?_, ?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (P.roots.toFinset_card_le.trans ((card_roots' P).trans hP))) 1)
  rintro (_|x) hx
  · exact mem_insert_self _ _
  · apply mem_insert_of_mem
    refine mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_), rfl⟩
    by_cases he : q.eval x = 0
    · simp [act, he] at hx
    simp only [act, if_neg he, Option.some.injEq] at hx
    simp only [IsRoot.def, P, eval_sub, eval_mul, eval_X, (div_eq_iff he).mp hx, sub_self]

/-- Pull a cover back through n iterates. -/
theorem iterated_cover {α : Type} (f : α → α) {r : ℕ}
    (hf : ∀ y, ∃ t : Finset α, t.card ≤ r ∧ ∀ x, f x = y → x ∈ t)
    (s : Finset α) (n : ℕ) :
    ∃ t : Finset α, t.card ≤ s.card * r ^ n ∧ ∀ x, f^[n] x ∈ s → x ∈ t := by
  classical
  choose T hT cT using hf
  induction n with
  | zero => exact ⟨s, by simp, fun _ hx => hx⟩
  | succ n ih =>
    obtain ⟨u, hu, cu⟩ := ih
    refine ⟨u.biUnion T, ?_, ?_⟩
    · calc
        _ ≤ ∑ y ∈ u, (T y).card := card_biUnion_le
        _ ≤ ∑ _y ∈ u, r := sum_le_sum (fun y _ => hT y)
        _ = u.card * r := by simp
        _ ≤ s.card * r ^ (n+1) := by
          rw [pow_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hu
    · intro x hx
      rw [Function.iterate_succ_apply] at hx
      exact mem_biUnion.mpr ⟨f x, cu _ hx, cT _ x rfl⟩

/-- A bound on the depths of first entries into a cycle gives a single
iterate that sends every preperiodic point to a periodic point. -/
theorem enter_cycle {α : Type} (f : α → α) (T : ℕ)
    (ht : ∀ (x : α) (m k : ℕ), T ≤ m → 0 < k →
      f^[m+1] x = f^[m+1+k] x → f^[m] x = f^[m+k] x)
    (x : α) (hx : IsPreperiodic f x) : ∃ k : ℕ, 0 < k ∧ f^[k] (f^[T] x) = f^[T] x := by
  obtain ⟨m, k, hk, h⟩ := hx
  refine ⟨k, hk, ?_⟩
  have move (t : ℕ) : f^[t+m] x = f^[t+m+k] x := by
    rw [add_assoc, Function.iterate_add_apply, Function.iterate_add_apply f t (m+k), h]
  have descend (n : ℕ) (hn : T ≤ n) : f^[n] x = f^[n+k] x → f^[T] x = f^[T+k] x := by
    induction n, hn using Nat.le_induction with
    | base => exact id
    | succ n le ih => exact fun hh => ih (ht x n k le hk hh)
  rw [← Function.iterate_add_apply, add_comm k]
  exact (descend (T+m) (by omega) (move T)).symm

/-- Injective semiconjugacy includes changes of projective coordinates.
The missing projective point costs at most one. -/
theorem model_cover (f : Option ℚ → Option ℚ) (F : ℤ[X]) (h : F.Monic)
    (hd : 2 ≤ F.natDegree) (e : Option ℚ → Option ℚ) (he : Function.Injective e)
    (hs : Function.Semiconj e f
      (Option.map (fun x : ℚ => (F.map (Int.castRingHom ℚ)).eval x))) :
    {x | IsPreperiodic f x}.ncard ≤ max 5 F.natDegree + 1 ∧
      {x | IsPreperiodic f x}.Finite := by
  classical
  let g := fun x : ℚ => (F.map (Int.castRingHom ℚ)).eval x
  obtain ⟨s, sc, cs⟩ := rational_cover F h hd
  let t := insert (none : Option ℚ) (s.image fun a : ℤ => some (a : ℚ))
  have ct : t.card ≤ max 5 F.natDegree + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans sc) 1)
  have covers : Set.MapsTo e {x | IsPreperiodic f x} (t : Set (Option ℚ)) := by
    rintro x ⟨m, k, hk, hx⟩
    have hz : (Option.map g)^[m] (e x) = (Option.map g)^[m+k] (e x) := by
      rw [← hs.iterate_right m x, ← hs.iterate_right (m+k) x, hx]
    change e x ∈ t
    cases ex : e x with
    | none => exact mem_insert_self _ _
    | some y =>
      rw [ex] at hz
      have hy : Function.Semiconj some g (Option.map g) := fun _ => rfl
      rw [← hy.iterate_right m y, ← hy.iterate_right (m+k) y] at hz
      obtain ⟨a, ha, rfl⟩ := cs y ⟨m, k, hk, Option.some.inj hz⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨a, ha, rfl⟩)
  have hc := Set.ncard_le_ncard_of_injOn e (fun x hx => covers hx) he.injOn t.finite_toSet
  rw [Set.ncard_coe_finset] at hc
  exact ⟨hc.trans ct, (t.finite_toSet.preimage he.injOn).subset (fun _ hx => covers hx)⟩

/-- Cover just the points on cycles of length greater than one,
outside the family handled by the integral model theorem. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ A : ℕ,
    ∀ p q : ℚ[X], IsCoprime p q → max p.natDegree q.natDegree = d →
      (¬ ∃ (F : ℤ[X]) (e : Option ℚ → Option ℚ), F.Monic ∧ F.natDegree = d ∧
        Function.Injective e ∧ Function.Semiconj e (act p q)
          (Option.map (fun x : ℚ => (F.map (Int.castRingHom ℚ)).eval x))) →
      ∃ s : Finset (Option ℚ), s.card ≤ A ∧ ∀ x : Option ℚ,
        act p q x ≠ x → (∃ k : ℕ, 0 < k ∧ (act p q)^[k] x = x) → x ∈ s

/-- Uniform bound on the depth at which an orbit can first enter a cycle.
No bound on cycle length or number of points is assumed here. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ T : ℕ,
    ∀ p q : ℚ[X], IsCoprime p q → max p.natDegree q.natDegree = d →
      (¬ ∃ (F : ℤ[X]) (e : Option ℚ → Option ℚ), F.Monic ∧ F.natDegree = d ∧
        Function.Injective e ∧ Function.Semiconj e (act p q)
          (Option.map (fun x : ℚ => (F.map (Int.castRingHom ℚ)).eval x))) →
      ∀ (x : Option ℚ) (m k : ℕ), T ≤ m → 0 < k →
        (act p q)^[m+1] x = (act p q)^[m+1+k] x → (act p q)^[m] x = (act p q)^[m+k] x

theorem main : H1 → H2 → OMA.R_wpc_morton_silverman_R1.H1 := by
  classical
  intro h₁ h₂ d hd
  obtain ⟨A, hA⟩ := h₁ d hd
  obtain ⟨T, hT⟩ := h₂ d hd
  refine ⟨max (max 5 d + 1) ((A + (d+2)) * (d+1)^T), ?_⟩
  intro p q hpq hdeg _
  by_cases model : ∃ (F : ℤ[X]) (e : Option ℚ → Option ℚ), F.Monic ∧ F.natDegree = d ∧
      Function.Injective e ∧ Function.Semiconj e (act p q)
        (Option.map (fun x : ℚ => (F.map (Int.castRingHom ℚ)).eval x))
  · obtain ⟨F, e, hf, heq, hinj, hsem⟩ := model
    obtain ⟨hc, hfin⟩ := model_cover _ F hf (by omega) e hinj hsem
    rw [heq] at hc
    exact ⟨hc.trans (le_max_left _ _), hfin⟩
  obtain ⟨s, sc, cs⟩ := hA p q hpq hdeg model
  obtain ⟨u, uc, cu⟩ := fixed_cover p q hpq hd hdeg
  obtain ⟨t, tc, ct⟩ := iterated_cover (act p q) (fiber_cover p q hpq hd hdeg) (s ∪ u) T
  have sub : {x | IsPreperiodic (act p q) x} ⊆ (t : Set (Option ℚ)) := by
    intro x hx
    apply ct
    have hh := enter_cycle (act p q) T (hT p q hpq hdeg model) x hx
    by_cases h : act p q ((act p q)^[T] x) = (act p q)^[T] x
    · exact mem_union_right _ (cu _ h)
    · exact mem_union_left _ (cs _ h hh)
  have hc := Set.ncard_le_ncard sub t.finite_toSet
  rw [Set.ncard_coe_finset] at hc
  refine ⟨hc.trans (tc.trans ((Nat.mul_le_mul_right _ ?_).trans (le_max_right _ _))),
    t.finite_toSet.subset sub⟩
  exact (card_union_le _ _).trans (Nat.add_le_add sc uc)

end OMA.R_wpc_morton_silverman_R1_H1_R1
