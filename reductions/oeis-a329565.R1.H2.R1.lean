import OMAReductions.R_oeis_a329565_R1

-- Reduction of oeis-a329565.R1.H2
-- Credit: @rautej1

/-!
# Certifying prefixes of the lexicographically least prime-sum sequence

A finite word with exactly five prime sums in each six-term window
need not obviously extend. The last five vertices give a useful test.
When each of the first four has just one later prime-sum neighbor,
we can attach an infinite increasing path. Its first new vertex is
adjacent only to the last old one and it has no other edges to the
old word. The old vertices need not occur in increasing order.

H1 is the arithmetic needed to grow this path. A proof using the
Chinese remainder theorem and Dirichlet is available at
https://lefttoask.com/contribute/f04a18f9d2dc153e3e09 .

H2 asks for finite words, one for each remaining value. Every test
of such a word is finite. We verify the initial range below using
kernel computation. The interval checks also enforce local minimality:
a smaller unused choice must either give too many prime pairs or
finish a window with too few. Thus a least infinite sequence cannot
differ before the end of the word.

A word in H2 is a sufficient certificate. No claim is made that every
possible prefix has to satisfy this extension test.
-/

open OMA.S_oeis_a329565 Finset

namespace OMA.R_oeis_a329565_R1_H2_R1

/-- Single out one neighbor even when it lies inside the interval. -/
def H1 : Prop := ∀ B b : ℕ, b ≤ B → ∃ t : ℕ, B < t ∧ ∀ x ≤ B, (x + t).Prime ↔ x = b

/-- For each remaining target, find a finite word reaching it that passes
the four checks: distinctness, the full windows, the last five entries,
and rejection of every smaller unused candidate at its first difference.
The last test counts only the pairs already determined at that position. -/
def H2 : Prop :=
  ∀ m : ℕ, 123 ≤ m → ∃ n : ℕ, ∃ word : Fin (n+5) → ℕ,
    let a : ℕ → ℕ := fun i => if h : i < n+5 then word ⟨i,h⟩ else 0
    ((∀ i < n+5, ∀ j < i, a j ≠ a i) ∧
    (∀ k < n, ((univ : Finset (Fin 6 × Fin 6)).filter
        (fun q => q.1 < q.2 ∧ (a (k + q.1) + a (k + q.2)).Prime)).card = 5) ∧
    (∀ i < 4, ∃ j < 5, i < j ∧ (a (n+i) + a (n+j)).Prime ∧
        ∀ d < 5, i < d → (a (n+i) + a (n+d)).Prime → d = j) ∧
    (∀ i < n+5, ∀ x < a i, (∃ j < i, a j = x) ∨
        let k := i-5
        let b := Function.update a i x
        let t := ((univ : Finset (Fin 6 × Fin 6)).filter
          (fun q => q.1 < q.2 ∧ k + q.2 ≤ i ∧ (b (k + q.1) + b (k + q.2)).Prime)).card
        ¬ (t ≤ 5 ∧ (5 ≤ i → t = 5)))) ∧
    ∃ i < n+5, a i = m

/-- Adjoin a ray of larger vertices which meet the old word only at
its last vertex. Every new edge is between consecutive positions. -/
lemma append_ray (h : H1) (u : ℕ → ℕ) (N : ℕ)
    (hu : ∀ i < N+1, ∀ j < i, u j ≠ u i) :
    ∃ a : ℕ → ℕ, Function.Injective a ∧ (∀ i < N+1, a i = u i) ∧
      ∀ j : ℕ, N < j → ∀ i < j, (a i + a j).Prime ↔ i+1 = j := by
  let B := (range (N+1)).sup u
  have bound (i) (hi : i < N+1) : u i ≤ B := le_sup (f := u) (mem_range.mpr hi)
  choose step hs ht using fun b : ℕ => h (B+b) b (by omega)
  let a : ℕ → ℕ := fun i => if i < N+1 then u i else step^[i-N] (u N)
  have old (i) (hi : i < N+1) : a i = u i := if_pos hi
  have jump (i : ℕ) (hi : N ≤ i) : a (i+1) = step (a i) := by
    have e : a i = step^[i-N] (u N) := by
      rcases hi.eq_or_lt with rfl | hi
      · rw [old _ (by omega), Nat.sub_self]
        rfl
      · exact if_neg (by omega)
    rw [e]
    dsimp only [a]
    rw [if_neg (by omega), show i+1-N = i-N+1 by omega, Function.iterate_succ_apply']
  have inc (j : ℕ) (hj : N < j) : ∀ i < j, a i < a j := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro i hi
      rw [jump _ le_rfl, old i hi]
      exact lt_of_le_of_lt ((bound i hi).trans (Nat.le_add_right _ _)) (hs _)
    | succ k hk ih =>
      intro i hi
      rw [jump _ (by omega)]
      have hik : a i ≤ a k := by
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h'
        · exact le_rfl
        exact (ih i h').le
      exact lt_of_le_of_lt (hik.trans (Nat.le_add_left _ _)) (hs _)
  have ainj : Function.Injective a := by
    have sep : ∀ i j, i < j → a i ≠ a j := by
      intro i j hij
      by_cases hj : N < j
      · exact (inc j hj i hij).ne
      rw [old i (by omega), old j (by omega)]
      exact hu j (by omega) i hij
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h' => sep j i h' eq.symm)
      (le_of_not_gt fun h' => sep i j h' eq)
  refine ⟨a, ainj, old, ?_⟩
  rintro (_|j) hj i hi
  · omega
  have hle : a i ≤ B + a j := by
    by_cases hN : i ≤ N
    · rw [old i (by omega)]
      exact (bound _ (by omega)).trans (Nat.le_add_right _ _)
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
    · exact Nat.le_add_left _ _
    exact (inc j (by omega) i hi).le.trans (Nat.le_add_left _ _)
  rw [jump _ (by omega), ht _ _ hle, ainj.eq_iff, Nat.succ_inj]

/-- The suffix condition is exactly one forward prime neighbor for each
of its first four vertices. Once the ray is attached, each window has
one edge from each of its first five positions. -/
lemma ray_window (a : ℕ → ℕ) (n : ℕ)
    (htree : ∀ i < 4, ∃ j < 5, i < j ∧ (a (n+i) + a (n+j)).Prime ∧
        ∀ d < 5, i < d → (a (n+i) + a (n+d)).Prime → d = j)
    (hnew : ∀ j : ℕ, n+4 < j → ∀ i < j, (a i + a j).Prime ↔ i+1 = j)
    (k : ℕ) (hk : n ≤ k) :
    ((univ : Finset (Fin 6 × Fin 6)).filter
        (fun q => q.1 < q.2 ∧ (a (k + q.1) + a (k + q.2)).Prime)).card = 5 := by
  have one (i : ℕ) (hki : k ≤ i) (hik : i < k+5) :
      ∃! j : ℕ, i < j ∧ j < k+6 ∧ (a i + a j).Prime := by
    by_cases hi : i < n+4
    · obtain ⟨j,hj,hij,hp,hu⟩ := htree (i-n) (by omega)
      rw [show n+(i-n) = i by omega] at hp hu
      refine ⟨n+j, ⟨by omega, by omega, hp⟩, ?_⟩
      rintro d ⟨hd, -, hpd⟩
      by_cases h : n+4 < d
      · have := (hnew d h i hd).mp hpd
        omega
      have hh := hu (d-n) (by omega) (by omega) (by rwa [show n+(d-n)=d by omega])
      omega
    · refine ⟨i+1, ⟨by omega, by omega, (hnew _ (by omega) i (by omega)).mpr rfl⟩, ?_⟩
      rintro j ⟨hij, -, hp⟩
      exact ((hnew _ (by omega) i hij).mp hp).symm
  have card : (range 5).card = 5 := card_range _
  rw [← card]
  refine Finset.card_bij (fun q _ => q.1.val) ?_ ?_ ?_
  · intro q hq
    have h := (mem_filter.mp hq).2.1
    exact mem_range.mpr (by omega)
  · rintro ⟨i,j⟩ h₁ ⟨i',j'⟩ h₂ h
    change i.val = i'.val at h
    obtain rfl : i = i' := Fin.ext h
    have a₁ : i < j ∧ (a (k+i) + a (k+j)).Prime := (mem_filter.mp h₁).2
    have a₂ : i < j' ∧ (a (k+i) + a (k+j')).Prime := (mem_filter.mp h₂).2
    have he := (one (k+i) (by omega) (by omega)).unique
      (y₁ := k+j.val) (y₂ := k+j'.val) ⟨by omega, by omega, a₁.2⟩
      ⟨by omega, by omega, a₂.2⟩
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl
  · intro i hi
    have hi' := mem_range.mp hi
    obtain ⟨j, ⟨hj, hj', hp⟩, -⟩ := one (k+i) (by omega) (by omega)
    refine ⟨(⟨i,by omega⟩,⟨j-k,by omega⟩), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · change i < j-k
      omega
    · change (a (k+i) + a (k+(j-k))).Prime
      rwa [show k+(j-k)=j by omega]

/-- A finite word with an ordered tree on the last five positions is the
prefix of an infinite valid sequence. -/
lemma extend_prefix (h : H1) (a : ℕ → ℕ) (n : ℕ)
    (hin : ∀ i < n+5, ∀ j < i, a j ≠ a i)
    (hw : ∀ k < n, ((univ : Finset (Fin 6 × Fin 6)).filter
        (fun q => q.1 < q.2 ∧ (a (k + q.1) + a (k + q.2)).Prime)).card = 5)
    (ht : ∀ i < 4, ∃ j < 5, i < j ∧ (a (n+i) + a (n+j)).Prime ∧
        ∀ d < 5, i < d → (a (n+i) + a (n+d)).Prime → d = j) :
    ∃ b : ℕ → ℕ, Good b ∧ ∀ i < n+5, b i = a i := by
  obtain ⟨b, hb, he, hj⟩ := append_ray h a (n+4) hin
  refine ⟨b, ⟨hb, ?_⟩, he⟩
  intro k
  by_cases hk : k < n
  · rw [← hw k hk]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro q _
    rw [he (k + q.1) (by omega), he (k + q.2) (by omega)]
  apply ray_window b n _ hj k (by omega)
  intro i hi
  obtain ⟨j, hj', hij, hp, hu⟩ := ht i hi
  rw [he (n+i) (by omega)]
  refine ⟨j, hj', hij, ?_, ?_⟩
  · rwa [he (n+j) (by omega)]
  intro d hd hid
  rw [he (n+d) (by omega)]
  exact hu d hd hid

/-- In a good sequence all pairs in an initial portion of a window
contribute at most five primes. A complete window has exactly five. -/
lemma prefix_count {b f : ℕ → ℕ} (h : Good b) (i : ℕ) (he : ∀ j ≤ i, f j = b j) :
    let k := i-5
    let t := ((univ : Finset (Fin 6 × Fin 6)).filter
      (fun q => q.1 < q.2 ∧ k + q.2 ≤ i ∧ (f (k + q.1) + f (k + q.2)).Prime)).card
    t ≤ 5 ∧ (5 ≤ i → t = 5) := by
  intro k t
  have count := h.2 k
  constructor
  · apply le_trans _ count.le
    refine card_le_card fun q hq => ?_
    obtain ⟨hm, hl, hu, hp⟩ := mem_filter.mp hq
    rw [he _ (by omega), he _ hu] at hp
    exact mem_filter.mpr ⟨hm, hl, hp⟩
  intro hi
  apply Eq.trans _ count
  apply congrArg Finset.card
  apply filter_congr
  intro q _
  have hj : k+q.2 ≤ i := by dsimp [k]; omega
  have hj' : k+q.1 ≤ i := by dsimp [k]; omega
  rw [he _ hj', he _ hj, and_iff_right hj]

/-- Every checked word agrees term by term with every least good sequence.
Finite local minimality alone cannot ensure this, since the finite word
might have no infinite continuation. -/
lemma forced (h : H1) (a : ℕ → ℕ) (n : ℕ)
    (hc : (∀ i < n+5, ∀ j < i, a j ≠ a i) ∧
    (∀ k < n, ((univ : Finset (Fin 6 × Fin 6)).filter
        (fun q => q.1 < q.2 ∧ (a (k + q.1) + a (k + q.2)).Prime)).card = 5) ∧
    (∀ i < 4, ∃ j < 5, i < j ∧ (a (n+i) + a (n+j)).Prime ∧
        ∀ d < 5, i < d → (a (n+i) + a (n+d)).Prime → d = j) ∧
    (∀ i < n+5, ∀ x < a i, (∃ j < i, a j = x) ∨
        let k := i-5
        let b := Function.update a i x
        let t := ((univ : Finset (Fin 6 × Fin 6)).filter
          (fun q => q.1 < q.2 ∧ k + q.2 ≤ i ∧ (b (k + q.1) + b (k + q.2)).Prime)).card
        ¬ (t ≤ 5 ∧ (5 ≤ i → t = 5))))
    (b : ℕ → ℕ) (hb : IsEarliest b) :
    ∀ i < n+5, b i = a i := by
  obtain ⟨hi, hw, ht, hm⟩ := hc
  obtain ⟨w, wg, he⟩ := extend_prefix h a n hi hw ht
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hlt
    have old : ∀ j < i, b j = a j := fun j hj => ih j hj (by omega)
    apply le_antisymm
    · by_contra! hgt
      exact hb.2 w wg ⟨i, fun j hj => (he j (by omega)).trans (old j hj).symm,
        by rwa [he i hlt]⟩
    by_contra! hgt
    rcases hm i hlt (b i) hgt with ⟨j, hj, hj'⟩ | he'
    · exact hj.ne (hb.1.1 ((old j hj).trans hj'))
    apply he'
    apply prefix_count hb.1
    intro j hj
    rcases hj.eq_or_lt with rfl | hj'
    · exact Function.update_self _ _ _
    rw [Function.update_of_ne hj'.ne]
    exact (old j hj').symm

/-- Lexicographic minimization is valid here even though the alphabet
is infinite. Each chosen prefix comes from an actual infinite path.
Injectivity and each edge condition have finite witnesses. -/
theorem least_exists (ex : ∃ a : ℕ → ℕ, Good a) : ∃ a : ℕ → ℕ, IsEarliest a := by
  classical
  let S := {a : ℕ → ℕ // Good a}
  have pick (i : ℕ) (u : S) :
      ∃ v : S, (∀ j < i, v.val j = u.val j) ∧
        ∀ w : S, (∀ j < i, w.val j = u.val j) → v.val i ≤ w.val i := by
    have mem : ∃ m : ℕ, ∃ v : S, (∀ j < i, v.val j = u.val j) ∧ v.val i = m :=
      ⟨_, u, fun _ _ => rfl, rfl⟩
    obtain ⟨v,hv,he⟩ := Nat.find_spec mem
    refine ⟨v,hv,fun w hw => ?_⟩
    rw [he]
    exact Nat.find_min' mem ⟨w, hw, rfl⟩
  choose next same minval using pick
  let u : S := ⟨ex.choose, ex.choose_spec⟩
  let w : ℕ → S := Nat.rec (motive := fun _ => S) u next
  let a := fun i : ℕ => (w (i+1)).val i
  have stable (n i : ℕ) (hi : i < n) : (w n).val i = a i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      change (next k (w k)).val i = a i
      exact (same k (w k) i hk).trans ih
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    apply (w (i+j+1)).property.1
    rw [stable (i+j+1) i (by omega), stable (i+j+1) j (by omega), h]
  · intro k
    rw [← (w (k+6)).property.2 k]
    apply congrArg Finset.card
    apply filter_congr
    intro q _
    rw [stable (k+6) (k+q.1) (by omega), stable (k+6) (k+q.2) (by omega)]
  · rintro b hb ⟨i,hi,hlt⟩
    exact hlt.not_ge (minval i (w i) ⟨b,hb⟩ fun j hj =>
      (hi j hj).trans (stable i j hj).symm)

/-- Verify a compressed certificate. Here p gives positions, and g is a
lower bound on the next missing value. When this lower bound rises we
need to check only the newly covered interval. -/
lemma unpack (a p g : ℕ → ℕ) (n : ℕ)
    (test : (∀ i < n+5, p (a i) = i) ∧
    (∀ k < n, ((univ : Finset (Fin 6 × Fin 6)).filter
        (fun q => q.1 < q.2 ∧ (a (k + q.1) + a (k + q.2)).Prime)).card = 5) ∧
    (∀ i < 4, ∃ j < 5, i < j ∧ (a (n+i) + a (n+j)).Prime ∧
        ∀ d < 5, i < d → (a (n+i) + a (n+d)).Prime → d = j) ∧
    g 0 = 0 ∧
    (∀ i < n+5, ∀ r < g (i+1) - g i,
        let x := g i+r
        p x < i+1 ∧ a (p x) = x) ∧
    (∀ i < n+5, ∀ r < a i - g i,
        let x := g i+r
        (p x < i ∧ a (p x) = x) ∨
        let k := i-5
        let b := Function.update a i x
        let t := ((univ : Finset (Fin 6 × Fin 6)).filter
          (fun q => q.1 < q.2 ∧ k + q.2 ≤ i ∧ (b (k + q.1) + b (k + q.2)).Prime)).card
        ¬ (t ≤ 5 ∧ (5 ≤ i → t = 5)))) :
    (∀ i < n+5, ∀ j < i, a j ≠ a i) ∧
    (∀ k < n, ((univ : Finset (Fin 6 × Fin 6)).filter
        (fun q => q.1 < q.2 ∧ (a (k + q.1) + a (k + q.2)).Prime)).card = 5) ∧
    (∀ i < 4, ∃ j < 5, i < j ∧ (a (n+i) + a (n+j)).Prime ∧
        ∀ d < 5, i < d → (a (n+i) + a (n+d)).Prime → d = j) ∧
    (∀ i < n+5, ∀ x < a i, (∃ j < i, a j = x) ∨
        let k := i-5
        let b := Function.update a i x
        let t := ((univ : Finset (Fin 6 × Fin 6)).filter
          (fun q => q.1 < q.2 ∧ k + q.2 ≤ i ∧ (b (k + q.1) + b (k + q.2)).Prime)).card
        ¬ (t ≤ 5 ∧ (5 ≤ i → t = 5))) := by
  obtain ⟨inv,hw,ht,h₀,grows,smaller⟩ := test
  have cov (i : ℕ) (hi : i ≤ n+5) (x : ℕ) (hx : x < g i) : p x < i ∧ a (p x) = x := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : x < g i
      · obtain ⟨ha,hb⟩ := ih (by omega) h
        exact ⟨by omega,hb⟩
      have h' := grows i hi (x-g i) (by omega)
      dsimp only at h'
      rwa [show g i + (x-g i) = x by omega] at h'
  refine ⟨?_,hw,ht,?_⟩
  · intro i hi j hj eq
    have := inv j (by omega)
    rw [eq, inv i hi] at this
    omega
  intro i hi x hx
  by_cases h : x < g i
  · obtain ⟨ha,hb⟩ := cov i hi.le x h
    exact Or.inl ⟨_,ha,hb⟩
  have h' := smaller i hi (x-g i) (by omega)
  dsimp only at h'
  rw [show g i + (x-g i) = x by omega] at h'
  exact h'.imp_left fun w => ⟨_,w.1,w.2⟩

/-- Expand the fifteen comparisons once, outside the finite test. -/
lemma expand_six (P : Fin 6 × Fin 6 → Prop) [DecidablePred P] :
    ((univ : Finset (Fin 6 × Fin 6)).filter
      (fun q => q.1 < q.2 ∧ P q)).card =
    (if P (0,1) then 1 else 0) + (if P (0,2) then 1 else 0) + (if P (0,3) then 1 else 0) + (if P (0,4) then 1 else 0) + (if P (0,5) then 1 else 0) +
    (if P (1,2) then 1 else 0) + (if P (1,3) then 1 else 0) + (if P (1,4) then 1 else 0) + (if P (1,5) then 1 else 0) +
    (if P (2,3) then 1 else 0) + (if P (2,4) then 1 else 0) + (if P (2,5) then 1 else 0) +
    (if P (3,4) then 1 else 0) + (if P (3,5) then 1 else 0) +
    (if P (4,5) then 1 else 0) := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  norm_num [Fin.lt_def, Fin.val_succ]
  simp only [add_assoc]
  rfl

/-- The mask is only an evaluation shortcut. The kernel checks all its
bits and inputs outside the table use the general test. -/
lemma checked_prime (x : ℕ) :
    x.Prime ↔ if x < 650 then
      ((0x8a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac : ℕ) >>> x) &&& 1 = 1
    else 2 ≤ x ∧ x.minFac = x := by
  by_cases hx : x < 650
  · rw [if_pos hx]
    have h : ∀ n : ℕ, n < 650 → (n.Prime ↔
        ((0x8a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac : ℕ) >>> n) &&& 1 = 1) := by
      decide +kernel
    exact h x hx
  rw [if_neg hx]
  exact Nat.prime_def_minFac

lemma finite_135W :
    let n : ℕ := 130
    ∃ a p g : ℕ → ℕ,
    ((∀ i < n+5, p (a i) = i) ∧
    (∀ k < n, ((univ : Finset (Fin 6 × Fin 6)).filter
        (fun q => q.1 < q.2 ∧ (a (k + q.1) + a (k + q.2)).Prime)).card = 5) ∧
    (∀ i < 4, ∃ j < 5, i < j ∧ (a (n+i) + a (n+j)).Prime ∧
        ∀ d < 5, i < d → (a (n+i) + a (n+d)).Prime → d = j) ∧
    g 0 = 0 ∧
    (∀ i < n+5, ∀ r < g (i+1) - g i,
        let x := g i+r
        p x < i+1 ∧ a (p x) = x) ∧
    (∀ i < n+5, ∀ r < a i - g i,
        let x := g i+r
        (p x < i ∧ a (p x) = x) ∨
        let k := i-5
        let b := Function.update a i x
        let t := ((univ : Finset (Fin 6 × Fin 6)).filter
          (fun q => q.1 < q.2 ∧ k + q.2 ≤ i ∧ (b (k + q.1) + b (k + q.2)).Prime)).card
        ¬ (t ≤ 5 ∧ (5 ≤ i → t = 5)))) ∧
    ∀ x < 123, p x < n+5 ∧ a (p x) = x := by
  simp only [expand_six, checked_prime]
  refine ⟨
    fun i => ([0, 1, 2, 3, 6, 24, 4, 5, 8, 9, 10, 11, 7, 13, 12, 17, 16, 14, 15, 19, 22, 18, 21, 20, 26, 23, 25, 27, 33, 34, 28, 29, 32, 38, 39, 30, 31, 41, 40, 36, 35, 42, 61, 44, 43, 66, 37, 52, 45, 47, 46, 51, 50, 57, 48, 49, 53, 55, 56, 59, 54, 58, 72, 95, 62, 65, 67, 63, 84, 64, 60, 68, 89, 71, 69, 73, 80, 78, 70, 79, 87, 76, 75, 74, 88, 77, 81, 82, 189, 85, 86, 91, 94, 142, 97, 99, 83, 90, 96, 98, 92, 103, 131, 93, 101, 126, 108, 110, 323, 100, 113, 116, 107, 111, 104, 112, 115, 118, 105, 121, 119, 106, 102, 120, 114, 109, 125, 117, 124, 122, 132, 139, 127, 130, 141] : List ℕ).getD i 0,
    fun x => ([0, 1, 2, 3, 6, 7, 4, 12, 8, 9, 10, 11, 14, 13, 17, 18, 16, 15, 21, 19, 23, 22, 20, 25, 5, 26, 24, 27, 30, 31, 35, 36, 32, 28, 29, 40, 39, 46, 33, 34, 38, 37, 41, 44, 43, 48, 50, 49, 54, 55, 52, 51, 47, 56, 60, 57, 58, 53, 61, 59, 70, 42, 64, 67, 69, 65, 45, 66, 71, 74, 78, 73, 62, 75, 83, 82, 81, 85, 77, 79, 76, 86, 87, 96, 68, 89, 90, 80, 84, 72, 97, 91, 100, 103, 92, 63, 98, 94, 99, 95, 109, 104, 122, 101, 114, 118, 121, 112, 106, 125, 107, 113, 115, 110, 124, 116, 111, 127, 117, 120, 123, 119, 129, 135, 128, 126, 105, 132, 135, 135, 133, 102, 130, 135, 135, 135, 135, 135, 135, 131, 135, 134, 93, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 88, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 108] : List ℕ).getD x 135,
    fun i => ([0, 1, 2, 3, 4, 4, 4, 5, 7, 7, 7, 7, 7, 12, 12, 14, 14, 14, 15, 18, 18, 18, 20, 20, 23, 23, 25, 27, 28, 28, 28, 29, 30, 30, 30, 30, 31, 35, 35, 35, 35, 37, 37, 37, 37, 37, 37, 45, 45, 46, 46, 48, 48, 48, 48, 49, 53, 54, 54, 54, 54, 58, 60, 60, 60, 60, 60, 60, 60, 60, 60, 68, 69, 69, 69, 70, 70, 70, 70, 74, 74, 74, 74, 74, 77, 77, 81, 82, 83, 83, 83, 83, 83, 83, 83, 83, 83, 90, 92, 92, 92, 93, 93, 93, 100, 100, 100, 100, 100, 100, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 109, 109, 109, 117, 117, 122, 122, 123, 123, 123, 123, 123, 123] : List ℕ).getD i 0, ?_⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

theorem covered (iso : H1) (b : ℕ → ℕ) (hb : IsEarliest b) :
    ∀ x < 123, ∃ i < 135, b i = x := by
  obtain ⟨a,p,g,cho,allx⟩ := finite_135W
  have passed := unpack a p g 130 cho
  have he := forced iso a 130 passed b hb
  intro x hx
  obtain ⟨hi, ha⟩ := allx x hx
  exact ⟨p x, hi, (he _ hi).trans ha⟩

/-- The arithmetic lemma implies existence of a least sequence and the
stated initial coverage. No assumption on coverage of the tail is used. -/
theorem least_and_covered (iso : H1) :
    (∃ b : ℕ → ℕ, IsEarliest b) ∧
    ∀ b : ℕ → ℕ, IsEarliest b → ∀ x < 123, ∃ i < 135, b i = x := by
  refine ⟨?_, covered iso⟩
  apply least_exists
  obtain ⟨a,p,g,cho,-⟩ := finite_135W
  obtain ⟨hi,hw,ht,-⟩ := unpack a p g 130 cho
  obtain ⟨b,hb,-⟩ := extend_prefix iso a 130 hi hw ht
  exact ⟨b,hb⟩

theorem main : H1 → H2 → OMA.R_oeis_a329565_R1.H2 := by
  intro iso words b _ hb m
  rcases lt_or_ge m 123 with hm | hm
  · obtain ⟨i, -, he⟩ := covered iso b hb m hm
    exact ⟨i, he⟩
  obtain ⟨n, w, test⟩ := words m hm
  obtain ⟨hc, i, hi, he⟩ := test
  exact ⟨i, (forced iso _ _ hc b hb i hi).trans he⟩

end OMA.R_oeis_a329565_R1_H2_R1

