import OMAStatements.S_oeis_a271863

/-!
For Max Barrentine's descending triangular reversal sequence (OEIS A271863), all possible
survivors at the end of row r are confined to width twice the triangular
row containing r-1. The earlier team observation recorded in wiki failure
3266e39a33516a028eab8460 identified
the relevance of the excess a(j)-j. Here the excess is bounded uniformly
and yields a quantitative fourth-root bound in the boundary position.
-/
namespace OMA.R_oeis_a271863_R2
open OMA.S_oeis_a271863

private def tri (r : ℕ) : ℕ := r * (r + 1) / 2

private noncomputable def row (n : ℕ) : ℕ := sInf {r : ℕ | n < tri r}

/-- Every fixed-width strip following a triangular boundary eventually
contains only labels greater than any prescribed threshold. -/
def H1 : Prop :=
  let T := fun r : ℕ => r * (r + 1) / 2
  ∀ B M : ℕ, ∃ R : ℕ, ∀ r ≥ R, ∀ d : ℕ,
    0 < d → d ≤ B → M < arrangement (T r) (T r + d)

/-- For each individual label there is a bounded inner strip such that,
arbitrarily late, it is absent from the outer part of the survivor window. -/
def H2 : Prop :=
  let T := fun r : ℕ => r * (r + 1) / 2
  ∀ m : ℕ, ∃ B : ℕ, ∀ R : ℕ, ∃ r ≥ R, ∀ d : ℕ,
    B < d → d ≤ 2 * sInf {s : ℕ | r - 1 < T s} → arrangement (T r) (T r + d) ≠ m

section

theorem tri_succ (r : ℕ) : tri (r+1) = tri r + r+1 := by
  unfold tri
  have h : (r+1)*(r+1+1) = r*(r+1)+2*(r+1) := by ring
  omega

theorem self_le_tri (r : ℕ) : r ≤ tri r := by
  induction r with
  | zero => decide
  | succ r ih => rw [tri_succ]; omega

theorem twice_le_tri_add_one (r : ℕ) : 2*r ≤ tri r + 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [tri_succ]
    cases r with
    | zero => decide
    | succ r => omega

theorem tri_mono : Monotone tri := by
  exact monotone_nat_of_le_succ (fun r => by rw [tri_succ]; omega)

theorem index_lt_tri (n : ℕ) : n < tri (row n) := by
  have ne : {r : ℕ | n < tri r}.Nonempty := ⟨n+1, by
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (self_le_tri (n+1))⟩
  exact Nat.sInf_mem ne

theorem row_le_of_lt {n r : ℕ} (h : n < tri r) : row n ≤ r := by
  exact Nat.sInf_le (s := {r : ℕ | n < tri r}) h

theorem row_mono : Monotone row := fun _ j hij =>
  row_le_of_lt (lt_of_le_of_lt hij (index_lt_tri j))

theorem prev_tri_le (n : ℕ) : tri (row n-1) ≤ n := by
  have h := index_lt_tri n
  by_contra! hne
  have hl := row_le_of_lt hne
  have hz : row n ≠ 0 := by
    intro hz
    rw [hz] at h
    simp [tri] at h
  omega

theorem index_identity (n : ℕ) : n+1+reversalIndex n = tri (row n) := by
  change n+1+(tri (row n)-(n+1)) = tri (row n)
  have := index_lt_tri n
  omega

theorem index_lt_row (n : ℕ) : reversalIndex n < row n := by
  have h := index_lt_tri n
  have hprev := prev_tri_le n
  have hi := index_identity n
  cases hrow : row n with
  | zero => simp [hrow, tri] at h
  | succ r => rw [hrow] at hi hprev; simp only [Nat.succ_sub_one] at hprev; rw [tri_succ] at hi; omega

theorem twice_index_le (n : ℕ) : 2*reversalIndex n ≤ n+1 := by
  have ha := index_lt_row n
  have hb := twice_le_tri_add_one (row n-1)
  have hc := prev_tri_le n
  omega

theorem index_le (n : ℕ) : reversalIndex n ≤ n := by
  have := twice_index_le n
  omega

private def flip (n L i : ℕ) : ℕ :=
  if n < i ∧ i ≤ n+L then n+n+L+1-i else i

private theorem flip_twice (n L i : ℕ) : flip n L (flip n L i) = i := by
  unfold flip
  split_ifs <;> omega

theorem frozen {i n : ℕ} (h : i ≤ n) : arrangement n i = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    by_cases hin : i ≤ n
    · simpa [arrangement, show ¬n < i by omega] using ih hin
    · have : i = n+1 := by omega
      subst i
      rfl

private theorem arrangement_succ (n i : ℕ) :
    arrangement (n+1) i = arrangement n (flip n (a (reversalIndex n)) i) := by
  simp only [arrangement, frozen (index_le n), flip]
  split <;> rfl

theorem arrangement_injective (n : ℕ) : Function.Injective (arrangement n) := by
  induction n with
  | zero => intro i j h; simpa [arrangement] using h
  | succ n ih =>
    intro i j h
    rw [arrangement_succ, arrangement_succ] at h
    have hh := congrArg (flip n (a (reversalIndex n))) (ih h)
    simpa only [flip_twice] using hh

theorem positive_arrangement (n i : ℕ) : 0 < arrangement n i := by
  induction n generalizing i with
  | zero => simp [arrangement]
  | succ n ih => rw [arrangement_succ]; exact ih _

theorem arrangement_onto (n m : ℕ) (h : 0 < m) : ∃ i, arrangement n i = m := by
  induction n with
  | zero => exact ⟨m-1, by change m - 1 + 1 = m; omega⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨flip n (a (reversalIndex n)) i, by rw [arrangement_succ, flip_twice, hi]⟩

theorem output_injective : Function.Injective a := by
  intro i j h
  apply arrangement_injective (max i j)
  rwa [frozen (le_max_left i j), frozen (le_max_right i j)]

private theorem unchanged_above {n B : ℕ} (hb : ∀ i < n, i+a (reversalIndex i) ≤ B)
    {j : ℕ} (hj : B < j) : arrangement n j = j+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := hb n (by omega)
    rw [arrangement_succ, flip, if_neg (by omega)]
    exact ih fun i hi => hb i (by omega)

private theorem values_bounded {n B : ℕ} (hb : ∀ i < n, i+a (reversalIndex i) ≤ B)
    {j : ℕ} (hj : j ≤ B) : arrangement n j ≤ B+1 := by
  by_contra! hh
  have ha := unchanged_above hb (j := arrangement n j-1) (by omega)
  have hz : arrangement n (arrangement n j-1) = arrangement n j := by omega
  have := arrangement_injective n hz
  omega

theorem linear_bound (n : ℕ) : a n ≤ 2*n+2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply values_bounded (B := 2*n+1) _ (by omega)
    intro i hi
    have hidx := index_le i
    have hlow := ih (reversalIndex i) (by omega)
    have hsmall := twice_index_le i
    omega

theorem excess_bound (n : ℕ) : a n ≤ n + 2*row n + 1 := by
  apply values_bounded (B := n + 2*row n) _ (by omega)
  intro i hi
  have h := linear_bound (reversalIndex i)
  have hrow := row_mono hi.le
  have ht := tri_mono hrow
  have hi' := index_identity i
  have hn := index_identity n
  have hri := index_lt_row i
  have hrn := index_lt_row n
  omega

/-- After a whole descending row, all positions further than twice the
row of the maximal address still hold their original positive labels. -/
theorem triangular_tail {r j : ℕ} (hj : tri r + 2*row (r-1) < j) :
    arrangement (tri r) j = j+1 := by
  apply unchanged_above _ hj
  intro i hi
  have hr := row_le_of_lt hi
  have ht := tri_mono hr
  have hidx := index_lt_row i
  have hx := index_identity i
  have h := excess_bound (reversalIndex i)
  have hb := row_mono (show reversalIndex i ≤ r-1 by omega)
  omega

/-- A numerical form of the fourth-root width, valid at every nonzero
triangular boundary. -/
theorem fourth_power_bound {r : ℕ} (hr : 0 < r) :
    (2 * row (r-1))^4 ≤ 512 * tri r := by
  have divbound (k : ℕ) : k * (k+1) ≤ 2 * tri k + 1 := by
    unfold tri
    omega
  have hprev := prev_tri_le (r-1)
  have hs : row (r-1) * row (r-1) ≤ 4*r := by
    cases he : row (r-1) with
    | zero => simp
    | succ k =>
      rw [he, Nat.succ_sub_one] at hprev
      have hk := divbound k
      have ht : tri k + 1 ≤ r := by omega
      nlinarith [Nat.zero_le (k*k)]
  have hs2 := Nat.mul_self_le_mul_self hs
  have htri := divbound r
  nlinarith

/-- By stage 2N, all but at most a fourth-root number of the labels up
to N have already appeared. -/
theorem prefix_omissions_fourth_power (N : ℕ) (S : Finset ℕ)
    (bounds : ∀ m ∈ S, 0 < m ∧ m ≤ N)
    (omitted : ∀ m ∈ S, ∀ i ≤ 2*N, a i ≠ m) : S.card^4 ≤ 1024*N := by
  classical
  by_cases hn : N=0
  · have hs : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm => by
      have := bounds m hm
      omega
    simp [hs]
  let r := row (N-1)
  have he := index_lt_tri (N-1)
  have hN : N ≤ tri r := by
    change N ≤ tri (row (N-1))
    omega
  have hr : 0 < r := by
    by_contra! h
    obtain hr0 : r=0 := by omega
    simp [hr0,tri] at hN
    omega
  have hi := index_identity (N-1)
  have hi' := index_le (N-1)
  change (N-1)+1+reversalIndex (N-1) = tri r at hi
  let W := Finset.Ioc (tri r) (tri r+2*row (r-1))
  have sub : S ⊆ W.image (arrangement (tri r)) := by
    intro m hm
    obtain ⟨hm0,hmN⟩ := bounds m hm
    obtain ⟨j,hj⟩ := arrangement_onto (tri r) m hm0
    refine Finset.mem_image.mpr ⟨j,Finset.mem_Ioc.mpr ⟨?_,?_⟩,hj⟩
    · by_contra! h
      exact omitted m hm j (by omega) (by rwa [frozen h] at hj)
    · by_contra! h
      have := triangular_tail h
      omega
  have hcard : S.card ≤ 2*row (r-1) := by
    calc S.card ≤ (W.image (arrangement (tri r))).card := Finset.card_le_card sub
         _ ≤ W.card := Finset.card_image_le
         _ = _ := by simp [W]
  have hpow := Nat.pow_le_pow_left hcard 4
  have hquart := fourth_power_bound hr
  omega

/-- At most a fourth-root number of labels up to N are permanently omitted. -/
theorem omitted_labels_fourth_power (N : ℕ) (S : Finset ℕ)
    (bounds : ∀ m ∈ S, 0 < m ∧ m ≤ N)
    (omitted : ∀ m ∈ S, ∀ i, a i ≠ m) : S.card^4 ≤ 1024*N :=
  prefix_omissions_fourth_power N S bounds fun m hm i _ => omitted m hm i

/-- An elementary density-one statement. Given any denominator b, the
fraction of omitted labels in every sufficiently long initial interval
is at most one over b. -/
theorem omitted_labels_density_zero (b : ℕ) : ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset ℕ,
    (∀ m ∈ S, 0 < m ∧ m ≤ N) → (∀ m ∈ S, ∀ i, a i ≠ m) → b*S.card ≤ N := by
  refine ⟨1024*b*b, ?_⟩
  intro N hN S hb ho
  by_cases hc : S.card ≤ 1024*b
  · nlinarith [Nat.mul_le_mul_right b hc]
  have h := omitted_labels_fourth_power N S hb ho
  have hs : S.card ≤ S.card^3 := Nat.le_self_pow (by decide) _
  have hx := Nat.mul_le_mul_right S.card (show 1024*b ≤ S.card^3 by omega)
  nlinarith


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271863.main := by
  intro inner outer
  change ∀ B M : ℕ, ∃ R : ℕ, ∀ r ≥ R, ∀ d : ℕ, 0 < d → d ≤ B → M < arrangement (tri r) (tri r+d) at inner
  change ∀ m : ℕ, ∃ B : ℕ, ∀ R : ℕ, ∃ r ≥ R, ∀ d : ℕ, B < d → d ≤ 2*row (r-1) → arrangement (tri r) (tri r+d) ≠ m at outer
  refine ⟨output_injective, fun i => positive_arrangement i i, ?_⟩
  intro m hm
  obtain ⟨B,hB⟩ := outer m
  obtain ⟨R,hR⟩ := inner B m
  obtain ⟨r,hr,ho⟩ := hB (max R m)
  obtain ⟨j,hj⟩ := arrangement_onto (tri r) m hm
  have ht := self_le_tri r
  by_cases hjt : j ≤ tri r
  · exact ⟨j, by rwa [frozen hjt] at hj⟩
  have hd : 0 < j-tri r := by omega
  have he : tri r+(j-tri r) = j := by omega
  have hw : j-tri r ≤ 2*row (r-1) := by
    by_contra! h
    have := triangular_tail (r:=r) (j:=j) (by omega)
    omega
  by_cases low : j-tri r ≤ B
  · have := hR r (by omega) _ hd low
    rw [he,hj] at this
    omega
  · exact (ho _ (by omega) hw (by rwa [he])).elim

private theorem captured_absent {m i : ℕ} (hm : a i = m) (r : ℕ) (hr : i ≤ r)
    (d : ℕ) (hd : 0 < d) : arrangement (tri r) (tri r+d) ≠ m := by
  have hf := frozen (le_trans hr (self_le_tri r))
  intro he
  have h := arrangement_injective (tri r) (he.trans (hf.trans hm).symm)
  have := self_le_tri r
  omega

/-- Under surjectivity both assertions hold. In fact every fixed finite set
of labels eventually disappears from the entire tail of every boundary. -/
theorem necessary_of_coverage (cover : ∀ m : ℕ, 0 < m → ∃ i, a i=m) : H1 ∧ H2 := by
  constructor
  · change ∀ B M : ℕ, ∃ R : ℕ, ∀ r ≥ R, ∀ d : ℕ, 0 < d → d ≤ B → M < arrangement (tri r) (tri r+d)
    intro B M
    induction M with
    | zero => exact ⟨0,fun r _ d _ _ => positive_arrangement _ _⟩
    | succ M ih =>
      obtain ⟨R,hR⟩ := ih
      obtain ⟨i,hi⟩ := cover (M+1) (by omega)
      refine ⟨max R i, ?_⟩
      intro r hr d hd hB
      have h := hR r (by omega) d hd hB
      have hn := captured_absent hi r (by omega) d hd
      omega
  · intro m
    by_cases hm : m=0
    · subst m
      exact ⟨0,fun R => ⟨R,le_rfl,fun d _ _ => Nat.ne_of_gt (positive_arrangement _ _)⟩⟩
    obtain ⟨i,hi⟩ := cover m (by omega)
    exact ⟨0,fun R => ⟨max R i,le_max_left _ _,fun d hd _ =>
      captured_absent hi _ (le_max_right _ _) _ hd⟩⟩

end
end OMA.R_oeis_a271863_R2
