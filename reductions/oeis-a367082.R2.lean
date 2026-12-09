import OMAStatements.S_oeis_a367082

/-!
For A367082, the 7 December 2026 team note by @sunidhiashtekar described
the prime introduction and ordering invariant. We prove that every prime p
actually appears among the first p²+2 entries: a missing p bounds each driver
by p, and its multiple d*p bounds the next term by p². Distinctness completes
the counting argument. The composite range is left open.
-/
namespace OMA.R_oeis_a367082_R2

open OMA.S_oeis_a367082

private def sym (x y : ℕ) := {r : ℕ | r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y)}

private theorem sym_finite {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : (sym x y).Finite := by
  apply (Set.finite_Iic (max x y)).subset
  rintro r ⟨_,h⟩
  by_cases hd : r ∣ x
  · exact (Nat.le_of_dvd hx hd).trans (le_max_left _ _)
  · have hy' : r ∣ y := by by_contra no; exact hd (h.mpr no)
    exact (Nat.le_of_dvd hy hy').trans (le_max_right _ _)

private theorem q_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : (q x y).Prime := by
  classical
  unfold q
  split_ifs with h
  · exact ((show (sym x y).Nonempty from h).csSup_mem (sym_finite hx hy)).1
  · apply (Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y}) ?_).1
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max x y + 1)
    exact ⟨p,prime, fun h => by have := Nat.le_of_dvd hx h; omega,
      fun h => by have := Nat.le_of_dvd hy h; omega⟩

private theorem selector_le {x y p : ℕ} (hp : p.Prime) (_hx : 0 < x) (_hy : 0 < y)
    (bound : ∀ r : ℕ, r.Prime → (r ∣ x ∨ r ∣ y) → r ≤ p)
    (nx : ¬ p ∣ x) (ny : ¬ p ∣ y) : q x y ≤ p := by
  classical
  unfold q
  split_ifs with h
  · apply csSup_le h
    rintro r ⟨hr, hd⟩
    exact bound r hr (by by_cases h : r ∣ y; exact Or.inr h; exact Or.inl (hd.mpr h))
  · exact Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬ r ∣ x ∧ ¬ r ∣ y}) ⟨hp,nx,ny⟩

private theorem selector_eq {x y p : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (bound : ∀ r : ℕ, r.Prime → (r ∣ x ∨ r ∣ y) → r ≤ p)
    (dx : p ∣ x) (ny : ¬ p ∣ y) : q x y = p := by
  classical
  have pm : p ∈ sym x y := ⟨hp, fun _ => ny, fun _ => dx⟩
  have nonempty : (sym x y).Nonempty := ⟨_,pm⟩
  rw [q, if_pos (show ∃ r : ℕ, r.Prime ∧ (r ∣ x ↔ ¬ r ∣ y) from nonempty)]
  apply le_antisymm _ (le_csSup (sym_finite hx hy).bddAbove pm)
  apply csSup_le nonempty
  rintro r ⟨hr,hd⟩
  exact bound r hr (by by_cases h : r ∣ y; exact Or.inr h; exact Or.inl (hd.mpr h))

private noncomputable def driver (L : List ℕ) := q (L.getLastD 0) (L.dropLast.getLastD 0)
private def ok (L : List ℕ) (m : ℕ) := 0 < m ∧ m ∉ L ∧ driver L ∣ m

private theorem chosen {L : List ℕ} (hd : 0 < driver L) : ok L (next L) := by
  classical
  apply Nat.sInf_mem (s := {m : ℕ | ok L m})
  let v := L.sum + 1
  have hn : v * driver L ∉ L := by
    intro hm
    have h := List.le_sum_of_mem hm
    have hg : v ≤ v*driver L := Nat.le_mul_of_pos_right _ hd
    dsimp [v] at *; omega
  exact ⟨v*driver L, Nat.mul_pos (by dsimp [v]; omega) hd, hn, dvd_mul_left _ _⟩

private theorem next_le {L : List ℕ} {m : ℕ} (h : ok L m) : next L ≤ m :=
  Nat.sInf_le (s := {m : ℕ | ok L m}) h

private theorem len (n : ℕ) : (terms n).length = n+2 := by induction n <;> simp_all [terms]
private theorem last_mem {L : List ℕ} (h : L ≠ []) : L.getLastD 0 ∈ L := by
  cases L with
  | nil => contradiction
  | cons a xs => simpa only [List.getLastD_cons] using List.getLastD_mem_cons (a := a) (l := xs)
private theorem nonnil (n : ℕ) : terms n ≠ [] := by intro h; have := len n; rw [h] at this; simp at this
private theorem nonnil_drop (n : ℕ) : (terms n).dropLast ≠ [] := by
  intro h; have hh := congrArg List.length h; simp [len] at hh
private theorem last0 (n : ℕ) : (terms n).getLastD 0 ∈ terms n := last_mem (nonnil _)
private theorem earlier0 (n : ℕ) : (terms n).dropLast.getLastD 0 ∈ (terms n).dropLast := last_mem (nonnil_drop _)
private theorem data_ok (n : ℕ) : (∀ x ∈ terms n, 0 < x) ∧ (terms n).Nodup := by
  induction n with
  | zero => norm_num [terms]
  | succ n ih =>
    have c := chosen (q_prime (ih.1 _ (last0 n)) (ih.1 _ (List.mem_of_mem_dropLast (earlier0 n)))).pos
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases (show x ∈ terms n ∨ x = next (terms n) by simpa [terms] using hx) with hx | rfl
      · exact ih.1 x hx
      · exact c.1
    · simp [terms, List.nodup_append, ih.2]
      rintro x hx rfl
      exact c.2.1 hx

private theorem missing_bound (p : ℕ) (hp : p.Prime) (n : ℕ) (notmem : p ∉ terms n) :
    (∀ x ∈ terms n, x ≤ p^2 ∧ ∀ r : ℕ, r.Prime → r ∣ x → r ≤ p) ∧
    ∀ x ∈ (terms n).dropLast, ¬p ∣ x := by
  induction n with
  | zero =>
    have hp2 := hp.two_le
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at notmem ⊢
    constructor
    · rintro x (rfl | rfl) <;> refine ⟨by nlinarith, fun r hr hd => ?_⟩
      · exact (Nat.le_of_dvd (by decide : 0<1) hd).trans (by omega)
      · exact (Nat.le_of_dvd (by decide : 0<2) hd).trans hp2
    · simp [Nat.dvd_one, hp.ne_one]
  | succ n ih =>
    have nh : p ∉ terms n ∧ next (terms n) ≠ p := by simpa [terms,eq_comm] using notmem
    obtain ⟨old,drop⟩ := ih nh.1
    let L := terms n
    let d := driver L
    have xm := last0 n
    have ym := earlier0 n
    have ym' := List.mem_of_mem_dropLast ym
    have xp := (data_ok n).1 _ xm
    have yp := (data_ok n).1 _ ym'
    have dp : d.Prime := q_prime xp yp
    have c : ok L (next L) := chosen dp.pos
    have bd (r : ℕ) (hr : r.Prime)
        (hit : r ∣ L.getLastD 0 ∨ r ∣ L.dropLast.getLastD 0) : r ≤ p := by
      rcases hit with h | h
      · exact (old _ xm).2 r hr h
      · exact (old _ ym').2 r hr h
    have nx : ¬p ∣ L.getLastD 0 := by
      intro hx
      have de : d=p := selector_eq hp xp yp bd hx (drop _ ym)
      have fit : ok L p := ⟨hp.pos,nh.1, by change d ∣ p; rw [de]⟩
      have hdvd : p ∣ next L := de ▸ c.2.2
      exact nh.2 (le_antisymm (next_le fit) (Nat.le_of_dvd c.1 hdvd))
    have no (x : ℕ) (hx : x ∈ L) : ¬p ∣ x := by
      by_cases eqn : x = L.getLastD 0
      · simpa [eqn] using nx
      · exact drop x (List.mem_dropLast_of_mem_of_ne_getLastD hx eqn)
    have hdp : d ≤ p := selector_le hp xp yp bd nx (drop _ ym)
    have fit : ok L (d*p) := ⟨Nat.mul_pos dp.pos hp.pos,
      fun hy => no _ hy (dvd_mul_left _ _), dvd_mul_right _ _⟩
    have sz := next_le fit
    obtain ⟨k,hk⟩ := c.2.2
    have kp : k ≤ p := by
      change next L = d*k at hk
      rw [hk] at sz
      exact Nat.le_of_mul_le_mul_left sz dp.pos
    have new : next L ≤ p^2 ∧ ∀ r : ℕ, r.Prime → r ∣ next L → r ≤ p := by
      refine ⟨sz.trans (by simpa [pow_two] using Nat.mul_le_mul_right p hdp), ?_⟩
      intro r hr hrm
      change next L = d*k at hk
      rw [hk] at hrm
      rcases hr.dvd_mul.mp hrm with h | h
      · exact (Nat.le_of_dvd dp.pos h).trans hdp
      · have hkpos : 0 < k := by
          apply Nat.pos_of_ne_zero
          intro h0
          exact c.1.ne' (by simpa [h0] using hk)
        exact (Nat.le_of_dvd hkpos h).trans kp
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases (show x ∈ terms n ∨ x = next L by simpa [terms,L] using hx) with hx | rfl
      · exact old x hx
      · exact new
    · simpa [terms, L] using no
private theorem older (i j : ℕ) (h : i ≤ j) : terms i <+: terms j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (List.prefix_append _ _)

private theorem read_at {n i : ℕ} (_hi : 1 ≤ i) (h : i ≤ n+2) :
    a i = (terms n)[i-1]'(by rw [len]; omega) := by
  have bi : i-1 < (terms i).length := by rw [len]; omega
  rw [a, List.getD_eq_getElem (terms i) 0 bi]
  by_cases ij : i ≤ n
  · exact (older i n ij).getElem bi
  · exact ((older n i (by omega)).getElem (by rw [len]; omega : i-1 < (terms n).length)).symm

private theorem index_of_mem {n x : ℕ} (h : x ∈ terms n) :
    ∃ i, 1 ≤ i ∧ i ≤ n+2 ∧ a i = x := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem h
  have bj := hj
  rw [len] at bj
  exact ⟨j+1,by omega,by omega, by simpa using (read_at (n := n) (i := j+1) (by omega) (by omega)).trans (by simpa using he)⟩

/-- All primes are represented, with a quadratic bound on their position. -/
theorem prime_by_square {p : ℕ} (hp : p.Prime) : ∃ i, 1 ≤ i ∧ i ≤ p^2+2 ∧ a i = p := by
  apply index_of_mem (n := p^2)
  by_contra missing
  have h := (missing_bound p hp (p^2) missing).1
  have sub : (terms (p^2)).toFinset ⊆ Finset.range (p^2+1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h x (List.mem_toFinset.mp hx)).1)
  have hc := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (data_ok _).2, len, Finset.card_range] at hc
  omega

private theorem pos_a {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  rw [read_at (n := i) hi (by omega)]
  exact (data_ok i).1 _ (List.getElem_mem _)

private theorem inj_a {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i=j := by
  let n := i+j
  rw [read_at (n:=n) hi (by dsimp[n]; omega), read_at (n:=n) hj (by dsimp[n]; omega)] at h
  have hh := (data_ok n).2.getElem_inj_iff.mp h
  omega

private theorem prime_order {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : (a i).Prime)
    (hq : (a j).Prime) (lt : a i < a j) : i < j := by
  by_contra! hji
  have jbig : 2 ≤ j := by
    by_contra! hj0
    have eq1 : j=1 := by omega
    rw [eq1] at hq
    norm_num [a,terms] at hq
  let n := j-2
  have last : j = n+2 := by dsimp[n];omega
  have qmem : a j ∈ terms n := by
    rw [read_at (n := n) hj last.le]
    exact List.getElem_mem _
  by_cases h : a i ∈ terms n
  · obtain ⟨v,hv,ub,eqv⟩ := index_of_mem h
    have := inj_a hv hi eqv
    have : i = j := by omega
    simp [this] at lt
  · have hb := ((missing_bound _ hp n h).1 _ qmem).2 _ hq (dvd_refl _)
    omega

/-- Every composite power of two appears. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ i, 1 ≤ i ∧ a i = 2^k

/-- Every composite integer other than a power of two appears. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → ¬m.Prime → (¬∃ k : ℕ, m = 2^k) →
  ∃ i, 1 ≤ i ∧ a i = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367082.main := by
  intro twos other
  refine ⟨⟨?_, ?_, ?_⟩, fun _ _ => prime_order⟩
  · intro i hi
    change 1 ≤ i at hi
    change 1 ≤ a i
    have := pos_a hi
    omega
  · exact fun _ hi _ hj h => inj_a hi hj h
  · intro m hm
    change 1 ≤ m at hm
    by_cases h1 : m=1
    · exact ⟨1,by decide,by simp [h1,a,terms]⟩
    by_cases hp : m.Prime
    · obtain ⟨i,hi,_,hh⟩ := prime_by_square hp
      exact ⟨i,hi,hh⟩
    by_cases htw : ∃ k : ℕ, m=2^k
    · obtain ⟨k,rfl⟩ := htw
      have hk : 2 ≤ k := by
        by_contra! hh
        interval_cases k <;> norm_num at *
      exact twos k hk
    · exact other m (by omega) hp htw

end OMA.R_oeis_a367082_R2
