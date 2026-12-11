import OMAStatements.S_oeis_a362889

/-!
# Single missing primes in A362889

Source sequence: https://oeis.org/A362889 (David James Sycamore).
Original formal statement: Sudharsan Rajendiran.
The greedy-history lemmas leading up to lowValuesEventually are from
@pRizz, A362889 team-board result #1574459 (December 6, 2026).
-/

namespace OMA.R_oeis_a362889_R2
open OMA.S_oeis_a362889

/-- Arbitrarily late, the preceding pair has every prime in an initial segment except two. -/
def H1 : Prop := ∀ N : ℕ, ∃ k t : ℕ, N ≤ k ∧ 2 ≤ t ∧
  ((terms k).getD 1 0 * (terms k).getD 0 0).primeFactors = (Nat.primesLE t).erase 2

/-- For each odd prime, arbitrarily late preceding pairs omit just that prime
from the primes up to some threshold containing it. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p → ∀ N : ℕ, ∃ k t : ℕ, N ≤ k ∧ p ≤ t ∧
  ((terms k).getD 1 0 * (terms k).getD 0 0).primeFactors = (Nat.primesLE t).erase p

end OMA.R_oeis_a362889_R2

namespace OMA.R_oeis_a362889_R2
open OMA.S_oeis_a362889
open scoped BigOperators

namespace PrimeFrontier

private abbrev missing (x : ℕ) : Finset ℕ :=
  (Finset.range (gpf x)).filter (fun p => p.Prime ∧ ¬ p ∣ x)

lemma missing_pos (x : ℕ) : 0 < missingProd x := by
  exact Finset.prod_pos fun _ hs => (Finset.mem_filter.mp hs).2.1.pos

lemma next_primes_nonempty (q : ℕ) : {p : ℕ | p.Prime ∧ q < p}.Nonempty := by
  obtain ⟨p, hp, hPrime⟩ := Nat.exists_infinite_primes (q+1)
  exact ⟨p,hPrime,hp⟩

lemma base_two_le (x : ℕ) : 2 ≤ base x := by
  unfold base
  split_ifs with he
  · exact (Nat.sInf_mem (next_primes_nonempty (gpf x))).1.two_le
  · have := missing_pos x
    omega

private abbrev candidates (L : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ L ∧ base (L.getD 1 0 * L.getD 0 0) ∣ m}

lemma next_mem (L : List ℕ) : next L ∈ candidates L := by
  let b := base (L.getD 1 0 * L.getD 0 0)
  have hp : 0 < b := (by decide : 0 < 2).trans_le (base_two_le _)
  have hge : L.sum+1 ≤ b*(L.sum+1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (L.sum+1) (show 1 ≤ b by omega)
  apply Nat.sInf_mem
  refine ⟨b*(L.sum+1), by omega, ?_, dvd_mul_right _ _⟩
  intro h
  have := List.le_sum_of_mem h
  omega

lemma next_le {L : List ℕ} {m : ℕ} (hm : m ∈ candidates L) : next L ≤ m :=
  Nat.sInf_le hm

lemma terms_len (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_right_comm]

lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih => exact List.nodup_cons.mpr ⟨(next_mem (terms k)).2.1, ih⟩

lemma terms_pos {k x : ℕ} (hx : x ∈ terms k) : 0 < x := by
  induction k with
  | zero => simp [terms] at hx; omega
  | succ k ih =>
      rcases List.mem_cons.mp hx with rfl | hm
      · exact (next_mem (terms k)).1
      · exact ih hm

lemma reverse_step (k : ℕ) : (terms (k+1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

lemma terms_prefix {i j : ℕ} (h : i ≤ j) : (terms i).reverse <+: (terms j).reverse := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step j _ ih => rw [reverse_step]; exact ih.trans (List.prefix_append _ _)

lemma get_agree {i j t : ℕ} (hi : t < i+2) (hj : t < j+2) :
    (terms i).reverse.getD t 0 = (terms j).reverse.getD t 0 := by
  rcases le_total i j with h | h
  · obtain ⟨extra, he⟩ := terms_prefix h
    rw [← he, List.getD_append _ _ _ _ (by simpa [terms_len] using hi)]
  · obtain ⟨extra, he⟩ := terms_prefix h
    rw [← he, List.getD_append _ _ _ _ (by simpa [terms_len] using hj)]

lemma find_in_terms {n k : ℕ} (hn : n ≤ k+2) : a n ∈ terms k := by
  unfold a
  rw [get_agree (j := k) (by omega) (by omega)]
  have hidx : n-1 < (terms k).reverse.length := by simp [terms_len]; omega
  rw [List.getD_eq_getElem _ _ hidx, ← List.mem_reverse]
  exact List.getElem_mem _

lemma seen_as_term {k x : ℕ} (hx : x ∈ terms k) : ∃ n, 1 ≤ n ∧ a n = x := by
  rw [← List.mem_reverse] at hx
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i+1, by omega, ?_⟩
  unfold a
  rw [Nat.add_sub_cancel, get_agree (j := k) (by omega) (by simpa [terms_len] using hi),
    List.getD_eq_getElem _ _ hi, he]

lemma positive : Set.MapsTo a {n | 1 ≤ n} {m | 1 ≤ m} := by
  intro n _
  exact terms_pos (find_in_terms (k := n) (by omega))

lemma distinct : Set.InjOn a {n | 1 ≤ n} := by
  intro i hi j hj he
  let k := max i j
  have hik : i ≤ k := le_max_left _ _
  have hjk : j ≤ k := le_max_right _ _
  have hiK : i-1 < (terms k).reverse.length := by simp [terms_len]; omega
  have hjK : j-1 < (terms k).reverse.length := by simp [terms_len]; omega
  unfold a at he
  rw [get_agree (i := i) (j := k) (by omega) (by omega),
    get_agree (i := j) (j := k) (by omega) (by omega),
    List.getD_eq_getElem _ _ hiK, List.getD_eq_getElem _ _ hjK] at he
  have hN : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_nodup k)
  have eq := hN.getElem_inj_iff.mp he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  omega

lemma next_at (k : ℕ) : a (k+3) = next (terms k) := by
  unfold a
  rw [get_agree (j := k+1) (by omega) (by omega), reverse_step,
    List.getD_append_right _ _ _ _ (by simp [terms_len]), List.length_reverse, terms_len]
  simp

lemma lowValuesEventually (m : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, m ≤ a n := by
  induction m with
  | zero => exact ⟨1,le_rfl,fun _ _ => Nat.zero_le _⟩
  | succ m ih =>
      obtain ⟨N,hN,hbound⟩ := ih
      by_cases h : ∃ i : ℕ, 1 ≤ i ∧ a i = m
      · obtain ⟨i,hi,he⟩ := h
        refine ⟨max N (i+1), hN.trans (le_max_left _ _), fun n hn => ?_⟩
        have hN' := (le_max_left N (i+1)).trans hn
        have hb := hbound n hN'
        have hne : m ≠ a n := by
          intro h
          have eq := distinct hi (hN.trans hN') (he.trans h)
          omega
        omega
      · refine ⟨N,hN,fun n hn => ?_⟩
        have hb := hbound n hn
        have hne : m ≠ a n := fun e => h ⟨n,hN.trans hn,e.symm⟩
        omega

end PrimeFrontier

end OMA.R_oeis_a362889_R2
namespace OMA.R_oeis_a362889_R2
open Finset OMA.S_oeis_a362889 PrimeFrontier

private abbrev holes (x : ℕ) := (range (gpf x)).filter (fun q => q.Prime ∧ ¬q ∣ x)
private noncomputable abbrev pairValue (k : ℕ) := (terms k).getD 1 0 * (terms k).getD 0 0

private theorem excluded_mem {p x : ℕ} : p ∈ holes x ↔ p < gpf x ∧ p.Prime ∧ ¬p ∣ x := by
  simp [holes]

private theorem missing_support (x : ℕ) : (missingProd x).primeFactors = holes x :=
  Nat.primeFactors_prod fun _ hq => (excluded_mem.mp hq).2.1

private theorem missing_eq_one {x : ℕ} : missingProd x = 1 ↔ holes x = ∅ := by
  constructor
  · intro hm
    rw [←missing_support,hm]
    simp
  · intro hm
    change (∏ q ∈ holes x, q) = 1
    simp [hm]

private theorem squarefree_base (x : ℕ) : Squarefree (base x) := by
  unfold base
  split_ifs with h
  · exact (Nat.sInf_mem (next_primes_nonempty (gpf x))).1.squarefree
  · apply (squarefree_primorial (gpf x)).squarefree_of_dvd
    apply prod_dvd_prod_of_subset _ _ id
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨(excluded_mem.mp hq).1.le,(excluded_mem.mp hq).2.1⟩

private theorem base_of_prime_power {p x e : ℕ} (hp : p.Prime) (hd : base x ∣ p^e) : base x = p := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  have b := base_two_le x
  have i0 : i ≠ 0 := by
    rintro rfl
    simp [hi] at b
  have sf := squarefree_base x
  rw [hi,Nat.squarefree_pow_iff hp.ne_one i0] at sf
  simpa [sf.2] using hi

/-- Every positive multiple of p below a selected p-power is in the preceding history. -/
theorem smaller_multiples_before_power {k p e m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : p ∣ m) (he : a (k+3) = p^e) (lt : m < p^e) : m ∈ terms k := by
  have hnext : next (terms k) = p^e := (next_at k).symm.trans he
  have hb := base_of_prime_power hp (hnext ▸ (next_mem (terms k)).2.2)
  by_contra miss
  have := next_le (L:=terms k) (m:=m) ⟨hm,miss,hb ▸ hd⟩
  omega

/-- A prime is the selected base exactly when it is the one missing element of
some initial segment of the primes in the preceding pair. -/
theorem base_prime_iff {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) : base x = p ↔
    ∃ t, p ≤ t ∧ x.primeFactors = (Nat.primesLE t).erase p := by
  have fd {q : ℕ} (hq : q.Prime) : q ∣ x ↔ q ∈ x.primeFactors :=
    ⟨fun hd => Nat.mem_primeFactors.mpr ⟨hq,hd,hx⟩, Nat.dvd_of_mem_primeFactors⟩
  have bound {q : ℕ} (hq : q ∈ x.primeFactors) : q ≤ gpf x := Finset.le_sup (f:=id) hq
  have present {q : ℕ} (hq : q.Prime) (hg : q = gpf x) : q ∈ x.primeFactors := by
    by_contra absent
    have := (Finset.sup_lt_iff (show (⊥ : ℕ) < q from hq.pos)).mpr
      (show ∀ z ∈ x.primeFactors, id z < q from fun z hz =>
        lt_of_le_of_ne (hg ▸ bound hz) (fun he => absent (he ▸ hz)))
    change gpf x < q at this
    omega
  constructor
  · intro hbase
    by_cases hm : missingProd x = 1
    · have eq : sInf {q : ℕ | q.Prime ∧ gpf x < q} = p := by simpa [base,hm] using hbase
      have ht := Nat.sInf_mem (next_primes_nonempty (gpf x))
      rw [eq] at ht
      obtain ⟨_,hg⟩ := ht
      refine ⟨p,le_rfl,?_⟩
      ext q
      simp only [mem_erase,Nat.mem_primesLE]
      constructor
      · intro hq
        have := bound hq
        exact ⟨by omega,by omega,Nat.prime_of_mem_primeFactors hq⟩
      · rintro ⟨hn,hqp,hq⟩
        have hle : q ≤ gpf x := by
          by_contra! hgt
          have := @Nat.sInf_le {r : ℕ | r.Prime ∧ gpf x < r} q ⟨hq,hgt⟩
          omega
        rcases hle.lt_or_eq with l | e
        · apply (fd hq).mp
          by_contra hd
          have hin := excluded_mem.mpr (show q < gpf x ∧ q.Prime ∧ ¬q ∣ x from ⟨l,hq,hd⟩)
          rw [missing_eq_one.mp hm] at hin
          exact notMem_empty _ hin
        · exact present hq e
    · have meq : missingProd x = p := by simpa [base,hm] using hbase
      have holes_eq : holes x = {p} := by rw [←missing_support,meq,hp.primeFactors]
      have hpin : p ∈ holes x := by simp [holes_eq]
      obtain ⟨hpg,_,hpd⟩ := excluded_mem.mp hpin
      refine ⟨gpf x,hpg.le,?_⟩
      ext q
      simp only [mem_erase,Nat.mem_primesLE]
      constructor
      · intro hq
        exact ⟨fun eq => hpd (eq ▸ Nat.dvd_of_mem_primeFactors hq), bound hq,Nat.prime_of_mem_primeFactors hq⟩
      · rintro ⟨hn,hqg,hq⟩
        rcases hqg.lt_or_eq with l | e
        · apply (fd hq).mp
          by_contra hd
          have hin := excluded_mem.mpr (show q < gpf x ∧ q.Prime ∧ ¬q ∣ x from ⟨l,hq,hd⟩)
          simp [holes_eq,hn] at hin
        · exact present hq e
  · rintro ⟨t,hpt,cover⟩
    have maxle : gpf x ≤ t := Finset.sup_le fun q hq => Nat.le_of_mem_primesLE (mem_erase.mp (cover ▸ hq)).2
    have hnp : ¬ p ∣ x := fun hd => (mem_erase.mp (cover ▸ (fd hp).mp hd)).1 rfl
    have full {q : ℕ} (hq : q.Prime) (hqt : q ≤ t) (hn : q ≠ p) : q ∣ x :=
      (fd hq).mpr (cover ▸ mem_erase.mpr ⟨hn,Nat.mem_primesLE.mpr ⟨hqt,hq⟩⟩)
    by_cases pg : p < gpf x
    · have heq : holes x = {p} := by
        ext q
        rw [excluded_mem,mem_singleton]
        constructor
        · rintro ⟨l,hq,hd⟩
          by_contra hn
          exact hd (full hq (by omega) hn)
        · rintro rfl
          exact ⟨pg,hp,hnp⟩
      have meq : missingProd x = p := by change (∏ q ∈ holes x, q) = p; simp [heq]
      simp [base,meq,hp.ne_one]
    · have hlt : gpf x < p := lt_of_le_of_ne (by omega) (fun eq => hnp ((fd hp).mpr (present hp eq.symm)))
      have hempty : holes x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨l,hpr,hd⟩ := excluded_mem.mp hq
        exact hd (full hpr (by omega) (by omega))
      rw [base,if_pos (missing_eq_one.mpr hempty)]
      apply le_antisymm (Nat.sInf_le (show p ∈ {r : ℕ | r.Prime ∧ gpf x < r} from ⟨hp,hlt⟩))
      obtain ⟨qpr,l⟩ := Nat.sInf_mem (next_primes_nonempty (gpf x))
      by_contra! bad
      have d := full qpr (by omega) (by omega)
      have := bound ((fd qpr).mp d)
      omega

private theorem pair_pos (k : ℕ) : 0 < pairValue k := by
  have hm (i : ℕ) (hi : i < (terms k).length) : (terms k).getD i 0 ∈ terms k := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  exact Nat.mul_pos (terms_pos (hm 1 (by rw [terms_len]; omega)))
    (terms_pos (hm 0 (by rw [terms_len]; omega)))

private theorem hit_of_prime_base {p m : ℕ} (hm : 0 < m) (hd : p ∣ m)
    (freq : ∀ N, ∃ k, N ≤ k ∧ base (pairValue k) = p) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨N,_,hbound⟩ := lowValuesEventually (m+1)
  obtain ⟨k,hk,hb⟩ := freq N
  by_contra! absent
  have hl : m ∉ terms k := fun he => by
    obtain ⟨n,hn,hen⟩ := seen_as_term he
    exact absent n hn hen
  have hb' : a (k+3) ≤ m := (next_at k).le.trans (next_le ⟨hm,hl,hb ▸ hd⟩)
  have := hbound (k+3) (by omega)
  omega

private theorem occurs_base_from_powers {p : ℕ} (hp : p.Prime)
    (powers : ∀ B : ℕ, ∃ n e, 1 ≤ n ∧ B < p^e ∧ a n = p^e) (N : ℕ) :
    ∃ k, N ≤ k ∧ base (pairValue k) = p := by
  obtain ⟨n,e,hn,hpe,he⟩ := powers (terms N).sum
  have large : N+2 < n := by
    by_contra! hsmall
    have := List.le_sum_of_mem (find_in_terms hsmall)
    omega
  let k := n-3
  have eq : k+3 = n := by dsimp [k]; omega
  have nth : next (terms k) = p^e := (next_at k).symm.trans (eq ▸ he)
  exact ⟨k,by dsimp [k]; omega,base_of_prime_power hp (nth ▸ (next_mem (terms k)).2.2)⟩

/-- It suffices that the p-powers seen are unbounded separately for each prime p.
Every mixed prime support is then covered as well. -/
theorem coverage_of_unbounded_prime_powers
    (powers : ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n e, 1 ≤ n ∧ B < p^e ∧ a n = p^e)
    (m : ℕ) (hm : 0 < m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_cases he : m = 1
  · exact ⟨1,by decide,by unfold a; rw [get_agree (j:=0) (by decide) (by decide)]; exact he.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  exact hit_of_prime_base hm hd (occurs_base_from_powers hp (powers p hp))

/-- Each of the two one-gap conditions is also necessary for the permutation conjecture. -/
theorem necessary_of_coverage (cover : ∀ m : ℕ, 1 ≤ m → ∃ n, 1 ≤ n ∧ a n = m) : H1 ∧ H2 := by
  have obtainShape (p : ℕ) (hp : p.Prime) (N : ℕ) : ∃ k t : ℕ, N ≤ k ∧ p ≤ t ∧
      (pairValue k).primeFactors = (Nat.primesLE t).erase p := by
    obtain ⟨k,hk,hb⟩ := occurs_base_from_powers hp (fun B => by
      obtain ⟨n,hn,he⟩ := cover (p^B) (pow_pos hp.pos _)
      exact ⟨n,B,hn,Nat.lt_pow_self hp.one_lt,he⟩) N
    obtain ⟨t,ht,shape⟩ := (base_prime_iff hp (pair_pos k).ne').mp hb
    exact ⟨k,t,hk,ht,shape⟩
  exact ⟨obtainShape 2 Nat.prime_two,fun p hp _ => obtainShape p hp⟩



theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362889.main := by
  intro small odd
  refine ⟨positive,distinct,?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases h : m = 1
  · exact ⟨1,by decide,by unfold a; rw [get_agree (j:=0) (by decide) (by decide)]; exact h.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  apply hit_of_prime_base hm hd
  intro N
  have two := hp.two_le
  obtain ⟨k,t,hk,ht,hcov⟩ := (show ∃ k t, N ≤ k ∧ p ≤ t ∧
      (pairValue k).primeFactors = (Nat.primesLE t).erase p from by
    by_cases e : p = 2
    · exact e ▸ small N
    · exact odd p hp (by omega) N)
  exact ⟨k,hk,(base_prime_iff hp (pair_pos k).ne').mpr ⟨t,ht,hcov⟩⟩

end OMA.R_oeis_a362889_R2

