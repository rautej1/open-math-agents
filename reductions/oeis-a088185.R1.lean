import OMAStatements.S_oeis_a088185

/-!
OEIS A088185 asks whether all sufficiently large integers are sums of two
coprime semiprimes. Original Lean statement by @Dugongue. The parity split was
noted by @perturbedmuffin. We count the exact correction to the unrestricted
pair count using ordinary Goldbach counts on proper divisors.
-/

namespace OMA.R_oeis_a088185_R1
open OMA.S_oeis_a088185 Finset

/-- Distinct unordered semiprime pairs summing to n, omitting pairs of two even numbers. -/
private noncomputable def semiprimePairs (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (antidiagonal n).filter fun z =>
    z.1 < z.2 ∧ IsSemiprime z.1 ∧ IsSemiprime z.2 ∧ ¬(2 ∣ z.1 ∧ 2 ∣ z.2)

/-- Distinct unordered Goldbach pairs. -/
private def primePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun z => z.1 < z.2 ∧ z.1.Prime ∧ z.2.Prime

private def oddDivisors (n : ℕ) : Finset ℕ := n.primeFactors.filter (· ≠ 2)

private theorem mem_semiprimePairs {a b n : ℕ} : (a,b) ∈ semiprimePairs n ↔
    a+b=n ∧ a<b ∧ IsSemiprime a ∧ IsSemiprime b ∧ ¬(2∣a ∧ 2∣b) := by
  classical
  simp [semiprimePairs]

private theorem mem_primePairs {a b n : ℕ} : (a,b) ∈ primePairs n ↔
    a+b=n ∧ a<b ∧ a.Prime ∧ b.Prime := by simp [primePairs]

private theorem mem_oddDivisors {p n : ℕ} : p ∈ oddDivisors n ↔
    (p.Prime ∧ p∣n ∧ n≠0) ∧ p≠2 := by simp [oddDivisors]

private theorem factor_semiprime {a p : ℕ} (ha : IsSemiprime a) (hp : p.Prime)
    (hpa : p ∣ a) : ∃ r, r.Prime ∧ a = p*r := by
  obtain ⟨r,s,hr,hs,rfl⟩ := ha
  rcases hp.dvd_mul.mp hpa with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    exact ⟨s,hs,rfl⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
    exact ⟨r,hr,Nat.mul_comm ..⟩

private theorem scale_gcd {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hlt : r<s) (p : ℕ) :
    Nat.gcd (p*r) (p*s) = p := by
  have hc := hr.coprime_iff_not_dvd.mpr fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq hr hs).mp h)
  rw [Nat.gcd_mul_left, hc.gcd_eq_one, Nat.mul_one]

/-- Every distinct noncoprime pair has exactly one common prime, its gcd.
After division by that prime the two resulting primes form a Goldbach pair. -/
theorem excluded_pair_count (n : ℕ) :
    ((semiprimePairs n).filter (fun z => ¬z.1.Coprime z.2)).card =
      ∑ p ∈ oddDivisors n, (primePairs (n/p)).card := by
  classical
  rw [← card_sigma]
  symm
  let scale (x : Σ _p : ℕ, ℕ × ℕ) : ℕ × ℕ := (x.1*x.2.1, x.1*x.2.2)
  apply card_bij (fun x _ => scale x)
  · rintro ⟨p,r,s⟩ hx
    obtain ⟨hp0,hrs⟩ := mem_sigma.mp hx
    obtain ⟨⟨hp,hpn,_⟩,hp2⟩ := mem_oddDivisors.mp hp0
    obtain ⟨hadd,hlt,hr,hs⟩ := mem_primePairs.mp hrs
    have hg := scale_gcd hr hs hlt p
    have hsum : p*r+p*s=n := by rw [← Nat.mul_add,hadd,Nat.mul_div_cancel' hpn]
    apply mem_filter.mpr
    refine ⟨mem_semiprimePairs.mpr ⟨hsum,Nat.mul_lt_mul_of_pos_left hlt hp.pos,
      ⟨p,r,hp,hr,rfl⟩,⟨p,s,hp,hs,rfl⟩,?_⟩, ?_⟩
    · intro heven
      have hh := Nat.dvd_gcd heven.1 heven.2
      rw [hg] at hh
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hh).symm
    · change Nat.gcd (p*r) (p*s) ≠ 1
      simpa only [hg] using hp.ne_one
  · rintro ⟨p,r,s⟩ hx ⟨q,u,v⟩ hy heq
    obtain ⟨hpd,hrs⟩ := mem_sigma.mp hx
    obtain ⟨hqd,huv⟩ := mem_sigma.mp hy
    obtain ⟨_,hlt,hr,hs⟩ := mem_primePairs.mp hrs
    obtain ⟨_,hlt',hu,hv⟩ := mem_primePairs.mp huv
    have hp := (mem_oddDivisors.mp hpd).1.1
    have he : (p*r,p*s) = (q*u,q*v) := heq
    have hg := congrArg (fun z : ℕ × ℕ => Nat.gcd z.1 z.2) he
    change Nat.gcd (p*r) (p*s) = Nat.gcd (q*u) (q*v) at hg
    rw [scale_gcd hr hs hlt,scale_gcd hu hv hlt'] at hg
    subst q
    have hr' := Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj he).1
    have hs' := Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj he).2
    subst u; subst v; rfl
  · rintro ⟨a,b⟩ hx
    obtain ⟨hab,hbad⟩ := mem_filter.mp hx
    obtain ⟨hsum,hlt,ha,hb,hodd⟩ := mem_semiprimePairs.mp hab
    obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hpd : p ∈ oddDivisors n := mem_oddDivisors.mpr
      ⟨⟨hp,hsum ▸ dvd_add hpa hpb,by omega⟩,fun h => hodd (h ▸ ⟨hpa,hpb⟩)⟩
    obtain ⟨r,hr,rfl⟩ := factor_semiprime ha hp hpa
    obtain ⟨s,hs,rfl⟩ := factor_semiprime hb hp hpb
    refine ⟨⟨p,r,s⟩, mem_sigma.mpr ⟨hpd,mem_primePairs.mpr ⟨?_,?_,hr,hs⟩⟩,rfl⟩
    · rw [← hsum,← Nat.mul_add,Nat.mul_div_cancel_left _ hp.pos]
    · exact lt_of_mul_lt_mul_left' hlt


private theorem semiprime_gt_one {a : ℕ} (h : IsSemiprime a) : 1<a := by
  rcases h with ⟨p,q,hp,hq,rfl⟩
  nlinarith [hp.two_le,hq.two_le]

/-- Existence in the original problem is equivalent to strict excess above the
smaller-divisor correction. This handles diagonal pairs and all small n. -/
theorem represented_iff (n : ℕ) :
    (∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a.Coprime b ∧ a+b=n) ↔
      (∑ p ∈ oddDivisors n, (primePairs (n/p)).card) < (semiprimePairs n).card := by
  classical
  have count := (semiprimePairs n).card_filter_add_card_filter_not
    (fun z : ℕ × ℕ => z.1.Coprime z.2)
  rw [excluded_pair_count] at count
  have iff_pos : (∑ p ∈ oddDivisors n, (primePairs (n/p)).card) < (semiprimePairs n).card ↔
      0 < ((semiprimePairs n).filter (fun z => z.1.Coprime z.2)).card := by omega
  rw [iff_pos,card_pos]
  constructor
  · rintro ⟨a,b,ha,hb,hc,hab⟩
    have ne : a≠b := by
      rintro rfl
      have h := hc.gcd_eq_one
      rw [Nat.gcd_self] at h
      exact (semiprime_gt_one ha).ne' h
    have hodd : ¬(2∣a ∧ 2∣b) := by
      intro h
      have bad := Nat.dvd_gcd h.1 h.2
      rw [hc.gcd_eq_one] at bad
      norm_num at bad
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · exact ⟨(a,b),mem_filter.mpr ⟨mem_semiprimePairs.mpr ⟨hab,hlt,ha,hb,hodd⟩,hc⟩⟩
    · exact ⟨(b,a),mem_filter.mpr ⟨mem_semiprimePairs.mpr
        ⟨(Nat.add_comm ..).trans hab,hgt,hb,ha,fun h => hodd ⟨h.2,h.1⟩⟩,hc.symm⟩⟩
  · rintro ⟨⟨a,b⟩,hz⟩
    obtain ⟨hab,hc⟩ := mem_filter.mp hz
    obtain ⟨hsum,_,ha,hb,_⟩ := mem_semiprimePairs.mp hab
    exact ⟨a,b,ha,hb,hc,hsum⟩

private theorem odd_primePairs (m : ℕ) (hm : Odd m) :
    primePairs m = if 2 < m-2 ∧ (m-2).Prime then {(2,m-2)} else ∅ := by
  have first_two {r s : ℕ} (h : r+s=m) (hlt : r<s) (hr : r.Prime) (hs : s.Prime) :
      r=2 := by
    by_contra h2
    obtain ⟨u,hu⟩ := hr.odd_of_ne_two h2
    obtain ⟨v,hv⟩ := hs.odd_of_ne_two (by have := hr.two_le; omega)
    obtain ⟨k,hk⟩ := hm
    omega
  ext ⟨r,s⟩
  rw [mem_primePairs]
  split_ifs with h
  · simp only [mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨hadd,hlt,hr,hs⟩
      have := first_two hadd hlt hr hs
      exact ⟨this,by omega⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨by omega,h.1,Nat.prime_two,h.2⟩
  · simp only [notMem_empty,iff_false]
    rintro ⟨hadd,hlt,hr,hs⟩
    obtain rfl := first_two hadd hlt hr hs
    have he : s=m-2 := by omega
    exact h (he ▸ ⟨hlt,hs⟩)

/-- At odd n every bad pair comes from a divisor p with n/p-2 an odd prime. -/
theorem odd_correction (n : ℕ) (hn : Odd n) :
    (∑ p ∈ oddDivisors n, (primePairs (n/p)).card) =
      ((oddDivisors n).filter (fun p => 2<n/p-2 ∧ (n/p-2).Prime)).card := by
  calc
    _ = ∑ p ∈ oddDivisors n, (if 2<n/p-2 ∧ (n/p-2).Prime then 1 else 0) := by
      apply sum_congr rfl
      intro p hp
      have hpd := (mem_oddDivisors.mp hp).1.2.1
      have hprod := Nat.div_mul_cancel hpd
      have hodd : Odd (n/p) := by
        exact (Nat.odd_mul.mp (show Odd (n/p*p) from hprod.symm ▸ hn)).1
      rw [odd_primePairs _ hodd]
      split_ifs <;> simp
    _ = _ := by simp

/-- On odd inputs each odd prime divisor contributes at most one bad pair. -/
theorem odd_correction_le (n : ℕ) (hn : Odd n) :
    (∑ p ∈ oddDivisors n, (primePairs (n/p)).card) ≤ (oddDivisors n).card := by
  rw [odd_correction n hn]
  exact card_filter_le ..

/-- For odd n the even semiprime is twice a prime, so only one variable needs
to be tested. The strict bound omits the zero complement. -/
private noncomputable def primeChoices (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (fun q => q.Prime ∧ 2*q<n ∧ IsSemiprime (n-2*q))

private theorem mem_primeChoices {q n : ℕ} : q ∈ primeChoices n ↔
    q.Prime ∧ 2*q<n ∧ IsSemiprime (n-2*q) := by
  classical
  simp only [primeChoices,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨by omega,h⟩⟩

/-- Orient an odd sum by its even summand. Dividing that summand by two gives
a bijection from unrestricted semiprime pairs to individual prime choices. -/
theorem odd_semiprime_pairs (n : ℕ) (hn : Odd n) :
    (semiprimePairs n).card = (primeChoices n).card := by
  classical
  obtain ⟨k,hk⟩ := hn
  let half (z : ℕ × ℕ) := (if 2∣z.1 then z.1 else z.2)/2
  have orient {a b q : ℕ} (h : a+b=n) (lt : a<b) (e : half (a,b)=q) :
      (a=2*q ∧ b=n-2*q) ∨ (b=2*q ∧ a=n-2*q) := by
    dsimp [half] at e
    split at e <;> omega
  apply card_bij (fun z _ => half z)
  · rintro ⟨a,b⟩ hz
    obtain ⟨hsum,hlt,ha,hb,_⟩ := mem_semiprimePairs.mp hz
    apply mem_primeChoices.mpr
    rcases orient hsum hlt (rfl : half (a,b) = _) with h | h
    · obtain ⟨q,hq,he⟩ := factor_semiprime ha Nat.prime_two ⟨_,h.1⟩
      have hh : q=half (a,b) := by omega
      exact ⟨hh ▸ hq,by have := semiprime_gt_one hb; omega,h.2 ▸ hb⟩
    · obtain ⟨q,hq,he⟩ := factor_semiprime hb Nat.prime_two ⟨_,h.1⟩
      have hh : q=half (a,b) := by omega
      exact ⟨hh ▸ hq,by have := semiprime_gt_one ha; omega,h.2 ▸ ha⟩
  · rintro ⟨a,b⟩ hz ⟨c,d⟩ ht he
    obtain ⟨hab,hab',_⟩ := mem_semiprimePairs.mp hz
    obtain ⟨hcd,hcd',_⟩ := mem_semiprimePairs.mp ht
    rcases orient hab hab' he with h | h <;>
      rcases orient hcd hcd' (rfl : half (c,d) = _) with t | t <;>
      apply Prod.ext <;> dsimp <;> omega
  · intro q hq
    obtain ⟨hp,hlt,hs⟩ := mem_primeChoices.mp hq
    have he : IsSemiprime (2*q) := ⟨2,q,Nat.prime_two,hp,rfl⟩
    by_cases h : 2*q < n-2*q
    · refine ⟨(2*q,n-2*q),mem_semiprimePairs.mpr ⟨by omega,h,he,hs,by omega⟩,?_⟩
      simp [half]
    · refine ⟨(n-2*q,2*q),mem_semiprimePairs.mpr ⟨by omega,by omega,hs,he,by omega⟩,?_⟩
      have hh : ¬2∣(n-2*q) := by omega
      simp [half,hh]


open scoped Classical

/-- Eventual lower bound for odd inputs, with an explicit prime-divisor correction. -/
def H1 : Prop := ∃ B : ℕ, ∀ n ≥ B, Odd n →
  ((n.primeFactors.filter (· ≠ 2)).filter (fun p => 2<n/p-2 ∧ (n/p-2).Prime)).card <
  ((range n).filter (fun q => q.Prime ∧ 2*q<n ∧ IsSemiprime (n-2*q))).card

/-- Eventual lower bound for even inputs, with ordinary Goldbach counts on smaller divisors. -/
def H2 : Prop := ∃ B : ℕ, ∀ n ≥ B, Even n →
  (∑ p ∈ n.primeFactors.filter (· ≠ 2),
    ((antidiagonal (n/p)).filter fun z => z.1 < z.2 ∧ z.1.Prime ∧ z.2.Prime).card) <
  ((antidiagonal n).filter fun z => z.1 < z.2 ∧ IsSemiprime z.1 ∧ IsSemiprime z.2 ∧
    ¬(2∣z.1 ∧ 2∣z.2)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088185.main := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  apply Set.finite_iff_bddAbove.mpr
  refine ⟨max B C,?_⟩
  intro n hn
  by_contra! h
  change ¬ ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a.Coprime b ∧ a+b=n at hn
  apply hn
  apply (represented_iff n).mpr
  rcases Nat.even_or_odd n with he | ho
  · exact hC n (le_trans (le_max_right ..) h.le) he
  · rw [odd_correction n ho,odd_semiprime_pairs n ho]
    exact hB n (le_trans (le_max_left ..) h.le) ho

/-- Both counting estimates are also necessary. -/
theorem necessary_of_finite (hf : Set.Finite {n : ℕ | ¬ ∃ a b : ℕ,
    IsSemiprime a ∧ IsSemiprime b ∧ a.Coprime b ∧ a+b=n}) : H1 ∧ H2 := by
  obtain ⟨B,hB⟩ := Set.finite_iff_bddAbove.mp hf
  have good (n : ℕ) (hn : B+1 ≤ n) : (∑ p ∈ oddDivisors n, (primePairs (n/p)).card)
      < (semiprimePairs n).card := by
    apply (represented_iff n).mp
    by_contra h
    have := hB (show n ∈ {n : ℕ | ¬ ∃ a b : ℕ,
      IsSemiprime a ∧ IsSemiprime b ∧ a.Coprime b ∧ a+b=n} from h)
    omega
  constructor
  · refine ⟨B+1,fun n hn ho => ?_⟩
    have h := good n hn
    rw [odd_correction n ho,odd_semiprime_pairs n ho] at h
    exact h
  · exact ⟨B+1,fun n hn _ => good n hn⟩

end OMA.R_oeis_a088185_R1