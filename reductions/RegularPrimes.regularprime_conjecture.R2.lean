import FormalConjectures.Wikipedia.RegularPrimes
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
Credit: @rautej1. Cauchy's theorem separates trivial cyclotomic p-torsion from
p-torsion with at least p elements. Count a prime with the number of its
order-p lines, capped at two. Separating a lower bound for primes in dyadic
intervals from an upper bound for this torsion statistic avoids using Kummer's
Bernoulli criterion. The upper bound is an open arithmetic hypothesis.
-/
namespace OMA.R_RegularPrimes_regularprime_conjecture_R2
open scoped NumberField
open RegularPrimes

private theorem torsion_gap (G : Type*) [CommGroup G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (h : p ∣ Fintype.card G) :
    p ≤ Nat.card (powMonoidHom (α := G) p).ker := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) p h
  have hx' : x ∈ (powMonoidHom (α := G) p).ker := by
    change x ^ p = 1
    rw [← hx, pow_orderOf_eq_one]
  calc
    p = orderOf x := hx.symm
    _ ≤ _ := Nat.le_of_dvd Nat.card_pos ((powMonoidHom (α := G) p).ker.orderOf_dvd_natCard hx')

private theorem torsion_trivial (G : Type*) [CommGroup G] [Fintype G] (p : ℕ)
    (h : p.Coprime (Fintype.card G)) : Nat.card (powMonoidHom (α := G) p).ker = 1 := by
  have trivial : (powMonoidHom (α := G) p).ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes h (orderOf_dvd_iff_pow_eq_one.mpr hx) orderOf_dvd_card
  rw [trivial]
  simp

/-- At every prime the triviality of the p-torsion group is precisely regularity. -/
theorem regular_iff_torsion_card_one (p : ℕ) [hp : Fact p.Prime] :
    IsRegularPrime p ↔ Nat.card (powMonoidHom
      (α := ClassGroup (𝓞 (CyclotomicField p ℚ))) p).ker = 1 := by
  constructor
  · exact torsion_trivial _ p
  · intro h
    apply hp.out.coprime_iff_not_dvd.mpr
    intro hd
    have hg := torsion_gap (ClassGroup (𝓞 (CyclotomicField p ℚ))) p hd
    rw [h] at hg
    exact (not_le_of_gt hp.out.one_lt) hg


theorem weight_pos_of_irregular {p : ℕ} (hp : p.Prime) (bad : p ∉ regularPrimes) :
    1 ≤ (if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      let G := ClassGroup (𝓞 (CyclotomicField p ℚ))
      min 2 ((Nat.card (powMonoidHom (α := G) p).ker - 1) / (p - 1))
    else 0) := by
  let : Fact p.Prime := ⟨hp⟩
  let G := ClassGroup (𝓞 (CyclotomicField p ℚ))
  have divides : p ∣ Fintype.card G := by
    by_contra h
    exact bad ⟨hp, hp.coprime_iff_not_dvd.mpr h⟩
  have hg := torsion_gap G p divides
  have hp' := hp.two_le
  simp only [dif_pos hp, le_min_iff]
  refine ⟨by decide, ?_⟩
  apply (Nat.le_div_iff_mul_le (by omega)).2
  simpa using Nat.sub_le_sub_right hg 1

open scoped Classical

theorem window_bound (S : Finset ℕ) (w : ℕ → ℕ)
    (covers : ∀ p ∈ S, p ∉ regularPrimes → 1 ≤ w p) :
    (S.filter (fun p => p ∉ regularPrimes)).card ≤ ∑ p ∈ S, w p := by
  calc
    _ = ∑ p ∈ S.filter (fun p => p ∉ regularPrimes), 1 := by simp
    _ ≤ ∑ p ∈ S.filter (fun p => p ∉ regularPrimes), w p := by
      exact Finset.sum_le_sum fun p hp => covers p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)

def H1 : Prop := ∃ start : ℕ, ∀ n ≥ start, n / Nat.log 2 n ≤ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card

def H2 : Prop := ∀ lower : ℕ, ∃ n > lower, (∑ p ∈ ((Finset.Ioc n (2 * n)).filter Nat.Prime), (if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      let G := ClassGroup (𝓞 (CyclotomicField p ℚ))
      min 2 ((Nat.card (powMonoidHom (α := G) p).ker - 1) / (p - 1))
    else 0)) < n / Nat.log 2 n

theorem main : H1 → H2 → type_of% @RegularPrimes.regularprime_conjecture := by
  classical
  rintro ⟨start, count⟩ rare
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨n, hn, hmass⟩ := rare (max b start)
  have hc := count n ((le_max_right b start).trans hn.le)
  by_contra! h
  have allbad : ((Finset.Ioc n (2 * n)).filter Nat.Prime).filter (fun p => p ∉ regularPrimes) = ((Finset.Ioc n (2 * n)).filter Nat.Prime) := by
    apply Finset.filter_eq_self.mpr
    intro p hp hreg
    have := h p hreg
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have := le_max_left b start
    omega
  let wgt (p : ℕ) := if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      let G := ClassGroup (𝓞 (CyclotomicField p ℚ))
      min 2 ((Nat.card (powMonoidHom (α := G) p).ker - 1) / (p - 1))
    else 0
  have w := window_bound ((Finset.Ioc n (2 * n)).filter Nat.Prime) wgt (fun p hp bad =>
    weight_pos_of_irregular (Finset.mem_filter.mp hp).2 bad)
  change ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, wgt p < n / Nat.log 2 n at hmass
  rw [allbad] at w
  omega
end OMA.R_RegularPrimes_regularprime_conjecture_R2
