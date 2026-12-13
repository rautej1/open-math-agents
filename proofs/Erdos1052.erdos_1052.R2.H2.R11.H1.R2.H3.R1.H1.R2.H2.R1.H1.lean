import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2_H2_R1

-- Credit: @rautej1

namespace TakeDivisors

open Finset

/-- A divisor of b times a product of distinct primes takes a divisor
of b and a subset of those primes. The primes may also divide b. -/
theorem extract (c b : ℕ) (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r)
    (hd : c ∣ b * (∏ r ∈ S, r)) :
    ∃ a : ℕ, a ∣ b ∧ ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = S ∧
      c = a * (∏ r ∈ A, r) := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    rw [prod_empty, mul_one] at hd
    exact ⟨c,hd,∅,∅,by simp,by simp,by simp⟩
  | @insert p S hp ih =>
    have hpr := hS p (mem_insert_self _ _)
    have hrest : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    rw [prod_insert hp, mul_left_comm b] at hd
    obtain ⟨d,e⟩ := hd
    have hprod : p ∣ c * d := ⟨_, e.symm⟩
    rcases hpr.dvd_mul.mp hprod with hc | hq
    · obtain ⟨u,rfl⟩ := hc
      rw [mul_assoc p u d] at e
      obtain ⟨a,ha,A,B,hab,rfl,hu⟩ := ih u hrest ⟨d,Nat.mul_left_cancel hpr.pos e⟩
      simp only [mem_union, not_or] at hp
      refine ⟨a,ha,insert p A,B,disjoint_insert_left.mpr ⟨hp.2,hab⟩,insert_union _ _ _,?_⟩
      rw [hu, prod_insert hp.1, mul_left_comm]
    · obtain ⟨u,rfl⟩ := hq
      rw [mul_left_comm c p u] at e
      obtain ⟨a,ha,A,B,hab,rfl,hu⟩ := ih c hrest ⟨u,Nat.mul_left_cancel hpr.pos e⟩
      simp only [mem_union, not_or] at hp
      exact ⟨a,ha,A,insert p B,disjoint_insert_right.mpr ⟨hp.1,hab⟩,union_insert _ _ _,hu⟩

end TakeDivisors

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R2_H2_R1.H1 := by
  intro c n b S hS hc hd
  have hc2 : c.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hc).symm
  rw [mul_assoc] at hd
  exact TakeDivisors.extract c b S hS ((hc2.pow_right n).dvd_of_dvd_mul_left hd)

