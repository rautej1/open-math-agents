import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Credit: @rautej1

namespace SplitPrimes

open Finset

/-- Distribute a finite product of distinct primes and an extra prime
power between two factors. The extra prime may itself belong to W. -/
theorem split {r : ℕ} (hr : r.Prime) (A B n : ℕ) (W : Finset ℕ)
    (hW : ∀ p ∈ W, Nat.Prime p) (h : A * B = r ^ n * ∏ p ∈ W, p) :
    ∃ (b c : ℕ) (X Y : Finset ℕ), b + c = n ∧ Disjoint X Y ∧ W = X ∪ Y ∧
      A = r ^ b * ∏ p ∈ X, p ∧ B = r ^ c * ∏ p ∈ Y, p := by
  induction W using Finset.induction_on generalizing A B with
  | empty =>
    rw [prod_empty, mul_one] at h
    obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hr).mp (show A ∣ r ^ n from ⟨B,h.symm⟩)
    have hB : B = r ^ (n-b) := by
      apply mul_left_cancel₀ (pow_ne_zero b hr.ne_zero)
      rw [h, ← pow_add, Nat.add_sub_of_le hb]
    exact ⟨b, n-b, ∅, ∅, Nat.add_sub_of_le hb, by simp, by simp, by simp, by simpa using hB⟩
  | @insert p W hp ih =>
    have hpr := hW p (mem_insert_self _ _)
    have hrest : ∀ q ∈ W, Nat.Prime q := fun q hq => hW q (mem_insert_of_mem hq)
    rw [prod_insert hp, mul_left_comm] at h
    have hdiv : p ∣ A * B := ⟨_, h⟩
    rcases hpr.dvd_mul.mp hdiv with hA | hB
    · obtain ⟨a, rfl⟩ := hA
      rw [mul_assoc] at h
      obtain ⟨b,c,X,Y,hbc,hxy,rfl,ha,hb⟩ :=
        ih a B hrest (Nat.mul_left_cancel hpr.pos h)
      simp only [mem_union, not_or] at hp
      refine ⟨b,c,insert p X,Y,hbc,disjoint_insert_left.mpr ⟨hp.2,hxy⟩,
        (insert_union p X Y).symm,?_,hb⟩
      rw [ha, prod_insert hp.1, mul_left_comm]
    · obtain ⟨a, rfl⟩ := hB
      rw [mul_left_comm A p a] at h
      obtain ⟨b,c,X,Y,hbc,hxy,rfl,ha,hb⟩ :=
        ih A a hrest (Nat.mul_left_cancel hpr.pos h)
      simp only [mem_union, not_or] at hp
      refine ⟨b,c,X,insert p Y,hbc,disjoint_insert_right.mpr ⟨hp.1,hxy⟩,
        (union_insert p X Y).symm,ha,?_⟩
      rw [hb, prod_insert hp.2, mul_left_comm]

end SplitPrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro A B n W hW h
  exact SplitPrimes.split Nat.prime_two A B n W (fun p hp => (hW p hp).1) h

