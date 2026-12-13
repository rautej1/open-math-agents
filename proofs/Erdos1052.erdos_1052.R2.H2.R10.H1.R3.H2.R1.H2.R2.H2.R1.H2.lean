import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1

-- Credit: @rautej1

namespace FactorBudget

open Finset

/-- Each selected index supplies at least one copy of the modulus. -/
theorem supply {ι : Type*} (P : Finset ι) (f : ι → ℕ) (q : ℕ) :
    q ^ (P.filter fun p => q ∣ f p).card ∣ ∏ p ∈ P, f p := by
  calc
    _ = ∏ _i ∈ P.filter (fun p => q ∣ f p), q := by rw [prod_const]
    _ ∣ ∏ p ∈ P.filter (fun p => q ∣ f p), f p :=
      prod_dvd_prod_of_dvd _ _ fun _ hp => (mem_filter.mp hp).2
    _ ∣ _ := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

/-- Bound the number of indices contributing a prime factor by the
available exponent in a single coefficient on the other side. -/
theorem count {ι : Type*} (P : Finset ι) (f g : ι → ℕ) {q C k x y : ℕ}
    (hq : q.Prime) (hP : ∀ i ∈ P, ¬ q ∣ g i) (hy : ¬ q ∣ y)
    (hk : ¬ q ^ (k+1) ∣ C)
    (h : x * (∏ i ∈ P, f i) = y * C * (∏ i ∈ P, g i)) :
    (P.filter fun i => q ∣ f i).card ≤ k := by
  by_contra! hlt
  have hd : q ^ (k+1) ∣ x * ∏ i ∈ P, f i :=
    dvd_mul_of_dvd_right ((pow_dvd_pow q hlt).trans (supply P f q)) _
  rw [h] at hd
  have cp : q.Coprime (∏ i ∈ P, g i) :=
    Nat.coprime_prod_right_iff.mpr fun i hi => hq.coprime_iff_not_dvd.mpr (hP i hi)
  apply hk
  exact ((hq.coprime_iff_not_dvd.mpr hy).pow_left (k+1)).dvd_of_dvd_mul_left
    ((cp.pow_left (k+1)).dvd_of_dvd_mul_right hd)

end FactorBudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro P x y hP hy he
  exact FactorBudget.count P (fun p => p+1) (fun p => p) (q := 3) (C := 1565001)
    (by decide) hP hy (by decide) he

