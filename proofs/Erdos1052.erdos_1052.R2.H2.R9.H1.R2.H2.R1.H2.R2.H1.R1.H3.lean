import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1

-- Credit: @rautej1

namespace OutsideSupport

/-- Cancel a single factor and a whole product at once. The modulus can
be composite, and no primality or distinctness of the values is required. -/
theorem cancel {ι : Type*} (T : Finset ι) (f : ι → ℕ) {r x d : ℕ}
    (hx : r.Coprime x) (hT : ∀ i ∈ T, r.Coprime (f i)) :
    r ∣ x * d * (∏ i ∈ T, f i) ↔ r ∣ d := by
  have hc : r.Coprime (∏ i ∈ T, f i) := Nat.coprime_prod_right_iff.mpr hT
  constructor
  · intro h
    exact hx.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_right h)
  · intro h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _

end OutsideSupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1.H3 := by
  intro a d T hT hd
  have h2 : Nat.Coprime 65 2 := by decide
  have hx : Nat.Coprime 65 (2 * 2^a) :=
    Nat.coprime_mul_iff_right.mpr ⟨h2,h2.pow_right a⟩
  have hq : ∀ p ∈ T, Nat.Coprime 65 p := by
    intro p hp
    obtain ⟨h,h5,h13⟩ := hT p hp
    change Nat.Coprime (5*13) p
    exact Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes (by decide : Nat.Prime 5) h).mpr (Ne.symm h5),
       (Nat.coprime_primes (by decide : Nat.Prime 13) h).mpr (Ne.symm h13)⟩
  exact (OutsideSupport.cancel T (fun i => i) hx hq).mp hd

