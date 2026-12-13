import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Credit: @rautej1

namespace OrderSign

/-- The order divides twice the exponent but does not divide the
exponent itself. This singles out the other square root of one. -/
theorem eq_neg_one {R : Type*} [CommRing R] [IsDomain R]
    (x : R) (n : ℕ) (h : orderOf x ∣ 2 * n) (hn : ¬ orderOf x ∣ n) :
    x ^ n = -1 := by
  have hs : (x ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  exact (sq_eq_one_iff.mp hs).resolve_left (fun he => hn (orderOf_dvd_iff_pow_eq_one.mpr he))

end OrderSign

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1.H3 := by
  intro q r p a hq hr h hn
  let : Fact q.Prime := ⟨hq⟩
  have he := OrderSign.eq_neg_one (r : ZMod q) a h hn
  rw [← hr, ZMod.natCast_mod] at he
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, he, add_neg_cancel]

