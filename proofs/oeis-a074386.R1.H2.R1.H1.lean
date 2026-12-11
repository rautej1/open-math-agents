import OMAReductions.R_oeis_a074386_R1_H2_R1

/-!
# The five-digit repunit case of OEIS A074386

The argument below lifts the two square roots of one modulo the larger prime
by one further power. Two neighboring polynomial square bounds then force
the remaining integer coefficient. The exclusion holds even if the smaller
base is composite or the common repunit is not prime.

Source: OEIS A074386 and the five-digit case separated in reduction
R1.H2.R1. The proof of the five-digit case is independent of the three-digit case.
-/

namespace OMA.FiveDigitRepunit

private theorem squeeze_polynomials (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let p := 2+a
    let q := p+1+b
    let S := q^4+q^3+q^2+q+1
    let Z := 4*p*(1+(p-1)*S)
    let L := (2*p-2)*q^2+(p-1)*q+2*p
    let U := (2*p+1)*q^2-(p-1)*q-2*p
    L^2 < Z ∧ Z < U^2 ∧ 0 < U := by
  dsimp only
  constructor
  · rw [← sub_pos]
    ring_nf
    positivity
  constructor
  · rw [← sub_pos]
    ring_nf
    positivity
  · ring_nf
    positivity

private theorem lift_square {p q x : ℤ} (hp : 2 ≤ p) (hpq : p < q) (hq : Prime q)
    (hx : p*x^2 = 1+(p-1)*(q^4+q^3+q^2+q+1)) :
    ∃ s B : ℤ, (s=1 ∨ s= -1) ∧ 2*p*x=B*q^2+s*(p-1)*q+2*p*s := by
  have hn : ¬ q ∣ p := fun d => (not_le.mpr hpq) (Int.le_of_dvd (by omega) d)
  have hdiv : q ∣ p*((x-1)*(x+1)) := by
    refine ⟨(p-1)*(q^3+q^2+q+1),?_⟩
    linear_combination hx
  have hsign : ∃ s t : ℤ, (s=1 ∨ s= -1) ∧ x=s+q*t := by
    rcases hq.dvd_mul.mp ((hq.dvd_mul.mp hdiv).resolve_left hn) with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨1,t,Or.inl rfl,by omega⟩
    · exact ⟨-1,t,Or.inr rfl,by omega⟩
  obtain ⟨s,t,hs,he⟩ := hsign
  refine ⟨s,s*((p-1)*(q^2+q+1)-p*t^2),hs,?_⟩
  rw [he] at hx ⊢
  have hcancel : q*(2*p*s*t-(p-1))=q*(q*((p-1)*(q^2+q+1)-p*t^2)) := by
    rcases hs with rfl | rfl <;> linear_combination hx
  have h := mul_left_cancel₀ (show q ≠ 0 by omega) hcancel
  rcases hs with rfl | rfl
  · linear_combination q*h
  · linear_combination -q*h

private theorem pin_coefficient {p q x s B : ℤ} (hp : 2 ≤ p) (hpq : p < q) (hpos : 0 ≤ x)
    (hs : s=1 ∨ s= -1)
    (hx : p*x^2=1+(p-1)*(q^4+q^3+q^2+q+1))
    (hB : 2*p*x=B*q^2+s*(p-1)*q+2*p*s) :
    B=2*p-1 ∨ B=2*p := by
  obtain ⟨hl,hu,hup⟩ := squeeze_polynomials (p-2) (q-p-1) (by omega) (by omega)
  simp only [show 2+(p-2)=p by omega,show p+1+(q-p-1)=q by omega] at hl hu hup
  have heq : (2*p*x)^2=4*p*(1+(p-1)*(q^4+q^3+q^2+q+1)) := by
    linear_combination 4*p*hx
  rw [← heq] at hl hu
  have hpx : 0 ≤ 2*p*x := by positivity
  have hlo : (2*p-2)*q^2+(p-1)*q+2*p < 2*p*x := by
    by_contra! h
    exact (not_le.mpr hl) (pow_le_pow_left₀ hpx h 2)
  have hhi : 2*p*x < (2*p+1)*q^2-(p-1)*q-2*p := by
    by_contra! h
    exact (not_le.mpr hu) (pow_le_pow_left₀ hup.le h 2)
  have hq : 0 < q := by omega
  have hwidth : 0 ≤ (p-1)*q+2*p := by
    have hp1 : 0 ≤ p-1 := by omega
    positivity
  have hleft : 2*p-2 < B := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg q)
    rcases hs with rfl | rfl <;> linarith
  have hright : B < 2*p+1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg q)
    rcases hs with rfl | rfl <;> linarith
  omega

private theorem no_negative_sign {p q : ℤ} (hp : 2 ≤ p) (hq : 0 < q)
    (h : q^2=(8*p-2)*(p-1)*q+(11*p^2-6*p-1)) : False := by
  by_cases he : p=2
  · subst p
    have h₁ : 15 < q := by
      by_contra! hc
      have hh := mul_nonneg (show 0≤15-q by omega) (show 0≤q+1 by omega)
      nlinarith
    have h₂ : q < 16 := by
      by_contra! hc
      have hh := mul_nonneg (show 0≤q-16 by omega) (show 0≤q+2 by omega)
      nlinarith
    omega
  let A := (8*p-2)*(p-1)
  let D := 11*p^2-6*p-1
  have hD : A+1 < D := by dsimp [A,D]; nlinarith [sq_nonneg (p-2)]
  have hA : 0 ≤ A := mul_nonneg (by omega) (by omega)
  have hD' : D < 2*A := by dsimp [A,D]; nlinarith [mul_nonneg (show 0≤p-3 by omega) (show 0≤5*p+1 by omega)]
  have hh : q*(q-A)=D := by dsimp [A,D]; linear_combination h
  have hdist : 0 < q-A := by
    by_contra! hc
    have := mul_nonpos_of_nonneg_of_nonpos hq.le hc
    omega
  have hdist' : q-A < 2 := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_left hc hq.le
    omega
  have hdist1 : q-A=1 := by omega
  rw [hdist1,mul_one] at hh
  omega

/-- A five-digit repunit in a larger prime base cannot be an odd-length
repunit in a smaller base. The pure-square obstruction is independent of
the exponent and of primality of the repunit itself. -/
theorem square_obstruction {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq : q.Prime)
    {x : ℤ} (hpos : 0 ≤ x) :
    (p:ℤ)*x^2 ≠ 1+((p:ℤ)-1)*((q:ℤ)^4+q^3+q^2+q+1) := by
  intro hx
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp
  have hpq' : (p:ℤ) < q := by exact_mod_cast hpq
  have hq' : (0:ℤ) < q := by omega
  obtain ⟨s,B,hs,hB⟩ := lift_square hp' hpq' (Nat.prime_iff_prime_int.mp hq) hx
  rcases pin_coefficient hp' hpq' hpos hs hx hB with hb | hb
  · rw [hb] at hB
    have he : (2*(p:ℤ)*x)^2=4*p*(1+((p:ℤ)-1)*((q:ℤ)^4+q^3+q^2+q+1)) := by
      linear_combination 4*(p:ℤ)*hx
    rw [hB] at he
    rcases hs with rfl | rfl
    · have hpol : (q:ℤ)^2 * (((q:ℤ)-((p:ℤ)-1))^2+4*(p:ℤ)^2)=0 := by linear_combination he
      have hp0 : 0 < (p:ℤ)^2 := by positivity
      have hl : 0 < ((q:ℤ)-((p:ℤ)-1))^2+4*(p:ℤ)^2 := by positivity
      exact (ne_of_gt (mul_pos (sq_pos_of_pos hq') hl)) hpol
    · have hpol : (q:ℤ)^2 * ((q:ℤ)^2-(8*(p:ℤ)-2)*((p:ℤ)-1)*q-(11*(p:ℤ)^2-6*p-1))=0 := by
        linear_combination he
      have := (mul_eq_zero.mp hpol).resolve_left (ne_of_gt (sq_pos_of_pos hq'))
      exact no_negative_sign hp' hq' (by linarith)
  · rw [hb] at hB
    have hd : (p:ℤ) ∣ (q:ℤ) := by
      rcases hs with rfl | rfl
      · exact ⟨2*q^2+q+2-2*x,by linear_combination hB⟩
      · exact ⟨2*x-2*q^2+q+2,by linear_combination -hB⟩
    have hd' : p ∣ q := by exact_mod_cast hd
    rcases (Nat.dvd_prime hq).mp hd' with h | h <;> omega

end OMA.FiveDigitRepunit

theorem OMA.solution : OMA.R_oeis_a074386_R1_H2_R1.H1 := by
  intro p q k hp hq hpq _ _ h
  have he : (∑ i ∈ Finset.range (k+k+1), (p:ℤ)^i) = (q:ℤ)^4+q^3+q^2+q+1 := by
    exact_mod_cast h
  have hgeom := geom_sum_mul (p:ℤ) (k+k+1)
  rw [he, pow_add, pow_add, pow_one] at hgeom
  apply OMA.FiveDigitRepunit.square_obstruction hp.two_le hpq hq (x := (p:ℤ)^k) (by positivity)
  linear_combination -hgeom
