import OMAReductions.R_oeis_a230596_R1_H3_R1

/-!
For Zhi-Wei Sun's triangular-products conjecture (OEIS A230596), we characterize
exactly when the third allowed summand, 6, can be used before sorting. The
new norm calculation is in the form a²+3b²; the vector of length 3q needs a
rotation and division by 3. In the converse direction a prime norm divides
one of two strictly smaller positive factors. Sorting excludes y=4 modulo 5.
The exceptional y=2 and y=5 give the two explicit square progressions.

Credit: @Cameron-Lyons for the short-vector, factor conjugation and triangle
construction for the earlier norms, adapted here from the registered parent.
Parent source: https://github.com/lefttosolve2/open-math-agents/blob/4edb82ec75e3d637469ca64c429a4b270689dce3/reductions/oeis-a230596.R1.H3.R1.lean
Original Lean statement: @keiichisince1986-bot. Source: https://oeis.org/A230596
-/

namespace OMA.R_oeis_a230596_R1_H3_R1_H1_R1

/-- A short vector in the congruence lattice yields a factor of norm q. -/
private theorem small_norm_factor (S q : ℕ) (hq : q.Prime) (ho : q % 2 = 1)
    (hdiv : (q : ℤ) ∣ 1 + 3 * (S : ℤ)^2) :
    ∃ u v : ℤ, u^2 + 3*v^2 = q ∧ (q : ℤ) ∣ (S : ℤ)*u-v := by
  let m := q.sqrt
  let _: NeZero q := ⟨hq.ne_zero⟩
  let f : Fin (m+1) × Fin (m+1) → ZMod q := fun z => z.2.val - (S : ZMod q)*z.1.val
  have hc : Fintype.card (ZMod q) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    simpa [m, sq] using Nat.lt_succ_sqrt' q
  obtain ⟨A, B, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let u : ℤ := (A.1.val : ℤ)-B.1.val
  let v : ℤ := (A.2.val : ℤ)-B.2.val
  have hv : (q : ℤ) ∣ (S : ℤ)*u-v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [u,v]
    change ((A.2.val : ZMod q)-S*A.1.val) = ((B.2.val : ZMod q)-S*B.1.val) at heq
    linear_combination -heq
  have hbound : ∀ (i j : Fin (m+1)), -(m : ℤ) ≤ (i.val : ℤ) - j.val ∧
      (i.val : ℤ) - j.val ≤ m := by
    intro i j
    have := i.isLt
    have := j.isLt
    omega
  obtain ⟨hul, huh⟩ := hbound A.1 B.1
  obtain ⟨hvl, hvh⟩ := hbound A.2 B.2
  change -(m : ℤ) ≤ u at hul
  change u ≤ (m : ℤ) at huh
  change -(m : ℤ) ≤ v at hvl
  change v ≤ (m : ℤ) at hvh
  have hm : m^2 < q := by
    have hle : m^2 ≤ q := by simpa [m, sq] using Nat.sqrt_le q
    refine lt_of_le_of_ne hle ?_
    intro h
    exact hq.not_isSquare ⟨m, by simpa [sq] using h.symm⟩
  have hmz : (m : ℤ)^2 < q := by exact_mod_cast hm
  have hupper : u^2 + 3*v^2 < 4*q := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ)-u by omega) (show 0 ≤ (m : ℤ)+u by omega),
      mul_nonneg (show 0 ≤ (m : ℤ)-v by omega) (show 0 ≤ (m : ℤ)+v by omega)]
  have hnonzero : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    obtain ⟨h1,h2⟩ := h
    apply hne
    apply Prod.ext <;> apply Fin.ext
    · dsimp [u] at h1
      omega
    · dsimp [v] at h2
      omega
  have hpos : 0 < u^2 + 3*v^2 := by
    rcases hnonzero with hu | hv'
    · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith [sq_pos_of_ne_zero hv', sq_nonneg u]
  obtain ⟨k, hk⟩ := hv
  obtain ⟨l, hl⟩ := hdiv
  have hL : (q : ℤ) ∣ u^2 + 3*v^2 := by
    refine ⟨l*u^2 - 3*k*(v+S*u), ?_⟩
    linear_combination u^2*hl - 3*(v+S*u)*hk
  obtain ⟨j, hj⟩ := hL
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hj1 : 0 < j := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hqpos.le h]
  have hj4 : j < 4 := by
    by_contra! h
    nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr h)]

  obtain hj' | hj' | hj' : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact ⟨u,v, by simpa [hj'] using hj, ⟨k,hk⟩⟩
  · exfalso
    have hc : ∀ a b : ZMod 4, a^2+3*b^2 ≠ 2 := by decide
    have oddq : (q : ℤ) * 2 % 4 = 2 := by omega
    have hq4 : (((q : ℤ) * 2 : ℤ) : ZMod 4) = (2 : ZMod 4) := by
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub ((q:ℤ)*2) 2 4).mpr ⟨-((q:ℤ)/2), by omega⟩
    rw [hj'] at hj
    have h4 := congrArg (fun z : ℤ => (z : ZMod 4)) hj
    apply hc (u : ZMod 4) (v : ZMod 4)
    push_cast at h4 hq4
    exact h4.trans hq4
  · have hu3 : (3 : ℤ) ∣ u^2 := by
      refine ⟨(q:ℤ)-v^2, ?_⟩
      rw [hj'] at hj
      linarith
    obtain ⟨a, ha⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow hu3
    refine ⟨v, -a, ?_, ⟨a*l - (S : ℤ)*k, ?_⟩⟩
    · rw [hj', ha] at hj
      nlinarith
    · rw [ha] at hk
      linear_combination a*hl - (S : ℤ)*hk

/-- Conjugate one proper factor to obtain a second representation of the norm. -/
private theorem norm_factor_flip (S q : ℕ) (hq : q.Prime) (_hqodd : q % 2 = 1)
    (hproper : (q : ℤ) < 1 + 3 * (S : ℤ)^2)
    (hdiv : (q : ℤ) ∣ 1 + 3 * (S : ℤ)^2) (u v : ℤ)
    (hnorm : u^2 + 3*v^2 = q) (hroot : (q : ℤ) ∣ (S : ℤ)*u - v) :
    ∃ a b : ℤ, a^2 + 3*b^2 = 1 + 3*(S : ℤ)^2 ∧
      1 < a.natAbs ∧ b % 2 = (S : ℤ) % 2 ∧ a % 2 = 1 := by
  obtain ⟨e, he⟩ := hdiv
  obtain ⟨d, hd⟩ := hroot
  let c := u*e - 3*d*(S : ℤ)
  have hc : u + 3*v*(S : ℤ) = (q : ℤ)*c := by
    dsimp [c]
    linear_combination u*he - 3*(S : ℤ)*hd
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hreal : u*c - 3*v*d = 1 := by
    apply mul_left_cancel₀ hq0
    linear_combination -u*hc + 3*v*hd + hnorm
  have himag : u*d + v*c = (S : ℤ) := by
    apply mul_left_cancel₀ hq0
    linear_combination -u*hd - v*hc + (S : ℤ)*hnorm
  have hv : v ≠ 0 := by
    intro h
    rw [h] at hnorm
    have hpow : u ^ 2 = (q : ℤ) := by simpa using hnorm
    have hnat : u.natAbs ^ 2 = q := by
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hpow
    exact (Nat.Prime.not_prime_pow (x := u.natAbs) (by decide : 2 ≤ 2))
      (hnat ▸ hq)
  have hd0 : d ≠ 0 := by
    intro h
    have hunit : u*c = 1 := by simpa [h] using hreal
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with ⟨hu, hc'⟩ | ⟨hu, hc'⟩ <;>
      simp [h, hu, hc'] at himag <;>
      rw [hu] at hnorm <;> nlinarith
  let a := u*c + 3*v*d
  let b := u*d - v*c
  have ha : a = 1 + 6*(v*d) := by dsimp [a]; linarith only [hreal]
  have hb : b = (S : ℤ) - 2*(v*c) := by dsimp [b]; linarith only [himag]
  refine ⟨a, b, ?_, ?_, by omega, by omega⟩
  · change (u*c + 3*v*d)^2 + 3*(u*d-v*c)^2 = _
    calc
      _ = (u*c - 3*v*d)^2 + 3*(u*d+v*c)^2 := by ring
      _ = _ := by rw [hreal, himag]; ring
  · rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    have hne := mul_ne_zero hv hd0
    rcases le_total 0 a with hpos | hneg
    · rw [abs_of_nonneg hpos]
      omega
    · rw [abs_of_nonpos hneg]
      omega

private theorem norm_triangles (x A B m : ℕ) (hA : 1 < A)
    (hpar : A % 2 = 1 ∧ B % 2 = m % 2)
    (hN : A^2 + 2*x*B^2 = 1 + 2*x*m^2) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=m ∧ 2*(x*y*z) = t*(t+1) := by
  have hBm : B < m := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (2*x) (Nat.pow_le_pow_left h 2)
    nlinarith [Nat.mul_le_mul hA hA]
  let y := (m-B)/2
  let t := A/2
  have hm : m = 2*y+B := by dsimp [y]; omega
  have ha : A = 2*t+1 := by dsimp [t]; omega
  refine ⟨y,y+B,t,by omega,by omega,by omega,?_⟩
  rw [hm, ha] at hN
  nlinarith only [hN]

private theorem norm_twelve_parity (A B m : ℕ) (h : A^2+12*B^2 = 1+12*m^2) :
    A % 2 = 1 ∧ B % 2 = m % 2 := by
  have congr := congrArg (fun k : ℕ => k % 16) h
  have check : ∀ a b s : Fin 16, (a.val^2+12*b.val^2)%16 = (1+12*s.val^2)%16 →
      a.val%2=1 ∧ b.val%2=s.val%2 := by decide +kernel
  have modded : ((A%16)^2+12*(B%16)^2)%16 = (1+12*(m%16)^2)%16 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod A, Nat.pow_mod B, Nat.pow_mod m,
      Nat.mod_mod] using congr
  have hc := check ⟨A%16,by omega⟩ ⟨B%16,by omega⟩ ⟨m%16,by omega⟩ modded
  dsimp at hc
  omega

private theorem nat_abs_mod_two (z : ℤ) : (z.natAbs : ℤ) % 2 = z % 2 := by
  cases z <;> simp
  all_goals omega

private theorem norm_to_nat (S : ℕ) (a b : ℤ)
    (h : a^2+3*b^2=1+3*(S:ℤ)^2) :
    a.natAbs^2+3*b.natAbs^2=1+3*S^2 := by
  have ha := Int.natAbs_pow_two a
  have hb := Int.natAbs_pow_two b
  exact_mod_cast (show (a.natAbs:ℤ)^2+3*(b.natAbs:ℤ)^2 = 1+3*(S:ℤ)^2 by
    simpa only [ha, hb] using h)


private theorem composite_six {m : ℕ} (hm : 0 < m) (hc : ¬ (1+12*m^2).Prime) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=m ∧ 2*(6*y*z) = t*(t+1) := by
  let S := 2*m
  let N := 1+3*S^2
  have hN0 : N = 1+12*m^2 := by dsimp [N,S]; ring
  let q := N.minFac
  have hN : 2 ≤ N := by rw [hN0]; nlinarith [Nat.mul_le_mul hm hm]
  have hp : q.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hlt : q < N := (Nat.not_prime_iff_minFac_lt hN).mp (hN0 ▸ hc)
  have hdiv : q ∣ N := Nat.minFac_dvd N
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · rw [h,hN0] at hdiv
      omega
    · omega
  have hz : (q : ℤ) ∣ 1+3*(S:ℤ)^2 := by exact_mod_cast hdiv
  obtain ⟨u,v,hq,hr⟩ := small_norm_factor S q hp hodd hz
  have hlz : (q : ℤ) < 1+3*(S:ℤ)^2 := by exact_mod_cast hlt
  obtain ⟨a,b,heq,ha,hb,_⟩ := norm_factor_flip S q hp hodd hlz hz u v hq hr
  have hb2 : b.natAbs % 2 = S % 2 := by exact_mod_cast (nat_abs_mod_two b).trans hb
  let B := b.natAbs / 2
  have hB : b.natAbs = 2*B := by dsimp [S,B] at *; omega
  have hnorm := norm_to_nat S a b heq
  rw [hB] at hnorm
  dsimp [S] at hnorm
  have hfinal : a.natAbs^2 + 12*B^2 = 1+12*m^2 := by nlinarith only [hnorm]
  exact norm_triangles 6 a.natAbs B m ha (norm_twelve_parity _ _ _ hfinal) hfinal

/-- A prime represented by the principal vector (1,T) of a²+3b² has no
    representation in the strip 0 ≤ b < T. -/
private theorem prime_norm_strip {T A C : ℤ} (hT : 0 < T) (hA : 0 < A)
    (hC : 0 ≤ C) (hCT : C < T) (hp : Prime (1+3*T^2))
    (h : A^2+3*C^2 = 1+3*T^2) : False := by
  have hAT : A ≤ 2*T := by
    by_contra! hbig
    have hsq := mul_self_le_mul_self (by omega : 0 ≤ 2*T+1) (show 2*T+1 ≤ A by omega)
    nlinarith [sq_nonneg T, sq_nonneg C]
  have hpos : 0 < T*A-C := by
    have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ A by omega) hT.le
    linarith
  have hsum : T*A+C < 1+3*T^2 := by
    have hmul := mul_le_mul_of_nonneg_left hAT hT.le
    nlinarith [mul_nonneg hT.le (show 0 ≤ T-1 by omega)]
  have hdiv : 1+3*T^2 ∣ (T*A-C)*(T*A+C) := by
    refine ⟨T^2-C^2, ?_⟩
    linear_combination T^2*h
  rcases hp.dvd_or_dvd hdiv with hleft | hright
  · have := Int.le_of_dvd hpos hleft
    linarith
  · have := Int.le_of_dvd (show 0 < T*A+C by linarith) hright
    linarith

private theorem six_forces_composite {m y z t : ℕ} (hm : 0 < m) (hy : 0 < y)
    (hyz : y ≤ z) (hs : y+z=m) (htri : 2*(6*y*z)=t*(t+1)) :
    ¬ (1+12*m^2).Prime := by
  intro hp
  have hi : Prime (1+12*(m:ℤ)^2) := by
    exact_mod_cast Nat.prime_iff_prime_int.mp hp
  have hpi : Prime (1+3*(2*(m:ℤ))^2) := by convert hi using 1; ring
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hy' : (0:ℤ) < y := by exact_mod_cast hy
  have hyz' : (y:ℤ) ≤ z := by exact_mod_cast hyz
  have hs' : (y:ℤ)+z=m := by exact_mod_cast hs
  have htri' : 2*(6*(y:ℤ)*z)=t*(t+1) := by exact_mod_cast htri
  apply prime_norm_strip (T := 2*(m:ℤ)) (A := 2*(t:ℤ)+1) (C := 2*((z:ℤ)-y))
      (by omega) (by omega) (by omega) (by omega) hpi
  rw [← hs']
  nlinarith only [htri']

private theorem assemble_six {n y z t : ℕ} (hn : n%15=13) (hn13 : 13<n)
    (hy : 0<y) (hyz : y≤z) (hs : 6+y+z=n) (hprod : 2*(6*y*z)=t*(t+1))
    (hns : ¬ (IsSquare (96*(n-8)+1) ∨ IsSquare (240*(n-11)+1))) :
    ∃ x y z p t : ℕ, 0<x ∧ x≤y ∧ y≤z ∧ x+y+z=n ∧ x*y*z=t*(t+1)/2 ∧
      p.Prime ∧ p≠2 ∧ 8*x+1=p^2 := by
  have hz : 6 ≤ z := by omega
  have htri : 6*y*z=t*(t+1)/2 := by rw [← hprod]; omega
  by_cases h₁ : y=1
  · subst y
    exact ⟨1,6,z,3,t,by decide,by decide,hz,by omega,by simpa using htri,
      by decide,by decide,by decide⟩
  by_cases h₃ : y=3
  · subst y
    exact ⟨3,6,z,5,t,by decide,by decide,hz,by omega,by simpa using htri,
      by decide,by decide,by decide⟩
  by_cases h₂ : y=2
  · subst y
    exfalso
    apply hns
    left
    refine ⟨2*t+1, ?_⟩
    rw [show n-8=z by omega]
    nlinarith only [hprod]
  by_cases h₅ : y=5
  · subst y
    exfalso
    apply hns
    right
    refine ⟨2*t+1, ?_⟩
    rw [show n-11=z by omega]
    nlinarith only [hprod]
  by_cases h₄ : y=4
  · subst y
    have hc : ∀ i : Fin 5, (i.val^2)%5 ≠ 2 := by decide
    have hV : (2*t+1)^2=192*z+1 := by nlinarith only [hprod]
    have hmod : (192*z+1)%5 = 2 := by omega
    have hc' := hc ⟨(2*t+1)%5,by omega⟩
    change ((2*t+1)%5)^2%5 ≠ 2 at hc'
    rw [← Nat.pow_mod, hV] at hc'
    exact False.elim (hc' hmod)
  exact ⟨6,y,z,7,t,by decide,by omega,hyz,hs,htri,by decide,by decide,by decide⟩

/-- With 6 distinguished, the primality obstruction is exact, for every positive
    remaining sum m. The order constraint between 6 and y is addressed separately. -/
theorem six_representation_iff {m : ℕ} (hm : 0 < m) :
    (∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=m ∧ 2*(6*y*z)=t*(t+1)) ↔
      ¬ (1+12*m^2).Prime := by
  constructor
  · rintro ⟨y,z,t,hy,hyz,hs,ht⟩
    exact six_forces_composite hm hy hyz hs ht
  · exact composite_six hm

/-- All three quadratic norms are prime. -/
def H1 : Prop := ∀ n : ℕ, n%15=13 →
    (1+2*(n-1)^2).Prime → (1+6*(n-3)^2).Prime → (1+12*(n-6)^2).Prime →
    ∃ x y z p t : ℕ, 0<x ∧ x≤y ∧ y≤z ∧ x+y+z=n ∧ x*y*z=t*(t+1)/2 ∧
      p.Prime ∧ p≠2 ∧ 8*x+1=p^2

/-- With composite third norm, the two exceptional orderings leave just the
    square values 96(n−8)+1 and 240(n−11)+1. -/
def H2 : Prop := ∀ n : ℕ, n%15=13 →
    (1+2*(n-1)^2).Prime → (1+6*(n-3)^2).Prime → ¬ (1+12*(n-6)^2).Prime →
    (IsSquare (96*(n-8)+1) ∨ IsSquare (240*(n-11)+1)) →
    ∃ x y z p t : ℕ, 0<x ∧ x≤y ∧ y≤z ∧ x+y+z=n ∧ x*y*z=t*(t+1)/2 ∧
      p.Prime ∧ p≠2 ∧ 8*x+1=p^2

theorem main : H1 → H2 → OMA.R_oeis_a230596_R1_H3_R1.H1 := by
  intro prime_case square_case n hn hp₁ hp₃
  by_cases h₁₃ : n=13
  · subst n
    exact ⟨1,6,6,3,8,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  by_cases hp : (1+12*(n-6)^2).Prime
  · exact prime_case n hn hp₁ hp₃ hp
  by_cases hs : IsSquare (96*(n-8)+1) ∨ IsSquare (240*(n-11)+1)
  · exact square_case n hn hp₁ hp₃ hp hs
  obtain ⟨y,z,t,hy,hyz,hSum,hProd⟩ := (six_representation_iff (m := n-6) (by omega)).2 hp
  exact assemble_six hn (by omega) hy hyz (by omega) hProd hs

end OMA.R_oeis_a230596_R1_H3_R1_H1_R1
