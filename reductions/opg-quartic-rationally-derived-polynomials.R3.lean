import OMAStatements.S_opg_quartic_rationally_derived_polynomials
import Mathlib

/-!
# A denominator sieve and a divisor test for rationally derived quartics

H1 records the passage from four roots and two critical points to the
rational quadrics, using half the pair sums in the coordinates of the
alternative reduction by @para1lel in PR #252414. Its proof can be given
independently of the arithmetic below.

Choose the least simultaneous denominator. Primes congruent to 11 mod 12
would force all five numerators to vanish modulo the prime. Take a smallest
absolute numerator a on the sphere and recover the sum and difference
squares of the other two from a divisor of the cubic product. The strict
lower bound on q² excludes collisions with a. H2 is the open integer test.
-/

namespace OMA.R_opg_quartic_rationally_derived_polynomials_R3
open OMA.S_opg_quartic_rationally_derived_polynomials Polynomial

def H1 : Prop :=
  ∀ p : ℚ[X], p.natDegree = 4 → p.roots.toFinset.card = 4 → RationallyDerived p →
    ∃ a b c u v : ℚ, a ^ 2 ≠ b ^ 2 ∧ a ^ 2 ≠ c ^ 2 ∧ b ^ 2 ≠ c ^ 2 ∧
      a * b * c ≠ 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 ∧
      u ^ 2 + u * v + v ^ 2 = 3 ∧ 2 * a * b * c = u * v * (u + v)

def H2 : Prop :=
  ∀ h : ℕ, 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h → (∀ p : ℕ, p.Prime → p % 12 = 11 → ¬ p ∣ h) →
    ∀ u v a q : ℤ, u ^ 2 + u * v + v ^ 2 = 3 * (h:ℤ)^2 →
      0 < a → a < (h:ℤ) → a * q = u * v * (u + v) →
      let d := 3 * (h:ℤ)^2 - a^2
      4 * a^2 * (d - a^2) < q^2 →
      0 < d+q → 0 < d-q → IsSquare (d+q) → ¬ IsSquare (d-q)

/-- An inert denominator prime divides all five coordinates. -/
lemma inert {a b c u v h : ℤ} (hs : a^2+b^2+c^2=3*h^2)
    (ht : u^2+u*v+v^2=3*h^2) (hp : 2*a*b*c=u*v*(u+v))
    (p : ℕ) (pr : p.Prime) (mod : p % 12 = 11) (dv : (p:ℤ) ∣ h) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c ∧ (p:ℤ) ∣ u ∧ (p:ℤ) ∣ v := by
  let _ : Fact p.Prime := ⟨pr⟩
  have two : (2 : ZMod p) ≠ 0 := by
    have e : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp e
  have three : (3 : ZMod p) ≠ 0 := by
    have e : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp e
  have anis (x y : ZMod p) (e : x^2 + y^2 = 0) : x = 0 ∧ y = 0 := by
    by_cases hy : y = 0
    · subst y
      simpa using e
    · have ns : ¬ IsSquare (-1 : ZMod p) := by
        rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
        omega
      exfalso
      apply ns
      refine ⟨x / y, ?_⟩
      rw [← pow_two, div_pow]
      apply (eq_div_iff (pow_ne_zero 2 hy)).mpr
      linear_combination -e
  have inv (x : ZMod p) : (x^3)^(2 * (p / 3) + 1) = x := by
    rw [← pow_mul, show 3 * (2 * (p / 3) + 1) = p + (p - 1) by omega,
      pow_add, ZMod.pow_card]
    rcases eq_or_ne x 0 with rfl|hx
    · simp
    · rw [ZMod.pow_card_sub_one_eq_one hx, mul_one]
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd h p).mpr dv
  have S := congrArg (fun z : ℤ => (z : ZMod p)) hs
  have T := congrArg (fun z : ℤ => (z : ZMod p)) ht
  have P := congrArg (fun z : ℤ => (z : ZMod p)) hp
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at S T P
  have cube : (u : ZMod p)^3 = (v : ZMod p)^3 := by
    linear_combination ((u : ZMod p) - v) * T
  have eq : (u : ZMod p) = (v : ZMod p) := by
    calc
      _ = ((u : ZMod p)^3)^(2 * (p / 3) + 1) := (inv _).symm
      _ = _ := by rw [cube, inv]
  rw [eq] at T
  have prod : (3 : ZMod p) * (v : ZMod p)^2 = 0 := by linear_combination T
  have V := sq_eq_zero_iff.mp ((mul_eq_zero.mp prod).resolve_left three)
  have U := eq.trans V
  simp only [U, V, zero_mul, mul_eq_zero, two, false_or] at P
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, U, V, and_true]
  rcases P with (A|B)|C
  · rw [A, zero_pow (by decide : 2 ≠ 0), zero_add] at S
    exact ⟨A, anis _ _ S⟩
  · rw [B, zero_pow (by decide : 2 ≠ 0), add_zero] at S
    obtain ⟨A,C⟩ := anis _ _ S
    exact ⟨A,B,C⟩
  · rw [C, zero_pow (by decide : 2 ≠ 0), add_zero] at S
    obtain ⟨A,B⟩ := anis _ _ S
    exact ⟨A,B,C⟩

/-- At two, the first norm must be examined modulo four. -/
lemma inert_two {a b c u v h : ℤ} (hs : a^2+b^2+c^2=3*h^2)
    (ht : u^2+u*v+v^2=3*h^2) (dv : (2:ℤ) ∣ h) :
    (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ (2:ℤ) ∣ c ∧ (2:ℤ) ∣ u ∧ (2:ℤ) ∣ v := by
  obtain ⟨q,rfl⟩ := dv
  have ds : (4:ℤ) ∣ a^2+b^2+c^2 := by rw [hs]; exact ⟨3*q^2, by ring⟩
  have dt : (2:ℤ) ∣ u^2+u*v+v^2 := by rw [ht]; exact ⟨6*q^2, by ring⟩
  have S : (a : ZMod 4)^2 + (b : ZMod 4)^2 + (c : ZMod 4)^2 = 0 := by
    simpa only [Int.cast_add, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ds
  have T : (u : ZMod 2)^2 + (u : ZMod 2)*v + (v : ZMod 2)^2 = 0 := by
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr dt
  have even (x : ℤ) (e : 2 * (x : ZMod 4) = 0) : (2:ℤ) ∣ x := by
    have d : (4:ℤ) ∣ 2*x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      (by simpa only [Int.cast_mul, Int.cast_ofNat] using e)
    omega
  have sq : ∀ x y z : ZMod 4, x^2+y^2+z^2=0 → 2*x=0 ∧ 2*y=0 ∧ 2*z=0 := by decide
  have hex : ∀ x y : ZMod 2, x^2+x*y+y^2=0 → x=0 ∧ y=0 := by decide
  obtain ⟨A,B,C⟩ := sq _ _ _ S
  obtain ⟨U,V⟩ := hex _ _ T
  exact ⟨even a A, even b B, even c C,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp U,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp V⟩

/-- The second norm modulo nine forces both of its coordinates to vanish
modulo three. The product and the first norm then force all three others. -/
lemma inert_three {a b c u v h : ℤ} (hs : a^2+b^2+c^2=3*h^2)
    (ht : u^2+u*v+v^2=3*h^2) (hp : 2*a*b*c=u*v*(u+v)) (dv : (3:ℤ) ∣ h) :
    (3:ℤ) ∣ a ∧ (3:ℤ) ∣ b ∧ (3:ℤ) ∣ c ∧ (3:ℤ) ∣ u ∧ (3:ℤ) ∣ v := by
  obtain ⟨q,rfl⟩ := dv
  have ds : (3:ℤ) ∣ a^2+b^2+c^2 := by rw [hs]; exact dvd_mul_right _ _
  have dt : (9:ℤ) ∣ u^2+u*v+v^2 := by rw [ht]; exact ⟨3*q^2, by ring⟩
  have S : (a : ZMod 3)^2 + (b : ZMod 3)^2 + (c : ZMod 3)^2 = 0 := by
    simpa only [Int.cast_add, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ds
  have T : (u : ZMod 9)^2 + (u : ZMod 9)*v + (v : ZMod 9)^2 = 0 := by
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr dt
  have lift3 (x : ℤ) (e : 3 * (x : ZMod 9) = 0) : (3:ℤ) ∣ x := by
    have d : (9:ℤ) ∣ 3*x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
      (by simpa only [Int.cast_mul, Int.cast_ofNat] using e)
    omega
  have hex : ∀ x y : ZMod 9, x^2+x*y+y^2=0 → 3*x=0 ∧ 3*y=0 := by decide
  obtain ⟨U,V⟩ := hex _ _ T
  have du := lift3 u U
  have dv := lift3 v V
  have dp : (3:ℤ) ∣ 2*a*b*c := by
    rw [hp]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left du _) _
  have P : 2*(a : ZMod 3)*b*c = 0 := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr dp
  have sq : ∀ x y z : ZMod 3, x^2+y^2+z^2=0 → 2*x*y*z=0 → x=0 ∧ y=0 ∧ z=0 := by decide
  obtain ⟨A,B,C⟩ := sq _ _ _ S P
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp A,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp B,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp C,du,dv⟩

private lemma commonScale (a b c u v : ℚ) :
    ∃ h : ℕ, 0 < h ∧ ∃ A B C U V : ℤ,
      (A:ℚ) = h*a ∧ (B:ℚ) = h*b ∧ (C:ℚ) = h*c ∧ (U:ℚ) = h*u ∧ (V:ℚ) = h*v := by
  let h := a.den*b.den*c.den*u.den*v.den
  have aux (r : ℚ) (hr : r.den ∣ h) : ∃ t : ℤ, (t:ℚ) = h*r := by
    obtain ⟨k,hk⟩ := hr
    refine ⟨k*r.num,?_⟩
    rw [hk]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  obtain ⟨A,hA⟩ := aux a ⟨b.den*c.den*u.den*v.den,by dsimp [h]; ring⟩
  obtain ⟨B,hB⟩ := aux b ⟨a.den*c.den*u.den*v.den,by dsimp [h]; ring⟩
  obtain ⟨C,hC⟩ := aux c ⟨a.den*b.den*u.den*v.den,by dsimp [h]; ring⟩
  obtain ⟨U,hU⟩ := aux u ⟨a.den*b.den*c.den*v.den,by dsimp [h]; ring⟩
  obtain ⟨V,hV⟩ := aux v ⟨a.den*b.den*c.den*u.den,by dsimp [h]; ring⟩
  exact ⟨h,by dsimp [h]; positivity,A,B,C,U,V,hA,hB,hC,hU,hV⟩

private lemma integral {a b c u v : ℚ} (hab : a^2 ≠ b^2) (hac : a^2 ≠ c^2)
    (hbc : b^2 ≠ c^2) (hn : a*b*c ≠ 0) (hs : a^2+b^2+c^2 = 3)
    (ht : u^2+u*v+v^2 = 3) (hp : 2*a*b*c = u*v*(u+v)) :
    ∃ (h : ℕ) (A B C U V : ℤ), 0 < h ∧
      A^2 ≠ B^2 ∧ A^2 ≠ C^2 ∧ B^2 ≠ C^2 ∧ A*B*C ≠ 0 ∧
      A^2+B^2+C^2=3*(h:ℤ)^2 ∧ U^2+U*V+V^2=3*(h:ℤ)^2 ∧
      2*A*B*C=U*V*(U+V) ∧
      ∀ p : ℕ, 1 < p → p ∣ h → (p:ℤ) ∣ A → (p:ℤ) ∣ B → (p:ℤ) ∣ C →
        (p:ℤ) ∣ U → (p:ℤ) ∣ V → False := by
  classical
  have e := commonScale a b c u v
  let h := Nat.find e
  obtain ⟨hh,A,B,C,U,V,hA,hB,hC,hU,hV⟩ := Nat.find_spec e
  change 0 < h at hh
  have h0 : (h:ℚ) ≠ 0 := by positivity
  change (A:ℚ) = h*a at hA
  change (B:ℚ) = h*b at hB
  change (C:ℚ) = h*c at hC
  change (U:ℚ) = h*u at hU
  change (V:ℚ) = h*v at hV
  have dif {x y : ℚ} {X Y : ℤ} (hx : (X:ℚ) = h*x) (hy : (Y:ℚ) = h*y)
      (hxy : x^2 ≠ y^2) : X^2 ≠ Y^2 := by
    intro he
    have hc : (X:ℚ)^2 = (Y:ℚ)^2 := by exact_mod_cast he
    rw [hx,hy,mul_pow,mul_pow] at hc
    exact hxy (mul_left_cancel₀ (pow_ne_zero 2 h0) hc)
  refine ⟨h,A,B,C,U,V,hh,dif hA hB hab,dif hA hC hac,dif hB hC hbc,?_,?_,?_,?_,?_⟩
  · intro hn'
    have g : (A:ℚ)*B*C = 0 := by exact_mod_cast hn'
    rw [hA,hB,hC] at g
    apply mul_ne_zero (pow_ne_zero 3 h0) hn
    linear_combination g
  · have g : (A:ℚ)^2+B^2+C^2 = 3*(h:ℚ)^2 := by
      rw [hA,hB,hC]
      linear_combination (h:ℚ)^2 * hs
    exact_mod_cast g
  · have g : (U:ℚ)^2+U*V+V^2 = 3*(h:ℚ)^2 := by
      rw [hU,hV]
      linear_combination (h:ℚ)^2 * ht
    exact_mod_cast g
  · have g : 2*(A:ℚ)*B*C = (U:ℚ)*V*(U+V) := by
      rw [hA,hB,hC,hU,hV]
      linear_combination (h:ℚ)^3 * hp
    exact_mod_cast g
  · intro p pr dh dA dB dC dU dV
    obtain ⟨k,hk⟩ := dh
    have kp : 0 < k := Nat.pos_of_ne_zero fun eq => by rw [hk,eq,mul_zero] at hh; omega
    have kh : k < h := by rw [hk]; nlinarith
    have cancel {x : ℚ} {X : ℤ} (hx : (X:ℚ) = h*x) (dx : (p:ℤ) ∣ X) :
        ∃ y : ℤ, (y:ℚ) = k*x := by
      obtain ⟨y,hy⟩ := dx
      refine ⟨y,?_⟩
      rw [hy,hk] at hx
      push_cast at hx
      rw [mul_assoc] at hx
      exact mul_left_cancel₀ (by positivity : (p:ℚ) ≠ 0) hx
    obtain ⟨A',a'⟩ := cancel hA dA
    obtain ⟨B',b'⟩ := cancel hB dB
    obtain ⟨C',c'⟩ := cancel hC dC
    obtain ⟨U',u'⟩ := cancel hU dU
    obtain ⟨V',v'⟩ := cancel hV dV
    exact Nat.find_min e kh ⟨kp,A',B',C',U',V',a',b',c',u',v'⟩

private lemma rotate {a b c : ℤ} (hab : a^2 ≠ b^2) (hac : a^2 ≠ c^2)
    (hbc : b^2 ≠ c^2) (hn : a*b*c ≠ 0) :
    ∃ x y z : ℤ, 0 < x ∧ x^2 < y^2 ∧ x^2 < z^2 ∧ y^2 ≠ z^2 ∧
      x^2+y^2+z^2 = a^2+b^2+c^2 ∧ x*y*z = a*b*c := by
  have order (x y z : ℤ) (xy : x^2 < y^2) (xz : x^2 < z^2) (yz : y^2 ≠ z^2)
      (hs : x^2+y^2+z^2 = a^2+b^2+c^2) (hp : x*y*z = a*b*c) :
      ∃ i j k : ℤ, 0 < i ∧ i^2 < j^2 ∧ i^2 < k^2 ∧ j^2 ≠ k^2 ∧
        i^2+j^2+k^2 = a^2+b^2+c^2 ∧ i*j*k = a*b*c := by
    rcases lt_trichotomy 0 x with h|h|h
    · exact ⟨x,y,z,h,xy,xz,yz,hs,hp⟩
    · subst x
      exact False.elim (hn (by rw [←hp]; ring))
    · refine ⟨-x,-y,z,by omega,?_,?_,?_,?_,?_⟩
      · simpa only [neg_sq] using xy
      · simpa only [neg_sq] using xz
      · simpa only [neg_sq] using yz
      · simpa only [neg_sq] using hs
      · simpa only [neg_mul_neg] using hp
  rcases lt_or_gt_of_ne hab with ab|ab
  · rcases lt_or_gt_of_ne hac with ac|ac
    · exact order a b c ab ac hbc rfl rfl
    · exact order c a b ac (ac.trans ab) hab (by ring) (by ring)
  · rcases lt_or_gt_of_ne hbc with bc|bc
    · exact order b a c ab bc hac (by ring) (by ring)
    · exact order c a b (bc.trans ab) bc hab (by ring) (by ring)

private lemma squareTest (test : H2) {h : ℕ} (hh : 0 < h) (h2 : ¬ 2 ∣ h) (h3 : ¬ 3 ∣ h)
    (sieve : ∀ p : ℕ, p.Prime → p % 12 = 11 → ¬ p ∣ h)
    {a b c u v : ℤ} (ha : 0 < a) (ab : a^2 < b^2) (ac : a^2 < c^2) (bc : b^2 ≠ c^2)
    (hs : a^2+b^2+c^2=3*(h:ℤ)^2) (ht : u^2+u*v+v^2=3*(h:ℤ)^2)
    (hp : 2*a*b*c=u*v*(u+v)) : False := by
  have ah : a < (h:ℤ) := by
    have e : 0 < (h:ℤ) := by exact_mod_cast hh
    nlinarith
  have pos : 0 < (b^2-a^2)*(c^2-a^2) := mul_pos (by omega) (by omega)
  have plus : 0 < (b+c)^2 := sq_pos_of_ne_zero (fun e => bc (by linear_combination (b-c)*e))
  have minus : 0 < (b-c)^2 := sq_pos_of_ne_zero (fun e => bc (by linear_combination (b+c)*e))
  have ds : 3*(h:ℤ)^2-a^2 = b^2+c^2 := by linarith
  apply test h hh h2 h3 sieve u v a (2*b*c) ht ha ah (by linear_combination hp)
  · rw [ds]
    linear_combination 4 * pos
  · linarith only [ds,plus]
  · linarith only [ds,minus]
  · exact ⟨b+c,by linarith only [ds]⟩
  · exact ⟨b-c,by linarith only [ds]⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_quartic_rationally_derived_polynomials.main := by
  intro normalize test ⟨p,hp,hc,hd⟩
  obtain ⟨a,b,c,u,v,ab,ac,bc,nz,s,t,g⟩ := normalize p hp hc hd
  obtain ⟨h,A,B,C,U,V,hh,hab,hac,hbc,hn,hs,ht,hg,prim⟩ := integral ab ac bc nz s t g
  have two : ¬ 2 ∣ h := by
    intro dh
    obtain ⟨i,j,k,l,m⟩ := inert_two hs ht (by exact_mod_cast dh)
    exact prim 2 (by decide) dh i j k l m
  have three : ¬ 3 ∣ h := by
    intro dh
    obtain ⟨i,j,k,l,m⟩ := inert_three hs ht hg (by exact_mod_cast dh)
    exact prim 3 (by decide) dh i j k l m
  have sieve (r : ℕ) (pr : r.Prime) (mod : r % 12 = 11) : ¬ r ∣ h := by
    intro dh
    obtain ⟨i,j,k,l,m⟩ := inert hs ht hg r pr mod (by exact_mod_cast dh)
    exact prim r pr.one_lt dh i j k l m
  obtain ⟨x,y,z,hx,xy,xz,yz,norm,prod⟩ := rotate hab hac hbc hn
  apply squareTest test hh two three sieve hx xy xz yz (norm.trans hs) ht
  linear_combination 2 * prod + hg

end OMA.R_opg_quartic_rationally_derived_polynomials_R3
