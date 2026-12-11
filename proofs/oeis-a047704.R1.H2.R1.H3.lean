import OMAReductions.R_oeis_a047704_R1_H2_R1

/- Credit: @rautej1. Divide the roots by a common prime and descend on
the sum. Division by two lowers the power of eight; division by an odd
prime removes a cube from the remaining core. -/
namespace CubeDescent
open OMA.S_oeis_a047704

/-- Scaling the roots multiplies a sum of positive cubes by a cube. -/
theorem scale {r n d : ℕ} (hd : 0 < d) (h : isSumOfKCubes r n) :
    isSumOfKCubes r (d^3*n) := by
  obtain ⟨a,pos,ha⟩ := h
  refine ⟨fun i => d*a i,fun i => Nat.mul_pos hd (pos i),?_⟩
  simp [ha,Finset.mul_sum,mul_pow]

theorem descend {p n : ℕ} (hp : 0 < p) (h : needsFiveCubes (p^3*n))
    (rep : isSumOfKCubes 5 n) : needsFiveCubes n := by
  obtain ⟨_,h4,h3,h2,h1⟩ := h
  exact ⟨rep,fun r => h4 (scale hp r),fun r => h3 (scale hp r),
    fun r => h2 (scale hp r),fun r => h1 (scale hp r)⟩

def Primitive (n : ℕ) := ∃ a : Fin 5 → ℕ, (∀ i, 0 < a i) ∧ n = ∑ i, (a i)^3 ∧
  ∀ d : ℕ, 1 < d → ¬ ∀ i, d ∣ a i

theorem normalize (N : ℕ) : ∀ m e : ℕ, N = 8^e*m → ¬8 ∣ m → needsFiveCubes N →
    ∃ d c f : ℕ, 0 < d ∧ m = d^3*c ∧ ¬8 ∣ c ∧ needsFiveCubes (8^f*c) ∧ Primitive (8^f*c) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m e eq core five
    by_cases prim : Primitive N
    · exact ⟨1,m,e,by decide,by simp,core,eq ▸ five,eq ▸ prim⟩
    obtain ⟨a,pos,sum⟩ := five.1
    have bad : ¬ ∀ d : ℕ, 1 < d → ¬∀ i, d ∣ a i := fun h => prim ⟨a,pos,sum,h⟩
    push Not at bad
    obtain ⟨d,hd,common⟩ := bad
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have divs (i) := pd.trans (common i)
    let b (i : Fin 5) := a i / p
    have split (i) : p*b i = a i := Nat.mul_div_cancel' (divs i)
    have pb (i) : 0 < b i := Nat.div_pos (Nat.le_of_dvd (pos i) (divs i)) hp.pos
    let q := ∑ i, (b i)^3
    have positive : 0 < q := Finset.sum_pos (fun i _ => pow_pos (pb i) _) Finset.univ_nonempty
    have factor : N = p^3*q := by
      rw [sum]
      dsimp only [q]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_pow,split]
    have pbig : 1 < p^3 := one_lt_pow₀ hp.one_lt (by decide)
    have smaller : q < N := by rw [factor]; nlinarith
    have kept : needsFiveCubes q := descend hp.pos (factor ▸ five) ⟨b,pb,rfl⟩
    by_cases two : p=2
    · subst p
      cases e with
      | zero =>
        exfalso
        apply core
        exact ⟨q,by simpa [eq] using factor⟩
      | succ e =>
        have val : q = 8^e*m := by
          rw [eq,pow_succ] at factor
          nlinarith
        exact ih q smaller m e val core kept
    · have cop := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ 2 by
        intro h
        exact two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      have cop8 : (p^3).Coprime (8^e) := by
        change (p^3).Coprime ((2^3)^e)
        exact ((cop.pow 3 3).pow_right e)
      have pm : p^3 ∣ m := cop8.dvd_of_dvd_mul_left (eq ▸ factor ▸ dvd_mul_right _ _)
      obtain ⟨m',hm⟩ := pm
      have core' : ¬ 8 ∣ m' := fun h => core (hm ▸ dvd_mul_of_dvd_right h _)
      have val : q = 8^e*m' := by
        have h : p^3*q = p^3*(8^e*m') := by rw [←factor,eq,hm]; ring
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
      obtain ⟨d',c,f,hd',hc,rest⟩ := ih q smaller m' e val core' kept
      exact ⟨p*d',c,f,Nat.mul_pos hp.pos hd',by rw [hm,hc]; ring,rest⟩

end CubeDescent

theorem OMA.solution : OMA.R_oeis_a047704_R1_H2_R1.H3 := by
  intro m e hm h
  exact CubeDescent.normalize _ m e rfl hm h
