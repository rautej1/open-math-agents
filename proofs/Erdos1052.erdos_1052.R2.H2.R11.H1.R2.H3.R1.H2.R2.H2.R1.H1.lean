import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2_H2_R1

-- Credit: @rautej1

namespace DescendingSupport

open Finset Relation

/-- In a product of successor ratios on distinct odd primes, the largest
prime can be recovered from the numerator of the reduced fraction. -/
theorem recover {x y q : ℕ} (B : Finset ℕ) (hx : 0 < x)
    (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2) (hq : q ∈ B) (hmax : ∀ p ∈ B, p ≤ q)
    (he : x * (∏ p ∈ B, (p+1)) = y * (∏ p ∈ B, p)) :
    (x / Nat.gcd x y).primeFactors.sup id = q ∧ q ∣ x := by
  let g := Nat.gcd x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hdx : g ∣ x := Nat.gcd_dvd_left _ _
  have hdy : g ∣ y := Nat.gcd_dvd_right _ _
  have red : x / g * (∏ p ∈ B, (p+1)) = y / g * (∏ p ∈ B, p) := by
    apply Nat.mul_left_cancel hg
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy]
    exact he
  have sub : x / g ∣ ∏ p ∈ B, p := by
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    rw [← red]
    exact dvd_mul_right _ _
  have small : (x/g).primeFactors.sup id ≤ q := by
    apply Finset.sup_le
    intro p hp
    obtain ⟨hp',hd,-⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨r,hr,hpr⟩ := (hp'.prime.dvd_finsetProd_iff (fun a : ℕ => a)).mp (hd.trans sub)
    exact (Nat.le_of_dvd (hB r hr).1.pos hpr).trans (hmax r hr)
  obtain ⟨hprime,hodd⟩ := hB q hq
  have cp : q.Coprime (∏ p ∈ B, (p+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    rcases (hmax p hp).lt_or_eq with hlt | rfl
    · have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
      have hp1 := (hB p hp).1.eq_two_or_odd.resolve_left (hB p hp).2
      have hq1 := hprime.eq_two_or_odd.resolve_left hodd
      omega
    · exact hprime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl _)).mpr hd)
  have survives : q ∣ x/g := by
    apply cp.dvd_of_dvd_mul_right
    rw [red]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun a : ℕ => a) hq) _
  have hpos := Nat.div_pos (Nat.le_of_dvd hx hdx) hg
  exact ⟨le_antisymm small (le_sup (f := id) (hprime.mem_primeFactors survives hpos.ne')),
    survives.trans (Nat.div_dvd_of_dvd hdx)⟩

/-- One step reads the next prime from the current numerator and the
fixed target, with no reference to the original support. -/
def step (y : ℕ) (S : Finset ℕ) (u v : ℕ × ℕ) : Prop :=
  let q := (u.1 / Nat.gcd u.1 y).primeFactors.sup id
  2 < q ∧ q < u.2 ∧ q ∉ S ∧ q ∣ u.1 ∧ v = (u.1 / q * (q+1), q)

theorem walk {y : ℕ} (S B : Finset ℕ) {x c : ℕ} (hx : 0 < x)
    (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2 ∧ p ∉ S)
    (hcap : ∀ p ∈ B, p ∣ x → p < c)
    (he : x * (∏ p ∈ B, (p+1)) = y * (∏ p ∈ B, p)) :
    ∃ b, ReflTransGen (step y S) (x,c) (y,b) := by
  induction B using Finset.induction_on_max generalizing x c with
  | empty =>
    simp only [prod_empty, mul_one] at he
    exact ⟨c, he ▸ ReflTransGen.refl⟩
  | insert q B hlt ih =>
    have hq := mem_insert_self q B
    obtain ⟨hp,h2,hS⟩ := hB q hq
    have hm : ∀ p ∈ insert q B, p ≤ q := by
      intro p h
      rcases mem_insert.mp h with rfl | h'
      · exact le_rfl
      · exact (hlt p h').le
    obtain ⟨hr,hd⟩ := recover (insert q B) hx
      (fun p h => ⟨(hB p h).1,(hB p h).2.1⟩) hq hm he
    have first : step y S (x,c) (x/q*(q+1),q) := by
      unfold step
      dsimp only
      rw [hr]
      exact ⟨lt_of_le_of_ne hp.two_le (Ne.symm h2), hcap q hq hd, hS, hd, rfl⟩
    have hne : q ∉ B := fun h => (hlt q h).false
    rw [prod_insert hne, prod_insert hne] at he
    have nextEq : x/q*(q+1)*(∏ p ∈ B, (p+1)) = y*(∏ p ∈ B, p) := by
      apply Nat.mul_left_cancel hp.pos
      rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hd, mul_assoc,
        mul_left_comm q y]
      exact he
    have hpos := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hx hd) hp.pos) (Nat.succ_pos q)
    obtain ⟨b,hb⟩ := ih hpos (fun p h => hB p (mem_insert_of_mem h))
      (c := q) (fun p h _ => hlt p h) nextEq
    exact ⟨b, ReflTransGen.head first hb⟩

end DescendingSupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro x y B S hx _ hB he
  exact DescendingSupport.walk S B (c := x+1) hx hB
    (fun p _ hd => Nat.lt_succ_of_le (Nat.le_of_dvd hx hd)) he

