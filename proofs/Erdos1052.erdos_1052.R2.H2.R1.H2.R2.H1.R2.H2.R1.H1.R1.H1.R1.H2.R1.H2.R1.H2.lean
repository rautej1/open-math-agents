import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @rautej1

namespace SupportPaths

open Relation Finset

/-- In a strictly increasing deterministic relation, two paths from the
same start to the same finish cannot have different penultimate points. -/
theorem last_edge {α : Type*} [PartialOrder α] {R : α → α → Prop}
    (inc : ∀ ⦃x y⦄, R x y → x < y) (uniq : Relator.RightUnique R)
    {m p t r : α} (hp : ReflTransGen R m p) (ht : ReflTransGen R m t)
    (hpr : R p r) (htr : R t r) : p = t := by
  have up {a b : α} (h : ReflTransGen R a b) : a ≤ b := by
    induction h with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (inc e).le
  have aux {a b : α} (h : ReflTransGen R a b) (ha : R a r) (hb : R b r) : a = b := by
    rcases h.cases_head with e | ⟨x,hx,hb'⟩
    · exact e
    have e : x = r := uniq hx ha
    subst x
    exact False.elim ((inc hb).not_ge (up hb'))
  rcases ReflTransGen.total_of_right_unique uniq hp ht with h | h
  · exact aux h hpr htr
  · exact (aux h htr hpr).symm

/-- The factor indexed by x on the right is the only one divisible by x.
Consequently x cannot divide two separate factors on the left. -/
theorem unique_factor {S : Finset ℕ} {u c x y z : ℕ} {f : ℕ → ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ c)
    (h : u * (∏ p ∈ S, f p) = c * ∏ p ∈ S, p)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ∣ f y) (hxz : x ∣ f z) : y = z := by
  by_contra hne
  obtain ⟨hxp,hxc⟩ := hS x hx
  have hd : x * x ∣ u * ∏ p ∈ S, f p := by
    apply dvd_mul_of_dvd_right
    rw [← mul_prod_erase _ _ hy]
    exact mul_dvd_mul hxy (hxz.trans (dvd_prod_of_mem f (mem_erase.mpr ⟨Ne.symm hne,hz⟩)))
  rw [h, ← mul_prod_erase _ _ hx, mul_left_comm c x] at hd
  have he : x ∣ c * ∏ q ∈ S.erase x, q := (Nat.mul_dvd_mul_iff_left hxp.pos).mp hd
  obtain ⟨q,hq,hq'⟩ := (hxp.prime.dvd_finsetProd_iff (fun a : ℕ => a)).mp
    ((hxp.dvd_mul.mp he).resolve_left hxc)
  obtain ⟨hne',hmem⟩ := mem_erase.mp hq
  exact hne' ((Nat.prime_dvd_prime_iff_eq hxp (hS q hmem).1).mp hq').symm

end SupportPaths

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c u S hS eqn edge m p t r hp ht hpr htr
  have det : Relator.RightUnique edge := by
    intro x y z hy hz
    exact SupportPaths.unique_factor (f := fun q => 1 + q) hS eqn hy.1 hy.2.1 hz.2.1
      (by rw [add_comm]; exact hy.2.2.2) (by rw [add_comm]; exact hz.2.2.2)
  exact SupportPaths.last_edge (R := edge) (fun _ _ h => h.2.2.1) det hp ht hpr htr

