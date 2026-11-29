import Mathlib

/-!
# Periodic points after shortening a forced step

If marked points of a map f always have unmarked successors, one may skip
that successor when iterating from a marked input. This preserves finiteness
of the set of periodic points. The exact set identity below specifies which
points can disappear. Its specialization compares the integer maps C₅ and T₅
in equations (1.4) and (1.5) of Kontorovich and Lagarias,
https://arxiv.org/abs/0910.1944 (see also https://oeis.org/A328010).

Credit: @rautej1
-/

namespace OMA.ShortenForcedStep
open Function Set
variable {X : Type*} (f : X → X) (P : X → Prop) [DecidablePred P]

def short (x : X) : X := if P x then f (f x) else f x

private theorem expand (n : ℕ) (x : X) :
    ∃ m : ℕ, n ≤ m ∧ (short f P)^[n] x = f^[m] x := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨m,hm,eq⟩ := ih
    rw [iterate_succ_apply',eq]
    by_cases h : P (f^[m] x)
    · exact ⟨m+2,by omega,by simp only [short,if_pos h,iterate_succ_apply']⟩
    · exact ⟨m+1,by omega,by simp only [short,if_neg h,iterate_succ_apply']⟩

private theorem trace (n : ℕ) (x : X) : ∃ m : ℕ,
    ((0 < n → 0 < m) ∧ (short f P)^[m] x = f^[n] x) ∨
    (P ((short f P)^[m] x) ∧ f ((short f P)^[m] x) = f^[n] x) := by
  induction n with
  | zero => exact ⟨0,Or.inl ⟨id,rfl⟩⟩
  | succ n ih =>
    obtain ⟨m,⟨_,he⟩ | ⟨hp,he⟩⟩ := ih
    · by_cases hp : P ((short f P)^[m] x)
      · exact ⟨m,Or.inr ⟨hp,by rw [iterate_succ_apply',he]⟩⟩
      · exact ⟨m+1,Or.inl ⟨fun _ => by omega,by rw [iterate_succ_apply',iterate_succ_apply',short,if_neg hp,he]⟩⟩
    · exact ⟨m+1,Or.inl ⟨fun _ => by omega,by rw [iterate_succ_apply',iterate_succ_apply',short,if_pos hp,he]⟩⟩

private theorem periodic_of_short_periodic {x : X} (hx : x ∈ periodicPts (short f P)) :
    x ∈ periodicPts f := by
  obtain ⟨n,hn,hit⟩ := hx
  obtain ⟨m,hm,he⟩ := expand f P n x
  exact ⟨m,by omega,he.symm.trans hit.eq⟩

private theorem marked_periodic {x : X} (next : ∀ y, P y → ¬P (f y))
    (hx : x ∈ periodicPts f) (px : P x) : x ∈ periodicPts (short f P) := by
  obtain ⟨n,hn,hit⟩ := hx
  obtain ⟨m,⟨hm,he⟩ | ⟨pm,he⟩⟩ := trace f P n x
  · exact ⟨m,hm hn,he.trans hit.eq⟩
  · exact ((next _ pm) ((he.trans hit.eq).symm ▸ px)).elim

/-- The shortened map retains all the original periodic points except possibly
immediate successors of marked periodic points. -/
theorem periodicPts_eq (next : ∀ y, P y → ¬P (f y)) :
    periodicPts f = periodicPts (short f P) ∪ f '' {x | x ∈ periodicPts (short f P) ∧ P x} := by
  ext x
  constructor
  · rintro ⟨n,hn,hit⟩
    obtain ⟨m,⟨hm,he⟩ | ⟨pm,he⟩⟩ := trace f P n x
    · exact Or.inl ⟨m,hm hn,he.trans hit.eq⟩
    · right
      refine ⟨(short f P)^[m] x,⟨marked_periodic f P next ?_ pm,pm⟩,he.trans hit.eq⟩
      obtain ⟨k,_,e⟩ := expand f P m x
      rw [e]
      exact ⟨n,hn,hit.apply_iterate k⟩
  · rintro (h | ⟨y,⟨h,_⟩,rfl⟩)
    · exact periodic_of_short_periodic f P h
    · obtain ⟨n,hn,hit⟩ := periodic_of_short_periodic f P h
      exact ⟨n,hn,hit.apply⟩

theorem finite_iff (next : ∀ y, P y → ¬P (f y)) :
    (periodicPts f).Finite ↔ (periodicPts (short f P)).Finite := by
  constructor
  · intro h
    exact h.subset (fun _ hx => periodic_of_short_periodic f P hx)
  · intro h
    rw [periodicPts_eq f P next]
    exact h.union ((h.subset (fun _ hx => hx.1)).image f)

def ordinary (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else 5*z+1

def shortened (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (5*z+1)/2

theorem integer_five_iff : (periodicPts ordinary).Finite ↔ (periodicPts shortened).Finite := by
  let P := fun z : ℤ => z%2 ≠ 0
  have next : ∀ z, P z → ¬P (ordinary z) := by
    intro z hz
    change z % 2 ≠ 0 at hz
    change ¬(ordinary z % 2 ≠ 0)
    simp only [ordinary,if_neg hz]
    omega
  have eq : short ordinary P = shortened := by
    funext z
    by_cases h : z%2=0
    · simp [short,P,ordinary,shortened,h]
    · simp [short,P,ordinary,shortened,h,show (5*z+1)%2=0 by omega]
  simpa only [eq] using finite_iff ordinary P next

end OMA.ShortenForcedStep

#print axioms OMA.ShortenForcedStep.periodicPts_eq
#print axioms OMA.ShortenForcedStep.integer_five_iff
