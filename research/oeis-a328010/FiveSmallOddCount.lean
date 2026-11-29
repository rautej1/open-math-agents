import FiveCycleHeight
import FiveIntegerCycles17

/-!
# All integer 5x+1 cycles with at most five odd members

The result uses the two proofs in this folder. It puts no restriction on the
starting value or the period. A nonzero returning point with at most five
odd visits has 2^T ≤ 12^5 < 2^18. This reduces to the signed census for
ordinary return times up to 17. The zero fixed point is handled separately.

Credit: @rautej1
-/

namespace OMA.FiveSmallOddCount
open OMA.FiveCycleHeight

private theorem cycle_witnesses : (FiveIntegerCycles.cycles.flatten.all fun z =>
    (List.range 18).any fun T => decide (0 < T ∧ step^[T] z = z ∧ oddVisits z T ≤ 5)) = true := by
  decide +kernel

/-- Exactly the vertices in the five listed cycles admit a positive return
containing at most five odd inputs. -/
theorem returns_with_at_most_five_odds_iff (z : ℤ) :
    (∃ T : ℕ, 0 < T ∧ step^[T] z = z ∧ oddVisits z T ≤ 5) ↔ z ∈ FiveIntegerCycles.cycles.flatten := by
  constructor
  · rintro ⟨T,hT,hit,count⟩
    by_cases h0 : z=0
    · subst z
      decide
    have h := (visit_comparison z T).2
    rw [hit] at h
    have hh := le_of_mul_le_mul_right h (abs_pos.mpr h0)
    have upper : (2:ℤ)^T ≤ 12^5 := hh.trans (pow_le_pow_right₀ (by norm_num) count)
    have h17 : T ≤ 17 := by
      by_contra! ht
      have contra : (2:ℤ)^18 ≤ 2^T := pow_le_pow_right₀ (by norm_num) ht
      exact (by norm_num : ¬(2:ℤ)^18 ≤ 12^5) (contra.trans upper)
    obtain ⟨c,hc,hz⟩ := List.mem_flatten.mp ((FiveIntegerCycles.returns_iff z T hT h17).mp hit)
    exact List.mem_flatten.mpr ⟨c,(List.mem_filter.mp hc).1,hz⟩
  · intro hz
    obtain ⟨T,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp cycle_witnesses z hz)
    exact ⟨T,of_decide_eq_true h⟩

end OMA.FiveSmallOddCount

#print axioms OMA.FiveSmallOddCount.returns_with_at_most_five_odds_iff
