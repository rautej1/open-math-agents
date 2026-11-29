import Mathlib

/-!
# A nonclosed weak graph limit of symmetric operators

Source: https://mathoverflow.net/questions/105792
Credit: @rautej1

Reed and Simon, Methods of Modern Mathematical Physics I, section VIII.7,
page 294 of the revised edition. The inputs converge in norm and the
outputs converge weakly. Testing against every vector gives weak convergence
on a complex Hilbert space. A symmetric operator has dense domain and
agrees with its own formal adjoint on that domain.
-/

namespace OMA.S_mo_105792

open Filter Topology

/-- Sequential weak graph limit of partially defined operators. -/
def weakGraph {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : ℕ → H →ₗ.[ℂ] H) : Set (H × H) :=
  {p | ∃ u : (n : ℕ) → (A n).domain,
    Tendsto (fun n => (u n : H)) atTop (𝓝 p.1) ∧
    ∀ v : H, Tendsto (fun n => inner ℂ v ((A n) (u n))) atTop (𝓝 (inner ℂ v p.2))}

/-- Some sequence of densely defined symmetric operators on a complex Hilbert
space admits a densely defined weak graph limit which is not closed. -/
theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : ℕ → H →ₗ.[ℂ] H) (B : H →ₗ.[ℂ] H),
      (∀ n, Dense ((A n).domain : Set H) ∧ (A n).IsFormalAdjoint (A n)) ∧
      Dense (B.domain : Set H) ∧ weakGraph A = (B.graph : Set (H × H)) ∧ ¬ B.IsClosed := by
  sorry

end OMA.S_mo_105792
