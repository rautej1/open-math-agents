import Mathlib

/-!
# Some constants in the martingale Stein inequality

The question asks for positive right-hand linear lower bounds at two different
exponents. Each optimal constant is the infimum of all universal constants for
its inequality. A lower bound for the infimum is stated as a lower bound for
every admissible constant. The second question uses the ordinary expectation.

Source: https://mathoverflow.net/questions/106255
Credit: @rautej1
-/

open MeasureTheory
open scoped BigOperators MeasureTheory

namespace OMA.S_mo_106255

/-- The pointwise Euclidean norm of a finite family of real functions. -/
noncomputable def squareFunction {Ω : Type*} {n : ℕ} (f : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (∑ i, (f i ω) ^ 2)

/-- Admissible universal constants for the martingale Stein inequality in `Lᵖ`. -/
def SteinBound (p C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (Ω : Type) [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    (n : ℕ) (_ : 0 < n) (f : Fin n → Ω → ℝ),
    (∀ i, MemLp (f i) (ENNReal.ofReal p) μ) →
      lpNorm (squareFunction (fun i => μ[f i | ℱ (i.val + 1)])) (ENNReal.ofReal p) μ ≤
        C * lpNorm (squareFunction f) (ENNReal.ofReal p) μ

/-- Admissible constants for the two-function estimate, before taking the square root. -/
def TwoFunctionBound (q C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ),
    MemLp f (ENNReal.ofReal (2 * q)) μ → MemLp g (ENNReal.ofReal (2 * q)) μ →
      lpNorm (fun ω => (f ω) ^ 2 + (∫ z, g z ∂μ) ^ 2) (ENNReal.ofReal q) μ ≤
        C * lpNorm (fun ω => (f ω) ^ 2 + (g ω) ^ 2) (ENNReal.ofReal q) μ

/-- The optimal Stein constant has a positive linear lower bound to the right of `2`. -/
def SteinPositiveSlope : Prop :=
  ∃ M > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : ℝ, 2 < p → p < 2 + δ →
    ∀ C : ℝ, SteinBound p C → 1 + M * (p - 2) ≤ C

/-- The optimal two-function constant has a positive linear lower bound to the right of `1`. -/
def TwoFunctionPositiveSlope : Prop :=
  ∃ M > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q : ℝ, 1 < q → q < 1 + δ →
    ∀ C : ℝ, TwoFunctionBound q C → 1 + M * (q - 1) ≤ C

/-- The two affirmative propositions posed in the original question. -/
theorem main : SteinPositiveSlope ∧ TwoFunctionPositiveSlope := by
  sorry

end OMA.S_mo_106255
