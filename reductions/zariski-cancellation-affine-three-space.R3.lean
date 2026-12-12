import OMAStatements.S_zariski_cancellation_affine_three_space
import Mathlib

/-!
# Degree descent for the polynomial variable of a cylinder

Work in four variables throughout the two hypotheses. Substituting a
parameter for the slice p gives a polynomial section through every point.
Its coefficients are constant along the sections. This last condition is
retained for descent but unnecessary in small degree.

H1 asks for a constant transverse direction when the degree is at most two.
The gradient then has affine image and avoids zero, suggesting separation
by a linear functional. We give explicit inverse shears for such a direction.
H2 is the open step of decreasing the degree once in the higher-degree case.
Any minimal presentation therefore reaches the shear case. Finally we
recover the coefficient algebra by specializing the free variable to zero.
-/

namespace OMA.R_zariski_cancellation_affine_three_space_R3
section
open Polynomial

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- Passing to the constant fiber in a polynomial isomorphism fixing X. -/
lemma fiber (e : Polynomial A ≃ₐ[ℂ] Polynomial B) (h : e X = X) :
    Nonempty (A ≃ₐ[ℂ] B) := by
  let f : A →ₐ[ℂ] B := ((aeval (0 : B)).restrictScalars ℂ).comp (e.toAlgHom.comp CAlgHom)
  have he (p : Polynomial A) : f (p.coeff 0) = (e p).coeff 0 := by
    change aeval (0 : B) (e (C (p.coeff 0))) = _
    rw [← coeff_zero_eq_aeval_zero]
    obtain ⟨q,hq⟩ := X_dvd_sub_C (p := p)
    have h' := congrArg e hq
    rw [map_sub, map_mul, h] at h'
    have h'' := X_dvd_iff.mp (show X ∣ e p - e (C (p.coeff 0)) from ⟨_,h'⟩)
    rw [coeff_sub, sub_eq_zero] at h''
    exact h''.symm
  refine ⟨AlgEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro a b hab
    have hab' : (e (C a)).coeff 0 = (e (C b)).coeff 0 := by simpa [← he] using hab
    have hdiv : X ∣ e (C a) - e (C b) := X_dvd_iff.mpr (by rw [coeff_sub,hab',sub_self])
    obtain ⟨q,hq⟩ := hdiv
    have hx : e.symm X = X := by rw [← h, e.symm_apply_apply]
    have h' := congrArg e.symm hq
    rw [map_sub, map_mul, hx, e.symm_apply_apply, e.symm_apply_apply] at h'
    have hz := X_dvd_iff.mp (show X ∣ C a - C b from ⟨_,h'⟩)
    simpa [coeff_sub, sub_eq_zero] using hz
  · intro b
    exact ⟨(e.symm (C b)).coeff 0, by rw [he, e.apply_symm_apply, coeff_C_zero]⟩

/-- Transport the free variable. All coefficients are fixed by the second substitution. -/
lemma transport (e : Polynomial A ≃ₐ[ℂ] B) :
    ∃ σ : B →ₐ[ℂ] Polynomial B, σ (e X) = X ∧
      (∀ b, eval (e X) (σ b) = b) ∧
      ∀ b i, σ ((σ b).coeff i) = C ((σ b).coeff i) := by
  let ι : A →ₐ[ℂ] B := e.toAlgHom.comp CAlgHom
  let σ : B →ₐ[ℂ] Polynomial B := (mapAlgHom ι).comp e.symm.toAlgHom
  have act (p : Polynomial A) : σ (e p) = p.map ι.toRingHom := by
    change Polynomial.map ι.toRingHom (e.symm (e p)) = _
    rw [e.symm_apply_apply]
  refine ⟨σ, by rw [act, map_X], ?_, ?_⟩
  · intro b
    obtain ⟨p,rfl⟩ := e.surjective b
    rw [act]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, eval_add, hp, hq, map_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
        eval_mul, eval_pow, eval_C, eval_X, map_mul, map_pow]
      rfl
  · intro b i
    obtain ⟨p,rfl⟩ := e.surjective b
    rw [act, coeff_map]
    change σ (e (C (p.coeff i))) = C (ι (p.coeff i))
    rw [act, map_C]
    rfl
end

end
open MvPolynomial

/-- A nonzero constant direction suffices. The two mutually inverse shears
    also rescale the selected coordinate, so no change of basis is needed. -/
lemma straighten (p : MvPolynomial (Fin 4) ℂ) (d : Fin 4 → ℂ)
    (h : ∀ (x : Fin 4 → ℂ) (t : ℂ), eval (fun i => x i + d i * t) p = eval x p + t) :
    ∃ α : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ, α p = X 0 := by
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! hz
    have hu := h 0 1
    simp [hz] at hu
  let f : Fin 4 → MvPolynomial (Fin 4) ℂ := fun i => X i + C (d i) * (X j - p)
  let g : Fin 4 → MvPolynomial (Fin 4) ℂ :=
    fun i => X i + C (d i / d j) * (p - X j)
  have fval : bind₁ f p = X j := by
    apply MvPolynomial.funext
    intro x
    change aeval x (bind₁ f p) = aeval x (X j)
    rw [aeval_bind₁, aeval_X]
    simp only [f, map_add, aeval_X, map_mul, aeval_C, Algebra.algebraMap_self_apply, map_sub]
    change eval (fun i => x i + d i * (x j - eval x p)) p = x j
    rw [h]; ring
  have gval : bind₁ g p = p + C (d j)⁻¹ * (p - X j) := by
    apply MvPolynomial.funext
    intro x
    change aeval x (bind₁ g p) = aeval x _
    rw [aeval_bind₁]
    simp only [g, map_add, aeval_X, map_mul, aeval_C, Algebra.algebraMap_self_apply, map_sub,
      div_eq_mul_inv, mul_assoc]
    exact h x ((d j)⁻¹ * (eval x p - x j))
  have fg : (bind₁ f).comp (bind₁ g) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply]
    dsimp only [g]
    rw [map_add, bind₁_X_right, map_mul, bind₁_C_right, map_sub, fval, bind₁_X_right]
    dsimp only [f]
    rw [div_eq_mul_inv, map_mul]
    have hu : C ((d j)⁻¹) * C (d j) = (1 : MvPolynomial (Fin 4) ℂ) := by
      rw [← map_mul, inv_mul_cancel₀ hj, map_one]
    linear_combination C (d i) * (p - X j) * hu
  have gf : (bind₁ g).comp (bind₁ f) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply]
    dsimp only [f]
    rw [map_add, bind₁_X_right, map_mul, bind₁_C_right, map_sub, bind₁_X_right, gval]
    dsimp only [g]
    rw [div_self hj, map_one, div_eq_mul_inv, map_mul]
    ring
  let α := AlgEquiv.ofAlgHom (bind₁ f) (bind₁ g) fg gf
  refine ⟨α.trans (renameEquiv ℂ (Equiv.swap j 0)), ?_⟩
  rw [AlgEquiv.trans_apply, show α p = X j from fval, renameEquiv_apply, rename_X,
    Equiv.swap_apply_left]

/-- Low-degree slices have a constant transverse direction. -/
def H1 : Prop :=
  ∀ (p : MvPolynomial (Fin 4) ℂ) (σ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ]
      Polynomial (MvPolynomial (Fin 4) ℂ)), σ p = Polynomial.X →
    (∀ b, Polynomial.eval p (σ b) = b) → p.totalDegree ≤ 2 →
    ∃ d : Fin 4 → ℂ, ∀ (x : Fin 4 → ℂ) (t : ℂ),
      eval (fun i => x i + d i * t) p = eval x p + t

/-- The outstanding descent problem involves only four-variable polynomials
    with a coherent family of polynomial sections. It asks for one strict
    improvement, with no specified normal form for the output. -/
def H2 : Prop :=
  ∀ (p : MvPolynomial (Fin 4) ℂ) (σ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ]
      Polynomial (MvPolynomial (Fin 4) ℂ)), σ p = Polynomial.X →
    (∀ b, Polynomial.eval p (σ b) = b) →
    (∀ b i, σ ((σ b).coeff i) = Polynomial.C ((σ b).coeff i)) →
    2 < p.totalDegree →
    ∃ α : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ,
      (α p).totalDegree < p.totalDegree

theorem main : H1 → H2 → type_of% @OMA.S_zariski_cancellation_affine_three_space.main := by
  classical
  intro low lower A _ _ he
  let D := fun n : ℕ => ∃ e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ,
    (e Polynomial.X).totalDegree = n
  have hex : ∃ n, D n := ⟨_, he.some, rfl⟩
  obtain ⟨e,heq⟩ := Nat.find_spec hex
  obtain ⟨σ,hs,hr,hc⟩ := transport e
  have hd : (e Polynomial.X).totalDegree ≤ 2 := by
    by_contra! h
    obtain ⟨α,ht⟩ := lower _ σ hs hr hc h
    have le := Nat.find_min' hex (m := (α (e Polynomial.X)).totalDegree)
      (show D _ from ⟨e.trans α,rfl⟩)
    omega
  obtain ⟨d,h⟩ := low _ σ hs hr hd
  obtain ⟨α,hα⟩ := straighten _ d h
  apply fiber ((e.trans α).trans (MvPolynomial.finSuccEquiv ℂ 3))
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hα, MvPolynomial.finSuccEquiv_X_zero]

end OMA.R_zariski_cancellation_affine_three_space_R3
