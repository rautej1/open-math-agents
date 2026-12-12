import OMAReductions.R_wpc_exponential_closedness_R1
import Mathlib

/-!
# Zilber exponential-algebraic closedness via hypersurface fibers

Under a one-variable analytic lemma we solve every single polynomial
in arbitrarily many variable pairs as soon as it has one torus point.
Even coordinates already matched to their exponential may be held fixed.

For a zero-free restriction to the exponential graph, reflection on
lines in the period lattice gives a product identity. Both factors
have the original multiplicative coordinates there. Polynomial
interpolation makes the identity hold on the entire additive fiber,
contradicting the given torus zero. This uses no freeness or rotundity.

The same argument allows any finite sequence of such moves. H2 leaves
only systems without a triangular description even up to radical.
H1 is proved separately at https://lefttoask.com/contribute/08113a8af4ae950923a9
using the one-variable analytic work of @Cameron-Lyons. The period
lattice argument here does not require independence of exponentials.

Credit: @rautej1. Statement and parent reduction by @Dugongue.
-/

namespace OMA.R_wpc_exponential_closedness_R1_H2_R2

open OMA.S_wpc_exponential_closedness MvPolynomial

/-- Reflection for zero-free entire functions of exponential type. -/
def H1 : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ t, f t ≠ 0) →
    (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, ‖f t‖ ≤ Real.exp (A * ‖t‖ + B)) →
    f 1 * f (-1) = f 0 ^ 2

lemma exp_bound {σ : Type} (x : σ → ℂ → ℂ)
    (hx : ∀ i, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, ‖x i t‖ ≤ Real.exp (A * ‖t‖ + B))
    (p : MvPolynomial σ ℂ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, ‖eval (fun i => x i t) p‖ ≤ Real.exp (A * ‖t‖ + B) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ‖a‖, le_rfl, norm_nonneg _, fun t => ?_⟩
    rw [eval_C, zero_mul, zero_add]
    linarith [Real.add_one_le_exp ‖a‖]
  | add p q hp hq =>
    obtain ⟨A, B, hA, hB, h⟩ := hp
    obtain ⟨D, E, hD, hE, k⟩ := hq
    refine ⟨A+D, B+E+1, by positivity, by positivity, fun t => ?_⟩
    rw [map_add]
    refine (norm_add_le _ _).trans ((add_le_add (h t) (k t)).trans ?_)
    let M := (A+D)*‖t‖+(B+E)
    calc
      _ ≤ Real.exp M + Real.exp M := by
        apply add_le_add <;> apply Real.exp_le_exp.mpr <;> dsimp only [M] <;>
          nlinarith [mul_nonneg hD (norm_nonneg t), mul_nonneg hA (norm_nonneg t)]
      _ ≤ Real.exp M * Real.exp 1 := by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos M).le
      _ = _ := by rw [← Real.exp_add]; unfold M; ring_nf
  | mul_X p i hp =>
    obtain ⟨A, B, hA, hB, h⟩ := hp
    obtain ⟨D, E, hD, hE, k⟩ := hx i
    refine ⟨A+D, B+E, by positivity, by positivity, fun t => ?_⟩
    rw [map_mul, eval_X, norm_mul]
    refine (mul_le_mul (h t) (k t) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

lemma eval_diff {σ : Type} (x : σ → ℂ → ℂ)
    (hx : ∀ i, Differentiable ℂ (x i)) (p : MvPolynomial σ ℂ) :
    Differentiable ℂ (fun t => eval (fun i => x i t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hx i)

lemma line_reflect (h : H1) {n : ℕ} (p : PolyRing n) (z v : Fin n → ℂ)
    (hn : ∀ t : ℂ, eval (Sum.elim (fun i => z i + t * v i)
      (fun i => Complex.exp (z i + t * v i))) p ≠ 0) :
    eval (Sum.elim (fun i => z i + v i) (fun i => Complex.exp (z i + v i))) p *
    eval (Sum.elim (fun i => z i - v i) (fun i => Complex.exp (z i - v i))) p =
    eval (Sum.elim z (fun i => Complex.exp (z i))) p ^ 2 := by
  let x : Fin n ⊕ Fin n → ℂ → ℂ := Sum.elim (fun i t => z i + t * v i)
    (fun i t => Complex.exp (z i + t * v i))
  have hd : ∀ i, Differentiable ℂ (x i) := by
    rintro (i|i) <;> simp only [x, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hb : ∀ i, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, ‖x i t‖ ≤ Real.exp (A * ‖t‖ + B) := by
    have hh (i : Fin n) (t : ℂ) : ‖z i + t * v i‖ ≤ ‖v i‖ * ‖t‖ + ‖z i‖ := by
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul, mul_comm, add_comm])
    rintro (i|i)
    · refine ⟨‖v i‖, ‖z i‖, norm_nonneg _, norm_nonneg _, fun t => ?_⟩
      exact (hh i t).trans (by linarith [Real.add_one_le_exp (‖v i‖ * ‖t‖ + ‖z i‖)])
    · refine ⟨‖v i‖, ‖z i‖, norm_nonneg _, norm_nonneg _, fun t => ?_⟩
      simp only [x, Sum.elim_inr, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hh i t))
  have he (t : ℂ) : (fun i => x i t) =
      Sum.elim (fun i => z i + t * v i) (fun i => Complex.exp (z i + t * v i)) := by
    funext j
    cases j <;> rfl
  have hr := h _ (eval_diff x hd p) (fun t => by simpa only [he] using hn t) (exp_bound x hb p)
  simpa only [he, one_mul, neg_one_mul, zero_mul, add_zero, sub_eq_add_neg] using hr

lemma subst_eval {σ τ : Type} (p : MvPolynomial σ ℂ)
    (F : σ → MvPolynomial τ ℂ) (w : τ → ℂ) :
    eval w (bind₁ F p) = eval (fun j => eval w (F j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp]

/-- Every torus point of a single polynomial can be replaced by an
exponential point, holding fixed any already matched coordinates. -/
lemma move_block (h : H1) {n : ℕ} (p : PolyRing n) (s : Set (Fin n)) (a b : Fin n → ℂ)
    (hb : ∀ i, b i ≠ 0) (hp : eval (Sum.elim a b) p = 0)
    (hfix : ∀ i ∉ s, b i = Complex.exp (a i)) :
    ∃ z : Fin n → ℂ, eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0 ∧
      ∀ i ∉ s, z i = a i := by
  classical
  by_contra! hno
  let z := fun i => if i ∈ s then Complex.log (b i) else a i
  have hz (i) (hi : i ∉ s) : z i = a i := if_neg hi
  have hex (i) : Complex.exp (z i) = b i := by
    by_cases hi : i ∈ s
    · simp [z, hi, Complex.exp_log (hb i)]
    · rw [hz i hi, hfix i hi]
  have hne (x : Fin n → ℂ) (hx : ∀ i ∉ s, x i = a i) :
      eval (Sum.elim x (fun i => Complex.exp (x i))) p ≠ 0 := by
    intro he
    obtain ⟨i, hi, hia⟩ := hno x he
    exact hia (hx i hi)
  let D := fun i : Fin n => if i ∈ s then (X i : MvPolynomial (Fin n) ℂ) else 0
  let F : Fin n ⊕ Fin n → MvPolynomial (Fin n) ℂ :=
    Sum.elim (fun i => C (z i) + D i) (fun i => C (b i))
  let G : Fin n ⊕ Fin n → MvPolynomial (Fin n) ℂ :=
    Sum.elim (fun i => C (z i) - D i) (fun i => C (b i))
  let c := eval (Sum.elim z (fun i => Complex.exp (z i))) p
  let Λ := Set.range (fun k : ℕ => (k : ℂ) * (2 * Real.pi * Complex.I))
  have hiΛ : Λ.Infinite := by
    apply Set.infinite_range_of_injective
    intro k l he
    have hh : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    exact Nat.cast_injective (mul_right_cancel₀ hh he)
  have heq : bind₁ F p * bind₁ G p = C (c ^ 2) := by
    refine MvPolynomial.funext_set (fun _ => Λ) (fun _ => hiΛ) (fun w hw => ?_)
    let v := fun i => eval w (D i)
    have hv (i) (hi : i ∉ s) : v i = 0 := by simp [v, D, hi]
    have hev (i) : Complex.exp (v i) = 1 := by
      by_cases hi : i ∈ s
      · obtain ⟨k, hk⟩ := hw i (Set.mem_univ _)
        simpa only [v, D, if_pos hi, eval_X, ← hk] using Complex.exp_nat_mul_two_pi_mul_I k
      · rw [hv i hi, Complex.exp_zero]
    have hF : (fun j => eval w (F j)) =
        Sum.elim (fun i => z i + v i) (fun i => Complex.exp (z i + v i)) := by
      funext j
      rcases j with i|i
      · simp [F, v]
      · simp [F, Complex.exp_add, hex, hev]
    have hG : (fun j => eval w (G j)) =
        Sum.elim (fun i => z i - v i) (fun i => Complex.exp (z i - v i)) := by
      funext j
      rcases j with i|i
      · simp [G, v]
      · simp [G, Complex.exp_sub, hex, hev]
    rw [map_mul, subst_eval, subst_eval, hF, hG, eval_C]
    exact line_reflect h p z v (fun t => hne (fun i => z i + t * v i)
      (fun i hi => by rw [hz i hi, hv i hi, mul_zero, add_zero]))
  let w := fun i => a i - z i
  have ho : (fun j => eval w (F j)) = Sum.elim a b := by
    funext j
    rcases j with i|i
    · by_cases hi : i ∈ s
      · simp [F, D, hi, w]
      · simp [F, D, hi, hz i hi]
    · simp [F]
  have he := congrArg (eval w) heq
  rw [map_mul, subst_eval, ho, hp, zero_mul, eval_C] at he
  exact (pow_ne_zero 2 (hne z hz)) he.symm

/-- Only systems admitting no such finite algebraic elimination remain.
The order and the list may be freely chosen. At each partial torus
solution one can choose a block so that changing it preserves the
earlier equations and the next equation has a torus solution on that
fiber. The block may depend on the partial point. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ I : Ideal (PolyRing n),
    I ≠ ⊥ → I.IsPrime →
    (∏ i : Fin n, X (Sum.inr i)) ∉ I →
    (∀ (i : Fin n) (c : ℂ), X (Sum.inl i) - C c ∉ I) →
    (∀ (i : Fin n) (c : ℂ), X (Sum.inr i) - C c ∉ I) →
    IsAdditivelyFree I → IsMultiplicativelyFree I → IsRotund I →
    (¬ ∃ (m : ℕ) (P : ℕ → PolyRing n),
      I ≤ (Ideal.span (P '' Set.Iio m)).radical ∧
      ∀ j < m, ∀ x y : Fin n → ℂ, (∀ i, y i ≠ 0) →
        (∀ k < j, eval (Sum.elim x y) (P k) = 0) →
        ∃ s : Set (Fin n),
          (∀ u v : Fin n → ℂ, (∀ i, v i ≠ 0) →
            (∀ i ∉ s, u i = x i ∧ v i = y i) →
            ∀ k < j, eval (Sum.elim u v) (P k) = 0) ∧
          ∃ a b : Fin n → ℂ, (∀ i, b i ≠ 0) ∧
            (∀ i ∉ s, a i = x i ∧ b i = y i) ∧ eval (Sum.elim a b) (P j) = 0) →
    ∃ z : Fin n → ℂ, ∀ p ∈ I, eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

lemma triangular (h : H1) {n : ℕ} (I : Ideal (PolyRing n))
    (ht : ∃ (m : ℕ) (P : ℕ → PolyRing n),
      I ≤ (Ideal.span (P '' Set.Iio m)).radical ∧
      ∀ j < m, ∀ x y : Fin n → ℂ, (∀ i, y i ≠ 0) →
        (∀ k < j, eval (Sum.elim x y) (P k) = 0) →
        ∃ s : Set (Fin n),
          (∀ u v : Fin n → ℂ, (∀ i, v i ≠ 0) →
            (∀ i ∉ s, u i = x i ∧ v i = y i) →
            ∀ k < j, eval (Sum.elim u v) (P k) = 0) ∧
          ∃ a b : Fin n → ℂ, (∀ i, b i ≠ 0) ∧
            (∀ i ∉ s, a i = x i ∧ b i = y i) ∧ eval (Sum.elim a b) (P j) = 0) :
    ∃ z : Fin n → ℂ, ∀ p ∈ I, eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0 := by
  obtain ⟨m, P, hI, hstep⟩ := ht
  have aux (j : ℕ) (hj : j ≤ m) : ∃ z : Fin n → ℂ, ∀ k < j,
      eval (Sum.elim z (fun i => Complex.exp (z i))) (P k) = 0 := by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨x, hx⟩ := ih (by omega)
      obtain ⟨s, hold, a, b, hb, hab, he⟩ :=
        hstep j hj x (fun i => Complex.exp (x i)) (fun _ => Complex.exp_ne_zero _) hx
      obtain ⟨z, hz, hfixed⟩ := move_block h (P j) s a b hb he (fun i hi => by
        rw [(hab i hi).1, (hab i hi).2])
      refine ⟨z, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · apply hold z (fun i => Complex.exp (z i)) (fun _ => Complex.exp_ne_zero _) _ k hlt
        intro i hi
        rw [hfixed i hi, (hab i hi).1]
        exact ⟨rfl, rfl⟩
      · exact hz
  obtain ⟨z, hz⟩ := aux m le_rfl
  let e := eval (Sum.elim z (fun i => Complex.exp (z i)))
  have hs : Ideal.span (P '' Set.Iio m) ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    exact RingHom.mem_ker.mpr (hz k hk)
  have he := (Ideal.radical_mono hs).trans (RingHom.ker_isPrime e).radical.le
  exact ⟨z, fun p hp => RingHom.mem_ker.mp (he (hI hp))⟩

theorem main : H1 → H2 → OMA.R_wpc_exponential_closedness_R1.H2 := by
  intro h g n hn I hnI hprime hprod ha hb hf hm hr
  by_contra hno
  exact hno (g n hn I hnI hprime hprod ha hb hf hm hr (fun ht => hno (triangular h I ht)))

end OMA.R_wpc_exponential_closedness_R1_H2_R2

