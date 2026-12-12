import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1
import Mathlib

/-!
Static shear factorization for the spherical isotopy step of @titxue.
Each positively homogeneous shear has slope bounded below along its own
axis. There is no upper bound on the derivatives in transverse directions.
Use the same smooth time parameter in every factor, project to the sphere
and compose the inverses in reverse order. The remaining topological
question H2 asks for finite generation without any parameter or isotopy.
H1 is proved separately at https://lefttoask.com/contribute/f3372121bf18ed49c769 .
This is a different approach from the germ construction in PR #214955.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1_H1_R2

open Set
open scoped ContDiff

/-- Smooth inverse of the interpolated monotone shear away from the zero vector. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) (h : E → ℝ), Continuous h → (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ h x) →
    h 0 = 0 →
    (∀ (x : E) (t : ℝ), 0 ≤ t → -(t / 2) ≤ h (x + t • v) - h x) →
    (∀ x : E, x ≠ 0 → -(1 / 2 : ℝ) ≤ fderiv ℝ h x v) →
    ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → (∀ t, 0 ≤ a t) → (∀ t, a t ≤ 1) →
    ∃ G : ℝ × E → E, (∀ (t : ℝ) (x : E),
      G (t, x + (a t * h x) • v) = x ∧ G (t,x) + (a t * h (G (t,x))) • v = x) ∧
      ∀ (t : ℝ) (x : E), x ≠ 0 → ContDiffAt ℝ ∞ G (t,x)

/-- A finite word of static scalar shears, following one orthogonal map. -/
def H2 : Prop :=
  ∀ n : ℕ, n ∈ ({6, 12, 56, 61} : Set ℕ) →
    let E := EuclideanSpace ℝ (Fin n)
    ∀ f g : E → E,
      (∀ u, ‖u‖ = 1 →
        ‖f u‖ = 1 ∧ ‖g u‖ = 1 ∧ g (f u) = u ∧ f (g u) = u ∧
        ContDiffAt ℝ ∞ f u ∧ ContDiffAt ℝ ∞ g u) →
      ∃ (a : E ≃ₗᵢ[ℝ] E) (w : List (E × (E → ℝ))),
        (∀ b ∈ w, Continuous b.2 ∧ (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ b.2 x) ∧
          (∀ (r : ℝ), 0 ≤ r → ∀ x : E, b.2 (r • x) = r * b.2 x) ∧
          (∀ (x : E) (t : ℝ), 0 ≤ t → -(t / 2) ≤ b.2 (x + t • b.1) - b.2 x) ∧
          (∀ x : E, x ≠ 0 → -(1 / 2 : ℝ) ≤ fderiv ℝ b.2 x b.1)) ∧
        ∀ u, ‖u‖ = 1 → w.foldr
          (fun b x => ‖x + b.2 x • b.1‖⁻¹ • (x + b.2 x • b.1)) (a u) = f u

lemma projected_family {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : ℝ × E → E)
    (hPQ : ∀ t x, Q (t,P (t,x)) = x ∧ P (t,Q (t,x)) = x)
    (hP : ∀ t (r : ℝ), 0 ≤ r → ∀ x, P (t,r • x) = r • P (t,x))
    (hps : ∀ t x, x ≠ 0 → ContDiffAt ℝ ∞ P (t,x))
    (hqs : ∀ t x, x ≠ 0 → ContDiffAt ℝ ∞ Q (t,x)) :
    let F := fun z => ‖P z‖⁻¹ • P z
    let G := fun z => ‖Q z‖⁻¹ • Q z
    ∀ t x, ‖x‖ = 1 →
      ‖F (t,x)‖ = 1 ∧ ‖G (t,x)‖ = 1 ∧ G (t,F (t,x)) = x ∧ F (t,G (t,x)) = x ∧
      ContDiffAt ℝ ∞ F (t,x) ∧ ContDiffAt ℝ ∞ G (t,x) := by
  intro F G t x hx
  have hx0 : x ≠ 0 := by intro he; simp [he] at hx
  have hp0 : P (t,0) = 0 := by simpa using hP t 0 le_rfl (0 : E)
  have hq0 : Q (t,0) = 0 := by simpa [hp0] using (hPQ t 0).1
  have hp : P (t,x) ≠ 0 := by
    intro he
    exact hx0 ((hPQ t x).1.symm.trans (by rw [he,hq0]))
  have hq : Q (t,x) ≠ 0 := by
    intro he
    exact hx0 ((hPQ t x).2.symm.trans (by rw [he,hp0]))
  have hQ (r : ℝ) (hr : 0 ≤ r) (y : E) : Q (t,r • y) = r • Q (t,y) := by
    calc
      _ = Q (t,P (t,r • Q (t,y))) := by rw [hP _ _ hr, (hPQ t y).2]
      _ = _ := (hPQ t _).1
  have hnorm (y : E) (hy : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hid (r : ℝ) (hr : 0 < r) : ‖r • x‖⁻¹ • r • x = x := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,hx,mul_one,smul_smul,inv_mul_cancel₀ hr.ne', one_smul]
  refine ⟨hnorm _ hp, hnorm _ hq, ?_, ?_, ?_, ?_⟩
  · dsimp only [F,G]
    rw [hQ _ (by positivity), (hPQ t x).1]
    exact hid _ (inv_pos.mpr (norm_pos_iff.mpr hp))
  · dsimp only [F,G]
    rw [hP _ _ (by positivity), (hPQ t x).2]
    exact hid _ (inv_pos.mpr (norm_pos_iff.mpr hq))
  · exact (((hps _ _ hx0).norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul (hps _ _ hx0)
  · exact (((hqs _ _ hx0).norm ℝ hq).inv (norm_ne_zero_iff.mpr hq)).smul (hqs _ _ hx0)

lemma one_step (hi : H1) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) (h : E → ℝ)
    (hh : Continuous h) (hs : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ h x)
    (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x : E, h (r • x) = r * h x)
    (hl : ∀ (x : E) (t : ℝ), 0 ≤ t → -(t / 2) ≤ h (x + t • v) - h x)
    (hd : ∀ x : E, x ≠ 0 → -(1 / 2 : ℝ) ≤ fderiv ℝ h x v) :
    ∃ F G : ℝ × E → E,
      (∀ x, ‖x‖ = 1 → F (0,x) = x ∧ F (1,x) = ‖x + h x • v‖⁻¹ • (x + h x • v)) ∧
      ∀ t x, ‖x‖ = 1 →
        ‖F (t,x)‖ = 1 ∧ ‖G (t,x)‖ = 1 ∧ G (t,F (t,x)) = x ∧ F (t,G (t,x)) = x ∧
        ContDiffAt ℝ ∞ F (t,x) ∧ ContDiffAt ℝ ∞ G (t,x) := by
  let a := fun t => Real.sin (t * (Real.pi / 2)) ^ 2
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have ha0 (t) : 0 ≤ a t := sq_nonneg _
  have ha1 (t) : a t ≤ 1 := by
    have H := Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
    unfold a
    linarith [sq_nonneg (Real.cos (t * (Real.pi / 2)))]
  have h0 : h 0 = 0 := by simpa using hom 0 le_rfl 0
  obtain ⟨Q,hPQ,hqs⟩ := hi E v h hh hs h0 hl hd a ha ha0 ha1
  let P := fun z : ℝ × E => z.2 + (a z.1 * h z.2) • v
  have hp (t) (r : ℝ) (hr : 0 ≤ r) (x : E) : P (t,r • x) = r • P (t,x) := by
    dsimp only [P]
    rw [hom _ hr, smul_add, smul_smul,mul_left_comm]
  have hps (t) (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ P (t,x) := by
    exact contDiffAt_snd.add (((ha.contDiffAt.comp _ contDiffAt_fst).mul
      ((hs _ hx).comp _ contDiffAt_snd)).smul contDiffAt_const)
  refine ⟨(fun z => ‖P z‖⁻¹ • P z),(fun z => ‖Q z‖⁻¹ • Q z),?_,projected_family P Q hPQ hp hps hqs⟩
  intro x hx
  simp [P,a,hx,Real.sin_pi_div_two]

lemma word (hi : H1) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : E ≃ₗᵢ[ℝ] E) (w : List (E × (E → ℝ)))
    (hw : ∀ b ∈ w, Continuous b.2 ∧ (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ b.2 x) ∧
          (∀ (r : ℝ), 0 ≤ r → ∀ x : E, b.2 (r • x) = r * b.2 x) ∧
          (∀ (x : E) (t : ℝ), 0 ≤ t → -(t / 2) ≤ b.2 (x + t • b.1) - b.2 x) ∧
          (∀ x : E, x ≠ 0 → -(1 / 2 : ℝ) ≤ fderiv ℝ b.2 x b.1)) :
    ∃ F G : ℝ × E → E,
      (∀ x, ‖x‖ = 1 → F (0,x) = a x ∧ F (1,x) = w.foldr
          (fun b y => ‖y + b.2 y • b.1‖⁻¹ • (y + b.2 y • b.1)) (a x)) ∧
      ∀ t x, ‖x‖ = 1 →
        ‖F (t,x)‖ = 1 ∧ ‖G (t,x)‖ = 1 ∧ G (t,F (t,x)) = x ∧ F (t,G (t,x)) = x ∧
        ContDiffAt ℝ ∞ F (t,x) ∧ ContDiffAt ℝ ∞ G (t,x) := by
  induction w with
  | nil =>
    refine ⟨fun z => a z.2, fun z => a.symm z.2, fun x _ => ⟨rfl,rfl⟩, ?_⟩
    intro t x hx
    refine ⟨by simp [hx], by simp [hx], by simp, by simp, ?_, ?_⟩
    · exact (a.contDiff.comp contDiff_snd).contDiffAt
    · exact (a.symm.contDiff.comp contDiff_snd).contDiffAt
  | cons b w ih =>
    obtain ⟨hc,hs,hh,hl,hd⟩ := hw b (by simp)
    obtain ⟨U,V,he,hp⟩ := one_step hi b.1 b.2 hc hs hh hl hd
    obtain ⟨F,G,hf,hg⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    refine ⟨fun z => U (z.1,F z),fun z => G (z.1,V z),?_,?_⟩
    · intro x hx
      dsimp only
      constructor
      · rw [(hf x hx).1]
        exact (he _ ((a.norm_map x).trans hx)).1
      · rw [(he _ (hg 1 x hx).1).2,(hf x hx).2]
        rfl
    · intro t x hx
      dsimp only
      have H := hg t x hx
      have J := hp t x hx
      have K := hp t _ H.1
      have L := hg t _ J.2.1
      refine ⟨K.1,L.2.1,?_,?_,?_,?_⟩
      · rw [K.2.2.1,H.2.2.1]
      · rw [L.2.2.2.1,J.2.2.2.1]
      · have hinner : ContDiffAt ℝ ∞ (fun z : ℝ × E => (z.1,F z)) (t,x) :=
          contDiffAt_fst.prodMk H.2.2.2.2.1
        exact K.2.2.2.2.1.comp (f := fun z : ℝ × E => (z.1,F z)) (t,x) hinner
      · have hinner : ContDiffAt ℝ ∞ (fun z : ℝ × E => (z.1,V z)) (t,x) :=
          contDiffAt_fst.prodMk J.2.2.2.2.2
        exact L.2.2.2.2.2.comp (f := fun z : ℝ × E => (z.1,V z)) (t,x) hinner

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1.H1 := by
  intro hi hword n hn E f g hfg
  obtain ⟨a,w,hw,hend⟩ := hword n hn f g hfg
  obtain ⟨F,G,he,hinv⟩ := word hi a w hw
  refine ⟨a,F,G,?_,?_,?_⟩
  · intro u hu
    exact ⟨(he u hu).1,(he u hu).2.trans (hend u hu)⟩
  · intro s u hu
    obtain ⟨hn1,hn2,hgf,hfg',_⟩ := hinv s u hu
    exact ⟨hn1,hn2,hgf,hfg'⟩
  · intro s _ u hu
    exact (hinv s u hu).2.2.2.2

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1_H1_R2
