import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1
import Mathlib

/-!
# A one-sided longitudinal strain criterion at record speeds

At a speed record x project the velocity onto each displacement d = y - x.
In the ray integral of the derivative of this projection, keep only the
sign that can decrease its initial magnitude. The averaged cost is allowed
to grow sublinearly with record speed. There is no condition on the
other sign, transverse derivatives, pressure or non-record points.

H1 is the geometric projection inequality, proved separately at
https://lefttoask.com/contribute/db1d8e3a148a6c19a9cb .
H2 is the existing energy estimate NavierStokesL2Energy.h1_proof:
https://github.com/lefttosolve2/open-math-agents/blob/f9de55f2e1e498c534e04ef64180a031a585d872/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R1.H1.lean
The outstanding analytic estimate is H3.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R2
open NavierStokes MeasureTheory Set InnerProductSpace ContDiff EuclideanGeometry Filter
open scoped Laplacian Topology InnerProductSpace

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x a : ℝ³,
    c * ‖a‖ ≤ ∫ y in {y : ℝ³ | ∀ i, y i ∈ Icc (0:ℝ) 1}, |⟪a,y-x⟫_ℝ|

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖v x t‖ ^ 2) ≤ E₀

def H3 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t ∈ Ico 0 T,
        ∀ x ∈ {x : ℝ³ | ∀ i, x i ∈ Icc (0:ℝ) 1},
          (∀ z, ∀ s ∈ Icc 0 t, ‖v z s‖ ≤ ‖v x t‖) →
          let S := fun (y : ℝ³) (r : ℝ) =>
            ⟪fderiv ℝ (v · t) (x+r • (y-x)) (y-x),y-x⟫_ℝ
          (∫ y in {y : ℝ³ | ∀ i, y i ∈ Icc (0:ℝ) 1},
            if 0 ≤ ⟪v x t,y-x⟫_ℝ then ∫ r in (0:ℝ)..1, max (-S y r) 0
            else ∫ r in (0:ℝ)..1, max (S y r) 0) ≤ B + ε * ‖v x t‖

-- The next four lemmas are by Efim S. Markov (@fomamarkov-creator).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fee31636dd704738e2f7482dc746a2982ecc85e6/reductions/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.lean#L45-L114 (via LTS Wiki)
lemma single_coord_eq (i j : Fin 3) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

lemma isOnePeriodic_add_int {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f)
    (x : ℝ³) (i : Fin 3) (n : ℤ) :
    f (x + EuclideanSpace.single i (n : ℝ)) = f x := by
  induction n using Int.induction_on with
  | zero =>
      simp only [Int.cast_zero]
      have h0 : EuclideanSpace.single i (0 : ℝ) = (0 : ℝ³) := by
        ext j; rw [single_coord_eq]; simp
      rw [h0, add_zero]
  | succ k ih =>
      have hstep : x + EuclideanSpace.single i (((k + 1 : ℤ) : ℝ)) =
          (x + EuclideanSpace.single i ((k : ℤ) : ℝ)) + EuclideanSpace.single i 1 := by
        ext j
        simp only [PiLp.add_apply, single_coord_eq]
        push_cast
        split_ifs <;> ring
      rw [hstep, hf, ih]
  | pred k ih =>
      have hstep : (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) + EuclideanSpace.single i 1 =
          x + EuclideanSpace.single i (((-k : ℤ) : ℝ)) := by
        ext j
        simp only [PiLp.add_apply, single_coord_eq]
        push_cast
        split_ifs <;> ring
      have hper := hf (x + EuclideanSpace.single i (((-k - 1 : ℤ) : ℝ))) i
      rw [hstep, ih] at hper
      exact hper.symm

lemma exists_unitCube_rep {α : Sort*} {f : ℝ³ → α} (hf : IsOnePeriodic f) (x : ℝ³) :
    ∃ y ∈ ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), f x = f y := by
  let y : ℝ³ := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => Int.fract (x i))
  have hy_coord : ∀ i : Fin 3, y i = Int.fract (x i) := fun _ => rfl
  have hy_mem : y ∈ ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
    intro i
    rw [hy_coord i]
    exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  refine ⟨y, hy_mem, ?_⟩
  have h0 : x = y + EuclideanSpace.single 0 (⌊x 0⌋ : ℝ) +
      EuclideanSpace.single 1 (⌊x 1⌋ : ℝ) + EuclideanSpace.single 2 (⌊x 2⌋ : ℝ) := by
    ext i
    simp only [PiLp.add_apply, hy_coord, single_coord_eq]
    fin_cases i
    · have h1 : (0 : Fin 3) ≠ 1 := by decide
      have h2 : (0 : Fin 3) ≠ 2 := by decide
      simp only [Fin.zero_eta, ↓reduceIte, h1, h2, add_zero]
      exact (Int.fract_add_floor (x 0)).symm
    · have h0' : (1 : Fin 3) ≠ 0 := by decide
      have h2 : (1 : Fin 3) ≠ 2 := by decide
      simp only [Fin.mk_one, ↓reduceIte, h0', h2, add_zero]
      exact (Int.fract_add_floor (x 1)).symm
    · have h0' : (2 : Fin 3) ≠ 0 := by decide
      have h1 : (2 : Fin 3) ≠ 1 := by decide
      simp only [Fin.reduceFinMk, ↓reduceIte, h0', h1, add_zero]
      exact (Int.fract_add_floor (x 2)).symm
  rw [h0]
  rw [isOnePeriodic_add_int hf _ 2 ⌊x 2⌋,
      isOnePeriodic_add_int hf _ 1 ⌊x 1⌋,
      isOnePeriodic_add_int hf _ 0 ⌊x 0⌋]

lemma slice_x_Ico {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (v · t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x, t)) univ :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this


-- Compactness and the maximization on a closed strip follow @rautej1 in PR #267203.
lemma cube_compact : IsCompact {x : ℝ³ | ∀ i, x i ∈ Icc (0:ℝ) 1} := by
  have hc : IsCompact {f : Fin 3 → ℝ | ∀ i, f i ∈ Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have he : {x : ℝ³ | ∀ i, x i ∈ Icc (0:ℝ) 1} = WithLp.toLp 2 '' {f : Fin 3 → ℝ | ∀ i, f i ∈ Icc (0:ℝ) 1} := by
    ext z
    exact ⟨fun hz => ⟨WithLp.ofLp z, hz, rfl⟩, by rintro ⟨f,hf,rfl⟩; exact hf⟩
  rw [he]
  exact hc.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

/-- Only the sign of strain which can decrease the initial projected speed
along a ray needs to be controlled. -/
lemma ray_projection {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (x y : ℝ³) :
    let d := y-x
    let S := fun r : ℝ => ⟪fderiv ℝ w (x + r • d) d, d⟫_ℝ
    |⟪w x, d⟫_ℝ| ≤ ‖w y‖ * ‖d‖ +
      if 0 ≤ ⟪w x,d⟫_ℝ then ∫ r in (0:ℝ)..1, max (-S r) 0
      else ∫ r in (0:ℝ)..1, max (S r) 0 := by
  intro d S
  let f := fun r : ℝ => ⟪w (x + r • d), d⟫_ℝ
  have hc : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hS : Continuous S := by unfold S; fun_prop
  have hd (r : ℝ) : HasDerivAt f (S r) r := by
    have hh : HasDerivAt (fun s : ℝ => x + s • d) d r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const d).const_add x
    have hv := ((hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hh)
    simpa only [inner_zero_right, zero_add, Function.comp_def] using
      hv.inner ℝ (hasDerivAt_const r d)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd r) (hS.intervalIntegrable (0:ℝ) 1)
  have hf0 : f 0 = ⟪w x, d⟫_ℝ := by simp [f]
  have hf1 : f 1 = ⟪w y, d⟫_ℝ := by simp [f, d]
  rw [hf0,hf1] at he
  have hh := abs_real_inner_le_norm (w y) d
  split_ifs with h
  · have hs : (∫ r in (0:ℝ)..1, -S r) ≤ ∫ r in (0:ℝ)..1, max (-S r) 0 :=
      intervalIntegral.integral_mono zero_le_one
        (hS.neg.intervalIntegrable _ _) ((hS.neg.max continuous_const).intervalIntegrable _ _)
        (fun r => le_max_left _ _)
    rw [intervalIntegral.integral_neg, he] at hs
    rw [abs_of_nonneg h]
    linarith [le_abs_self ⟪w y, d⟫_ℝ]
  · have hs : (∫ r in (0:ℝ)..1, S r) ≤ ∫ r in (0:ℝ)..1, max (S r) 0 :=
      intervalIntegral.integral_mono zero_le_one
        (hS.intervalIntegrable _ _) ((hS.max continuous_const).intervalIntegrable _ _)
        (fun r => le_max_left _ _)
    rw [he] at hs
    rw [abs_of_neg (not_le.mp h)]
    linarith [neg_le_abs ⟪w y, d⟫_ℝ]

lemma ray_integrable {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (x : ℝ³)
    {Q : Set ℝ³} (hQ : IsCompact Q) :
    let S := fun (y : ℝ³) (r : ℝ) => ⟪fderiv ℝ w (x+r • (y-x)) (y-x),y-x⟫_ℝ
    IntegrableOn (fun y =>
      if 0 ≤ ⟪w x,y-x⟫_ℝ then ∫ r in (0:ℝ)..1, max (-S y r) 0
      else ∫ r in (0:ℝ)..1, max (S y r) 0) Q := by
  intro S
  have hc : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have him : Continuous (fun y => ∫ r in (0:ℝ)..1, max (-S y r) 0) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold S Function.uncurry
    fun_prop
  have hip : Continuous (fun y => ∫ r in (0:ℝ)..1, max (S y r) 0) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold S Function.uncurry
    fun_prop
  classical
  let A := {y : ℝ³ | 0 ≤ ⟪w x, y-x⟫_ℝ}
  have hm : MeasurableSet A := (isClosed_le continuous_const (by fun_prop)).measurableSet
  exact Integrable.piecewise hm (him.continuousOn.integrableOn_compact hQ).integrable.integrableOn
    (hip.continuousOn.integrableOn_compact hQ).integrable.integrableOn


/-- The averaged projection is paid for by the kinetic energy, an explicit
diameter term, and one-sided longitudinal strain. -/
lemma ray_estimate {Q : Set ℝ³} (hQ : IsCompact Q) {D : ℝ}
    (hD : ∀ x ∈ Q, ∀ y ∈ Q, ‖y-x‖ ≤ D) {w : ℝ³ → ℝ³}
    (hw : ContDiff ℝ ∞ w) {x : ℝ³} (hx : x ∈ Q) :
    let S := fun (y : ℝ³) (r : ℝ) => ⟪fderiv ℝ w (x+r • (y-x)) (y-x),y-x⟫_ℝ
    (∫ y in Q, |⟪w x, y-x⟫_ℝ|) ≤
      (∫ y in Q, ‖w y‖^2) + volume.real Q * D^2 +
      ∫ y in Q, if 0 ≤ ⟪w x,y-x⟫_ℝ then ∫ r in (0:ℝ)..1, max (-S y r) 0
                 else ∫ r in (0:ℝ)..1, max (S y r) 0 := by
  intro S
  let R (y : ℝ³) := if 0 ≤ ⟪w x,y-x⟫_ℝ then ∫ r in (0:ℝ)..1, max (-S y r) 0
    else ∫ r in (0:ℝ)..1, max (S y r) 0
  have hR : IntegrableOn R Q := ray_integrable hw x hQ
  have hE : IntegrableOn (fun y => ‖w y‖^2) Q :=
    (hw.continuous.norm.pow 2).continuousOn.integrableOn_compact hQ
  have hC : IntegrableOn (fun _ : ℝ³ => D^2) Q := continuousOn_const.integrableOn_compact hQ
  have hp : IntegrableOn (fun y : ℝ³ => |⟪w x,y-x⟫_ℝ|) Q :=
    (show Continuous (fun y : ℝ³ => |⟪w x,y-x⟫_ℝ|) by fun_prop).continuousOn.integrableOn_compact hQ
  have h : (∫ y in Q, |⟪w x,y-x⟫_ℝ|) ≤ ∫ y in Q, (‖w y‖^2 + D^2) + R y := by
    refine setIntegral_mono_on hp ((hE.add hC).add hR) hQ.measurableSet ?_
    intro y hy
    refine (ray_projection hw x y).trans (add_le_add ?_ le_rfl)
    have hdiff := mul_le_mul_of_nonneg_left (hD x hx y hy) (norm_nonneg (w y))
    nlinarith [sq_nonneg (‖w y‖ - D), sq_nonneg (‖w y‖ + D)]
  have hEC : IntegrableOn (fun y => ‖w y‖^2 + D^2) Q := hE.add hC
  rw [integral_add hEC.integrable hR.integrable,
    integral_add hE.integrable hC.integrable, setIntegral_const, smul_eq_mul] at h
  exact h

set_option maxHeartbeats 600000 in
lemma strip_maximum {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ x ∈ {x : ℝ³ | ∀ i, x i ∈ Icc (0:ℝ) 1}, ∃ s ∈ Icc 0 t,
      ∀ y, ∀ r ∈ Icc 0 t, ‖v y r‖ ≤ ‖v x s‖ := by
  let Q : Set ℝ³ := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}
  have hQ : IsCompact Q := cube_compact
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  let g : ℝ³ × ℝ → ℝ := fun z => ‖v z.1 z.2‖
  have hvc : ContinuousOn (↿v) (Q ×ˢ Icc 0 t) :=
    hv.continuousOn.mono (prod_mono (subset_univ _) hsub)
  have hg : ContinuousOn g (Q ×ˢ Icc 0 t) := hvc.norm
  have hne : (Q ×ˢ Icc 0 t).Nonempty :=
    ⟨(0,0), fun i => by simp, le_rfl, ht.1⟩
  obtain ⟨⟨x,s⟩,hs,hm⟩ := (hQ.prod isCompact_Icc).exists_isMaxOn hne hg
  refine ⟨x,hs.1,s,hs.2,fun y r hr => ?_⟩
  obtain ⟨z,hz,he⟩ := exists_unitCube_rep (hper r (hsub hr)) y
  rw [he]
  change g (z,r) ≤ g (x,s)
  exact hm (show (z,r) ∈ Q ×ˢ Icc 0 t from ⟨hz,hr⟩)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H2 := by
  rintro ⟨c,hc,hproj⟩ henergy hrays u₀ hu₀ T hT v p h
  obtain ⟨E,_,he⟩ := henergy u₀ hu₀ T hT v p h
  obtain ⟨B,hB⟩ := hrays u₀ hu₀ T hT v p h (c/2) (half_pos hc)
  let Q : Set ℝ³ := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}
  have hQ : IsCompact Q := cube_compact
  obtain ⟨D,hD⟩ := (hQ.prod hQ).exists_bound_of_continuousOn
    (f := fun z : ℝ³ × ℝ³ => z.2 - z.1) (by fun_prop)
  have hd : ∀ x ∈ Q, ∀ y ∈ Q, ‖y-x‖ ≤ D := fun x hx y hy => hD (x,y) ⟨hx,hy⟩
  refine ⟨(2 * (E + volume.real Q * D^2 + B)) / c, fun y t ht => ?_⟩
  obtain ⟨x,hx,s,hs,hm⟩ := strip_maximum h.2.2.2.1 h.2.2.2.2.2.1 ht
  have hs' : s ∈ Ico 0 T := ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hsmax : ∀ z, ∀ r ∈ Icc 0 s, ‖v z r‖ ≤ ‖v x s‖ :=
    fun z r hr => hm z r ⟨hr.1,hr.2.trans hs.2⟩
  have htotal := ray_estimate hQ hd (slice_x_Ico h.2.2.2.1 hs') hx
  have hupper := hB s hs' x hx hsmax
  dsimp only at htotal hupper
  have hcomb := (hproj x (v x s)).trans (htotal.trans
    (add_le_add (add_le_add (he s hs') le_rfl) hupper))
  refine (hm y t ⟨ht.1,le_rfl⟩).trans ((le_div_iff₀ hc).mpr ?_)
  linarith only [hcomb]

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R2
