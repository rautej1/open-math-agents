import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
import Mathlib

/-!
# A pressure criterion restricted to record speeds

For smooth periodic flows, one need only control pressure work at spatial
speed maxima strictly faster than every earlier point. The time budget may
have unbounded slope, and the change of scale P can grow as slowly as desired.
The hard part left is H2, a one-sided estimate for pressure work.
H1 is a spatial maximum principle, independently
proved at https://lefttoask.com/contribute/beb00e3d94d86ba43248 .

The proof maximizes the transformed squared speed less the budget and a
strict linear time penalty on every closed subinterval. At a positive
maximizing time the left derivative is nonnegative, whereas the equation
and the pressure test force it to be strictly negative.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R3
open NavierStokes Set Filter MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian Topology InnerProductSpace

def H1 : Prop :=
  ∀ w : ℝ³ → ℝ³, ContDiff ℝ ∞ w → ∀ x, (∀ y, ‖w y‖ ≤ ‖w x‖) →
    ⟪w x, fderiv ℝ w x (w x)⟫_ℝ = 0 ∧ ⟪w x, Δ w x⟫_ℝ ≤ 0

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
      ∃ (P B : ℝ → ℝ) (C : ℝ),
        StrictMonoOn P (Ici 0) ∧ Tendsto P atTop atTop ∧
        (∀ r ∈ Ici (0:ℝ), DifferentiableAt ℝ P r ∧ 0 ≤ deriv P r) ∧
        ContinuousOn B (Ico 0 T) ∧ MonotoneOn B (Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, B t ≤ C) ∧
        ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, ‖v y t‖ ≤ ‖v x t‖) →
          (∀ y, ∀ s ∈ Ico 0 t, ‖v y s‖ < ‖v x t‖) →
          DifferentiableAt ℝ B t ∧
          -(deriv P (‖v x t‖ ^ 2)) * (2 * ⟪v x t, gradient (p · t) x⟫_ℝ) ≤ deriv B t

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


lemma cube_compact : IsCompact {x : ℝ³ | ∀ i, x i ∈ Icc (0:ℝ) 1} := by
  have hc : IsCompact {f : Fin 3 → ℝ | ∀ i, f i ∈ Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have he : {x : ℝ³ | ∀ i, x i ∈ Icc (0:ℝ) 1} = WithLp.toLp 2 '' {f : Fin 3 → ℝ | ∀ i, f i ∈ Icc (0:ℝ) 1} := by
    ext z
    exact ⟨fun hz => ⟨WithLp.ofLp z, hz, rfl⟩, by rintro ⟨f,hf,rfl⟩; exact hf⟩
  rw [he]
  exact hc.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

lemma strip_continuous {D : Type*} [TopologicalSpace D] {S : Set D}
    {v : D → ℝ³} {u : D → ℝ} {P B : ℝ → ℝ} {T : ℝ}
    (hvc : ContinuousOn v S) (hu : ContinuousOn u S) (hi : MapsTo u S (Ico 0 T))
    (hpc : ContinuousOn P (Ici 0)) (hB : ContinuousOn B (Ico 0 T)) (k : ℝ) :
    ContinuousOn (fun z => P (‖v z‖ ^ 2) - B (u z) - k*u z) S := by
  have ha : ContinuousOn (fun z => ‖v z‖ ^ 2) S := by
    simp only [sq]
    exact hvc.norm.mul hvc.norm
  have hb : MapsTo (fun z => ‖v z‖ ^ 2) S (Ici (0:ℝ)) :=
    fun z _ => sq_nonneg ‖v z‖
  exact ((hpc.comp ha hb).sub (hB.comp hu hi)).sub (continuousOn_const.mul hu)

set_option maxHeartbeats 600000 in
lemma max_on_strip {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    {P B : ℝ → ℝ} (hP : ∀ r ∈ Ici (0:ℝ), DifferentiableAt ℝ P r ∧ 0 ≤ deriv P r)
    (hB : ContinuousOn B (Ico 0 T)) (k : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ x, ∃ s ∈ Icc 0 t, ∀ y, ∀ r ∈ Icc 0 t,
      P (‖v y r‖ ^ 2) - B r - k*r ≤ P (‖v x s‖ ^ 2) - B s - k*s := by
  let Q : Set ℝ³ := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}
  have hQ : IsCompact Q := cube_compact
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  let g : ℝ³ × ℝ → ℝ := fun z => P (‖v z.1 z.2‖ ^ 2) - B z.2 - k*z.2
  have hvc : ContinuousOn (↿v) (Q ×ˢ Icc 0 t) :=
    hv.continuousOn.mono (prod_mono (subset_univ _) hsub)
  have hpc : ContinuousOn P (Ici 0) := fun r hr => (hP r hr).1.continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Q ×ˢ Icc 0 t) :=
    strip_continuous hvc continuous_snd.continuousOn (fun _ h => hsub h.2) hpc hB k
  have hne : (Q ×ˢ Icc 0 t).Nonempty :=
    ⟨(0,0), fun i => by simp, le_rfl, ht.1⟩
  obtain ⟨⟨x,s⟩,hs,hm⟩ := (hQ.prod isCompact_Icc).exists_isMaxOn hne hg
  refine ⟨x,s,hs.2,fun y r hr => ?_⟩
  obtain ⟨z,hz,he⟩ := exists_unitCube_rep (hper r (hsub hr)) y
  rw [he]
  change g (z,r) ≤ g (x,s)
  exact hm (show (z,r) ∈ Q ×ˢ Icc 0 t from ⟨hz,hr⟩)

lemma left_derivative {f : ℝ → ℝ} {a s : ℝ} (hs : 0 < s)
    (hm : ∀ r ∈ Icc 0 s, f r ≤ f s) (hd : HasDerivAt f a s) : 0 ≤ a := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_neg_of_pos hs))] with r hr hsr
  have hr' : r < 0 := hr
  have hsr' : -s < r := hsr
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hr'.le)
    (sub_nonpos.mpr (hm (s+r) ⟨by linarith, by linarith⟩))

set_option maxHeartbeats 600000 in
/-- Sharp comparison on every half-open interval. No uniform bound on B
or growth assumption on P is needed for this part. -/
lemma record_comparison (spatial : H1) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ} {T : ℝ}
    (hNS : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    {P B : ℝ → ℝ} (hmP : StrictMonoOn P (Ici 0))
    (hP : ∀ r ∈ Ici (0:ℝ), DifferentiableAt ℝ P r ∧ 0 ≤ deriv P r)
    (hB : ContinuousOn B (Ico 0 T)) (hmB : MonotoneOn B (Ico 0 T))
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, ‖v y t‖ ≤ ‖v x t‖) →
          (∀ y, ∀ s ∈ Ico 0 t, ‖v y s‖ < ‖v x t‖) →
          DifferentiableAt ℝ B t ∧
          -(deriv P (‖v x t‖ ^ 2)) * (2 * ⟪v x t, gradient (p · t) x⟫_ℝ) ≤ deriv B t)
    {K : ℝ} (hK : ∀ y, P (‖v y 0‖ ^ 2) - B 0 ≤ K) (z : ℝ³) {t : ℝ} (ht : t ∈ Ico 0 T) :
    P (‖v z t‖ ^ 2) - B t ≤ K := by
  by_contra! hbad
  obtain ⟨k,hk,hgap⟩ : ∃ k : ℝ, 0 < k ∧ K < P (‖v z t‖ ^ 2) - B t - k*t := by
    have hc : Continuous (fun k : ℝ => P (‖v z t‖ ^ 2) - B t - k*t) := by fun_prop
    have hlim := hc.continuousWithinAt (x := 0) (s := Ioi 0)
    have h0 : K < P (‖v z t‖ ^ 2) - B t - 0*t := by simpa using hbad
    exact (eventually_mem_nhdsWithin.and (hlim.eventually (lt_mem_nhds h0))).exists
  obtain ⟨x,s,hs,hbest⟩ := max_on_strip hv hper hP hB k ht
  have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hs0 : 0 < s := by
    have h := hgap.trans_le (hbest z t ⟨ht.1, le_rfl⟩)
    exact lt_of_le_of_ne hs.1 (by rintro rfl; exact (not_lt_of_ge (hK x)) (by simpa using h))
  have hspace : ∀ y, ‖v y s‖ ≤ ‖v x s‖ := by
    intro y
    by_contra! hy
    have hy' := hmP (show ‖v x s‖^2 ∈ Ici (0:ℝ) from sq_nonneg ‖v x s‖)
      (show ‖v y s‖^2 ∈ Ici (0:ℝ) from sq_nonneg ‖v y s‖) (sq_lt_sq' (by linarith [norm_nonneg (v x s)]) hy)
    exact (not_lt_of_ge (hbest y s hs)) (sub_lt_sub_right (sub_lt_sub_right hy' _) _)
  have hearlier : ∀ y, ∀ r ∈ Ico 0 s, ‖v y r‖ < ‖v x s‖ := by
    intro y r hr
    by_contra! hy
    have hy' := hmP.monotoneOn (show ‖v x s‖^2 ∈ Ici (0:ℝ) from sq_nonneg ‖v x s‖)
      (show ‖v y r‖^2 ∈ Ici (0:ℝ) from sq_nonneg ‖v y r‖) (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    have hb := hmB (show r ∈ Ico 0 T from ⟨hr.1, hr.2.trans hsT.2⟩) hsT hr.2.le
    exact (not_lt_of_ge (hbest y r ⟨hr.1, hr.2.le.trans hs.2⟩))
      (by linarith only [hy',hb,mul_lt_mul_of_pos_left hr.2 hk])
  obtain ⟨hdB,hpres⟩ := hp s ⟨hs0,hsT.2⟩ x hspace hearlier
  obtain ⟨htr,hlap⟩ := spatial _ (slice_x_Ico hv hsT) x hspace
  have hdt : ContDiffOn ℝ ∞ (v x) (Ico 0 T) :=
    hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hr => ⟨mem_univ _,hr⟩)
  have hdx : HasDerivAt (v x) (derivWithin (v x ·) (Ici 0) s) s := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs0)]
    exact ((hdt.differentiableOn (by simp) s hsT).differentiableAt
      (Ico_mem_nhds hs0 hsT.2)).hasDerivAt
  obtain ⟨hdP,hpos⟩ := hP (‖v x s‖^2) (sq_nonneg ‖v x s‖)
  have hd := ((hdP.hasDerivAt.comp s hdx.norm_sq).sub hdB.hasDerivAt).sub
    ((hasDerivAt_id' s).const_mul k)
  have hlo := left_derivative (f := fun r => P (‖v x r‖^2) - B r - k*r) hs0
    (fun r hr => hbest x r ⟨hr.1,hr.2.trans hs.2⟩) hd
  have heq := congrArg (fun w : ℝ³ => ⟪v x s, w⟫_ℝ) (hNS x s hsT)
  simp only [inner_add_right, inner_sub_right, htr, add_zero] at heq
  rw [heq] at hlo
  linarith only [hlo, hpres, mul_nonpos_of_nonneg_of_nonpos hpos hlap, hk]

theorem main :
    H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2 := by
  intro spatial pressure u₀ hu₀ T hT v p hsol
  obtain ⟨P,B,C,hmP,hlim,hP,hB,hmB,hC,hp⟩ := pressure u₀ hu₀ T hT v p hsol
  rcases hsol with ⟨hNS,_,_,hv,_,hper,_⟩
  obtain ⟨a,s,hs,hbest⟩ :=
    max_on_strip hv hper hP hB 0 (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT⟩)
  have he : s = 0 := le_antisymm hs.2 hs.1
  subst s
  let K := P (‖v a 0‖^2) - B 0
  have hK : ∀ y, P (‖v y 0‖^2) - B 0 ≤ K := fun y => by
    simpa [K] using hbest y 0 ⟨le_rfl, le_rfl⟩
  obtain ⟨M,hM,hbig⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (eventually_gt_atTop (K+C)))).exists
  refine ⟨M+1, fun x t ht => ?_⟩
  have h := record_comparison spatial hNS hv hper hmP hP hB hmB hp hK x ht
  have hlt : ‖v x t‖^2 < M := by
    by_contra! hge
    have hl := hmP.monotoneOn (show M ∈ Ici (0:ℝ) from hM.le)
      (show ‖v x t‖^2 ∈ Ici (0:ℝ) from sq_nonneg ‖v x t‖) hge
    linarith only [hl,hbig,h,hC t ht]
  nlinarith [sq_nonneg (‖v x t‖ - 1)]

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R3
