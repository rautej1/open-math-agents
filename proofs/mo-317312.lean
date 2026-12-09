import OMAStatements.S_mo_317312

/-!
Credit: @rautej1. The compact unit-sphere argument is from the accepted
MO 317312 proof (GiacomoBarbi, PR 219882) and its shortening (vgeller, PR 224735).
Compare the lower limit directly with
the vanishing upper bounds along the normalized minimizing sequence.
-/
open OMA.S_mo_317312 Filter Set
open scoped Topology

private abbrev A {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (x d : EuclideanSpace ℝ (Fin n)) :=
  (𝓝[>] (0:ℝ) ×ˢ 𝓝 d) ⊓ 𝓟 {p : ℝ × _ | x + p.1 • p.2 ∈ C}

theorem OMA.solution : type_of% @OMA.S_mo_317312.main := by
  intro n C f x hx hf
  have hm : IsLocalMinOn f C x ↔ 0 ∈ constrainedSubdiff f C x := by
    rw [show 0 ∈ constrainedSubdiff f C x ↔ IsMinOn f C x by
      simp [constrainedSubdiff, IsMinOn, IsMinFilter, eventually_principal]]
    exact ⟨(.of_isLocalMinOn_of_convexOn hx · hf), IsMinOn.localize⟩
  have feasible d : ∀ᶠ p in A C x d, x+p.1 • p.2 ∈ C :=
    (eventually_mem_principal _).filter_mono inf_le_right
  refine ⟨hm, fun g hg d => le_sSup ?_, ?_⟩
  · filter_upwards [feasible d] with p hp
    have h := hg _ hp
    rw [add_sub_cancel_left, inner_smul_right] at h
    exact EReal.coe_nonneg.mpr (div_nonneg (by linarith) (by positivity))
  constructor
  · rintro ⟨a, ha, δ, hδ, hq⟩
    refine ⟨hm.mp (Metric.mem_nhdsWithin_iff.mpr ⟨δ,hδ,?_⟩), fun d hd => ?_⟩
    · rintro y ⟨hy,hC⟩
      exact (le_add_of_nonneg_right (by positivity)).trans (hq _ hC (by simpa [dist_eq_norm] using hy))
    have ht : Tendsto Prod.fst (A C x d) (𝓝[>] (0:ℝ)) := tendsto_fst.mono_left inf_le_left
    have hv : Tendsto Prod.snd (A C x d) (𝓝 d) := tendsto_snd.mono_left inf_le_left
    have c := norm_pos_iff.mpr hd
    have hc : 0 < a * ‖d‖^2 := by positivity
    refine (EReal.coe_pos.mpr (half_pos hc)).trans_le (le_sSup ?_)
    have hs := ((ht.mono_right nhdsWithin_le_nhds).smul hv).norm
    simp only [zero_smul, norm_zero] at hs
    filter_upwards [ht.eventually self_mem_nhdsWithin, hs.eventually_lt_const hδ,
      (tendsto_const_nhds.mul (hv.norm.pow 2)).eventually_const_lt (half_lt_self hc),
      feasible d] with p hp hs hl hf
    have hp' : 0 < p.1 := hp
    have h := hq _ hf (by simpa using hs)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp'.le] at h
    simp only [mem_preimage, mem_ofPred_eq]
    rw [inner_zero_left, mul_zero, sub_zero, EReal.coe_le_coe_iff, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl.le (sq_nonneg p.1)]
  · rintro ⟨_, h⟩
    by_contra! hn
    unfold HasQuadraticGrowthOn at hn
    push Not at hn
    let e (k:ℕ) : ℝ := 1/(k+1)
    have he k : 0 < e k := by positivity
    choose y hC hs hb using fun k => hn (e k) (he k) (e k) (he k)
    let t k := ‖y k-x‖
    have ht k : 0 < t k := norm_pos_iff.2 fun he => by
      have hh := hb k
      simp [sub_eq_zero.1 he] at hh
    let u k := (t k)⁻¹ • (y k-x)
    have hu k : u k ∈ Metric.sphere 0 1 := by simp [u,t,norm_smul,(ht k).ne']
    obtain ⟨d,hd,φ,hφ,hu⟩ := (isCompact_sphere _ _).tendsto_subseq hu
    specialize h d (by rintro rfl; simp at hd)
    have he' : Tendsto (e ∘ φ) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    let p j := (t (φ j),u (φ j))
    have pt j : x+(p j).1 • (p j).2 = y (φ j) := by simp [p,u,smul_smul,(ht _).ne']
    have H : Tendsto (t ∘ φ) atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.2
      ⟨squeeze_zero (fun j => (ht _).le) (fun j => (hs _).le) he', .of_forall fun _ => ht _⟩
    have hp : Tendsto p atTop (A C x d) := tendsto_inf.2 ⟨H.prodMk hu,
      tendsto_principal.2 (.of_forall fun j => by simpa only [mem_ofPred_eq, pt] using hC (φ j))⟩
    apply h.not_ge
    unfold secondSubderiv
    refine hp.liminf_le_liminf_comp.trans ((liminf_le_liminf (v := fun j => (e (φ j) : EReal)) ?_).trans_eq ?_)
    · apply Eventually.of_forall
      intro j
      change (((_ - _ - _)/_ : ℝ) : EReal) ≤ (e (φ j) : EReal)
      rw [pt,inner_zero_left,mul_zero,sub_zero,EReal.coe_le_coe_iff,div_le_iff₀
        (by have := ht (φ j); change 0 < t (φ j)^2/2; positivity)]
      have hh := hb (φ j)
      change f (y (φ j))-f x ≤ e (φ j)*(‖y (φ j)-x‖^2/2)
      linarith
    · simpa using (EReal.tendsto_coe.2 he').liminf_eq
