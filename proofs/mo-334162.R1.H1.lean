import OMAReductions.R_mo_334162_R1

/- The fixed-dimensional Hardy–Littlewood weak (1,1) estimate.
   The standard Vitali covering argument gives the explicit constant 4^d. -/
open MeasureTheory Metric Set
open scoped BigOperators ENNReal
open OMA.S_mo_334162 OMA.R_mo_334162_R1

namespace MaximalBall

theorem finite_dimensional (d : ℕ) (hd : 0 < d) : weakBound d ((4:ℝ)^d) := by
  classical
  intro f hf t ht
  let ν := volume.withDensity fun x ↦ ENNReal.ofReal |f x|
  have mass : ν univ = ENNReal.ofReal (∫ x, |f x|) := by
    simpa [ν] using density_measure_apply hf MeasurableSet.univ
  let D := ENNReal.ofReal ((4:ℝ)^d/t)
  have cancel : D * ENNReal.ofReal t = (ENNReal.ofReal 4)^d := by
    dsimp [D]
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ ht.ne', ENNReal.ofReal_pow (by norm_num)]
  rw [← measureLevel_density hf ht, ENNReal.ofReal_mul (by positivity), ← mass]
  rw [(isOpen_measureLevel hd ν t).measure_eq_iSup_isCompact volume]
  refine iSup_le fun K ↦ iSup_le fun hsub ↦ iSup_le fun hK ↦ ?_
  have witness (x : K) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal t *
      volume (ball x.1 r) < ν (ball x.1 r) := hsub x.property
  choose r hr hw using witness
  have cov : K ⊆ ⋃ x : K, ball x.1 (r x) := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr ⟨y,hy⟩)⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x))
    (fun _ ↦ isOpen_ball) cov
  have bound (x : K) (hx : x ∈ T) : r x ≤ ∑ y ∈ T, r y :=
    Finset.single_le_sum (fun y _ ↦ (hr y).le) hx
  obtain ⟨u,hu,disj,cover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (T : Set K) (fun x ↦ x.1) r _ bound 4 (by norm_num)
  have fin := T.finite_toSet.subset hu
  let : Fintype u := fin.fintype
  let B (i : u) := ball i.1.1 (r i.1)
  let E (i : u) := ball i.1.1 (4*r i.1)
  have cK : K ⊆ ⋃ i, E i := by
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hT hy)
    obtain ⟨hxT,hyB⟩ := mem_iUnion.mp hx
    obtain ⟨j,hju,hj⟩ := cover x hxT
    exact mem_iUnion.mpr ⟨⟨j,hju⟩,hj hyB⟩
  have scale (i : u) : volume (E i) ≤ D * ν (B i) := calc
    volume (E i) = (ENNReal.ofReal 4)^d * volume (B i) := by
      dsimp only [E,B]
      rw [ball_volume_factor hd,ball_volume_factor hd _ (r i.1),
        ENNReal.ofReal_mul (by norm_num),mul_pow,mul_assoc]
    _ = D * (ENNReal.ofReal t * volume (B i)) := by rw [← cancel,mul_assoc]
    _ ≤ D * ν (B i) := mul_le_mul_right (hw i.1).le D
  have dp : Pairwise (fun i j : u ↦ Disjoint (B i) (B j)) :=
    fun i j hij ↦ disj i.property j.property (fun e ↦ hij (Subtype.ext e))
  have total : ∑ i, ν (B i) ≤ ν univ := by
    rw [← tsum_fintype (L := .unconditional _),← measure_iUnion dp (fun _ ↦ measurableSet_ball)]
    exact measure_mono (subset_univ _)
  calc
    volume K ≤ volume (⋃ i, E i) := measure_mono cK
    _ ≤ ∑ i, volume (E i) := (measure_iUnion_le _).trans_eq (tsum_fintype _)
    _ ≤ ∑ i, D * ν (B i) := Finset.sum_le_sum fun i _ ↦ scale i
    _ = D * ∑ i, ν (B i) := (Finset.mul_sum ..).symm
    _ ≤ D * ν univ := mul_le_mul_right total D

end MaximalBall

theorem OMA.solution : OMA.R_mo_334162_R1.H1 := by
  intro d hd
  exact ⟨4^d,by positivity,MaximalBall.finite_dimensional d hd⟩
