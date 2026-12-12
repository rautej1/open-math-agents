import OMAReductions.R_opg_rendezvous_on_a_line_R1
import Mathlib

/-
# From finite schedules to symmetric rendezvous on the line

H1 asks only for some finite-mean law. H2 is a finite optimization at each
tolerance, with integer positions and integer weights. A pair with a
missing orientation may simply be charged twice the horizon. There is no
assumption about the shape of the optimal infinite strategy.

The transfer interpolates each schedule, appends an independent copy of H1
after the return to zero, and pushes the resulting mixture onto path space.
The two samples have the same law. The proof bounds even the cost of the
unsuccessful orientations, without exchanging an infimum and an expectation.

Context: Alpern, Du and Leone, https://arxiv.org/abs/2612.11977, on finite
renewal strategies. Their numerical bound does not imply H2.
-/

namespace OMA.R_opg_rendezvous_on_a_line_R1_H2_R1
open OMA.S_opg_rendezvous_on_a_line MeasureTheory Set
open scoped ENNReal NNReal

def H1 : Prop :=
  ∃ μ : @Measure Route (borel Route), @IsProbabilityMeasure Route (borel Route) μ ∧
    expectedTime μ < ∞

def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ N : ℕ, ∃ (T m : ℕ) (w : Fin m → Fin (T+1) → ℤ)
    (p : Fin m → ℕ) (B : Fin m → Fin m → ℕ),
    N ≤ T ∧ 0 < (∑ i, p i) ∧
    (∀ i, w i 0 = 0 ∧ w i (Fin.last T) = 0 ∧
      ∀ s t, |w i s - w i t| ≤ |(s.val : ℤ) - t.val|) ∧
    (∀ i j, 8*T ≤ B i j ∨
      ∃ a b d e : Fin (T+1),
        w i a = 2 + w j a ∧ w i b = 2 - w j b ∧
        -w i d = 2 + w j d ∧ -w i e = 2 - w j e ∧
        a.val + b.val + d.val + e.val ≤ B i j) ∧
    q * (∑ i, ∑ j, p i * p j * B i j) ≤ (17*q + 1) * (∑ i, p i)^2

lemma interpolate {T : ℕ} (w : Fin (T+1) → ℤ) (h0 : w 0 = 0)
    (hT : w (Fin.last T) = 0) (hw : ∀ s t, |w s - w t| ≤ |(s.val : ℤ) - t.val|) :
    ∃ r : Route, r.val T = 0 ∧ ∀ s : Fin (T+1), r.val s.val = (w s : ℝ) := by
  let f : ℝ≥0 → ℝ := fun x => (w ⟨min ⌊x⌋₊ T, Nat.lt_succ_of_le (min_le_right _ _)⟩ : ℝ)
  let A := Set.range (fun s : Fin (T+1) => (s.val : ℝ≥0))
  have hf : ∀ s : Fin (T+1), f s.val = (w s : ℝ) := by
    intro s
    have hs : (⟨min ⌊(s.val : ℝ≥0)⌋₊ T, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (T+1)) = s :=
      Fin.ext (by simp [min_eq_left (Nat.le_of_lt_succ s.isLt)])
    change (w _ : ℝ) = _
    rw [hs]
  have hlip : LipschitzOnWith 1 f A := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    simp only [hf, NNReal.coe_one, one_mul, Real.dist_eq, NNReal.dist_eq, NNReal.coe_natCast]
    exact_mod_cast hw s t
  obtain ⟨g,hg,he⟩ := hlip.extend_real
  have he' : ∀ s : Fin (T+1), g s.val = (w s : ℝ) :=
    fun s => (he (show (s.val : ℝ≥0) ∈ A from ⟨s,rfl⟩)).symm.trans (hf s)
  have hg0 : g 0 = 0 := by simpa [h0] using he' 0
  refine ⟨⟨⟨g,hg.continuous⟩,hg0,hg⟩,?_,he'⟩
  change g T = 0
  simpa [hT] using he' (Fin.last T)

lemma stitch (T : ℝ≥0) (r : Route) (hr : r.val T = 0) :
    ∃ F : Route → Route, Continuous F ∧
      (∀ f, ∀ t ≤ T, (F f).val t = r.val t) ∧
      (∀ f t, (F f).val (T+t) = f.val t) := by
  let g (f : Route) (t : ℝ≥0) := if t ≤ T then r.val t else f.val (t-T)
  have hleft (f : Route) (t : ℝ≥0) (ht : t ≤ T) : g f t = r.val t := if_pos ht
  have hright (f : Route) (t : ℝ≥0) (ht : T ≤ t) : g f t = f.val (t-T) := by
    rcases ht.eq_or_lt with h|h
    · subst t
      rw [hleft f T le_rfl,hr,tsub_self,f.property.1]
    · exact if_neg h.not_ge
  have hlip (f : Route) : LipschitzWith 1 (g f) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [NNReal.coe_one,one_mul]
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm,dist_comm s]
      exact this t s (le_of_not_ge hst)
    rcases le_total t T with ht|ht
    · rw [hleft f t ht,hleft f s (hst.trans ht)]
      simpa using r.property.2.dist_le_mul s t
    rcases le_total T s with hs|hs
    · rw [hright f t ht,hright f s hs]
      have h := f.property.2.dist_le_mul (s-T) (t-T)
      simpa only [NNReal.coe_one, one_mul, NNReal.dist_eq, NNReal.coe_sub hs,
        NNReal.coe_sub ht, sub_sub_sub_cancel_right] using h
    · rw [hleft f s hs,hright f t ht]
      have h1 := r.property.2.dist_le_mul s T
      have h2 := f.property.2.dist_le_mul 0 (t-T)
      rw [hr, NNReal.coe_one, one_mul] at h1
      rw [f.property.1, NNReal.coe_one, one_mul] at h2
      refine (dist_triangle _ (0:ℝ) _).trans ((add_le_add h1 h2).trans ?_)
      rw [NNReal.dist_eq, NNReal.dist_eq, NNReal.dist_eq, NNReal.coe_zero, NNReal.coe_sub ht,
        abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hs)),
        abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))),
        abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))]
      linarith
  let F : Route → Route := fun f =>
    ⟨⟨g f,(hlip f).continuous⟩, (hleft f 0 bot_le).trans r.property.1, hlip f⟩
  refine ⟨F,?_,hleft,fun f t => ?_⟩
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Route × ℝ≥0 => if z.2 ≤ T then r.val z.2 else z.1.val (z.2 - T))
    exact (r.val.continuous.comp continuous_snd).if_le
      ((continuous_subtype_val.comp continuous_fst).eval (continuous_snd.sub continuous_const))
      continuous_snd continuous_const (fun z h => by
        change z.2 = T at h
        simp [h,hr,z.1.property.1])
  · change g f (T+t) = _
    rw [hright f _ le_self_add, add_tsub_cancel_left]

lemma hit_at {u v : Route} {a b : ℝ} {k : ℕ}
    (h : a * u.val k = 2 + b * v.val k) : firstHit a b u v ≤ (k : ℝ≥0∞) := by
  unfold firstHit
  exact iInf_le_of_le ⟨k,h⟩ (by simp)

lemma restart_bound {u v f g : Route} {T : ℝ≥0}
    (hu : ∀ t, u.val (T+t) = f.val t) (hv : ∀ t, v.val (T+t) = g.val t) :
    orientationMean u v ≤ (T : ℝ≥0∞) + orientationMean f g := by
  have hh (a b : ℝ) : firstHit a b u v ≤ (T : ℝ≥0∞) + firstHit a b f g := by
    unfold firstHit
    rw [ENNReal.add_iInf]
    refine le_iInf fun ⟨t,ht⟩ => iInf_le_of_le ⟨T+t,?_⟩ ?_
    · rwa [hu,hv]
    · simp
  unfold orientationMean
  apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
  rw [add_mul, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  refine (add_le_add (add_le_add (add_le_add (hh 1 1) (hh 1 (-1))) (hh (-1) 1))
    (hh (-1) (-1))).trans (le_of_eq ?_)
  ring

lemma scheduled_bound {T : ℕ} {u v : Route} {w z : Fin (T+1) → ℤ}
    (hu : ∀ k : Fin (T+1), u.val (k.val : ℝ≥0) = (w k : ℝ))
    (hv : ∀ k : Fin (T+1), v.val (k.val : ℝ≥0) = (z k : ℝ))
    {a b d e : Fin (T+1)}
    (ha : w a = 2 + z a) (hb : w b = 2 - z b)
    (hd : -w d = 2 + z d) (he : -w e = 2 - z e) :
    orientationMean u v ≤ ((a.val : ℝ≥0∞) + b.val + d.val + e.val) / 4 := by
  apply ENNReal.div_le_div_right
  refine add_le_add (add_le_add (add_le_add (hit_at ?_) (hit_at ?_)) (hit_at ?_)) (hit_at ?_)
  · rw [hu,hv,one_mul,one_mul]
    exact_mod_cast ha
  · rw [hu,hv,one_mul,neg_one_mul,←sub_eq_add_neg]
    exact_mod_cast hb
  · rw [hu,hv,neg_one_mul,one_mul]
    exact_mod_cast hd
  · rw [hu,hv,neg_one_mul,neg_one_mul,←sub_eq_add_neg]
    exact_mod_cast he

lemma mix {X : Type*} [MeasurableSpace X] {m : ℕ} (p : Fin m → ℝ≥0∞)
    (hp : (∑ i, p i) = 1) (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Fin m → X → X) (hF : ∀ i, Measurable (F i))
    (cost : X × X → ℝ≥0∞) (B : Fin m → Fin m → ℝ≥0∞)
    (bound : ∀ i j, (∫⁻ z, cost (F i z.1, F j z.2) ∂(μ.prod μ)) ≤ B i j) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      (∫⁻ z, cost z ∂(ν.prod ν)) ≤ ∑ i, ∑ j, p i * p j * B i j := by
  let q (i : Fin m) : Measure X := p i • μ.map (F i)
  have hmap (i : Fin m) : IsProbabilityMeasure (μ.map (F i)) :=
    Measure.isProbabilityMeasure_map (hF i).aemeasurable
  have : ∀ i, SFinite (q i) := fun i => by
    have _ := hmap i
    dsimp [q]
    infer_instance
  refine ⟨Measure.sum q,⟨?_⟩,?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simpa [q,Measure.smul_apply,Measure.map_apply (hF _),smul_eq_mul] using hp
  · rw [Measure.prod_sum, lintegral_sum_measure, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have _ := hmap i
    have _ := hmap j
    change (∫⁻ z, cost z ∂(q i).prod (q j)) ≤ p i * p j * B i j
    dsimp [q]
    rw [Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.map_prod_map μ μ (hF i) (hF j), lintegral_smul_measure, lintegral_smul_measure,
      smul_eq_mul,smul_eq_mul,mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right ((lintegral_map_le cost _).trans (bound i j)) _) _

lemma tolerance {c : ℝ≥0∞} (hc : 17 / 4 < c) :
    ∃ q : ℕ, 0 < q ∧ (↑((17 * (q:ℝ≥0) + 1) / (4*q)) : ℝ≥0∞) ≤ c := by
  by_cases ht : c = ∞
  · exact ⟨1,one_pos,ht.symm ▸ le_top⟩
  have hc' : (17:ℝ) / 4 < c.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num)) ht).mpr hc
  have hd : 0 < 4*c.toReal - 17 := by linarith
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / (4*c.toReal - 17))
  have hq' := (div_pos one_pos hd).trans hq
  refine ⟨q,by exact_mod_cast hq',?_⟩
  apply (ENNReal.toReal_le_toReal ENNReal.coe_ne_top ht).mp
  rw [ENNReal.coe_toReal]
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [(div_lt_iff₀ hd).mp hq]

lemma integer_weights {m q : ℕ} (p : Fin m → ℕ) (B : Fin m → Fin m → ℕ)
    (hq : 0 < q) (hp : 0 < (∑ i, p i))
    (hcost : q * (∑ i, ∑ j, p i * p j * B i j) ≤ (17*q + 1) * (∑ i, p i)^2) :
    ∃ P : Fin m → ℝ≥0∞, (∑ i, P i) = 1 ∧
      (∑ i, ∑ j, P i * P j * ((B i j : ℝ≥0∞)/4)) ≤
        (↑((17 * (q:ℝ≥0) + 1) / (4*q)) : ℝ≥0∞) := by
  let S : ℝ≥0 := ↑(∑ i, p i)
  have hS : 0 < S := by dsimp [S]; exact_mod_cast hp
  have hq' : 0 < (q:ℝ≥0) := by exact_mod_cast hq
  let f (i : Fin m) : ℝ≥0 := p i / S
  refine ⟨fun i => (f i : ℝ≥0∞),?_,?_⟩
  · have hh : ∑ i, f i = 1 := by
      simp only [f, ← Finset.sum_div, ← Nat.cast_sum]
      exact div_self hS.ne'
    rw [← ENNReal.ofNNReal_finsetSum,hh,ENNReal.coe_one]
  · have hn (i j : Fin m) : (f i : ℝ≥0∞) * f j * ((B i j : ℝ≥0∞)/4) =
        (↑(((p i : ℝ≥0) * p j * B i j) / (4*S^2) : ℝ≥0) : ℝ≥0∞) := by
      rw [show (B i j : ℝ≥0∞) / 4 = (↑((B i j:ℝ≥0)/4 : ℝ≥0):ℝ≥0∞) from by
          rw [ENNReal.coe_div (by norm_num)]; simp,
          ← ENNReal.coe_mul,← ENNReal.coe_mul]
      apply congrArg (fun y : ℝ≥0 => (y : ℝ≥0∞))
      dsimp [f]
      rw [div_mul_div_comm, div_mul_div_comm, sq, mul_comm (S*S) 4]
    simp_rw [hn, ← ENNReal.ofNNReal_finsetSum]
    rw [ENNReal.coe_le_coe]
    simp_rw [← Finset.sum_div]
    have h : (q:ℝ≥0) * (∑ i, ∑ j, (p i:ℝ≥0) * p j * B i j) ≤ (17*q + 1)*S^2 := by
      dsimp [S]
      exact_mod_cast hcost
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_left h (show (0:ℝ≥0) ≤ 4 from by norm_num) using 1 <;> ring

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_opg_rendezvous_on_a_line_R1.H2 := by
  intro h1 h2
  classical
  let _ : MeasurableSpace Route := borel Route
  have : BorelSpace Route := ⟨rfl⟩
  obtain ⟨μ,hμ,hfin⟩ := h1
  have : IsProbabilityMeasure μ := hμ
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hfin.ne
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  obtain ⟨q,hq,hc'⟩ := tolerance hc
  obtain ⟨T,m,w,p,B,hT,hp,hw,hpairs,hcost⟩ := h2 q hq N
  obtain ⟨P,hP,hval⟩ := integer_weights p B hq hp hcost
  choose r hr he using fun i => interpolate (w i) (hw i).1 (hw i).2.1 (hw i).2.2
  choose F hF hl ht using fun i => stitch T (r i) (hr i)
  have heval (i : Fin m) (f : Route) (k : Fin (T+1)) :
      (F i f).val k.val = (w i k : ℝ) :=
    (hl i f k.val (by exact_mod_cast Nat.le_of_lt_succ k.isLt)).trans (he i k)
  let cost := fun z : Route × Route => orientationMean z.1 z.2
  have hbound (i j : Fin m) :
      (∫⁻ z, cost (F i z.1, F j z.2) ∂(μ.prod μ)) ≤ (B i j : ℝ≥0∞) / 4 := by
    rcases hpairs i j with hu | ⟨a,b,d,e,ha,hb,hd,he',hub⟩
    · calc
        _ ≤ ∫⁻ z, ((T:ℝ≥0∞) + cost z) ∂(μ.prod μ) := by
          refine lintegral_mono fun z => ?_
          simpa only [ENNReal.coe_natCast] using restart_bound (ht i z.1) (ht j z.2)
        _ = (T : ℝ≥0∞) + expectedTime μ := by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
          rfl
        _ ≤ (T : ℝ≥0∞) + T := add_le_add_right (hN.le.trans (by exact_mod_cast hT)) _
        _ ≤ _ := by
          apply (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr
          rw [show ((T:ℝ≥0∞) + T) * 4 = 8 * T from by ring]
          exact_mod_cast hu
    · calc
        _ ≤ ∫⁻ _z, ((B i j:ℝ≥0∞)/4) ∂(μ.prod μ) :=
          lintegral_mono fun z =>
            (scheduled_bound (heval i z.1) (heval j z.2) ha hb hd he').trans
              (ENNReal.div_le_div_right (by exact_mod_cast hub) _)
        _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  obtain ⟨ν,hν,hb⟩ := mix P hP μ F (fun i => (hF i).measurable) cost (fun i j => (B i j : ℝ≥0∞)/4) hbound
  exact iInf_le_of_le ⟨ν,hν⟩ (hb.trans (hval.trans hc'))

end OMA.R_opg_rendezvous_on_a_line_R1_H2_R1
