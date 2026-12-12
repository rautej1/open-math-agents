import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1
import Mathlib

/-!
Directed triangles in regular-outdegree oriented graphs. We use the common
outneighbor argument of J. Shen, Directed Triangles in Digraphs, retaining
the finite correction from the unused vertex and the missing diagonal.
We count two upper tails of internal outdegrees to cover r through 9,
then pass to a smallest induced obstruction for the deletion problem.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R1

open Finset OMA.S_opg_caccetta_haggkvist_conjecture

variable {V : Type} [DecidableEq V] (S : Finset V) (O I : V → Finset V)

lemma exchange (hs : ∀ u ∈ S, O u ⊆ S)
    (hi : ∀ v, I v = S.filter fun u => v ∈ O u)
    (f : V → V → ℝ) :
    ∑ u ∈ S, ∑ v ∈ O u, f u v = ∑ v ∈ S, ∑ u ∈ I v, f u v := by
  calc
    _ = ∑ u ∈ S, ∑ v ∈ S, if v ∈ O u then f u v else 0 := by
      apply sum_congr rfl
      intro u hu
      have h : S.filter (fun v => v ∈ O u) = O u := by
        ext v
        exact mem_filter.trans ⟨And.right, fun h => ⟨hs u hu h,h⟩⟩
      rw [← sum_filter,h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [hi, sum_filter]

/-- Transitive triples can be grouped by their first or last edge. -/
lemma triples (hs : ∀ u ∈ S, O u ⊆ S)
    (hi : ∀ v, I v = S.filter fun u => v ∈ O u) :
    ∑ u ∈ S, ∑ v ∈ O u, ((I u ∩ I v).card : ℝ) =
      ∑ u ∈ S, ∑ v ∈ O u, ((O u ∩ O v).card : ℝ) := by
  calc
    _ = ∑ u ∈ S, ∑ v ∈ O u, ∑ w ∈ I u, if v ∈ O w then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      have h : (I u).filter (fun w => v ∈ O w) = I u ∩ I v := by
        ext w
        simp only [hi,mem_inter,mem_filter]
        tauto
      rw [sum_boole,h]
    _ = ∑ u ∈ S, ∑ w ∈ I u, ((O w ∩ O u).card : ℝ) := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      congr 2
      ext v
      simp only [mem_filter,mem_inter,and_comm]
    _ = _ := (exchange S O I hs hi (fun w u => ((O w ∩ O u).card : ℝ))).symm

lemma arc_count (hs : ∀ u ∈ S, O u ⊆ S)
    (hi : ∀ v, I v = S.filter fun u => v ∈ O u)
    {r : ℕ} (hr : ∀ u ∈ S, (O u).card = r) :
    ∑ u ∈ S, ((I u).card : ℝ) = S.card * (r : ℝ) := by
  have h := exchange S O I hs hi (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← h]
  calc
    _ = ∑ _u ∈ S, (r : ℝ) := sum_congr rfl (fun u hu => by rw [hr u hu])
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- An induced oriented graph has at most one arc per unordered pair. -/
lemma row_bound (hor : ∀ u v, v ∈ O u → u ∉ O v) :
    2 * (∑ v ∈ S, ((S ∩ O v).card : ℝ)) ≤ S.card * ((S.card : ℝ) - 1) := by
  let F (v) := S ∩ O v
  let J (v) := S.filter fun w => v ∈ F w
  have he := exchange S F J (fun _ _ => inter_subset_left) (fun _ => rfl) (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hb (v) (hv : v ∈ S) : ((F v).card : ℝ) + (J v).card + 1 ≤ S.card := by
    have hdis : Disjoint (F v) (J v) := by
      refine disjoint_left.mpr ?_
      intro w hw hj
      exact hor v w (mem_inter.mp hw).2 (mem_inter.mp (mem_filter.mp hj).2).2
    have hsub : F v ∪ J v ⊆ S.erase v := by
      intro w hw
      rcases mem_union.mp hw with hf|hj
      · obtain ⟨hw,ha⟩ := mem_inter.mp hf
        refine mem_erase.mpr ⟨?_,hw⟩
        rintro rfl
        exact hor _ _ ha ha
      · obtain ⟨hw,ha⟩ := mem_filter.mp hj
        have ha' := (mem_inter.mp ha).2
        refine mem_erase.mpr ⟨?_,hw⟩
        rintro rfl
        exact hor _ _ ha' ha'
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdis] at h
    have := card_erase_add_one hv
    exact_mod_cast (show (F v).card + (J v).card + 1 ≤ S.card by omega)
  have h := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,← he,sum_const,sum_const] at h
  simp only [nsmul_eq_mul,mul_one] at h
  change 2 * (∑ v ∈ S, ((F v).card : ℝ)) ≤ _
  linarith

/- The sets Iu, Iv, Ov, Ow and the singleton v. The extra part of Ow outside
Ov is controlled by choosing w inside the common outneighborhood with small
outdegree there. The unused vertex v supplies the finite correction. -/
set_option maxHeartbeats 500000 in
lemma local_bound (hs : ∀ u ∈ S, O u ⊆ S)
    (hi : ∀ v, I v = S.filter fun u => v ∈ O u)
    {r : ℕ} (hr : ∀ u ∈ S, (O u).card = r)
    (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (b : ℝ) (hb : 0 ≤ b) (u) (hu : u ∈ S) (v) (hv : v ∈ O u)
    (low : (O u ∩ O v).Nonempty → ∃ w ∈ O u ∩ O v,
      (((O u ∩ O v) ∩ O w).card : ℝ) ≤ b) :
    1 + (r : ℝ) + (I u).card + (I v).card + ((O u ∩ O v).card : ℝ) ≤
      S.card + ((I u ∩ I v).card : ℝ) + b := by
  let T := O u ∩ O v
  have hvS := hs u hu hv
  have fresh (x y) (hy : y ∈ O x) : Disjoint (I x) (O y) := by
    refine disjoint_left.mpr ?_
    intro z hz hzy
    rw [hi] at hz
    exact hnt z x y (mem_filter.mp hz).2 hy hzy
  have self (x) : Disjoint (I x) (O x) := by
    refine disjoint_left.mpr ?_
    intro z hz hzx
    rw [hi] at hz
    exact hor x z hzx (mem_filter.mp hz).2
  have base : Disjoint (I u ∪ I v) (O v) :=
    disjoint_union_left.mpr ⟨fresh u v hv,self v⟩
  have bound : ∃ W ⊆ S, v ∉ W ∧ Disjoint (I u ∪ I v) W ∧
      (r : ℝ) + T.card ≤ (W.card : ℝ) + b := by
    by_cases hT : T.Nonempty
    · obtain ⟨w,hw,hwc⟩ := low hT
      have ⟨hwu,hwv⟩ := mem_inter.mp hw
      have hwS := hs u hu hwu
      have hd : Disjoint (I u ∪ I v) (O w) :=
        disjoint_union_left.mpr ⟨fresh u w hwu,fresh v w hwv⟩
      refine ⟨O v ∪ O w,union_subset (hs v hvS) (hs w hwS),?_,
        disjoint_union_right.mpr ⟨base,hd⟩,?_⟩
      · intro h
        rcases mem_union.mp h with h | h
        · exact hor _ _ h h
        · exact hor v w hwv h
      · have sub : T \ O w ⊆ O v \ O w := sdiff_subset_sdiff (inter_subset_right) (by exact Subset.rfl)
        have hle : (T \ O w).card ≤ (O v \ O w).card := card_le_card sub
        have hcard : (T \ O w).card + (T ∩ O w).card = T.card := card_sdiff_add_card_inter _ _
        have he : (O v \ O w).card + (O w).card = (O v ∪ O w).card :=
          card_sdiff_add_card _ _
        have hb : (r : ℝ) + T.card ≤ ((O v ∪ O w).card : ℝ) + (T ∩ O w).card := by
          have := hr w hwS
          exact_mod_cast (show r + T.card ≤ (O v ∪ O w).card + (T ∩ O w).card by omega)
        exact hb.trans (add_le_add_right hwc _)
    · refine ⟨O v,hs v hvS,fun h => hor _ _ h h,base,?_⟩
      rw [not_nonempty_iff_eq_empty.mp hT,card_empty,hr v hvS]
      simpa only [Nat.cast_zero,add_zero] using le_add_of_nonneg_right (a := (r : ℝ)) hb
  obtain ⟨W,hw,hvW,hd,hsize⟩ := bound
  have hsub : (I u ∪ I v) ∪ W ⊆ S.erase v := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · rw [hi,hi] at h
      rcases mem_union.mp h with h|h
      · have ⟨hxs,hadj⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨fun he => hor u v hv (he ▸ hadj),hxs⟩
      · have ⟨hxs,hadj⟩ := mem_filter.mp h
        have hxv : x ≠ v := by rintro rfl; exact hor _ _ hadj hadj
        exact mem_erase.mpr ⟨hxv,hxs⟩
    exact mem_erase.mpr ⟨fun he => hvW (he ▸ h),hw h⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hd] at h1
  have h2 := card_erase_add_one hvS
  have h3 := card_union_add_card_inter (I u) (I v)
  have hc : 1 + ((I u).card : ℝ) + (I v).card + W.card ≤ S.card + ((I u ∩ I v).card : ℝ) := by
    exact_mod_cast (show 1 + (I u).card + (I v).card + W.card ≤ S.card + (I u ∩ I v).card by omega)
  unfold T at hsize
  linarith

lemma average (hs : ∀ u ∈ S, O u ⊆ S)
    (hi : ∀ v, I v = S.filter fun u => v ∈ O u)
    {r : ℕ} (hr : ∀ u ∈ S, (O u).card = r) :
    (S.card : ℝ) * r * r ≤ ∑ u ∈ S, ∑ v ∈ O u, ((I v).card : ℝ) := by
  rw [exchange S O I hs hi (fun _ v => ((I v).card : ℝ))]
  have hh (u) (_ : u ∈ S) :
      2 * (r : ℝ) * (I u).card - (r:ℝ)^2 ≤
        ∑ _v ∈ I u, ((I u).card : ℝ) := by
    rw [sum_const,nsmul_eq_mul]
    nlinarith [sq_nonneg (((I u).card : ℝ) - r)]
  have he := sum_le_sum hh
  rw [sum_sub_distrib,← mul_sum,arc_count S O I hs hi hr,sum_const,nsmul_eq_mul] at he
  apply le_trans _ he
  exact le_of_eq (by ring)

/- Summing the local inequalities cancels the two counts of transitive triples.
The head indegree sum is a second moment, the tail indegree sum a first moment. -/
set_option maxHeartbeats 650000 in
lemma budget (hs : ∀ u ∈ S, O u ⊆ S)
    (hi : ∀ v, I v = S.filter fun u => v ∈ O u)
    {r : ℕ} (hr : ∀ u ∈ S, (O u).card = r)
    (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (b : V → V → ℝ) (hb : ∀ u v, 0 ≤ b u v)
    (low : ∀ u ∈ S, ∀ v ∈ O u, (O u ∩ O v).Nonempty → ∃ w ∈ O u ∩ O v,
      (((O u ∩ O v) ∩ O w).card : ℝ) ≤ b u v) :
    (S.card : ℝ) * r * (1 + 3 * (r : ℝ) - S.card) ≤
      ∑ u ∈ S, ∑ v ∈ O u, b u v := by
  have h := sum_le_sum (s := S) (fun u hu => sum_le_sum (s := O u)
    (fun v hv => local_bound S O I hs hi hr hor hnt (b u v) (hb u v) u hu v hv (low u hu v hv)))
  simp only [sum_add_distrib] at h
  have const (f : V → ℝ) : ∑ u ∈ S, ∑ _v ∈ O u, f u = (r : ℝ) * ∑ u ∈ S, f u := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    rw [sum_const,nsmul_eq_mul,hr u hu]
  rw [const (fun _ => 1), const (fun _ => (r : ℝ)), const (fun u => ((I u).card : ℝ)),
    const (fun _ => (S.card : ℝ)), triples S O I hs hi, arc_count S O I hs hi hr] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have hav := average S O I hs hi hr
  linarith only [h,hav]

set_option maxHeartbeats 650000 in
lemma global_bound (hs : ∀ u ∈ S, O u ⊆ S)
    (hi : ∀ v, I v = S.filter fun u => v ∈ O u)
    {r : ℕ} (hr : ∀ u ∈ S, (O u).card = r)
    (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (hS : S.Nonempty) (hrp : 0 < r)
    (c : ℝ) (hc : 0 ≤ c)
    (low : ∀ u ∈ S, ∀ v ∈ O u, (O u ∩ O v).Nonempty → ∃ w ∈ O u ∩ O v,
      (((O u ∩ O v) ∩ O w).card : ℝ) ≤ c * (O u ∩ O v).card) :
    1 + 3 * (r : ℝ) ≤ (S.card : ℝ) + c * ((r : ℝ) - 1) / 2 := by
  have h := budget S O I hs hi hr hor hnt (fun u v => c * (O u ∩ O v).card)
    (fun _ _ => mul_nonneg hc (by positivity)) low
  simp only [← mul_sum] at h
  have ht := sum_le_sum (s := S) (fun u _ => row_bound (O u) O hor)
  rw [← mul_sum] at ht
  have he : ∑ u ∈ S, ((O u).card : ℝ) * ((O u).card - 1) =
      (S.card : ℝ) * ((r : ℝ) * (r - 1)) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro u hu
    rw [hr u hu]
  rw [he] at ht
  have ht' := mul_le_mul_of_nonneg_left ht hc
  have hp : (0 : ℝ) < S.card * (r : ℝ) := by
    have := card_pos.mpr hS
    positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht',h]

lemma thin {r : ℕ} (hm : ∀ u ∈ S, r ≤ (S ∩ O u).card) :
    ∃ F : V → Finset V, (∀ u, F u ⊆ S ∩ O u) ∧ (∀ u ∈ S, (F u).card = r) := by
  have he (u) : ∃ T ⊆ S ∩ O u, u ∈ S → T.card = r := by
    by_cases h : u ∈ S
    · obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (hm u h)
      exact ⟨T,ht,fun _ => hc⟩
    exact ⟨∅,empty_subset _,fun hu => (h hu).elim⟩
  choose F hf hr using he
  exact ⟨F,hf,hr⟩

lemma common_lt {r : ℕ} (hor : ∀ u v, v ∈ O u → u ∉ O v)
    {u v : V} (hr : (O u).card = r) (hv : v ∈ O u) :
    (O u ∩ O v).card < r := by
  have h : O u ∩ O v ⊆ (O u).erase v := by
    intro w hw
    have ⟨hwu,hwv⟩ := mem_inter.mp hw
    refine mem_erase.mpr ⟨?_,hwu⟩
    rintro rfl
    exact hor _ _ hwv hwv
  have := card_le_card h
  have := card_erase_add_one hv
  omega

lemma lift_bound {r : ℕ} (hS : S.Nonempty) (hrp : 0 < r)
    (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (hm : ∀ u ∈ S, r ≤ (S ∩ O u).card)
    (c : ℝ) (hc : 0 ≤ c)
    (ind : ∀ T : Finset V, T.Nonempty → T.card < r →
      ∃ w ∈ T, ((T ∩ O w).card : ℝ) ≤ c * T.card) :
    1 + 3 * (r : ℝ) ≤ (S.card : ℝ) + c * ((r : ℝ) - 1) / 2 := by
  obtain ⟨F,hf,hr⟩ := thin S O hm
  let I (v) := S.filter fun u => v ∈ F u
  have sub (u) : F u ⊆ O u := (hf u).trans inter_subset_right
  have hor' (u v) (hv : v ∈ F u) (hu : u ∈ F v) := hor u v (sub u hv) (sub v hu)
  have hnt' (u v w) (hv : v ∈ F u) (hw : w ∈ F v) (hu : u ∈ F w) :=
    hnt u v w (sub u hv) (sub v hw) (sub w hu)
  apply global_bound S F I (fun u _ => (hf u).trans inter_subset_left) (fun _ => rfl)
    hr hor' hnt' hS hrp c hc
  intro u hu v hv hne
  obtain ⟨w,hw,hl⟩ := ind _ hne (common_lt F hor' (hr u hu) hv)
  refine ⟨w,hw,le_trans ?_ hl⟩
  exact_mod_cast (show ((F u ∩ F v) ∩ F w).card ≤ ((F u ∩ F v) ∩ O w).card from
    card_le_card (inter_subset_inter_left (sub w)))

lemma constant_bounds :
    0 < 3 - Real.sqrt 7 ∧ 3 - Real.sqrt 7 < 9 / 25 ∧
    (3 - Real.sqrt 7) * (3 - (3 - Real.sqrt 7) / 2) = 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have hn := Real.sqrt_nonneg (7 : ℝ)
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- Shen's constant with the finite-order terms retained. The bound applies
to a lower bound on outdegrees, without a regularity assumption. -/
lemma shen {r : ℕ} (hS : S.Nonempty) (hrp : 0 < r)
    (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (hm : ∀ u ∈ S, r ≤ (S ∩ O u).card) :
    1 + 3 * (r : ℝ) ≤ (S.card : ℝ) + (3 - Real.sqrt 7) * ((r : ℝ) - 1) / 2 := by
  let c : ℝ := 3 - Real.sqrt 7
  have ⟨hpos,hlt,hid⟩ := constant_bounds
  induction r using Nat.strong_induction_on generalizing S with
  | h r ih =>
    apply lift_bound S O hS hrp hor hnt hm c hpos.le
    intro T ht hlt'
    obtain ⟨w,hw,hmin⟩ := exists_min_image T (fun x => (T ∩ O x).card) ht
    let d := (T ∩ O w).card
    refine ⟨w,hw,?_⟩
    change (d : ℝ) ≤ c * T.card
    by_cases hd : d = 0
    · rw [hd,Nat.cast_zero]
      exact mul_nonneg hpos.le (by positivity)
    have hrd : d < r := (card_le_card inter_subset_left).trans_lt hlt'
    have hrec : 1 + 3 * (d : ℝ) ≤ (T.card : ℝ) + c * ((d : ℝ) - 1) / 2 :=
      ih d hrd T ht (Nat.pos_of_ne_zero hd) hmin
    have hc : 0 < c := hpos
    have hh : c * (3 - c / 2) = 1 := hid
    have haux : (3 - c / 2) * d ≤ (T.card : ℝ) := by linarith
    calc
      _ = c * ((3 - c / 2) * d) := by rw [← mul_assoc,hh,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left haux hc.le

lemma small_six {r : ℕ} (hS : S.Nonempty) (hrp : 0 < r)
    (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (hm : ∀ u ∈ S, r ≤ (S ∩ O u).card) (h6 : r ≤ 6) : 3 * r < S.card := by
  have h := shen S O hS hrp hor hnt hm
  obtain ⟨hp,hc,_⟩ := constant_bounds
  have hh : (r : ℝ) ≤ 6 := by exact_mod_cast h6
  have h2 := mul_le_mul_of_nonneg_left (show (r:ℝ) - 1 ≤ 5 by linarith) hp.le
  have : 3 * (r : ℝ) < S.card := by linarith
  exact_mod_cast this

/-- Finite correction for very small induced subgraphs. -/
lemma tiny (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (hne : S.Nonempty) (hsize : S.card ≤ 9) :
    ∃ x ∈ S, 3 * (S ∩ O x).card < S.card := by
  by_contra! h
  have hm : ∀ x ∈ S, (S.card + 2) / 3 ≤ (S ∩ O x).card := by
    intro x hx
    have := h x hx
    omega
  have hp := card_pos.mpr hne
  have := small_six S O hne (by omega) hor hnt hm (by omega)
  omega

lemma subset_min (A : Finset V) (hs : A ⊆ S) {k : ℕ}
    (h : ∀ v ∈ A, k ≤ (S ∩ O v).card)
    (x) (hx : x ∈ A) :
    k + A.card ≤ (A ∩ O x).card + S.card := by
  have sub : S ∩ O x ⊆ (A ∩ O x) ∪ (S \ A) := by
    intro y hy
    by_cases hya : y ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨hya,(mem_inter.mp hy).2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).1,hya⟩)
  have he := (h x hx).trans ((card_le_card sub).trans (card_union_le _ _))
  have := card_sdiff_add_card_eq_card hs
  omega

/-- A triangle-free seven-vertex set of minimum outdegree two has no
vertex of outdegree five. Delete a source if there is one. Otherwise, a
vertex of outdegree at least five leaves no room for a second outneighbor
of a suitable successor. -/
lemma seven (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (hn : S.card = 7)
    (hm : ∀ v ∈ S, 2 ≤ (S ∩ O v).card)
    (x) (hx : x ∈ S) : (S ∩ O x).card ≤ 4 := by
  by_contra! h
  have pred : ∃ w ∈ S, x ∈ O w := by
    by_contra! ho
    have h6 := card_erase_add_one hx
    have h' : ∀ v ∈ S.erase x, 2 ≤ (S.erase x ∩ O v).card := by
      intro v hv
      have hv' := (mem_erase.mp hv).2
      have he : S ∩ O v ⊆ S.erase x ∩ O v := by
        intro z hz
        have ⟨hzs,hzv⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun he => ho v hv' (he ▸ hzv),hzs⟩,hzv⟩
      exact (hm v hv').trans (card_le_card he)
    have hne : (S.erase x).Nonempty := card_pos.mp (by omega)
    have := small_six _ O hne (by decide : 0 < 2) hor hnt h' (by decide)
    omega
  obtain ⟨w,hw,hxw⟩ := pred
  have hwx : w ≠ x := by rintro rfl; exact hor _ _ hxw hxw
  have ht : S ∩ O x ⊆ (S.erase x).erase w := by
    intro u hu
    have ⟨hus,hux⟩ := mem_inter.mp hu
    have hn1 : u ≠ w := fun he => hor w x hxw (he ▸ hux)
    have hn2 : u ≠ x := by rintro rfl; exact hor _ _ hux hux
    exact mem_erase.mpr ⟨hn1,mem_erase.mpr ⟨hn2,hus⟩⟩
  have ha := card_erase_add_one (mem_erase.mpr ⟨hwx,hw⟩ : w ∈ S.erase x)
  have hb := card_erase_add_one hx
  have hc := card_le_card ht
  have he : S ∩ O x = (S.erase x).erase w := eq_of_subset_of_card_le ht (by omega)
  obtain ⟨v,hv,hl⟩ := tiny (S ∩ O x) O hor hnt (card_pos.mp (by omega)) (by omega)
  obtain ⟨hvs,hvx⟩ := mem_inter.mp hv
  have sub : S ∩ O v ⊆ (S ∩ O x) ∩ O v := by
    intro u hu
    have ⟨hus,huv⟩ := mem_inter.mp hu
    have hn1 : u ≠ w := fun h' => hnt w x v hxw hvx (h' ▸ huv)
    have hn2 : u ≠ x := fun h' => hor x v hvx (h' ▸ huv)
    rw [he]
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨hn1,mem_erase.mpr ⟨hn2,hus⟩⟩,huv⟩
  have := (hm v hvs).trans (card_le_card sub)
  omega

/-- For seven to nine vertices, the two upper tails of the internal outdegree
sequence cannot simultaneously attain the sizes needed to evade the arc count. -/
lemma tails (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (h7 : 7 ≤ S.card) (h9 : S.card ≤ 9) :
    (S.filter fun v => 4 ≤ (S ∩ O v).card).card +
      (S.filter fun v => 7 ≤ (S ∩ O v).card).card < S.card := by
  let A := S.filter fun v => 4 ≤ (S ∩ O v).card
  let B := S.filter fun v => 7 ≤ (S ∩ O v).card
  have bound (k : ℕ) (T : Finset V) (hs : T ⊆ S)
      (ht : ∀ v ∈ T, k ≤ (S ∩ O v).card) (hne : T.Nonempty) :
      3 * k + 2 * T.card < 3 * S.card := by
    obtain ⟨v,hv,hl⟩ := tiny T O hor hnt hne ((card_le_card hs).trans h9)
    have := subset_min S O T hs ht v hv
    omega
  have subA : A ⊆ S := filter_subset _ _
  have subB : B ⊆ S := filter_subset _ _
  have ha (v) (hv : v ∈ A) := (mem_filter.mp hv).2
  have hb (v) (hv : v ∈ B) := (mem_filter.mp hv).2
  change A.card + B.card < S.card
  by_cases hA : A.Nonempty
  · have h1 := bound 4 A subA ha hA
    by_cases hB : B.Nonempty
    · have h2 := bound 7 B subB hb hB
      by_contra! hcon
      have hA7 : A.card = 7 := by omega
      have hmin (v) (hv : v ∈ A) : 2 ≤ (A ∩ O v).card := by
        have := subset_min S O A subA ha v hv
        omega
      obtain ⟨v,hv⟩ := hB
      have hvA : v ∈ A := mem_filter.mpr ⟨subB hv, (by have := hb v hv; omega)⟩
      have hmax := seven A O hor hnt hA7 hmin v hvA
      have sub : S ∩ O v ⊆ (A ∩ O v) ∪ (S \ A) := by
        intro w hw
        by_cases hwa : w ∈ A
        · exact mem_union_left _ (mem_inter.mpr ⟨hwa,(mem_inter.mp hw).2⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hw).1,hwa⟩)
      have := (hb v hv).trans ((card_le_card sub).trans (card_union_le _ _))
      have := card_sdiff_add_card_eq_card subA
      omega
    · rw [not_nonempty_iff_eq_empty.mp hB,card_empty]
      omega
  · have hsub : B ⊆ A := by
      intro v hv
      have := hb v hv
      exact mem_filter.mpr ⟨subB hv,by omega⟩
    have := card_le_card hsub
    have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hA)
    omega

lemma small (hs : ∀ u ∈ S, O u ⊆ S)
    (hi : ∀ v, I v = S.filter fun u => v ∈ O u)
    {r : ℕ} (hr : ∀ u ∈ S, (O u).card = r)
    (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (hS : S.Nonempty) (h7 : 7 ≤ r) (h9 : r ≤ 9) :
    3 * r < S.card := by
  let b (u v) := (if 4 ≤ (O u ∩ O v).card then (1:ℝ) else 0) +
    if 7 ≤ (O u ∩ O v).card then (1:ℝ) else 0
  have hb (u v) : 0 ≤ b u v := by
    unfold b
    split_ifs <;> norm_num
  have low (u) (hu : u ∈ S) (v) (hv : v ∈ O u) (ht : (O u ∩ O v).Nonempty) :
      ∃ w ∈ O u ∩ O v, (((O u ∩ O v) ∩ O w).card : ℝ) ≤ b u v := by
    have hlt := common_lt O hor (hr u hu) hv
    obtain ⟨w,hw,hl⟩ := tiny (O u ∩ O v) O hor hnt ht (by omega)
    refine ⟨w,hw,?_⟩
    have h' : ((O u ∩ O v) ∩ O w).card ≤
        (if 4 ≤ (O u ∩ O v).card then 1 else 0) +
        (if 7 ≤ (O u ∩ O v).card then 1 else 0) := by
      split_ifs <;> omega
    unfold b
    exact_mod_cast h'
  have he := budget S O I hs hi hr hor hnt b hb low
  have row (u) (hu : u ∈ S) : ∑ v ∈ O u, b u v < (r : ℝ) := by
    have h := tails (O u) O hor hnt (by rw [hr u hu]; exact h7)
      (by rw [hr u hu]; exact h9)
    rw [hr u hu] at h
    unfold b
    rw [sum_add_distrib,sum_boole,sum_boole]
    exact_mod_cast h
  have hlt := sum_lt_sum_of_nonempty hS row
  rw [sum_const,nsmul_eq_mul] at hlt
  by_contra! h
  have h' : (S.card : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast h
  have hnn : 0 ≤ (S.card : ℝ) * r := by positivity
  have hge := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + 3 * (r : ℝ) - S.card by linarith) hnn
  linarith only [he,hlt,hge]

/-- The small-outdegree range, stated for arbitrary minimum outdegree. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : Finset V) (O : V → Finset V) (r : ℕ),
    S.Nonempty → 0 < r → r ≤ 9 →
    (∀ u v, v ∈ O u → u ∉ O v) →
    (∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w) →
    (∀ u ∈ S, r ≤ (S ∩ O u).card) → 3 * r < S.card

/-- Remaining deletion problem on just two orders. Find a nonempty proper B
so no remaining vertex loses more than a third of the removed vertices, with
one unit of slack in the numerator if the order is 3r-1. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : Finset V) (O : V → Finset V) (r : ℕ),
    10 ≤ r → S.card + 1 = 3 * r ∨ S.card = 3 * r →
    (∀ u ∈ S, O u ⊆ S) → (∀ u ∈ S, (O u).card = r) →
    (∀ u v, v ∈ O u → u ∉ O v) →
    (∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w) →
    ∃ B ⊂ S, B.Nonempty ∧
      ∀ u ∈ S \ B, 3 * (B ∩ O u).card + S.card ≤ B.card + 3 * r

theorem solved : H1 := by
  intro V _ S O r hS hp h9 hor hnt hm
  by_cases h6 : r ≤ 6
  · exact small_six S O hS hp hor hnt hm h6
  obtain ⟨F,hf,hr⟩ := thin S O hm
  let I (v) := S.filter fun u => v ∈ F u
  have sub (u) : F u ⊆ O u := (hf u).trans inter_subset_right
  have hor' (u v) (hv : v ∈ F u) (hu : u ∈ F v) := hor u v (sub u hv) (sub v hu)
  have hnt' (u v w) (hv : v ∈ F u) (hw : w ∈ F v) (hu : u ∈ F w) :=
    hnt u v w (sub u hv) (sub v hw) (sub w hu)
  exact small S F I (fun u _ => (hf u).trans inter_subset_left) (fun _ => rfl)
    hr hor' hnt' hS (by omega) h9

/-- A smallest induced dense set has order 3r or 3r-1 and admits no deletion
satisfying the external loss test. We may thin it to a regular outdegree. -/
lemma descent (h₁ : H1) (h₂ : H2)
    (hS : S.Nonempty) (hor : ∀ u v, v ∈ O u → u ∉ O v)
    (hnt : ∀ u v w, v ∈ O u → w ∈ O v → u ∉ O w)
    (hm : ∀ u ∈ S, S.card ≤ 3 * (S ∩ O u).card) : False := by
  let D := S.powerset.filter fun T =>
    T.Nonempty ∧ ∀ u ∈ T, T.card ≤ 3 * (T ∩ O u).card
  have hd : D.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (by exact Subset.rfl),hS,hm⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image D Finset.card hd
  obtain ⟨hs,hne,hdeg⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hs
  let r := (T.card + 2) / 3
  have hpos := card_pos.mpr hne
  have hp : 0 < r := by unfold r; omega
  have hreg (u) (hu : u ∈ T) : r ≤ (T ∩ O u).card := by
    have := hdeg u hu
    unfold r
    omega
  have hsize : T.card ≤ 3 * r := by unfold r; omega
  have h10 : 10 ≤ r := by
    by_contra! h
    exact (not_lt_of_ge hsize) (h₁ V T O r hne hp (by omega) hor hnt hreg)
  obtain ⟨F,hf,hr⟩ := thin T O hreg
  have sub (u) : F u ⊆ O u := (hf u).trans inter_subset_right
  have hor' (u v) (hv : v ∈ F u) (hu : u ∈ F v) := hor u v (sub u hv) (sub v hu)
  have hnt' (u v w) (hv : v ∈ F u) (hw : w ∈ F v) (hu : u ∈ F w) :=
    hnt u v w (sub u hv) (sub v hw) (sub w hu)
  have remove : ∃ B ⊂ T, B.Nonempty ∧
      ∀ u ∈ T \ B, 3 * (B ∩ F u).card + T.card ≤ B.card + 3 * r := by
    by_cases h : T.card + 1 = 3 * r ∨ T.card = 3 * r
    · exact h₂ V T F r h10 h (fun u _ => (hf u).trans inter_subset_left) hr hor' hnt'
    obtain ⟨v,hv⟩ := hne
    have hst : ({v} : Finset V) ⊂ T := by
      refine ⟨singleton_subset_iff.mpr hv, ?_⟩
      intro hsub'
      have hl := card_le_card hsub'
      rw [card_singleton] at hl
      unfold r at h10
      omega
    refine ⟨{v},hst,singleton_nonempty _,?_⟩
    intro u _
    have hb : (({v} : Finset V) ∩ F u).card ≤ ({v} : Finset V).card :=
      card_le_card inter_subset_left
    rw [card_singleton] at hb ⊢
    omega
  obtain ⟨B,hbt,hb,loss⟩ := remove
  have hB := card_lt_card hbt
  have hdiff := card_sdiff_add_card_eq_card hbt.1
  have hnew : T \ B ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hsub),card_pos.mp (by omega),?_⟩
    intro u hu
    have he := hr u (mem_sdiff.mp hu).1
    have hle : F u \ B ⊆ (T \ B) ∩ O u := by
      intro v hv
      have ⟨hvu,hvb⟩ := mem_sdiff.mp hv
      have ⟨hvt,hvo⟩ := mem_inter.mp (hf u hvu)
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvt,hvb⟩,hvo⟩
    have hcard := card_sdiff_add_card_inter (F u) B
    rw [inter_comm (F u) B] at hcard
    have := card_le_card hle
    have := loss u hu
    omega
  have := hmin _ hnew
  have := card_pos.mpr hb
  omega

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ n r G _ hr hn hsize hloop hor hreg _
  by_contra hcycle
  let O (v) := univ.filter (G.Adj v)
  have adj (x y) : y ∈ O x ↔ G.Adj x y := by simp [O]
  have noThree (x y z) (hy : y ∈ O x) (hz : z ∈ O y) (hx : x ∈ O z) : False := by
    have a := (adj x y).mp hy
    have b := (adj y z).mp hz
    have c := (adj z x).mp hx
    apply hcycle
    refine ⟨by decide, ![x,y,z],?_,?_⟩
    · have hxy : x ≠ y := by rintro rfl; exact hloop x a
      have hyz : y ≠ z := by rintro rfl; exact hloop y b
      have hxz : x ≠ z := by rintro rfl; exact hloop x c
      intro i j he
      fin_cases i <;> fin_cases j <;> simp [hxy,hyz,hxz,hxy.symm,hyz.symm,hxz.symm] at he ⊢
    · intro i
      fin_cases i
      · exact a
      · exact b
      · exact c
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  apply descent univ O h₁ h₂ hne (fun u v hv hu =>
    hor u v ((adj _ _).mp hv) ((adj _ _).mp hu)) noThree
  intro u _
  rw [card_univ,Fintype.card_fin,univ_inter]
  have he : (O u).card = r := hreg u
  rwa [he]

end OMA.R_opg_caccetta_haggkvist_conjecture_R3_H2_R1_H2_R1_H1_R1
