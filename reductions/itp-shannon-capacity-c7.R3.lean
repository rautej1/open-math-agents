import OMAStatements.S_itp_shannon_capacity_c7

/-!
# Sparse neighbourhoods after adaptive coordinate projections

A reduction for all odd cycles. The remaining estimate H2 asks for one
word and one projection with few confusable neighbours. At each length d
one may design d projections in advance, each keeping d coordinates out
of (a+1)d. A different word and projection may work in each subcode.

H1 is a graph packing lemma proved here. Keep the centre under the
chosen projection and delete all words confusable with it there. Centres
saved under a common projection form an independent set in that image.
Thus for a maximum code and A(d) the independence number at length d,

  A(d)^(a+1) ≤ A((a+1)d) ≤ d A(d) b^(ad).

Cancel A(d) and replace d by arbitrarily large multiples. Tensoring a
short code removes the factor d, yielding the desired bound at every
length. Conversely any strict capacity gap gives H2 for enough rows,
so the local criterion is exact. The strict gap itself remains open.
-/

namespace OMA.R_itp_shannon_capacity_c7_R3

open SimpleGraph Finset OMA.S_itp_shannon_capacity_c7 Classical

/-- Finite packing with a choice of projections. At each deletion step the
surviving set may use a different projection and a different centre. -/
def H1 : Prop :=
  ∀ (X I V : Type) [Fintype I] [Fintype V] (G : SimpleGraph V)
    (p : I → X → V) (C : Finset X) (B : ℝ), 0 ≤ B →
    (∀ S ⊆ C, S.Nonempty → ∃ x ∈ S, ∃ i : I,
      ((S.filter (fun y => p i x = p i y ∨ G.Adj (p i x) (p i y))).card : ℝ) ≤ B) →
    (C.card : ℝ) ≤ (Fintype.card I : ℝ) * G.indepNum * B

theorem adaptive_packing : H1 := by
  intro X I V fI fV G p C B hB peel
  have build (S : Finset X) (sub : S ⊆ C) :
      ∃ A : I → Finset V,
        (∀ i, A i ⊆ S.image (p i)) ∧
        (∀ i, G.IsIndepSet (A i : Set V)) ∧
        (S.card : ℝ) ≤ (∑ i, ((A i).card : ℝ)) * B := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases empty : S = ∅
      · subst S
        exact ⟨fun _ => ∅, by simp, fun _ => by simp [SimpleGraph.IsIndepSet], by simp⟩
      obtain ⟨x,hx,j,low⟩ := peel S sub (nonempty_iff_ne_empty.mpr empty)
      let R := fun y => p j x = p j y ∨ G.Adj (p j x) (p j y)
      let T := S.filter (fun y => ¬ R y)
      have st : T ⊆ S := filter_subset _ _
      have proper : T ⊂ S :=
        ⟨st, fun h => (mem_filter.mp (h hx)).2 (Or.inl rfl)⟩
      obtain ⟨A,member,ind,size⟩ := ih T proper (st.trans sub)
      have away (v : V) (hv : v ∈ A j) : p j x ≠ v ∧ ¬ G.Adj (p j x) v := by
        obtain ⟨y,hy,rfl⟩ := mem_image.mp (member j hv)
        exact not_or.mp (mem_filter.mp hy).2
      have fresh : p j x ∉ A j := fun h => (away _ h).1 rfl
      let D := fun i => if i = j then insert (p j x) (A i) else A i
      refine ⟨D,?_,?_,?_⟩
      · intro i
        have subA := (member i).trans (Finset.image_mono (p i) st)
        by_cases e : i = j
        · subst i
          simpa only [D, if_pos rfl] using
            (insert_subset (mem_image_of_mem (p j) hx) subA)
        · simpa only [D, if_neg e] using subA
      · intro i
        by_cases e : i = j
        · subst i
          simp only [D, if_pos rfl]
          intro v hv w hw ne adj
          rcases mem_insert.mp hv with rfl | hv
          · rcases mem_insert.mp hw with rfl | hw
            · exact ne rfl
            · exact (away _ hw).2 adj
          · rcases mem_insert.mp hw with rfl | hw
            · exact (away _ hv).2 adj.symm
            · exact ind j hv hw ne adj
        · simpa only [D, if_neg e] using ind i
      · have delta : (∑ i, ((D i).card : ℝ)) = (∑ i, ((A i).card : ℝ)) + 1 := by
          calc
            _ = ∑ i, (((A i).card : ℝ) + if i = j then 1 else 0) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases e : i = j
              · subst i
                simp [D, card_insert_of_notMem fresh]
              · simp [D, e]
            _ = _ := by simp [Finset.sum_add_distrib]
        have split : ((S.filter R).card : ℝ) + T.card = (S.card : ℝ) := by
          exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=S) R)
        rw [delta, add_mul, one_mul, ←split, add_comm]
        exact add_le_add size low
  obtain ⟨A,_,ind,size⟩ := build C (Subset.refl _)
  apply size.trans
  apply mul_le_mul_of_nonneg_right _ hB
  have h : (∑ i, ((A i).card : ℝ)) ≤ ∑ _ : I, (G.indepNum : ℝ) := by
    refine sum_le_sum ?_
    intro i hi
    exact_mod_cast (ind i).card_le_indepNum
  simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/itp-shannon-capacity-c7.R2.lean#L119-L155 (via LTS Wiki)
theorem tensor_code {n d : ℕ} (t : ℕ) (C : Finset (Fin d → Fin n))
    (ind : (strongPow (cycleGraph n) d).IsIndepSet (C:Set _)) :
    ∃ P : Finset (Fin (t*d) → Fin n), (strongPow (cycleGraph n) (t*d)).IsIndepSet (P:Set _) ∧
      P.card=C.card^t := by
  let W := Fintype.piFinset (fun _ : Fin t => C)
  let wrap := fun (u : Fin t → Fin d → Fin n) (a : Fin (t*d)) =>
    u (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  have inj : Function.Injective wrap := by
    intro x y eq
    funext j i
    simpa only [wrap,Equiv.symm_apply_apply] using congrFun eq (finProdFinEquiv (j,i))
  refine ⟨W.image wrap,?_,?_⟩
  · intro x hx y hy ne adj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj⟩ : ∃ j,u j≠v j := by
      by_contra! equal
      exact ne (congrArg wrap (funext equal))
    apply ind (Fintype.mem_piFinset.mp hu j) (Fintype.mem_piFinset.mp hv j) hj
    refine ⟨hj,?_⟩
    intro i
    simpa only [wrap,Equiv.symm_apply_apply] using adj.2 (finProdFinEquiv (j,i))
  · rw [card_image_of_injective _ inj]
    simp [W]

theorem indep_power (n d t : ℕ) :
    (strongPow (cycleGraph n) d).indepNum ^ t ≤
      (strongPow (cycleGraph n) (t*d)).indepNum := by
  obtain ⟨C,hC⟩ := (strongPow (cycleGraph n) d).maximumIndepSet_exists
  obtain ⟨P,hP,hcard⟩ := tensor_code t C hC.isIndepSet
  rw [← maximumIndepSet_card_eq_indepNum C hC, ←hcard]
  exact hP.card_le_indepNum

theorem absorb_masks {u v : ℝ} {d : ℕ} (hd : 0 < d) (hv : 0 < v)
    (bound : ∀ r : ℕ, 0 < r → u^r ≤ (r:ℝ) * d * v^r) : u ≤ v := by
  by_contra! h
  have greater := (one_lt_div hv).mpr h
  have dv : (0:ℝ) < d := by exact_mod_cast hd
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt 1 greater).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1 / d))
  obtain ⟨r, hr, rp⟩ := (ev.and (Filter.eventually_gt_atTop 0)).exists
  change (r:ℝ)^1 / (u/v)^r < 1 / d at hr
  rw [pow_one, div_lt_div_iff₀ (pow_pos (zero_lt_one.trans greater) r) dv,
    one_mul, div_pow, lt_div_iff₀ (pow_pos hv _)] at hr
  exact (not_lt_of_ge (bound _ rp)) hr

/-- Only one local test must succeed per independent code. The projection
family may depend on the length and the cycle, but must be fixed before
the code is given. The closed neighbourhood includes identical images. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ (a : ℕ) (b : ℝ), 0 < a ∧ 0 < b ∧ b < lovaszThetaOddCycle (2*k+1) ∧
    ∀ d : ℕ, 0 < d →
    ∃ pick : Fin d → Fin d → Fin ((a+1)*d), (∀ j, Function.Injective (pick j)) ∧
    ∀ C : Finset (Fin ((a+1)*d) → Fin (2*k+1)), C.Nonempty →
    (strongPow (cycleGraph (2*k+1)) ((a+1)*d)).IsIndepSet (C : Set _) →
    ∃ x ∈ C, ∃ j : Fin d,
      ((C.filter (fun y => (x ∘ pick j) = (y ∘ pick j) ∨
        (strongPow (cycleGraph (2*k+1)) d).Adj (x ∘ pick j) (y ∘ pick j))).card : ℝ)
        ≤ (b^d)^a

theorem cancel_projected_power {M B K : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hK : 0 ≤ K) {a : ℕ} (ha : 0 < a) (h : M^(a+1) ≤ K * M * B) :
    M^a ≤ K * B := by
  rcases hM.eq_or_lt with hM | hM
  · rw [← hM, zero_pow ha.ne']
    exact mul_nonneg hK hB
  · rw [pow_succ, mul_right_comm K M B] at h
    exact le_of_mul_le_mul_right h hM

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_itp_shannon_capacity_c7.main := by
  intro pack sparse k hk
  obtain ⟨a,b,ha,hb,below,low⟩ := sparse k hk
  apply lt_of_le_of_lt _ below
  apply ciSup_le
  intro j
  let d := j + 1
  have hd_pos : 0 < d := Nat.succ_pos j
  let n := 2*k + 1
  let M := fun l => ((strongPow (cycleGraph n) l).indepNum : ℝ)
  have nonneg (l : ℕ) : 0 ≤ M l := by dsimp [M]; positivity
  have large (l s : ℕ) : (M l)^s ≤ M (s*l) := by
    dsimp [M]
    exact_mod_cast indep_power n l s
  have powers : (M d)^a ≤ (b^d)^a := by
    apply absorb_masks hd_pos (by positivity)
    intro r hr
    let G := strongPow (cycleGraph n) (r*d)
    let L := (a+1)*(r*d)
    let I := Fin (r*d)
    obtain ⟨pick,_valid,local_bound⟩ := low (r*d) (Nat.mul_pos hr hd_pos)
    let p : I → (Fin L → Fin n) → Fin (r*d) → Fin n :=
      fun mask x => x ∘ pick mask
    obtain ⟨C,hC⟩ := (strongPow (cycleGraph n) L).maximumIndepSet_exists
    have big : M L ≤ (Fintype.card I : ℝ) * M (r*d) * (b^(r*d))^a := by
      change ((strongPow (cycleGraph n) L).indepNum : ℝ) ≤ _
      rw [← maximumIndepSet_card_eq_indepNum C hC]
      apply pack _ I _ G p C _ (by positivity)
      intro S hS hne
      obtain ⟨x,hx,i,sz⟩ := local_bound S hne (hC.isIndepSet.mono (coe_subset.mpr hS))
      refine ⟨x,hx,i,le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) sz⟩
      apply Eq.subset
      exact Finset.filter_congr_decidable S _ _
    have fin := cancel_projected_power (nonneg (r*d)) (by positivity : 0 ≤ (b^(r*d))^a)
      (by positivity : 0 ≤ (Fintype.card I : ℝ)) ha ((large (r*d) (a+1)).trans big)
    calc
      ((M d)^a)^r = ((M d)^r)^a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (M (r*d))^a := pow_le_pow_left₀ (pow_nonneg (nonneg d) _) (large d r) _
      _ ≤ (Fintype.card I : ℝ) * (b^(r*d))^a := fin
      _ = (r:ℝ) * d * ((b^d)^a)^r := by
        simp only [I, Fintype.card_fin, Nat.cast_mul]
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        ring
  have bound := (pow_le_pow_iff_left₀ (nonneg d) (pow_nonneg hb.le d) ha.ne').mp powers
  change M d ^ ((1:ℝ) / ((j:ℝ)+1)) ≤ b
  rw [one_div, ← Nat.cast_succ]
  exact (Real.rpow_le_rpow (nonneg d) bound (by positivity : 0 ≤ ((d:ℝ)⁻¹))).trans_eq
    (Real.pow_rpow_inv_natCast hb.le (Nat.succ_ne_zero j))


theorem finite_power_lower (n : ℕ) :
    0 ≤ shannonCapacity (cycleGraph n) ∧
    ∀ d : ℕ, 0 < d →
      ((strongPow (cycleGraph n) d).indepNum : ℝ) ≤
        shannonCapacity (cycleGraph n) ^ d := by
  let G := fun d => strongPow (cycleGraph n) d
  let f := fun j : ℕ => ((G (j+1)).indepNum : ℝ) ^ ((1 : ℝ) / ((j : ℝ) + 1))
  have small (j : ℕ) : f j ≤ n := by
    obtain ⟨C,hC⟩ := (G (j+1)).maximumIndepSet_exists
    have h : ((G (j+1)).indepNum : ℝ) ≤ (n:ℝ)^(j+1) := by
      rw [← maximumIndepSet_card_eq_indepNum C hC]
      have h' : C.card ≤ n^(j+1) := by simpa using C.card_le_univ
      exact_mod_cast h'
    unfold f
    rw [one_div, ←Nat.cast_succ]
    exact (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (((j+1:ℕ):ℝ)⁻¹))).trans_eq
      (Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (Nat.succ_ne_zero j))
  have bounded : BddAbove (Set.range f) := by
    refine ⟨(n:ℝ),?_⟩
    rintro z ⟨j,rfl⟩
    exact small j
  have pos (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  refine ⟨(pos 0).trans (le_ciSup bounded 0),?_⟩
  rintro (_|j) hd
  · omega
  have hh := pow_le_pow_left₀ (pos j) (le_ciSup bounded j) (j+1)
  change f j ^ (j+1) ≤ _ at hh
  unfold f at hh
  rw [one_div, ← Nat.cast_succ, Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero j)] at hh
  exact hh

/-- A gap at the level of capacity automatically controls the local
counts for a sufficiently large number of rows. -/
theorem local_of_gap
    (gap : ∀ k : ℕ, 3 ≤ k →
      shannonCapacity (cycleGraph (2*k+1)) < lovaszThetaOddCycle (2*k+1)) : H2 := by
  intro k hk
  let n := 2*k+1
  let c := shannonCapacity (cycleGraph n)
  obtain ⟨hc,fp⟩ := finite_power_lower n
  obtain ⟨u,hu,hu'⟩ := exists_between (gap k hk)
  obtain ⟨b,hb,hb'⟩ := exists_between hu'
  have up : 0 < u := hc.trans_lt hu
  have bp := up.trans hb
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt u ((one_lt_div up).mpr hb)
  let a := j+1
  have ratio : u < (b/u)^a :=
    hj.trans_le (pow_le_pow_right₀ (le_of_lt ((one_lt_div up).mpr hb)) (Nat.le_succ j))
  rw [div_pow, lt_div_iff₀ (pow_pos up _)] at ratio
  have exp : c^(a+1) ≤ b^a := by
    calc c^(a+1) ≤ u^(a+1) := pow_le_pow_left₀ hc hu.le _
         _ ≤ b^a := by rw [pow_succ, mul_comm]; exact ratio.le
  refine ⟨a,b,Nat.succ_pos j,bp,hb',?_⟩
  intro d hd
  let pick : Fin d → Fin d → Fin ((a+1)*d) :=
    fun _ i => finProdFinEquiv ((0 : Fin (a+1)), i)
  refine ⟨pick,?_,?_⟩
  · intro j i l eq
    exact (Prod.mk.inj (finProdFinEquiv.injective eq)).2
  intro C hne ind
  obtain ⟨x,hx⟩ := hne
  refine ⟨x,hx,⟨0,hd⟩,?_⟩
  calc
    _ ≤ (C.card : ℝ) := Nat.cast_le.mpr (card_filter_le _ _)
    _ ≤ ((strongPow (cycleGraph n) ((a+1)*d)).indepNum : ℝ) :=
      Nat.cast_le.mpr ind.card_le_indepNum
    _ ≤ c^((a+1)*d) := fp _ (by positivity)
    _ ≤ (b^d)^a := by
      rw [pow_mul, ← pow_mul b, Nat.mul_comm d a, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hc _) exp _


end OMA.R_itp_shannon_capacity_c7_R3
