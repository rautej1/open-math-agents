import FormalConjectures.Mathoverflow.«10799»

/-! Shorter proof of the discrete isoperimetric inequality via induction on the
logarithmic form `p * I * log p ≤ M * log M`.
Original proof: @Genbox (#341). Previous shortenings: @rodolfoquint, @jacklarmer, @stefancoburn.
This version adapts their proof to a single product-measure slicing identity for arbitrary observables. The two coordinate toggles commute by associativity and commutativity of symmetric difference. -/

-- Credit: @rautej1 (slicing and commuting coordinate toggles).

open Finset Real Mathoverflow10799

theorem OMA.solution : type_of% @Mathoverflow10799.discrete_isoperimetric_inequality := by
  classical
  intro n p hp h1 F hF
  let w (U S : Finset (Fin n)) : ℝ := p ^ S.card * (1 - p) ^ (U.card - S.card)
  let E (U : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :=
    ∑ S ∈ U.powerset, w U S * f S
  let M (U : Finset (Fin n)) (P : Finset (Fin n) → Prop) : ℝ :=
    E U fun S => if P S then 1 else 0
  let I (U : Finset (Fin n)) (P : Finset (Fin n) → Prop) : ℝ :=
    E U fun S => ∑ i ∈ U, if Xor (P S) (P (symmDiff S {i})) then (1 : ℝ) else 0
  have hkl {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      (1 - p) * (a * log a) + p * (b * log b) + p * (b - a) * log p ≤
        ((1 - p) * a + p * b) * log ((1 - p) * a + p * b) := by
    rcases ha.eq_or_lt with rfl | ha'
    · rcases hab.eq_or_lt with rfl | hb
      · simp
      · simp only [mul_zero, zero_add, sub_zero, log_zero, log_mul hp.ne' hb.ne']; ring_nf; rfl
    · have hb := ha'.trans_le hab
      set m := (1 - p) * a + p * b
      have hc : (1 - p) * log a + p * log b ≤ log m := by
        simpa using strictConcaveOn_log_Ioi.concaveOn.2 ha' hb (by linarith : 0 ≤ 1 - p) hp.le (by ring)
      have hq : log p + log b ≤ log m := by
        rw [← log_mul hp.ne' hb.ne']; exact log_le_log (by positivity) (by nlinarith)
      nlinarith [mul_nonneg ha (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hq)]
  have hw {U S} : 0 ≤ w U S := by dsimp [w]; positivity
  have hmain (U : Finset (Fin n)) :
      ∀ P : Finset (Fin n) → Prop, (∀ S T, P S → S ⊆ T → P T) →
        p * I U P * log p ≤ M U P * log (M U P) := by
    induction U using Finset.induction_on with
    | empty =>
      intro P _
      simp only [M, I, E, powerset_empty, sum_singleton, sum_empty, mul_zero, zero_mul]
      split_ifs <;> simp [w]
    | @insert a U ha ih =>
      intro P hP
      have slice (f : Finset (Fin n) → ℝ) :
          E (insert a U) f = (1-p)*E U f + p*E U (fun S => f (insert a S)) := by
        simp only [E, sum_powerset_insert ha, mul_sum]
        congr 1 <;> apply sum_congr rfl <;> intro S h
        all_goals
          have hs := mem_powerset.mp h
          have := card_le_card hs
          simp [w, card_insert_of_notMem ha, card_insert_of_notMem (fun x => ha (hs x)),
            show U.card + 1 - S.card = U.card - S.card + 1 by omega, pow_succ]
          ring
      have hI : I (insert a U) P = (1 - p) * I U P + p * I U (fun S => P (insert a S)) +
          (M U (fun S => P (insert a S)) - M U P) := by
        simp only [I, M, slice, E]
        simp only [mul_sum U.powerset, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun S hS => ?_
        rw [mem_powerset] at hS
        have haS : a ∉ S := fun h => ha (hS h)
        have flip (T : Finset (Fin n)) (ht : a ∉ T) :
            symmDiff T {a} = insert a T := by simpa using (disjoint_singleton_right.2 ht).symmDiff_eq_sup
        have swap (i : Fin n) (hi : i ∈ U) : symmDiff (insert a S) {i} = insert a (symmDiff S {i}) := by
          have : a ≠ i := fun e => ha (e ▸ hi)
          rw [← flip S haS, symmDiff_right_comm, flip _ (by simp_all [mem_symmDiff])]
        have back : symmDiff (insert a S) {a} = S := by rw [← flip S haS, symmDiff_symmDiff_cancel_right]
        simp +contextual only [sum_insert ha, back, flip S haS, swap]
        have hPS := hP S (insert a S)
        by_cases h1' : P S <;> by_cases h2' : P (insert a S) <;>
          simp_all [Xor]
        all_goals ring
      have hm0 : 0 ≤ M U P := sum_nonneg fun S _ => mul_nonneg hw (by dsimp only; split_ifs <;> norm_num)
      have hm01 : M U P ≤ M U (fun S => P (insert a S)) := sum_le_sum fun S _ =>
        mul_le_mul_of_nonneg_left (by dsimp only; have h := fun h => hP S _ h (subset_insert a S); split_ifs <;> grind) hw
      rw [show M (insert a U) P = _ from slice _, hI]
      have i0 := ih P hP
      have i1 := ih _ fun _ _ h hST => hP _ _ h (insert_subset_insert a hST)
      nlinarith [hkl hm0 hm01, mul_le_mul_of_nonneg_left i0 (by linarith : 0 ≤ 1 - p),
        mul_le_mul_of_nonneg_left i1 hp.le]
  have h := hmain univ (· ∈ F) fun _ _ hS hST => hF hST hS
  have hM : M univ (· ∈ F) = μFamily p F := by
    simp [M, E, mul_ite, μFamily, powerset_univ, w, μ]
  have hI : I univ (· ∈ F) = edgeBoundary n p F := by
    simp only [I, E, edgeBoundary, boundaryCount, w, μ, powerset_univ, card_univ, Fintype.card_fin,
      Finset.natCast_card_filter]
    congr!
  rw [hM, hI] at h
  rw [ge_iff_le, div_le_iff₀ hp, logb, ← mul_div_assoc, div_le_iff_of_neg (log_neg hp h1)]
  linarith
