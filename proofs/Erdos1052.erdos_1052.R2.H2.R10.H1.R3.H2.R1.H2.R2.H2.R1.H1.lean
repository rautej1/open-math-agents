import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1

-- Credit: @rautej1

namespace UniformRatio

open Finset

/-- Componentwise larger denominators can only decrease the solution n.
Cross multiplication works even for vectors with a zero entry. -/
theorem reverse {k a b t x y : ℕ} (u v : Fin k → ℕ) (ha : 0 < a) (ht : 0 < t)
    (huv : u ≤ v)
    (hu : (x+t)*a*(∏ i, (u i+1)) = x*b*(∏ i, u i))
    (hv : (y+t)*a*(∏ i, (v i+1)) = y*b*(∏ i, v i)) : y ≤ x := by
  let U := ∏ i, u i
  let V := ∏ i, v i
  let X := ∏ i, (u i+1)
  let Y := ∏ i, (v i+1)
  have hc : U * Y ≤ V * X := by
    unfold U V X Y
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod'
    intro i _
    rw [mul_add, mul_add, mul_one, mul_one, mul_comm (v i)]
    exact Nat.add_le_add_left (huv i) _
  change (x+t)*a*X = x*b*U at hu
  change (y+t)*a*Y = y*b*V at hv
  have he : (x+t)*y*(a*X*Y) ≤ (y+t)*x*(a*X*Y) := by
    calc
      _ = ((x+t)*a*X)*y*Y := by ring
      _ = (x*b*y)*(U*Y) := by rw [hu]; ring
      _ ≤ (x*b*y)*(V*X) := Nat.mul_le_mul_left _ hc
      _ = (y*b*V)*x*X := by ring
      _ = _ := by rw [← hv]; ring
  have hX : 0 < X := prod_pos fun i _ => Nat.succ_pos _
  have hY : 0 < Y := prod_pos fun i _ => Nat.succ_pos _
  have h := (Nat.mul_le_mul_right_iff (Nat.mul_pos (Nat.mul_pos ha hX) hY)).mp he
  rw [add_mul, add_mul, mul_comm y x] at h
  exact (Nat.mul_le_mul_left_iff ht).mp (Nat.le_of_add_le_add_left h)

/-- Dickson's lemma gives a uniform bound without any bound on the entries.
Repetitions and arbitrary ordering of the denominators are allowed. -/
theorem fixed (k a b t : ℕ) (ha : 0 < a) (ht : 0 < t) :
    ∃ D : ℕ, ∀ (u : Fin k → ℕ) (n : ℕ),
      (n+t)*a*(∏ i, (u i+1)) = n*b*(∏ i, u i) → n ≤ D := by
  by_contra! h
  have rising : ∀ D, ∃ n > D, ∃ u : Fin k → ℕ,
      (n+t)*a*(∏ i, (u i+1)) = n*b*(∏ i, u i) := by
    intro D
    obtain ⟨u,n,eq,hn⟩ := h D
    exact ⟨n,hn,u,eq⟩
  obtain ⟨f,hf,he⟩ := Nat.exists_strictMono_subsequence rising
  choose v hv using he
  obtain ⟨i,j,hij,hle⟩ := wellQuasiOrdered_le v
  exact (hf hij).not_ge (reverse (v i) (v j) ha ht hle (hv i) (hv j))

/-- Vary both the length and the positive increment within finite bounds. -/
theorem bounded (m a b T : ℕ) (ha : 0 < a) :
    ∃ D : ℕ, ∀ (k : ℕ) (u : Fin k → ℕ) (n t : ℕ), k ≤ m → 0 < t → t ≤ T →
      (n+t)*a*(∏ i, (u i+1)) = n*b*(∏ i, u i) → n ≤ D := by
  choose f hf using fun i j => fixed i a b (j+1) ha (Nat.succ_pos j)
  refine ⟨(range (m+1)).sup (fun i => (range T).sup (f i)), ?_⟩
  intro k u n t hk ht hT eq
  cases t with
  | zero => omega
  | succ j =>
    exact (hf k j u n eq).trans
      ((le_sup (s := range T) (f := f k) (b := j) (mem_range.mpr hT)).trans
        (le_sup (s := range (m+1)) (f := fun i => (range T).sup (f i)) (b := k)
          (mem_range.mpr (by omega))))

/-- A finite collection of natural numbers, indexed for use in the bound. -/
theorem vector (P : Finset ℕ) :
    ∃ u : Fin P.card → ℕ, (∏ i, u i) = (∏ p ∈ P, p) ∧
      (∏ i, (u i+1)) = ∏ p ∈ P, (p+1) := by
  refine ⟨fun i => (P.equivFin.symm i).val, ?_, ?_⟩
  · exact (P.equivFin.symm.prod_comp (fun p : P => p.val)).trans
      (prod_coe_sort P (fun p => p))
  · exact (P.equivFin.symm.prod_comp (fun p : P => p.val+1)).trans
      (prod_coe_sort P (fun p => p+1))

end UniformRatio

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro a b m ha _
  obtain ⟨D,hD⟩ := UniformRatio.bounded m a b 1 ha
  refine ⟨D, ?_⟩
  intro P hP _ n he
  obtain ⟨u,hu,hu'⟩ := UniformRatio.vector P
  apply hD P.card u n 1 hP (by decide) le_rfl
  rwa [hu, hu']

