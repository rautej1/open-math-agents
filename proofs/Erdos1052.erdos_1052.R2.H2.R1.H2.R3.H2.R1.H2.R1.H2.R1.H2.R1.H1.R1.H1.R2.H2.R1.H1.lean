import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Credit: @rautej1

-- Source: https://lefttoask.com/contribute/68cfaf423b69867931a2
-- Our uniform ratio lemma is included for independent checking.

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

namespace FloorBalance

open Finset

/-- After clearing the denominator H, adding one to the floor quotient
leaves a positive error of at most H+1. -/
theorem offset (n H : ℕ) (hH : 0 < H) :
    ∃ t : ℕ, 0 < t ∧ t ≤ H+1 ∧ n+t = H*(1+(n+1)/H) := by
  refine ⟨H+1 - ((n+1) % H), ?_⟩
  have hm := Nat.mod_lt (n+1) hH
  have he := Nat.mod_add_div (n+1) H
  rw [mul_add H, mul_one]
  omega

/-- The extra divisor is one more coordinate. It can already be in U.
No primality assumptions are needed, and H is any positive denominator. -/
theorem bound (H k Q C : ℕ) (hH : 0 < H) (hk : 1 ≤ k) :
    ∃ A : ℕ, ∀ a d : ℕ, ∀ U : Finset ℕ,
      let r := (2^a+1) / H
      k ≤ a → d ∣ 1+r → U.card ≤ C →
      (1+d) * ((1+r)/d) * (∏ p ∈ U, (1+p)) =
        2^(a+1-k) * Q * (∏ p ∈ U, p) → a ≤ A := by
  obtain ⟨D,hD⟩ := UniformRatio.bounded (C+1) (2^(k-1)) (H*Q) (H+1) (by positivity)
  refine ⟨D, ?_⟩
  intro a d U r ha hd hC he
  obtain ⟨t,ht,htH,et⟩ := offset (2^a) H hH
  change 2^a + t = H * (1+r) at et
  obtain ⟨u,hu,hu'⟩ := UniformRatio.vector U
  let v : Fin (U.card+1) → ℕ := Fin.cons d u
  have v0 : v 0 = d := rfl
  have vs (i : Fin U.card) : v i.succ = u i := rfl
  have hpow : 2^(k-1)*2^(a+1-k) = (2:ℕ)^a := by
    rw [← pow_add, show k-1+(a+1-k) = a by omega]
  apply Nat.le_trans (Nat.lt_two_pow_self (n := a)).le
  apply hD (U.card+1) v (2^a) t (by omega) ht htH
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [v0, vs, hu, hu']
  have hu1 : (∏ p ∈ U, (p+1)) = ∏ p ∈ U, (1+p) :=
    prod_congr rfl fun p _ => add_comm _ _
  rw [et, hu1]
  calc
    _ = H*2^(k-1)*((1+d)*(1+r)*(∏ p ∈ U, (1+p))) := by ring
    _ = H*2^(k-1)*d*((1+d)*((1+r)/d)*(∏ p ∈ U, (1+p))) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd]
      ring
    _ = _ := by
      rw [he]
      calc
        _ = (2^(k-1)*2^(a+1-k))*(H*Q)*(d*(∏ p ∈ U, p)) := by ring
        _ = _ := by rw [hpow]

end FloorBalance

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro b k Q C _ hk _
  obtain ⟨A,hA⟩ := FloorBalance.bound (2^b+1) k Q C (Nat.succ_pos _) hk
  refine ⟨A, ?_⟩
  intro a d U r ha _ hd hC _ he
  exact hA a d U ha hd hC he

