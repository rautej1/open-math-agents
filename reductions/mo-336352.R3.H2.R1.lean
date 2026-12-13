import OMAReductions.R_mo_336352_R3

-- Credit: @rautej1

/-
The next three faces and a bounded factor search for the interior.

H1 classifies solutions with at least one coordinate equal to two, using
the three factorizations (7b-2)(7c-1), (7a-2)c and (8a-3)(4b-1).
I also checked H1 in a standalone proof in the LTS wiki.

H2 concerns the remaining n. It asks for a small parameter m and a divisor
pair in one of three progressions. A solution with all coordinates at
least three has n² ≥ 3abc, so m may be the smallest coordinate. The
identities come from taking a, b or c equal to m in that order. This
converts the interior question to a finite test for each individual n.
-/

namespace OMA.R_mo_336352_R3_H2_R1
def H1 : Prop := ∀ n : ℕ, 6 ∣ n → (∀ q : ℕ, q ∣ n^2+1 → q % 3 ≠ 2) →
    ((∃ a b c : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧
      (a = 2 ∨ b = 2 ∨ c = 2) ∧ n^2 + c*(a+b) + b = 4*a*b*c) ↔
    (∃ d : ℕ, d ∣ 7*n^2+2 ∧ d % 7 = 5) ∨
    (∃ d : ℕ, d ∣ n^2+2 ∧ d % 7 = 5) ∨
    (∃ d : ℕ, d ∣ 4*n^2+3 ∧ d % 8 = 5))

def H2 : Prop := ∀ n : ℕ, 0 < n → 6 ∣ n →
    (∀ q : ℕ, q ∣ n^2+1 → q % 3 ≠ 2) → (∀ q : ℕ, q ∣ 2*n^2+1 → q % 4 ≠ 3) →
    (∀ d : ℕ, d ∣ 7*n^2+2 → d % 7 ≠ 5) →
    (∀ d : ℕ, d ∣ n^2+2 → d % 7 ≠ 5) →
    (∀ d : ℕ, d ∣ 4*n^2+3 → d % 8 ≠ 5) →
    ∃ m : ℕ, 3 ≤ m ∧ 3*m^3 ≤ n^2 ∧
      ((∃ d e : ℕ, d*e = (4*m-1)*n^2 + m ∧
          3*(4*m-1) ≤ d+m ∧ 4*m-1 ∣ d+m ∧ 3*(4*m-1) ≤ e+1 ∧ 4*m-1 ∣ e+1) ∨
       (∃ d e : ℕ, d*e = n^2 + m ∧
          3*(4*m-1) ≤ d+m ∧ 4*m-1 ∣ d+m ∧ 3 ≤ e) ∨
       (∃ d e : ℕ, d*e = 4*n^2 + m+1 ∧
          12 ≤ d+1 ∧ 4 ∣ d+1 ∧ 12*m ≤ e+m+1 ∧ 4*m ∣ e+m+1))

lemma lift_three {w t : ℕ} (hw : 0 < w) (h : 3*w ≤ t) (hd : w ∣ t) :
    ∃ a : ℕ, 3 ≤ a ∧ t = w*a := by
  obtain ⟨a,rfl⟩ := hd
  rw [Nat.mul_comm 3] at h
  exact ⟨a,(Nat.le_of_mul_le_mul_left h hw),rfl⟩

/-- Each of the three product tests recovers a solution. The distinguished
small coordinate is a, b and c, respectively. -/
lemma from_test {n : ℕ}
    (h : ∃ m : ℕ, 3 ≤ m ∧ 3*m^3 ≤ n^2 ∧
      ((∃ d e : ℕ, d*e = (4*m-1)*n^2 + m ∧
          3*(4*m-1) ≤ d+m ∧ 4*m-1 ∣ d+m ∧ 3*(4*m-1) ≤ e+1 ∧ 4*m-1 ∣ e+1) ∨
       (∃ d e : ℕ, d*e = n^2 + m ∧
          3*(4*m-1) ≤ d+m ∧ 4*m-1 ∣ d+m ∧ 3 ≤ e) ∨
       (∃ d e : ℕ, d*e = 4*n^2 + m+1 ∧
          12 ≤ d+1 ∧ 4 ∣ d+1 ∧ 12*m ≤ e+m+1 ∧ 4*m ∣ e+m+1))) :
    ∃ a b c : ℤ, 1 < a ∧ 1 < b ∧ 1 < c ∧ (n : ℤ)^2 = c*(4*a*b-a-b)-b := by
  obtain ⟨m,hm,_,h⟩ := h
  have hm' : 1 ≤ 4*m := by omega
  rcases h with ⟨d,e,he,hd,hd',hf,hf'⟩ | ⟨d,e,he,hd,hd',hf⟩ | ⟨d,e,he,hd,hd',hf,hf'⟩
  · obtain ⟨b,hb,hb'⟩ := lift_three (by omega) hd hd'
    obtain ⟨c,hc,hc'⟩ := lift_three (by omega) hf hf'
    refine ⟨m,b,c,by omega,by omega,by omega,?_⟩
    zify [hm'] at he hb' hc'
    rw [show (d:ℤ) = (4*(m:ℤ)-1)*b-m by linarith,
      show (e:ℤ) = (4*(m:ℤ)-1)*c-1 by linarith] at he
    apply mul_left_cancel₀ (show (4*(m:ℤ)-1) ≠ 0 by omega)
    linear_combination -he
  · obtain ⟨a,ha,ha'⟩ := lift_three (by omega) hd hd'
    refine ⟨a,m,e,by omega,by omega,by omega,?_⟩
    zify [hm'] at he ha'
    rw [show (d:ℤ) = (4*(m:ℤ)-1)*a-m by linarith] at he
    linarith
  · obtain ⟨b,hb,hb'⟩ := lift_three (by decide : 0 < 4) hd hd'
    obtain ⟨a,ha,ha'⟩ := lift_three (by omega : 0 < 4*m) (by omega) hf'
    refine ⟨a,b,m,by omega,by omega,by omega,?_⟩
    zify at he ha' hb'
    rw [show (d:ℤ) = 4*(b:ℤ)-1 by linarith,
      show (e:ℤ) = 4*(m:ℤ)*a-m-1 by linarith] at he
    linarith

theorem main : H1 → H2 → OMA.R_mo_336352_R3.H2 := by
  intro h₁ h₂ n hn h6 h3 h4
  by_cases h : (∃ d : ℕ, d ∣ 7*n^2+2 ∧ d % 7 = 5) ∨
    (∃ d : ℕ, d ∣ n^2+2 ∧ d % 7 = 5) ∨
    (∃ d : ℕ, d ∣ 4*n^2+3 ∧ d % 8 = 5)
  · obtain ⟨a,b,c,ha,hb,hc,_,he⟩ := (h₁ n h6 h3).mpr h
    refine ⟨a,b,c,by omega,by omega,by omega,?_⟩
    zify at he
    linarith
  · apply from_test
    exact h₂ n hn h6 h3 h4 (fun d hd he => h (.inl ⟨d,hd,he⟩))
      (fun d hd he => h (.inr (.inl ⟨d,hd,he⟩))) (fun d hd he => h (.inr (.inr ⟨d,hd,he⟩)))

end OMA.R_mo_336352_R3_H2_R1

