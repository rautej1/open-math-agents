import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1
import Mathlib

/-!
# Elimination of a single length for six or more bodies

A coordinate-free polynomial test on positive distances suffices. Normalize
the first two bodies at zero and one and choose any off-axis pivot z. The
first anchor column gives X after polarization with the second. Subtract
the horizontal Gram term from the z column to obtain Y. For a configuration
these are the real parts and the imaginary parts multiplied by the pivot
height. In particular Y z is strictly positive. Project the force equations
onto these two columns and eliminate the multiplier with the pinned edge.

A nonzero polynomial is required on d 2 0 alone, independently of the pivot.
Relabeling and a half-turn recover both anchor distances for every body
from the finitely many root sets for permutations of the masses.

The statement is by @pyaf and the parent step by @pRizz. Related work on
normalized distances is @perturbedmuffin's root R2. The present pivot
test encodes planar realizability without coordinates, retaining the two
force components separately. The compactness approach in #268935 is
independent. H1 has a checked companion at
https://lefttoask.com/contribute/8cbee88813ae2644e900 .
-/

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1_H2_R2

open Finset
open OMA.S_wpc_smale_6_central_configurations
open scoped Classical

/-- Two anchor distances per body suffice for finite reconstruction. -/
def H1 : Prop :=
  ∀ (k : ℕ) (A : Finset ℝ), ∃ T : Finset (Fin (k+3) → ℂ),
    ∀ p : Fin (k+3) → ℂ, p 0 = 0 → p 1 = 1 →
      (∀ i, ‖p i - p 0‖ ∈ A) → (∀ i, ‖p i - p 1‖ ∈ A) → p ∈ T

/-- Eliminate down to the length of one edge, from body zero to body two. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (m : Fin (k+3) → ℝ), (∀ i, 0 < m i) → (∑ i, m i) = 1 →
    ∃ P : Polynomial ℝ, P ≠ 0 ∧
      ∀ (d u : Fin (k+3) → Fin (k+3) → ℝ) (z : Fin (k+3)),
        let X := fun i => (d i 0 ^ 2 + 1 - d i 1 ^ 2) / 2
        let Y := fun i => (d i 0 ^ 2 + d z 0 ^ 2 - d i z ^ 2) / 2 - X i * X z
        let F := fun (w : Fin (k+3) → ℝ) i => ∑ j ∈ univ.erase i, m j * u j i * (w j - w i)
        let L := F X 1 - F X 0
        (∀ i, d i i = 0) → d 1 0 = 1 → d 0 1 = 1 →
        (∀ i j, i ≠ j → 0 < d i j ∧ u i j * d i j ^ 3 = 1) →
        0 < Y z → Y 0 = 0 → Y 1 = 0 →
        (∀ i j, Y z * d i j ^ 2 = Y z * (X i - X j) ^ 2 + (Y i - Y j) ^ 2) →
        (∀ i, F X i = L * (X i - ∑ j, m j * X j)) →
        (∀ i, F Y i = L * (Y i - ∑ j, m j * Y j)) →
        P.IsRoot (d 2 0)

lemma norm_decomp (p q : ℂ) :
    ‖p-q‖ ^ 2 = (p.re-q.re) ^ 2 + (p.im-q.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma root_of_config (h : H2) (k : ℕ) (hk : 3 ≤ k) (m : Fin (k+3) → ℝ)
    (hm : ∀ i, 0 < m i) (hs : ∑ i, m i = 1) :
    ∃ A : Finset ℝ, ∀ p, IsCentralConfiguration m p → p 0 = 0 → p 1 = 1 →
      (∃ i, (p i).im ≠ 0) → ‖p 2 - p 0‖ ∈ A := by
  obtain ⟨P,hn,hP⟩ := h k hk m hm hs
  refine ⟨P.roots.toFinset, ?_⟩
  rintro p ⟨hp,l,hl⟩ h0 h1 ⟨z,hz⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
  let d := fun i j => ‖p i - p j‖
  let u := fun i j => (d i j ^ 3)⁻¹
  let X := fun i => (d i 0 ^ 2 + 1 - d i 1 ^ 2) / 2
  let Y := fun i => (d i 0 ^ 2 + d z 0 ^ 2 - d i z ^ 2) / 2 - X i * X z
  let F := fun (w : Fin (k+3) → ℝ) i => ∑ j ∈ univ.erase i, m j * u j i * (w j - w i)
  have hx (i) : X i = (p i).re := by
    simp only [X,d,norm_decomp,h0,h1,Complex.zero_re,Complex.zero_im,
      Complex.one_re,Complex.one_im]
    ring
  have hy (i) : Y i = (p i).im * (p z).im := by
    simp only [Y,hx,d,norm_decomp,h0,Complex.zero_re,Complex.zero_im]
    ring
  have hproj (f : ℂ →ₗ[ℝ] ℝ) (w : Fin (k+3) → ℝ) (hw : ∀ i, w i = f (p i)) (i) :
      F w i = l * (w i - ∑ j, m j * w j) := by
    have H := congrArg f (hl i)
    simp only [map_sum, map_smul, map_sub, smul_eq_mul, centreOfMass, hs, inv_one, one_smul,
      div_eq_mul_inv] at H
    simp only [F,u,d,hw]
    exact H
  have hfx := hproj Complex.reLm X hx
  have hfy := hproj ((p z).im • Complex.imLm) Y (fun i => by
    rw [hy, LinearMap.smul_apply, smul_eq_mul, mul_comm]; rfl)
  have hL : F X 1 - F X 0 = l := by
    rw [hfx, hfx, hx 1, hx 0, h0, h1, Complex.one_re,Complex.zero_re]
    ring
  have he (i j) : i ≠ j → 0 < d i j ∧ u i j * d i j ^ 3 = 1 := by
    intro hij
    have hd : 0 < d i j := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne hij))
    exact ⟨hd,inv_mul_cancel₀ (pow_pos hd 3).ne'⟩
  refine hP d u z (by simp [d]) (by simp [d,h0,h1]) (by simp [d,h0,h1]) he ?_ ?_ ?_ ?_ ?_ ?_
  · change 0 < Y z
    rw [hy, ← sq]
    exact sq_pos_of_ne_zero hz
  · change Y 0 = 0
    rw [hy,h0,Complex.zero_im,zero_mul]
  · change Y 1 = 0
    rw [hy,h1,Complex.one_im,zero_mul]
  · intro i j
    change Y z * d i j ^ 2 = Y z * (X i-X j)^2 + (Y i-Y j)^2
    rw [hy,hx,hx,hy,hy,show d i j^2 = _ from norm_decomp (p i) (p j)]
    ring
  · change ∀ i, F X i = (F X 1 - F X 0) * (X i - ∑ j, m j * X j)
    rw [hL]
    exact hfx
  · change ∀ i, F Y i = (F X 1 - F X 0) * (Y i - ∑ j, m j * Y j)
    rw [hL]
    exact hfy

lemma relabel (k : ℕ) (m : Fin (k+3) → ℝ) (hs : ∑ i, m i = 1)
    (p : Fin (k+3) → ℂ) (hp : IsCentralConfiguration m p)
    (e : Equiv.Perm (Fin (k+3))) :
    IsCentralConfiguration (m ∘ e) (p ∘ e) ∧
    IsCentralConfiguration (m ∘ e) (fun i => 1 - p (e i)) := by
  obtain ⟨hinj,L,hforce⟩ := hp
  have he : ∑ i, m (e i) = 1 := (Equiv.sum_comp e m).trans hs
  have hmass : centreOfMass (m ∘ e) (p ∘ e) = centreOfMass m p := by
    simp only [centreOfMass, Function.comp_apply, he, hs, inv_one, one_smul]
    exact Equiv.sum_comp e (fun j => m j • p j)
  have hforce' (i : Fin (k+3)) :
      ∑ j ∈ univ.erase i, (m (e j) / ‖p (e j) - p (e i)‖ ^ 3) • (p (e j) - p (e i)) =
      L • (p (e i) - centreOfMass m p) := by
    rw [← hforce (e i), sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ (e i))]
    simp only [sub_self, smul_zero, sub_zero]
    exact Equiv.sum_comp e (fun j => (m j / ‖p j - p (e i)‖ ^ 3) • (p j - p (e i)))
  constructor
  · refine ⟨hinj.comp e.injective, L, fun i => ?_⟩
    rw [hmass]
    exact hforce' i
  have hreflect : centreOfMass (m ∘ e) (fun i => 1 - p (e i)) = 1 - centreOfMass m p := by
    rw [← hmass]
    simp only [centreOfMass, Function.comp_apply, smul_sub, sum_sub_distrib,
      ← sum_smul, he, inv_one, one_smul]
  refine ⟨fun i j h => e.injective (hinj (sub_right_inj.mp h)), L, fun i => ?_⟩
  rw [hreflect]
  have rev (a b : ℂ) : 1 - a - (1 - b) = -(a-b) := by ring
  simp only [Function.comp_apply,rev,norm_neg,smul_neg,sum_neg_distrib,hforce']

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1.H2 := by
  intro hA h k hk m hm hs
  have hroot (e : Equiv.Perm (Fin (k+3))) :=
    root_of_config h k hk (m ∘ e) (fun i => hm (e i)) ((Equiv.sum_comp e m).trans hs)
  choose A hroots using hroot
  let B := insert (0 : ℝ) (insert 1 (univ.biUnion A))
  obtain ⟨T,hT⟩ := hA k B
  refine ⟨T, ?_⟩
  rintro p hp h0 h1 ⟨z,hz⟩
  have h02 : (0 : Fin (k+3)) ≠ 2 := by
    intro he
    have := congrArg Fin.val he
    simp [Nat.mod_eq_of_lt (by omega : 2 < k + 3)] at this
  have h12 : (1 : Fin (k+3)) ≠ 2 := by
    intro he
    have := congrArg Fin.val he
    simp [Nat.mod_eq_of_lt (by omega : 2 < k + 3),
      Nat.mod_eq_of_lt (by omega : 1 < k + 3)] at this
  have hmem {e : Equiv.Perm (Fin (k+3))} {a : ℝ} (ha : a ∈ A e) : a ∈ B := by
    exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨e,mem_univ _,ha⟩))
  have hedges (i : Fin (k+3)) : ‖p i - p 0‖ ∈ B ∧ ‖p i - p 1‖ ∈ B := by
    by_cases hi0 : i = 0
    · simp [hi0,h0,h1,B]
    by_cases hi1 : i = 1
    · simp [hi1,h0,h1,B]
    let e := Equiv.swap (2 : Fin (k+3)) i
    have he0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne h02 (Ne.symm hi0)
    have he1 : e 1 = 1 := Equiv.swap_apply_of_ne_of_ne h12 (Ne.symm hi1)
    have he2 : e 2 = i := Equiv.swap_apply_left _ _
    constructor
    · have hq := (relabel k m hs p hp e).1
      have ha := hroots e _ hq (by simp [he0,h0]) (by simp [he1,h1])
        ⟨e.symm z, by simp [hz]⟩
      apply hmem (e := e)
      simpa only [Function.comp_apply, he0, he2] using ha
    · let f := (Equiv.swap (0 : Fin (k+3)) 1).trans e
      have hf0 : f 0 = 1 := by simp [f,he1]
      have hf1 : f 1 = 0 := by simp [f,he0]
      have hf2 : f 2 = i := by
        exact (congrArg e (Equiv.swap_apply_of_ne_of_ne (Ne.symm h02) (Ne.symm h12))).trans he2
      have hq := (relabel k m hs p hp f).2
      have ha := hroots f _ hq (by simp [hf0,h1]) (by simp [hf1,h0])
        ⟨f.symm z, by simp [hz]⟩
      apply hmem (e := f)
      rw [hf2,hf0, show 1 - p i - (1 - p 1) = -(p i - p 1) by ring, norm_neg] at ha
      exact ha
  exact hT p h0 h1 (fun i => (hedges i).1) (fun i => (hedges i).2)

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1_H2_R2
