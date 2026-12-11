import OMAReductions.R_oeis_a351064_R1_H2_R1
import Mathlib

/-!
This proves the finite branch of @Alienchisel's reduction of Alberto Zanoni's
OEIS A351064. A bit at position n records n as a sum of powers, using each
exponent at most once. Three four-exponent families suffice throughout the
interval. Each shifted bit gives the positive base of the added power.
-/

namespace OMA.MixedPowerCover
open Finset OMA.S_oeis_a351064

/-- Add either no term or one power `a^e` with `1 ≤ a ≤ bound`. -/
private def extend (mask e : ℕ) : ℕ → ℕ
  | 0 => mask
  | b + 1 => extend mask e b ||| (mask <<< ((b+1)^e))

private theorem extend_cases (mask e b n : ℕ) (h : (extend mask e b).testBit n = true) :
    mask.testBit n = true ∨
    ∃ a : ℕ, 0 < a ∧ a ≤ b ∧ a^e ≤ n ∧ mask.testBit (n - a^e) = true := by
  induction b with
  | zero => exact Or.inl h
  | succ b ih =>
    simp only [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with prev | add
    · rcases ih prev with none | ⟨a, ha, hab, han, hit⟩
      · exact Or.inl none
      · exact Or.inr ⟨a, ha, by omega, han, hit⟩
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at add
      exact Or.inr ⟨b + 1, by omega, le_rfl, add.1, add.2⟩

/-- The mask certifies sums supported by subsets of `E`. -/
private def Sound (mask : ℕ) (E : Finset ℕ) : Prop :=
  ∀ n : ℕ, mask.testBit n = true → ∃ S : Finset ℕ, S ⊆ E ∧ ∃ f : ℕ → ℕ,
    (∀ i ∈ S, 2 ≤ i ∧ 0 < f i) ∧ (∑ i ∈ S, f i ^ i) = n

private theorem initially : Sound 1 ∅ := by
  intro n hn
  have h := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn
  subst n
  exact ⟨∅, by simp, fun _ => 1, by simp, by simp⟩

private theorem sound_extend {mask e : ℕ} {E : Finset ℕ} (sound : Sound mask E)
    (b : ℕ) (he : 2 ≤ e) (fresh : e ∉ E) : Sound (extend mask e b) (insert e E) := by
  intro n hn
  rcases extend_cases mask e b n hn with old | ⟨a, ha, _, hpow, hit⟩
  · obtain ⟨S, hS, f, hf, hs⟩ := sound n old
    exact ⟨S, hS.trans (Finset.subset_insert _ _), f, hf, hs⟩
  · obtain ⟨S, hS, f, hf, hs⟩ := sound _ hit
    have hnot : e ∉ S := fun hi => fresh (hS hi)
    let g : ℕ → ℕ := fun i => if i = e then a else f i
    have unchanged (i : ℕ) (hi : i ∈ S) : g i = f i := by
      have ne : i ≠ e := fun eq => hnot (eq ▸ hi)
      simp [g, ne]
    refine ⟨insert e S, Finset.insert_subset_insert e hS, g, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨he, by simpa [g] using ha⟩
      · rw [unchanged i hi]
        exact hf i hi
    · rw [Finset.sum_insert hnot]
      have same : (∑ i ∈ S, g i ^ i) = ∑ i ∈ S, f i ^ i :=
        Finset.sum_congr rfl fun i hi => by rw [unchanged i hi]
      rw [same, hs, show g e = a by simp [g]]
      omega

private def common : ℕ := extend (extend 1 2 200) 3 34
private def family (e b f c : ℕ) : ℕ := extend (extend common e b) f c

private theorem family_sound (e b f c : ℕ) (he : 3 < e) (hf : e < f) :
    Sound (family e b f c) {f,e,3,2} := by
  apply sound_extend (e := f)
  · apply sound_extend (e := e)
    · apply sound_extend (e := 3)
      · exact sound_extend initially 200 (by decide) (by decide)
      · decide
      · decide
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private theorem gives_representation {M : ℕ} {E : Finset ℕ} (h : Sound M E)
    (hcard : E.card < 5) {n : ℕ} (hit : M.testBit n = true) :
    ∃ m : ℕ, m < 5 ∧ HasRepresentation n m := by
  obtain ⟨S, hS, f, hf, hs⟩ := h n hit
  exact ⟨S.card, lt_of_le_of_lt (Finset.card_le_card hS) hcard, S, f, rfl, hf, hs⟩

private def covered : ℕ := family 4 14 5 8 ||| family 5 8 7 4 ||| family 4 14 7 4

/-- These 40,263 bits are precisely the indices from 72 through 40,334. -/
private theorem checked_interval :
    (covered >>> 72) &&& (2^40263 - 1) = 2^40263 - 1 := by
  decide +kernel

private theorem coverage (n : ℕ) (lo : 71 < n) (hi : n < 40335) :
    covered.testBit n = true := by
  have bit := congrArg (fun x : ℕ => x.testBit (n - 72)) checked_interval
  have hj : n - 72 < 40263 := by omega
  have eq : 72 + (n - 72) = n := by omega
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hj, decide_true, Bool.and_true, eq] using bit

end OMA.MixedPowerCover

open OMA.MixedPowerCover in
theorem OMA.solution : OMA.R_oeis_a351064_R1_H2_R1.H1 := by
  intro n lo hi
  have bit := coverage n lo hi
  simp only [covered, Nat.testBit_or, Bool.or_eq_true] at bit
  rcases bit with (hit | hit) | hit
  · exact gives_representation (family_sound 4 14 5 8 (by decide) (by decide)) (by decide) hit
  · exact gives_representation (family_sound 5 8 7 4 (by decide) (by decide)) (by decide) hit
  · exact gives_representation (family_sound 4 14 7 4 (by decide) (by decide)) (by decide) hit
