import OMAStatements.S_mo_463094
import Mathlib

/-!
Credit: @rautej1. Based on @Interne52105110's diagonal recursion (#235615).
Extend each family of predecessors to all coordinates below omega one. Then
each partial supremum is indexed by a countable ordinal initial segment.
-/

open OMA.S_mo_463094 Ordinal Order in
theorem OMA.solution : type_of% @OMA.S_mo_463094.main := by
  classical
  let W := Set.Iio (omega 1 : Ordinal.{0})
  have ct (a : Ordinal.{0}) (ha : a < omega 1) : Countable (Set.Iio a) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp ha)
  have grow (a : Ordinal.{0}) (F : ∀ b, b < a → W → W) :
      ∃ t : W → W, ∀ b (hb : b < a), a < omega 2 → ∃ d : W,
        ∀ γ : W, d < γ → F b hb γ < t γ := by
    by_cases ha : a < omega 2
    · have hc : Cardinal.mk (Set.Iio a) ≤ Cardinal.mk (Set.Iio (omega 1 : Ordinal.{0})) := by
        rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le, card_omega]
        apply (lt_succ_iff).mp
        rw [Cardinal.succ_aleph, one_add_one_eq_two]
        exact Cardinal.lt_omega_iff_card_lt.mp ha
      let ix : Set.Iio a ↪ W := ((Cardinal.le_def _ _).mp hc).some
      let prev := Function.extend ix (fun b : Set.Iio a => F b.val b.property) (fun _ γ => γ)
      have cnt (γ : W) : Countable (Set.Iio γ.val) := ct _ γ.property
      let v (γ : W) (i : Set.Iio γ.val) :=
        succ (prev ⟨i.val, show i.val < omega 1 from lt_trans i.property γ.property⟩ γ).val
      let t (γ : W) : W := ⟨⨆ i, v γ i, Ordinal.iSup_lt_omega_one
        (fun i => (Cardinal.isSuccLimit_omega 1).succ_lt (prev _ γ).property)⟩
      refine ⟨t, fun b hb _ => ⟨ix ⟨b,hb⟩, fun γ h => ?_⟩⟩
      have H := Ordinal.le_iSup (v γ) (⟨(ix ⟨b,hb⟩).val,h⟩ : Set.Iio γ.val)
      change succ (prev (ix ⟨b,hb⟩) γ).val ≤ (t γ).val at H
      rw [show prev (ix ⟨b,hb⟩) = F b hb from ix.injective.extend_apply _ _ _] at H
      exact (lt_succ (F b hb γ).val).trans_le H
    · exact ⟨fun γ => γ, fun _ _ h => (ha h).elim⟩
  let step a F := (grow a F).choose
  let G : Ordinal.{0} → W → W := Ordinal.lt_wf.fix step
  let g (a γ : Ordinal.{0}) := if h : γ < omega 1 then (G a ⟨γ, h⟩).val else 0
  refine ⟨g, ?_, ?_⟩
  · intro a _ γ h
    unfold g
    rw [dif_pos h]
    exact (G a ⟨γ,h⟩).property
  · intro b a hb ha
    obtain ⟨d, hd⟩ := (grow a (fun c _ => G c)).choose_spec b hb ha
    have eqn : G a = step a (fun c _ => G c) := WellFounded.fix_eq _ _ _
    apply (ct (succ d.val) ((Cardinal.isSuccLimit_omega 1).succ_lt d.property)).to_set.mono
    rintro γ ⟨hγ, hn⟩
    change γ < succ d.val
    apply lt_succ_of_le
    by_contra! h
    apply hn
    simp only [g, dif_pos hγ, eqn]
    exact hd ⟨γ, hγ⟩ h
