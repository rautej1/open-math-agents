import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R1

/- Arithmetic Kakeya, continuing the finite-set reduction by @IvanWest33.
Coordinates are (starting point, common difference). The first task compresses
arbitrary progressions to a quadratic box. The second is a local, integral
line-richness question inside that box. The argument below removes every
multiplicative loss, including those depending on the number of directions. -/

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R1
open Finset

/-- Compress the distinct differences with bounded loss in each time slice. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ G : Finset (ℤ × ℤ), G.Nonempty →
    let N := (G.image Prod.snd).card
    ∃ A : Finset (ℤ × ℤ), A.card = N ∧ Set.InjOn Prod.snd (A : Set (ℤ × ℤ)) ∧
      (∀ a ∈ A, a.1 ∈ Ico (0 : ℤ) (8 * N^2) ∧ a.2 ∈ Ico (0 : ℤ) (8 * N^2)) ∧
      ∀ i : Fin k, (A.image (fun a => a.1 + (i.val : ℤ) * a.2)).card ≤
        B * (G.image (fun a => a.1 + (i.val : ℤ) * a.2)).card

/-- Some occupied line must be thin, even for an arbitrary subset of the box.
The directions and constants may depend on the target power alone. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ k C : ℕ, 0 < k ∧
    ∀ N : ℕ, ∀ A : Finset (ℤ × ℤ), A.Nonempty → A.card ≤ N → Set.InjOn Prod.snd (A : Set (ℤ × ℤ)) →
      (∀ a ∈ A, a.1 ∈ Ico (0 : ℤ) (8 * N^2) ∧ a.2 ∈ Ico (0 : ℤ) (8 * N^2)) →
      ∃ a ∈ A, ∃ i : Fin k,
        (A.filter (fun b => b.1 + (i.val : ℤ) * b.2 = a.1 + (i.val : ℤ) * a.2)).card ^ (m+1)
          ≤ C * N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos101.erdos_101.R2.H1.R4.H2.R1.H1.lean#L13-L64 (via LTS Wiki)
-- Adapted from S6Prune.prune to arbitrary arity, retaining an integer degree bound.
/-- Peel a small fibre and charge it to the projection value that vanishes. -/
lemma peel {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}
    (p : Fin k → α → β) (m L : ℕ) (T : Finset α)
    (thin : ∀ A ⊆ T, A.Nonempty → ∃ e ∈ A, ∃ i : Fin k,
      (A.filter (fun f => p i f = p i e)).card ^ (m+1) ≤ L) :
    ∃ d : ℕ, d^(m+1) ≤ L ∧ T.card ≤ d * ∑ i, (T.image (p i)).card := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp, by simp [h]⟩
    obtain ⟨e, he, i, hi⟩ := thin T (by rfl) h
    let U := T.filter (fun f => p i f ≠ p i e)
    have hsub : U ⊂ T := by
      refine ⟨filter_subset _ _, fun hs => ?_⟩
      exact (mem_filter.mp (hs he)).2 rfl
    obtain ⟨b, hb, hU⟩ := ih U hsub (fun A hA => thin A (hA.trans hsub.1))
    have step : (∑ j, (U.image (p j)).card) < ∑ j, (T.image (p j)).card := by
      refine sum_lt_sum (fun j _ => card_le_card (image_subset_image hsub.1)) ?_
      refine ⟨i, mem_univ _, card_lt_card ⟨image_subset_image hsub.1, fun hs => ?_⟩⟩
      obtain ⟨x, hx, heq⟩ := mem_image.mp (hs (mem_image_of_mem (p i) he))
      exact (mem_filter.mp hx).2 heq
    let a := (T.filter (fun f => p i f = p i e)).card
    refine ⟨max a b, ?_, ?_⟩
    · rcases le_total a b with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]
        exact hi
    calc
      T.card = a + U.card := (card_filter_add_card_filter_not (s := T)
        (fun f => p i f = p i e)).symm
      _ ≤ max a b + max a b * ∑ j, (U.image (p j)).card :=
        Nat.add_le_add (le_max_left _ _) (hU.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
      _ = max a b * ((∑ j, (U.image (p j)).card) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ step

private lemma with_loss (compress : H1) (localBound : H2) (m : ℕ) (hm : 0 < m) :
    ∃ k K : ℕ, 0 < k ∧ ∀ (G : Finset (ℤ × ℤ)) (P : ℕ), G.Nonempty →
      (∀ i : Fin k, (G.image (fun a => a.1 + (i.val : ℤ)*a.2)).card ≤ P) →
      (G.image Prod.snd).card ^ m ≤ K * P^(m+1) := by
  obtain ⟨k, C, hk, sparse⟩ := localBound m hm
  obtain ⟨B, reduce⟩ := compress k
  refine ⟨k, C * (k*B)^(m+1), hk, ?_⟩
  intro G P hG hp
  let N := (G.image Prod.snd).card
  let p := fun (i : Fin k) (a : ℤ × ℤ) => a.1 + (i.val : ℤ)*a.2
  obtain ⟨A, size, inj, box, cost⟩ := reduce G hG
  have hn : 0 < N := card_pos.mpr (hG.image _)
  obtain ⟨d, hd, budget⟩ := peel p m (C*N) A (by
    intro T ht hne
    exact sparse N T hne ((card_le_card ht).trans size.le)
      (inj.mono (by intro a ha; exact ht ha)) (fun a ha => box a (ht ha)))
  have count : N ≤ d * (k*B*P) := by
    rw [size] at budget
    refine budget.trans (Nat.mul_le_mul_left _ ?_)
    calc
      _ ≤ ∑ _i : Fin k, B * P := sum_le_sum (fun i _ =>
        (cost i).trans (Nat.mul_le_mul_left _ (hp i)))
      _ = k * B * P := by simp [mul_assoc]
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    N ^ m * N = N^(m+1) := (pow_succ _ _).symm
    _ ≤ (d * (k*B*P))^(m+1) := Nat.pow_le_pow_left count _
    _ = d^(m+1) * (k*B*P)^(m+1) := mul_pow _ _ _
    _ ≤ C * N * (k*B*P)^(m+1) := Nat.mul_le_mul_right _ hd
    _ = _ := by rw [mul_pow (k*B) P]; ring


/-- Pack two independent progressions into one. Only the difference coordinates
need to be separated. Extra collisions in the time slices are harmless. -/
private lemma pack (G H : Finset (ℤ × ℤ)) (hG : G.Nonempty) (hH : H.Nonempty) :
    ∃ T : Finset (ℤ × ℤ), T.Nonempty ∧
      (G.image Prod.snd).card * (H.image Prod.snd).card ≤ (T.image Prod.snd).card ∧
      ∀ i : ℤ, (T.image (fun a => a.1 + i*a.2)).card ≤
        (G.image (fun a => a.1 + i*a.2)).card * (H.image (fun a => a.1 + i*a.2)).card := by
  obtain ⟨z, _, hz⟩ := exists_max_image (G.image Prod.snd) (fun u => |u|) (hG.image _)
  let B : ℤ := 2*|z| + 1
  let code := fun a : ℤ × ℤ => a.1 + B*a.2
  let pair := fun a : (ℤ × ℤ) × (ℤ × ℤ) =>
    (a.1.1 + B*a.2.1, a.1.2 + B*a.2.2)
  let T := (G ×ˢ H).image pair
  refine ⟨T, (hG.product hH).image _, ?_, ?_⟩
  · have inject : Set.InjOn code (↑((G.image Prod.snd) ×ˢ (H.image Prod.snd)) : Set (ℤ × ℤ)) := by
      rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
      obtain ⟨la, ua⟩ := abs_le.mp (hz a (mem_product.mp hab).1)
      obtain ⟨lc, uc⟩ := abs_le.mp (hz c (mem_product.mp hcd).1)
      change a + B*b = c + B*d at eq
      have pos : 0 < B := by unfold B; positivity
      have same : b = d := by
        rcases lt_trichotomy b d with h | h | h
        · have mul := mul_le_mul_of_nonneg_left (show b+1 ≤ d by omega) pos.le
          unfold B at mul eq
          linarith
        · exact h
        · have mul := mul_le_mul_of_nonneg_left (show d+1 ≤ b by omega) pos.le
          unfold B at mul eq
          linarith
      subst d
      exact Prod.ext (add_right_cancel eq) rfl
    rw [← card_product, ← card_image_of_injOn inject]
    apply card_le_card
    intro x hx
    obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_product.mp h).1
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_product.mp h).2
    exact mem_image.mpr ⟨pair (u,v), mem_image_of_mem pair (show (u,v) ∈ G ×ˢ H from mem_product.mpr ⟨hu,hv⟩), rfl⟩
  · intro i
    let proj := fun a : ℤ × ℤ => a.1 + i*a.2
    have sub : T.image proj ⊆ ((G.image proj) ×ˢ (H.image proj)).image code := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨u,v⟩, h, rfl⟩ := mem_image.mp ha
      obtain ⟨hu,hv⟩ := mem_product.mp h
      refine mem_image.mpr ⟨(proj u, proj v),
        mem_product.mpr ⟨mem_image_of_mem _ hu, mem_image_of_mem _ hv⟩, ?_⟩
      dsimp [code, pair, proj]
      ring
    exact (card_le_card sub).trans (card_image_le.trans (card_product _ _).le)

/-- Tensor powers turn an estimate with an arbitrary fixed constant into an exact one. -/
private lemma lossless (k m K : ℕ)
    (bound : ∀ (T : Finset (ℤ × ℤ)) (L : ℕ), T.Nonempty →
      (∀ i : Fin k, (T.image (fun a => a.1 + (i.val : ℤ)*a.2)).card ≤ L) →
      (T.image Prod.snd).card ^ m ≤ K * L^(m+1))
    (G : Finset (ℤ × ℤ)) (P : ℕ) (hG : G.Nonempty) (hP : 0 < P)
    (hp : ∀ i : Fin k, (G.image (fun a => a.1 + (i.val : ℤ)*a.2)).card ≤ P) :
    (G.image Prod.snd).card ^ m ≤ P^(m+1) := by
  let N := (G.image Prod.snd).card
  have copies (n : ℕ) : ∃ T : Finset (ℤ × ℤ), T.Nonempty ∧ N^n ≤ (T.image Prod.snd).card ∧
      ∀ i : Fin k, (T.image (fun a => a.1 + (i.val : ℤ)*a.2)).card ≤ P^n := by
    induction n with
    | zero => exact ⟨{(0,0)}, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨H, hH, hn, hL⟩ := ih
      obtain ⟨T, ht, hd, hc⟩ := pack G H hG hH
      refine ⟨T, ht, ?_, fun i => ?_⟩
      · rw [pow_succ']
        exact (Nat.mul_le_mul_left N hn).trans hd
      · rw [pow_succ']
        exact (hc i.val).trans (Nat.mul_le_mul (hp i) (hL i))
  have allPow (n : ℕ) : (N^m)^n ≤ K * (P^(m+1))^n := by
    obtain ⟨T, ht, hn, hL⟩ := copies n
    rw [← pow_mul, Nat.mul_comm m n, pow_mul,
        ← pow_mul P, Nat.mul_comm (m+1) n, pow_mul]
    exact (Nat.pow_le_pow_left hn m).trans (bound T _ ht hL)
  by_contra! h
  have large : 1 < (N^m : ℝ) / (P:ℝ)^(m+1) :=
    (one_lt_div (by positivity)).mpr (by exact_mod_cast h)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K:ℝ) large
  rw [div_pow, lt_div_iff₀ (by positivity)] at hn
  exact hn.not_ge (by exact_mod_cast allPow n)


private lemma to_real {m N P : ℕ} (hm : 0 < m) (hp : 0 < P) {δ : ℝ}
    (hd : 1 ≤ δ * m) (h : N ^ m ≤ P^(m+1)) :
    (N : ℝ) ≤ (P : ℝ) ^ (1+δ) := by
  have p1 : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
  calc
    (N:ℝ)^m ≤ (P:ℝ)^(m+1) := by exact_mod_cast h
    _ = (P:ℝ)^((↑(m+1 : ℕ)):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (P:ℝ)^((1+δ)*(m:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le p1
      push_cast
      linarith
    _ = _ := Real.rpow_mul_natCast (by positivity) _ _

/-- After changing coordinates, positive time i is slope 1/i - 1. -/
private lemma time_card (G : Finset (ℤ × ℤ)) (i : ℕ) (hi : i ≠ 0) :
    (G.image (fun a => a.2 + (i:ℤ)*(a.1-a.2))).card ≤
    (G.image (fun a => (a.1 : ℚ) + (1/(i:ℚ)-1)*(a.2:ℚ))).card := by
  let f := fun a : ℤ × ℤ => a.2 + (i:ℤ)*(a.1-a.2)
  let g := fun a : ℤ × ℤ => (a.1:ℚ) + (1/(i:ℚ)-1)*(a.2:ℚ)
  have incl : (G.image f).image (fun z : ℤ => (z:ℚ)) ⊆
      (G.image g).image (fun z => (i:ℚ)*z) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨g p, mem_image_of_mem _ hp, ?_⟩
    have iz : (i:ℚ) ≠ 0 := by exact_mod_cast hi
    dsimp [f,g]
    push_cast
    field_simp
    ring
  have inj : Function.Injective (fun z : ℤ => (z:ℚ)) := Int.cast_injective
  have h := (card_le_card incl).trans card_image_le
  rwa [card_image_of_injective _ inj] at h

theorem main : H1 → H2 → OMA.R_aist_arithmetic_kakeya_conjecture_R1.H2 := by
  intro compress sparse δ hδ _
  obtain ⟨m, hm⟩ := exists_nat_gt (1/δ)
  have scale : 1 < δ * m := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hm
  have hmpos : 0 < m := by
    exact_mod_cast (show (0:ℝ) < m from lt_trans (by positivity) hm)
  obtain ⟨k, K, hk, bound⟩ := with_loss compress sparse m hmpos
  let slope := fun j : ℕ => 1/((j:ℚ)+1)-1
  refine ⟨(range k).image slope, (nonempty_range_iff.mpr hk.ne').image _, ?_, ?_⟩
  · intro h
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    have : 0 < 1 / ((j:ℚ)+1) := by positivity
    unfold slope at hj
    linarith
  intro G hG
  let F := G.image (fun p => (p.2, p.1-p.2))
  let cost := fun i : Fin k => (F.image (fun a => a.1 + (i.val:ℤ)*a.2)).card
  obtain ⟨i, _, hmax⟩ := exists_max_image univ cost ⟨⟨0,hk⟩,mem_univ _⟩
  have hF : F.Nonempty := hG.image _
  have hp : 0 < cost i := card_pos.mpr (hF.image _)
  have sharp := lossless k m K bound F (cost i) hF hp (fun j => hmax j (mem_univ _))
  have final := to_real hmpos hp scale.le sharp
  have eq : F.image Prod.snd = G.image (fun a => a.1 - a.2) := by
    unfold F
    rw [image_image]
    rfl
  rw [eq] at final
  unfold cost F at final
  rw [image_image] at final
  by_cases zero : i.val = 0
  · left
    simpa [Function.comp_def, zero] using final
  · right
    refine ⟨slope (i.val-1), mem_image_of_mem _ (mem_range.mpr (by omega)), ?_⟩
    have hs : slope (i.val-1) = 1/(i.val:ℚ)-1 := by
      unfold slope
      rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one, sub_add_cancel]
    rw [hs]
    exact final.trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast time_card G i.val zero) (by positivity))

end OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R1

