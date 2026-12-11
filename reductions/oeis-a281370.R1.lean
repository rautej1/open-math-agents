import OMAStatements.S_oeis_a281370

/-!
For the A280864 map in the inverse-orbit conjecture of N. J. A. Sloane,
the greedy rule lists every radical class in increasing order without gaps.
Consequently one only needs coverage within the radical classes of the positive
integers which eventually map to 25 and nonperiodicity of 25 (the same
nonperiodicity condition as OEIS A281369). Both hypotheses are necessary.

The auxiliary positivity and injectivity argument is adapted from @nunukim,
proofs/oeis-a281369.R1.H3.lean, blob c0ec0d68dccdaaa6604bbbb5314e273a31e87a89,
Apache-2.0. The classes-by-prime-support argument localizes N. J. A. Sloane's
Properties of A280864, observation (1.8) and the square coverage criterion
(https://oeis.org/A280864/a280864_5.txt). The numerical growth bound
counts totatives in complete periods, addressing the type of estimate raised
in his Remark (1.6).
-/
namespace OMA.R_oeis_a281370_R1
open OMA.S_oeis_a281370

/-- The nonperiodicity condition shared with the forward orbit question. -/
def H1 : Prop := ∀ d : ℕ, 12 < d → t^[d] 25 ≠ 25

/-- Every positive ancestor of 25 has a range witness at least as large in
its radical class; the exact index of the ancestor need not be found. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → (∃ d : ℕ, t^[d] m = 25) →
    (∀ e : ℕ, e < 12 → t^[e] m ≠ 25) → ∃ j : ℕ, 0 < j ∧ m ≤ t j ∧ (t j).primeFactors = m.primeFactors

section

lemma rad_sqf (n : ℕ) : Squarefree (rad n) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).2 hpq)

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem next_spec (l : List ℕ) :
    let a := rad (l.getD 0 1)
    let w := a.gcd (rad (l.getD 1 1))
    0 < next l ∧ a/w ∣ next l ∧ next l ∉ l ∧ w.Coprime (next l) := by
  set a := rad (l.getD 0 1) with ha
  set b := rad (l.getD 1 1) with hb
  have hw : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (rad_pos _)
  have hmw : a / Nat.gcd a b * Nat.gcd a b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hm : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.gcd_le_left b (rad_pos _)) hw
  have hcop : Nat.Coprime (Nat.gcd a b) (a / Nat.gcd a b) := by
    have h := rad_sqf (l.getD 0 1)
    rw [← ha, ← hmw, Nat.squarefree_mul_iff] at h
    exact h.1.symm
  have h := Nat.sInf_mem (s := {k | 0 < k ∧ a / Nat.gcd a b ∣ k ∧ k ∉ l ∧
      Nat.Coprime (Nat.gcd a b) k})
    ⟨a / Nat.gcd a b * (1 + Nat.gcd a b * l.sum), Nat.mul_pos hm (by omega), dvd_mul_right _ _,
      fun hk => by
        have h1 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hk
        have h2 : 1 + Nat.gcd a b * l.sum ≤ a / Nat.gcd a b * (1 + Nat.gcd a b * l.sum) :=
          Nat.le_mul_of_pos_left _ hm
        have h3 : l.sum ≤ Nat.gcd a b * l.sum := Nat.le_mul_of_pos_left _ hw
        omega,
      Nat.Coprime.mul_right hcop
        ((Nat.coprime_add_mul_left_right _ 1 _).2 (Nat.coprime_one_right _))⟩
  exact h

private theorem next_mem (l : List ℕ) : 0 < next l ∧ next l ∉ l :=
  ⟨(next_spec l).1, (next_spec l).2.2.1⟩

lemma terms_len : ∀ k, (terms k).length = k + 2
  | 0 => rfl
  | k + 1 => by rw [terms, List.length_cons, terms_len k]

lemma terms_pos : ∀ k, ∀ x ∈ terms k, 0 < x
  | 0 => by simp [terms]
  | k + 1 => by
    intro x hx
    rw [terms, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (next_mem _).1
    · exact terms_pos k x hx

lemma terms_nodup : ∀ k, (terms k).Nodup
  | 0 => by simp [terms]
  | k + 1 => by rw [terms]; exact List.nodup_cons.2 ⟨(next_mem _).2, terms_nodup k⟩

lemma pre (k i : ℕ) (h : i < k + 2) : ∀ d, (terms (k + d)).reverse.getD i 0 =
    (terms k).reverse.getD i 0
  | 0 => rfl
  | d + 1 => by
    rw [← add_assoc, terms, List.reverse_cons, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, terms_len]; omega), pre k i h d]

lemma t_eq {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) :
    ∃ h : n - 1 < (terms j).reverse.length, t n = (terms j).reverse[n - 1] := by
  have hl : n - 1 < (terms j).reverse.length := by rw [List.length_reverse, terms_len]; omega
  refine ⟨hl, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← List.getD_eq_getElem _ 0 hl, pre n (n - 1) (by omega) d]; rfl

theorem pos_inj : (∀ n : ℕ, 1 ≤ n → 1 ≤ t n) ∧
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → t i = t j → i = j := by
  have key : ∀ i j : ℕ, 1 ≤ i → i ≤ j → t i = t j → i = j := by
    intro i j hi hij h
    obtain ⟨h1, e1⟩ := t_eq hi hij
    obtain ⟨h2, e2⟩ := t_eq (hi.trans hij) le_rfl
    rw [e1, e2, (List.nodup_reverse.2 (terms_nodup j)).getElem_inj_iff] at h
    omega
  refine ⟨fun n hn => ?_, fun i j hi hj h => ?_⟩
  · obtain ⟨h1, e1⟩ := t_eq hn le_rfl
    rw [e1]
    exact terms_pos n _ (List.mem_reverse.1 (List.getElem_mem h1))
  · rcases le_total i j with hij | hij
    · exact key i j hi hij h
    · exact (key j i hj hij h.symm).symm


private theorem next_smaller {l : List ℕ} {m : ℕ} (hm : 0 < m) (hlt : m < next l)
    (hs : (next l).primeFactors = m.primeFactors) : m ∈ l := by
  let a := rad (l.getD 0 1)
  let b := rad (l.getD 1 1)
  let w := a.gcd b
  let u := a / w
  have hw : w ≠ 0 := (Nat.gcd_pos_of_pos_left b (rad_pos _)).ne'
  obtain ⟨hz,hu,_,hc⟩ := next_spec l
  change u ∣ next l at hu
  change w.Coprime (next l) at hc
  have hsq : Squarefree u := (rad_sqf _).squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  have hsub := Nat.primeFactors_mono hu hz.ne'
  rw [hs] at hsub
  have hd := (Nat.prod_primeFactors_dvd_iff hm.ne').mpr hsub
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hd
  have hcop := hc.disjoint_primeFactors
  rw [hs, Nat.disjoint_primeFactors hw hm.ne'] at hcop
  by_contra hn
  have helig : m ∈ {k : ℕ | 0 < k ∧ u ∣ k ∧ k ∉ l ∧ w.Coprime k} := ⟨hm,hd,hn,hcop⟩
  have hleast : next l ≤ m := Nat.sInf_le helig
  omega

theorem terms_closed (k : ℕ) {m z : ℕ} (hz : z ∈ terms k) (hm : 0 < m) (hle : m ≤ z)
    (hs : z.primeFactors = m.primeFactors) : m ∈ terms k := by
  induction k with
  | zero =>
    simp [terms] at hz ⊢
    omega
  | succ k ih =>
    rw [terms, List.mem_cons] at hz ⊢
    rcases hz with rfl | hz
    · by_cases he : m = next (terms k)
      · exact Or.inl he
      · exact Or.inr (next_smaller hm (by omega) hs)
    · exact Or.inr (ih hz)

private theorem t_at (k i : ℕ) (hi : i < k+2) :
    t (i+1) = (terms k).reverse.getD i 0 := by
  simp only [t, Nat.add_sub_cancel]
  rw [← pre (i+1) i (by omega) k, Nat.add_comm (i+1) k, pre k i hi]

/-- Every smaller positive member of a radical class has appeared by the
time a given member does. This holds for the actual greedy sequence. -/
theorem radical_class_prefix {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (hle : m ≤ t j)
    (hs : (t j).primeFactors = m.primeFactors) : ∃ i : ℕ, 0 < i ∧ i ≤ j ∧ t i = m := by
  by_cases hj1 : j=1
  · subst j
    have h1 : t 1 = 1 := t_at 0 0 (by decide)
    exact ⟨1,by omega,le_rfl,by omega⟩
  let k := j-2
  have hk : k+2=j := by dsimp [k]; omega
  have hi : j-1 < (terms k).reverse.length := by rw [List.length_reverse,terms_len,hk]; omega
  have hjv : t j = (terms k).reverse[j-1] := by
    rw [← List.getD_eq_getElem _ 0 hi, ← t_at k (j-1) (by omega)]
    congr 1
    omega
  have hm' := terms_closed k (z := t j) (by
    rw [hjv]
    exact List.mem_reverse.mp (List.getElem_mem hi)) hm hle hs
  obtain ⟨i,hi',he⟩ := List.getElem_of_mem (List.mem_reverse.mpr hm')
  have hi2 : i < k+2 := by simpa [List.length_reverse,terms_len] using hi'
  exact ⟨i+1,by omega,by omega, by rw [t_at k i hi2, List.getD_eq_getElem _ 0 hi',he]⟩

private theorem iter_pos (d m : ℕ) (hm : 0 < m) : 0 < t^[d] m := by
  induction d with
  | zero => exact hm
  | succ d ih => rw [Function.iterate_succ_apply']; exact pos_inj.1 _ ih

private theorem iter_inj (d : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : t^[d] x=t^[d] y) : x=y := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (pos_inj.2 _ _ (iter_pos d x hx) (iter_pos d y hy) h)

private theorem period_count (w k : ℕ) :
    ((Finset.Ico 1 (1+w*k)).filter w.Coprime).card = w.totient*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Finset.Ico_union_Ico_eq_Ico
      (show 1 ≤ 1+w*k by omega) (show 1+w*k ≤ 1+w*k+w by omega),Finset.filter_union]
    rw [Finset.card_union_of_disjoint
      ((Finset.Ico_disjoint_Ico_consecutive _ _ _).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [ih,Nat.filter_coprime_Ico_eq_totient,Nat.mul_succ]

/-- A bound for the greedy choice in terms of the two links u,w and the
length L of its history. Each complete period of w has exactly φ(w)
possible coprime multipliers, so L divided by φ(w), rounded down,
plus one complete periods suffice to find an unused candidate. -/
theorem next_bound_totient (l : List ℕ) :
    let a := rad (l.getD 0 1)
    let w := a.gcd (rad (l.getD 1 1))
    next l ≤ (a/w) * (w * (l.length / w.totient + 1)) := by
  let a := rad (l.getD 0 1)
  let w := a.gcd (rad (l.getD 1 1))
  let u := a/w
  let k := l.length / w.totient + 1
  let C := (Finset.Ico 1 (1+w*k)).filter w.Coprime
  have hw : 0 < w := Nat.gcd_pos_of_pos_left _ (rad_pos _)
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left _ (rad_pos _)) hw
  have cop : w.Coprime u := by
    have h := rad_sqf (l.getD 0 1)
    change Squarefree a at h
    have he : u*w=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    rw [← he,Nat.squarefree_mul_iff] at h
    exact h.1.symm
  have count : l.toFinset.card < (C.image (fun z => u*z)).card := by
    rw [Finset.card_image_of_injective _ fun i j he => Nat.eq_of_mul_eq_mul_left hu he]
    change l.toFinset.card < ((Finset.Ico 1 (1+w*k)).filter w.Coprime).card
    rw [period_count]
    exact lt_of_le_of_lt l.toFinset_card_le (Nat.lt_mul_div_succ l.length (Nat.totient_pos.mpr hw))
  obtain ⟨x,hx,hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card count
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hz,hcop⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz1,hz2⟩ := Finset.mem_Ico.mp hz
  have hspec : u*z ∈ {y : ℕ | 0 < y ∧ u ∣ y ∧ y ∉ l ∧ w.Coprime y} :=
    ⟨Nat.mul_pos hu hz1,dvd_mul_right _ _,by simpa using hfresh,Nat.Coprime.mul_right cop hcop⟩
  have hle : next l ≤ u*z := Nat.sInf_le hspec
  change next l ≤ u * (w*k)
  exact hle.trans (Nat.mul_le_mul_left u (by omega))

private def choiceTest (v w seen x : ℕ) : Bool :=
  decide (0 < x ∧ v ∣ x ∧ w.Coprime x) && !seen.testBit x

private def scan (last previous seen : ℕ) : List ℕ → Bool
  | [] => true
  | x :: tail =>
    let w := (rad last).gcd (rad previous)
    let v := rad last / w
    (choiceTest v w seen x && (List.range x).all fun y => !choiceTest v w seen y) &&
      scan x last (seen ||| 2^x) tail

private theorem scan_sound {xs : List ℕ} {k seen : ℕ}
    (seen_ok : ∀ i, seen.testBit i=true ↔ i ∈ terms k)
    (test : scan ((terms k).getD 0 1) ((terms k).getD 1 1) seen xs=true) :
    terms (k+xs.length) = xs.reverse ++ terms k := by
  induction xs generalizing k seen with
  | nil => simp
  | cons x tail ih =>
    let l := terms k
    let a := rad (l.getD 0 1)
    let w := a.gcd (rad (l.getD 1 1))
    let v := a/w
    change ((choiceTest v w seen x && (List.range x).all fun y => !choiceTest v w seen y) &&
      scan x (l.getD 0 1) (seen ||| 2^x) tail)=true at test
    simp only [Bool.and_eq_true, List.all_eq_true] at test
    obtain ⟨⟨hx,hl⟩,ht⟩ := test
    have test_iff (y : ℕ) : choiceTest v w seen y=true ↔
        0 < y ∧ v ∣ y ∧ y ∉ l ∧ w.Coprime y := by
      simp only [choiceTest,Bool.and_eq_true,decide_eq_true_eq]
      have h := seen_ok y
      change seen.testBit y = true ↔ y ∈ l at h
      cases hbit : seen.testBit y <;> simp_all
    have hx' := (test_iff x).mp hx
    have eq : next l=x := by
      apply le_antisymm (Nat.sInf_le (s:={y : ℕ | 0 < y ∧ v ∣ y ∧ y ∉ l ∧ w.Coprime y}) hx')
      by_contra! h
      have hh := next_spec l
      have hg := (test_iff (next l)).mpr hh
      have hn := hl (next l) (List.mem_range.mpr h)
      simp [hg] at hn
    have hstep : terms (k+1)=x::l := by change next l::l=x::l; rw [eq]
    have hbit (i : ℕ) : (seen ||| 2^x).testBit i = true ↔ i ∈ terms (k+1) := by
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,hstep,List.mem_cons]
      rw [seen_ok]
      dsimp [l]
      tauto
    have hrest := ih (k:=k+1) hbit (by simpa only [hstep, List.getD_cons_zero, List.getD_cons_succ] using ht)
    simpa [List.reverse_cons,List.append_assoc,hstep,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hrest

private def data : List ℕ := [4, 3, 6, 8, 5, 10, 12, 9, 7, 14, 16, 11, 22, 18, 15, 20, 24, 21, 28, 26, 13, 17, 34, 30, 45, 19, 38, 32, 23, 46, 36, 27, 25, 35, 42, 48, 29, 58, 40, 55, 33, 39, 52, 44, 77, 49, 31, 62, 50, 65, 78, 54, 37, 74, 56, 63, 51, 68, 60, 75, 41, 82, 64, 43, 86, 66, 99, 47, 94, 70, 105, 57, 76, 72, 69, 92, 80, 85, 102, 84, 91, 104, 88, 121, 53, 106, 90, 135, 59, 118, 96, 81, 61, 122, 98, 119, 136, 100, 95, 114, 108, 67, 134, 110, 165, 87, 116, 112, 133, 152, 120, 195, 143, 132, 126, 161, 115, 125, 71, 142, 124, 93, 111, 148, 128, 73, 146, 130, 325, 79, 158, 138, 207, 83, 166, 140, 175, 89, 178, 144, 117, 169, 97, 194, 150, 225, 101, 202, 154, 231, 123, 164, 156, 273, 196, 160, 145, 174, 162, 103, 206, 168, 147, 107, 214, 170, 255, 129, 172, 176, 187, 153, 141, 188, 180, 285, 209, 198, 186, 155, 185, 222, 192, 109, 218, 182, 455, 190, 228, 159, 212, 184, 253, 220, 200, 113, 226, 204, 357, 203, 232, 208, 221, 238, 210, 345, 299, 234, 216, 127, 254, 224, 189, 171, 247, 260, 230, 391, 272, 236, 177, 183, 244, 240, 315, 217, 248, 242, 275, 205, 246, 252, 245, 215, 258, 264, 319, 261, 201, 268, 250, 235, 282, 270, 265, 318, 276, 437, 266, 280, 295, 354, 288, 131, 262, 256, 137, 274, 278, 139, 149]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table_correct : terms 261 = data.reverse ++ [2,1] := by
  have hc : scan 2 1 6 data = true := by decide +kernel
  have h := scan_sound (k:=0) (seen:=6) (xs:=data) (fun i => by
    change (6:ℕ).testBit i = true ↔ i∈[2,1]
    have he := Nat.testBit_lt_two_pow (x:=6) (i:=i)
    by_cases h : i ≤ 2
    · interval_cases i <;> decide
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ i by omega)
      have := he (by omega)
      simp [this]
      omega) hc
  exact h

private def inversePrefix (i : ℕ) : ℕ :=
  [25,35,36,33,43,66,68,60,61,95,101,149,263].getD i 0

private theorem prefix_bounds (i : ℕ) (hi : i ≤ 12) : 0 < inversePrefix i ∧ inversePrefix i ≤ 263 := by
  have : ∀ j : Fin 13, 0 < inversePrefix j ∧ inversePrefix j ≤ 263 := by decide
  exact this ⟨i,by omega⟩

private theorem prefix_step (i : ℕ) (hi : i < 12) :
    t (inversePrefix (i+1))=inversePrefix i := by
  have h := prefix_bounds (i+1) (by omega)
  have he := t_at 261 (inversePrefix (i+1)-1) (by omega)
  rw [show inversePrefix (i+1)-1+1=inversePrefix (i+1) by omega, table_correct] at he
  rw [he]
  have hc : ∀ j : Fin 12,
      (data.reverse ++ [2,1]).reverse.getD (inversePrefix (j.val+1)-1) 0 = inversePrefix j := by
    decide +kernel
  exact hc ⟨i,hi⟩

private theorem prefix_hit (d : ℕ) (hd : d ≤ 12) : t^[d] (inversePrefix d)=25 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, prefix_step d (by omega)]
    exact ih (by omega)

/-- The first twelve backward steps are realized in the true greedy table.
Thus every possible forward return time of 25 is greater than twelve. -/
theorem no_short_return {d : ℕ} (hd0 : 0 < d) (hd : d ≤ 12) : t^[d] 25 ≠ 25 := by
  intro he
  have h := iter_inj d (prefix_bounds d hd).1 (by decide) ((prefix_hit d hd).trans he.symm)
  have hn : ∀ i : Fin 12, inversePrefix (i.val+1) ≠ 25 := by decide
  exact hn ⟨d-1,by omega⟩ (by simpa [Nat.sub_add_cancel hd0] using h)

private theorem backward_iter (b : ℕ → ℕ) (hb : ∀ i, t (b (i+1))=b i) (i d : ℕ) :
    t^[d] (b (i+d))=b i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, show i+(d+1)=i+d+1 by omega, hb, ih]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281370.main := by
  intro noCycle witness
  let B := {m : ℕ // 0 < m ∧ ∃ d : ℕ, t^[d] m = 25}
  have start : 0 < 25 ∧ ∃ d : ℕ, t^[d] 25=25 := ⟨by decide,0,rfl⟩
  have preim (m : B) : ∃ y : B, t y.val=m.val := by
    have get : ∃ i : ℕ, 0 < i ∧ t i = m.val := by
      by_cases sh : ∃ e : ℕ, e < 12 ∧ t^[e] m.val = 25
      · obtain ⟨e,he,hv⟩ := sh
        have hpre := iter_inj e m.property.1 (prefix_bounds e (by omega)).1 (hv.trans (prefix_hit e (by omega)).symm)
        exact ⟨inversePrefix (e+1),(prefix_bounds _ (by omega)).1, (prefix_step e he).trans hpre.symm⟩
      · obtain ⟨j,hj,hlarge,hclass⟩ := witness m.val m.property.1 m.property.2 (by simpa [not_exists] using sh)
        obtain ⟨i,hi,_,himg⟩ := radical_class_prefix m.property.1 hj hlarge hclass
        exact ⟨i,hi,himg⟩
    obtain ⟨i,hi,himg⟩ := get
    obtain ⟨d,hd⟩ := m.property.2
    exact ⟨⟨i,hi,d+1,by rw [Function.iterate_succ_apply,himg,hd]⟩,himg⟩
  let back := fun m : B => (preim m).choose
  let b := fun i : ℕ => (back^[i] (⟨25,start⟩ : B)).val
  have h0 : b 0=25 := rfl
  have hstep (i : ℕ) : t (b (i+1)) = b i := by
    dsimp only [b]
    rw [Function.iterate_succ_apply']
    exact (preim _).choose_spec
  refine ⟨b,h0,fun i => (back^[i] (⟨25,start⟩ : B)).property.1,hstep, ?_⟩
  have norep {i j : ℕ} (hij : i < j) (h : b i=b j) : False := by
    have h1 := backward_iter b hstep i (j-i)
    rw [show i+(j-i)=j by omega, ← h] at h1
    have h2 := backward_iter b hstep 0 i
    simp only [Nat.zero_add,h0] at h2
    have hh := congrArg (t^[i]) h1
    rw [← Function.iterate_add_apply, Nat.add_comm i (j-i), Function.iterate_add_apply,h2] at hh
    by_cases hshort : j-i ≤ 12
    · exact no_short_return (by omega) hshort hh
    · exact noCycle (j-i) (by omega) hh
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (norep hij h).elim
  · exact hij
  · exact (norep hij h.symm).elim

theorem necessary (sol : type_of% @OMA.S_oeis_a281370.main) : H1 ∧ H2 := by
  obtain ⟨b,h0,hp,hs,hinj⟩ := sol
  have hback (d : ℕ) : t^[d] (b d)=25 := by
    simpa [h0] using backward_iter b hs 0 d
  constructor
  · intro d hd he
    have h := iter_inj d (hp d) (hp 0) (by simpa only [h0,he] using hback d)
    have := hinj h
    omega
  · intro m hm ha _
    obtain ⟨d,hd⟩ := ha
    have he := iter_inj d hm (hp d) (hd.trans (hback d).symm)
    exact ⟨b (d+1),hp _,by rw [hs,he], by rw [hs,he]⟩

end
end OMA.R_oeis_a281370_R1
