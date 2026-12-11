import OMAReductions.R_oeis_a309782_R1_H1_R1

/-!
# A sharp window bound for the digit rotor walk

Credit: @rautej1. The walk, its rotor table lemma and the thirteen-request
example are from @ordinarybob's reduction of OEIS A309782.

The search records the requests seen so far and the next digit of each used
rotor. Four bits encode one rotor, with zero meaning that its first digit
is still free. A branch closes on its fifth different request. The tracking
lemma shows that every admissible window follows one of the checked paths.
-/

namespace DigitWindow

private def get (t x : ℕ) := (t >>> (4*x)) &&& 15
private def put (t x old v : ℕ) := t ^^^ ((old ^^^ v) <<< (4*x))

private def scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, x, y, mask, count, t =>
    let old := get t x
    let visit := fun v =>
      let z := v + (if y ≤ 9 then y else 1)
      let t' := put t x old ((v+1)%10+1)
      if mask.testBit z then scan f y z mask count t'
      else if count = 4 then true
      else scan f y z (mask ||| (1 <<< z)) (count+1) t'
    if old = 0 then (List.range 10).all visit else visit (old-1)

private def start (x y : ℕ) :=
  scan 12 x y ((1 <<< x) ||| (1 <<< y)) (if x=y then 1 else 2) 0

private theorem get_testBit (t x j : ℕ) :
    (get t x).testBit j = (t.testBit (4*x+j) && decide (j<4)) := by
  change (((t >>> (4*x)) &&& (2^4-1)).testBit j) = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]

private theorem get_put (t x y v : ℕ) (hv : v < 16) :
    get (put t x (get t x) v) y = if y=x then v else get t y := by
  apply Nat.eq_of_testBit_eq
  intro j
  have zero_above (h : 4 ≤ j) : v.testBit j = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  by_cases hj : j < 4
  · by_cases eq : y=x
    · subst y
      simp [put, get_testBit, hj]
    · rw [if_neg eq, get_testBit, get_testBit]
      simp only [put, Nat.testBit_xor, Nat.testBit_shiftLeft, get_testBit, decide_eq_true hj,
        Bool.and_true]
      by_cases h : 4*x ≤ 4*y+j
      · have delta : 4 ≤ 4*y+j-4*x := by omega
        have hv' : v.testBit (4*y+j-4*x) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 0 < 2) delta))
        simp [h, not_lt.mpr delta, hv']
      · simp [h]
  · rw [get_testBit]
    split <;> simp [get_testBit, hj, zero_above (by omega)]

private theorem bit_single (x j : ℕ) : (1 <<< x).testBit j = decide (j=x) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases e : x = j <;> simp [e, Ne.symm] at *

private theorem follows (s l : ℕ → ℕ) (R : ℕ → ℕ → ℕ)
    (update : ∀ i, R (i+1) = Function.update (R i) (s i) ((l i+1)%10))
    (slot : ∀ i < 14, R i (s i) = l i)
    (digits : ∀ i < 14, l i < 10)
    (advance : ∀ i, i+2 < 14 → s (i+2) = l i + if s (i+1) ≤ 9 then s (i+1) else 1)
    (S : Finset ℕ) (mem : ∀ i < 14, s i ∈ S) (small : S.card ≤ 4)
    (f i : ℕ) (endAt : i+f=12) (A : Finset ℕ) (mask t : ℕ) (sub : A ⊆ S)
    (bits : ∀ j, mask.testBit j = decide (j ∈ A))
    (valid : ∀ j, get t j ≠ 0 → get t j = R i j + 1) :
    scan f (s i) (s (i+1)) mask A.card t = false := by
  induction f generalizing i A mask t with
  | zero => rfl
  | succ f ih =>
    let old := get t (s i)
    let T := put t (s i) old ((l i+1)%10+1)
    have vnext (j : ℕ) (nz : get T j ≠ 0) : get T j = R (i+1) j + 1 := by
      have h := get_put t (s i) j ((l i+1)%10+1) (by omega)
      change get T j = _ at h
      rw [h, update]
      split
      · rename_i e; subst j; simp
      · rename_i e; simp only [Function.update_of_ne e]; apply valid; simpa [h,e] using nz
    let visit := fun v =>
      let z := v + (if s (i+1) ≤ 9 then s (i+1) else 1)
      let t' := put t (s i) old ((v+1)%10+1)
      if mask.testBit z then scan f (s (i+1)) z mask A.card t'
      else if A.card = 4 then true
      else scan f (s (i+1)) z (mask ||| (1 <<< z)) (A.card+1) t'
    have v : visit (l i) = false := by
      dsimp only [visit]
      rw [← advance i (by omega), bits]
      let z := s (i+2)
      by_cases hz : z ∈ A
      · simpa only [show s (i+2) ∈ A from hz, decide_true, if_true] using
          ih (i+1) (by omega) A mask T sub bits vnext
      · have subset : insert z A ⊆ S := Finset.insert_subset (mem _ (by omega)) sub
        have card := Finset.card_le_card subset
        rw [Finset.card_insert_of_notMem hz] at card
        have step := ih (i+1) (by omega) (insert z A) (mask ||| (1 <<< z)) T subset
          (fun j => by rw [Nat.testBit_or, bits, bit_single]; simp only [Finset.mem_insert, Bool.decide_or]; exact Bool.or_comm _ _) vnext
        have hz' : s (i+2) ∉ A := hz
        simpa only [hz', decide_false, Bool.false_eq_true, if_false, show A.card ≠ 4 by omega,
          Finset.card_insert_of_notMem hz] using step
    change (if old = 0 then (List.range 10).all visit else visit (old-1)) = false
    split
    · exact List.all_eq_false.mpr ⟨l i, List.mem_range.mpr (digits i (by omega)), by simp [v]⟩
    · rename_i he
      have digit := valid (s i) he
      rw [slot _ (by omega)] at digit
      have e : old-1 = l i := by dsimp [old]; omega
      simpa only [e] using v

set_option maxHeartbeats 0 in
private theorem check_1_1 : [1,2,3].all (start 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_1_4 : [4,5,6].all (start 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_1_7 : [7,8,9].all (start 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_1_10 : [10,11,12].all (start 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_1_13 : [13,14,15].all (start 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_1_16 : [16,17,18].all (start 1) = true := by decide +kernel

private theorem row_1 : (List.range' 1 18).all (start 1) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_1_1, check_1_4, check_1_7, check_1_10, check_1_13, check_1_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_2_1 : [1,2,3].all (start 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_2_4 : [4,5,6].all (start 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_2_7 : [7,8,9].all (start 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_2_10 : [10,11,12].all (start 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_2_13 : [13,14,15].all (start 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_2_16 : [16,17,18].all (start 2) = true := by decide +kernel

private theorem row_2 : (List.range' 1 18).all (start 2) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_2_1, check_2_4, check_2_7, check_2_10, check_2_13, check_2_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_3_1 : [1,2,3].all (start 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_3_4 : [4,5,6].all (start 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_3_7 : [7,8,9].all (start 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_3_10 : [10,11,12].all (start 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_3_13 : [13,14,15].all (start 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_3_16 : [16,17,18].all (start 3) = true := by decide +kernel

private theorem row_3 : (List.range' 1 18).all (start 3) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_3_1, check_3_4, check_3_7, check_3_10, check_3_13, check_3_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_4_1 : [1,2,3].all (start 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_4_4 : [4,5,6].all (start 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_4_7 : [7,8,9].all (start 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_4_10 : [10,11,12].all (start 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_4_13 : [13,14,15].all (start 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_4_16 : [16,17,18].all (start 4) = true := by decide +kernel

private theorem row_4 : (List.range' 1 18).all (start 4) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_4_1, check_4_4, check_4_7, check_4_10, check_4_13, check_4_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_5_1 : [1,2,3].all (start 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_5_4 : [4,5,6].all (start 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_5_7 : [7,8,9].all (start 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_5_10 : [10,11,12].all (start 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_5_13 : [13,14,15].all (start 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_5_16 : [16,17,18].all (start 5) = true := by decide +kernel

private theorem row_5 : (List.range' 1 18).all (start 5) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_5_1, check_5_4, check_5_7, check_5_10, check_5_13, check_5_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_6_1 : [1,2,3].all (start 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_6_4 : [4,5,6].all (start 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_6_7 : [7,8,9].all (start 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_6_10 : [10,11,12].all (start 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_6_13 : [13,14,15].all (start 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_6_16 : [16,17,18].all (start 6) = true := by decide +kernel

private theorem row_6 : (List.range' 1 18).all (start 6) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_6_1, check_6_4, check_6_7, check_6_10, check_6_13, check_6_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_7_1 : [1,2,3].all (start 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_7_4 : [4,5,6].all (start 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_7_7 : [7,8,9].all (start 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_7_10 : [10,11,12].all (start 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_7_13 : [13,14,15].all (start 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_7_16 : [16,17,18].all (start 7) = true := by decide +kernel

private theorem row_7 : (List.range' 1 18).all (start 7) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_7_1, check_7_4, check_7_7, check_7_10, check_7_13, check_7_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_8_1 : [1,2,3].all (start 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_8_4 : [4,5,6].all (start 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_8_7 : [7,8,9].all (start 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_8_10 : [10,11,12].all (start 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_8_13 : [13,14,15].all (start 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_8_16 : [16,17,18].all (start 8) = true := by decide +kernel

private theorem row_8 : (List.range' 1 18).all (start 8) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_8_1, check_8_4, check_8_7, check_8_10, check_8_13, check_8_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_9_1 : [1,2,3].all (start 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_9_4 : [4,5,6].all (start 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_9_7 : [7,8,9].all (start 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_9_10 : [10,11,12].all (start 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_9_13 : [13,14,15].all (start 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_9_16 : [16,17,18].all (start 9) = true := by decide +kernel

private theorem row_9 : (List.range' 1 18).all (start 9) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_9_1, check_9_4, check_9_7, check_9_10, check_9_13, check_9_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_10_1 : [1,2,3].all (start 10) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_10_4 : [4,5,6].all (start 10) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_10_7 : [7,8,9].all (start 10) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_10_10 : [10,11,12].all (start 10) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_10_13 : [13,14,15].all (start 10) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_10_16 : [16,17,18].all (start 10) = true := by decide +kernel

private theorem row_10 : (List.range' 1 18).all (start 10) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_10_1, check_10_4, check_10_7, check_10_10, check_10_13, check_10_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_11_1 : [1,2,3].all (start 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_11_4 : [4,5,6].all (start 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_11_7 : [7,8,9].all (start 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_11_10 : [10,11,12].all (start 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_11_13 : [13,14,15].all (start 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_11_16 : [16,17,18].all (start 11) = true := by decide +kernel

private theorem row_11 : (List.range' 1 18).all (start 11) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_11_1, check_11_4, check_11_7, check_11_10, check_11_13, check_11_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_12_1 : [1,2,3].all (start 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_12_4 : [4,5,6].all (start 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_12_7 : [7,8,9].all (start 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_12_10 : [10,11,12].all (start 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_12_13 : [13,14,15].all (start 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_12_16 : [16,17,18].all (start 12) = true := by decide +kernel

private theorem row_12 : (List.range' 1 18).all (start 12) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_12_1, check_12_4, check_12_7, check_12_10, check_12_13, check_12_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_13_1 : [1,2,3].all (start 13) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_13_4 : [4,5,6].all (start 13) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_13_7 : [7,8,9].all (start 13) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_13_10 : [10,11,12].all (start 13) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_13_13 : [13,14,15].all (start 13) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_13_16 : [16,17,18].all (start 13) = true := by decide +kernel

private theorem row_13 : (List.range' 1 18).all (start 13) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_13_1, check_13_4, check_13_7, check_13_10, check_13_13, check_13_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_14_1 : [1,2,3].all (start 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_14_4 : [4,5,6].all (start 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_14_7 : [7,8,9].all (start 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_14_10 : [10,11,12].all (start 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_14_13 : [13,14,15].all (start 14) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_14_16 : [16,17,18].all (start 14) = true := by decide +kernel

private theorem row_14 : (List.range' 1 18).all (start 14) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_14_1, check_14_4, check_14_7, check_14_10, check_14_13, check_14_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_15_1 : [1,2,3].all (start 15) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_15_4 : [4,5,6].all (start 15) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_15_7 : [7,8,9].all (start 15) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_15_10 : [10,11,12].all (start 15) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_15_13 : [13,14,15].all (start 15) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_15_16 : [16,17,18].all (start 15) = true := by decide +kernel

private theorem row_15 : (List.range' 1 18).all (start 15) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_15_1, check_15_4, check_15_7, check_15_10, check_15_13, check_15_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_16_1 : [1,2,3].all (start 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_16_4 : [4,5,6].all (start 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_16_7 : [7,8,9].all (start 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_16_10 : [10,11,12].all (start 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_16_13 : [13,14,15].all (start 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_16_16 : [16,17,18].all (start 16) = true := by decide +kernel

private theorem row_16 : (List.range' 1 18).all (start 16) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_16_1, check_16_4, check_16_7, check_16_10, check_16_13, check_16_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_17_1 : [1,2,3].all (start 17) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_17_4 : [4,5,6].all (start 17) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_17_7 : [7,8,9].all (start 17) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_17_10 : [10,11,12].all (start 17) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_17_13 : [13,14,15].all (start 17) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_17_16 : [16,17,18].all (start 17) = true := by decide +kernel

private theorem row_17 : (List.range' 1 18).all (start 17) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_17_1, check_17_4, check_17_7, check_17_10, check_17_13, check_17_16, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem check_18_1 : [1,2,3].all (start 18) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_18_4 : [4,5,6].all (start 18) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_18_7 : [7,8,9].all (start 18) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_18_10 : [10,11,12].all (start 18) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_18_13 : [13,14,15].all (start 18) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem check_18_16 : [16,17,18].all (start 18) = true := by decide +kernel

private theorem row_18 : (List.range' 1 18).all (start 18) = true := by
  change ([1,2,3] ++ [4,5,6] ++ [7,8,9] ++ [10,11,12] ++ [13,14,15] ++ [16,17,18]).all _ = true
  simp only [List.all_append, check_18_1, check_18_4, check_18_7, check_18_10, check_18_13, check_18_16, Bool.and_self]

private theorem every_start (x y : ℕ) (hx : 1 ≤ x) (hX : x ≤ 18) (hy : 1 ≤ y) (hY : y ≤ 18) : start x y = true := by
  have row : (List.range' 1 18).all (start x) = true := by
    interval_cases x
    · exact row_1
    · exact row_2
    · exact row_3
    · exact row_4
    · exact row_5
    · exact row_6
    · exact row_7
    · exact row_8
    · exact row_9
    · exact row_10
    · exact row_11
    · exact row_12
    · exact row_13
    · exact row_14
    · exact row_15
    · exact row_16
    · exact row_17
    · exact row_18
  exact List.all_eq_true.mp row y (List.mem_range'.mpr ⟨y-1, by omega, by omega⟩)

end DigitWindow

theorem OMA.solution : OMA.R_oeis_a309782_R1_H1_R1.H1 := by
  intro s l bounded digits advance rotate
  obtain ⟨R, update, slot⟩ :=
    SolverBDigitWalk.rotor_tables (fun d : ℕ => (d+1)%10) 14 s l rotate
  let S := (Finset.range 14).image s
  have mem (i : ℕ) (hi : i < 14) : s i ∈ S :=
    Finset.mem_image_of_mem s (Finset.mem_range.mpr hi)
  by_contra! h
  let A : Finset ℕ := {s 0, s 1}
  have sub : A ⊆ S := by
    exact Finset.insert_subset (mem _ (by decide)) (Finset.singleton_subset_iff.mpr (mem _ (by decide)))
  have bits (j : ℕ) :
      ((1 <<< s 0) ||| (1 <<< s 1) : ℕ).testBit j = decide (j ∈ A) := by
    rw [Nat.testBit_or, DigitWindow.bit_single, DigitWindow.bit_single]
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Bool.decide_or]
  have pred := DigitWindow.follows s l R update slot digits advance S mem h
    12 0 rfl A _ 0 sub bits (by simp [DigitWindow.get])
  have card : A.card = (if s 0 = s 1 then 1 else 2) := by
    by_cases e : s 0 = s 1 <;> simp [A, e]
  rw [card] at pred
  change DigitWindow.start (s 0) (s 1) = false at pred
  have cert := DigitWindow.every_start (s 0) (s 1) (bounded 0 (by decide)).1
    (bounded 0 (by decide)).2 (bounded 1 (by decide)).1 (bounded 1 (by decide)).2
  simp [cert] at pred
