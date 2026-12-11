import OMAReductions.R_oeis_a082613_R1_H1_R1

/-
The table through exponent 50 is due to Chai Wah Wu and Giovanni Resta,
https://oeis.org/A082613/b082613.txt. Higher witnesses were found independently
by enumerating bounded decimal digits in a lattice modulo powers of two.
The exhaustive exclusion of smaller multiples of 3^n uses the leading
digits to determine the multiplier modulo 10^r. Every certificate is replayed
in the Lean kernel.
-/
namespace DecimalPowerSieve
open OMA.S_oeis_a082613

def reversedPrefix (h : ℕ) := Nat.ofDigits 10 (Nat.digits 10 h).reverse

lemma decimal_drop (P g : ℕ) : Nat.digits 10 (P/10^g) = (Nat.digits 10 P).drop g := by
  induction g generalizing P with
  | zero => simp
  | succ g ih =>
    by_cases hz : P = 0
    · simp [hz]
    · rw [pow_succ', ←Nat.div_div_eq_div_mul, ih, Nat.digits_eq_cons_digits_div (by decide) hz]
      simp

lemma palindrome_mod {P : ℕ} (hp : IsDecimalPalindrome P) (r : ℕ) :
    P % 10^r = reversedPrefix (P / 10^((Nat.digits 10 P).length-r)) := by
  rw [Nat.self_mod_pow_eq_ofDigits_take r P (by decide), reversedPrefix, decimal_drop]
  congr 1
  unfold IsDecimalPalindrome at hp
  calc
    (Nat.digits 10 P).take r = (Nat.digits 10 P).reverse.take r := congrArg (List.take r) hp.symm
    _ = _ := by simp [List.take_reverse]

def candidate (m y w b h z j : ℕ) : Bool :=
  let P := m*(j*w+b)
  P == 0 || y ≤ P || P/z != h || (Nat.digits 10 P).reverse != Nat.digits 10 P

def interval (l : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k+1, f => interval l k f && f (l+k)

lemma interval_sound {l k : ℕ} {f : ℕ → Bool} (h : interval l k f = true)
    {i : ℕ} (lo : l ≤ i) (hi : i < l+k) : f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [interval, Bool.and_eq_true] at h
    by_cases hn : i = l+k
    · simpa [hn] using h.2
    · exact ih h.1 (by omega)

/-- Check multipliers in the only compatible residue class for a decimal prefix h.
Here z is 10 raised to the number of unexamined digits. -/
def bucket (m y w inverse z h : ℕ) : Bool :=
  let l := (h*z/m)/w
  let u := min ((h+1)*z/m/w) (y/m/w)
  let b := inverse*reversedPrefix h % w
  interval l (u+1-l) (candidate m y w b h z)

lemma bucket_sound {m y w inverse z h q : ℕ} (hm : 0 < m)
    (hq : 0 < q) (hy : m*q < y) (hz : 0 < z) (hp : m*q/z = h)
    (hrev : m*q % w = reversedPrefix h) (hinv : inverse*m % w = 1 % w)
    (hbucket : bucket m y w inverse z h = true) : ¬ IsDecimalPalindrome (m*q) := by
  have hr : inverse*reversedPrefix h % w = q%w := by
    rw [←hrev, Nat.mul_mod_mod, ←Nat.mul_assoc, ←Nat.mod_mul_mod, hinv, Nat.mod_mul_mod, Nat.one_mul]
  have pLow : h*z ≤ m*q := by rw [←hp]; exact Nat.div_mul_le_self _ _
  have pHi : m*q < (h+1)*z := (Nat.div_lt_iff_lt_mul hz).mp (by omega)
  have leLow : (h*z/m)/w ≤ q/w := by
    apply Nat.div_le_div_right
    simpa [Nat.mul_comm m q, Nat.mul_div_cancel _ hm] using Nat.div_le_div_right (c := m) pLow
  have leHi : q/w ≤ min ((h+1)*z/m/w) (y/m/w) := by
    apply le_min <;> apply Nat.div_le_div_right <;> apply (Nat.le_div_iff_mul_le hm).mpr
    · simpa [Nat.mul_comm] using pHi.le
    · simpa [Nat.mul_comm] using hy.le
  unfold bucket at hbucket
  have ht := interval_sound hbucket leLow (i := q/w) (by omega)
  rw [hr] at ht
  simp only [candidate, Nat.div_add_mod' q w] at ht
  unfold IsDecimalPalindrome
  simpa [show m*q ≠ 0 by positivity, Nat.not_le.mpr hy, hp] using ht

def sieve (m y r inverse : ℕ) : Bool :=
  let lower := (Nat.digits 10 m).length-r
  let upper := (Nat.digits 10 y).length-r
  interval lower (upper+1-lower) fun g =>
    interval 0 (10^r) (bucket m y (10^r) inverse (10^g))

/-- Every rejected candidate belongs to a checked bucket. This verification works for
arbitrary positive m coprime to the decimal digit modulus, with a supplied inverse. -/
lemma sieve_sound {m y r inverse q : ℕ} (hm : 0 < m) (hq : 0 < q) (hy : m*q < y)
    (hinv : inverse*m % (10^r) = 1 % (10^r)) (hs : sieve m y r inverse = true) :
    ¬ IsDecimalPalindrome (m*q) := by
  intro hpal
  let g := (Nat.digits 10 (m*q)).length-r
  let h := m*q / 10^g
  have hl := Nat.le_length_digits_le 10 m (m*q) (by nlinarith)
  have hu := Nat.le_length_digits_le 10 (m*q) y hy.le
  have hlo : (Nat.digits 10 m).length-r ≤ g := by dsimp [g]; omega
  unfold sieve at hs
  have rows := interval_sound hs hlo (by dsimp [g]; omega)
  have hh : h < 10^r := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^g)).mpr
    rw [←pow_add]
    exact (Nat.lt_base_pow_length_digits (by decide : 1 < 10)).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [g]; omega))
  have hb := interval_sound rows (i := h) (Nat.zero_le _) (by simpa using hh)
  exact bucket_sound hm hq hy (by positivity) rfl (palindrome_mod hpal r) hinv hb hpal

def certificate (n y r inverse : ℕ) : Bool :=
  0 < y && (Nat.digits 10 y).reverse == Nat.digits 10 y && y % (2^n) == 0 &&
    inverse*3^n % (10^r) == 1 % (10^r) && sieve (3^n) y r inverse

theorem certified {n y r inverse : ℕ} (hc : certificate n y r inverse = true)
    (P : ℕ) (hp : 0 < P) (hpal : IsDecimalPalindrome P) (hd : 3^n ∣ P) :
    ∃ z, 0 < z ∧ IsDecimalPalindrome z ∧ 2^n ∣ z ∧ z ≤ P := by
  simp only [certificate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hy, hpy⟩, h2⟩, hinv⟩, hs⟩ := hc
  refine ⟨y, hy, hpy, Nat.dvd_of_mod_eq_zero h2, ?_⟩
  obtain ⟨q,rfl⟩ := hd
  by_contra! h
  exact sieve_sound (by positivity) (by by_contra! hn; simp [show q=0 by omega] at hp)
    h hinv hs hpal

end DecimalPowerSieve

namespace DecimalPowerSieve
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert41 : certificate 41 2513572368146418632753152 2 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert42 : certificate 42 2513572368146418632753152 2 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert43 : certificate 43 2513572368146418632753152 2 63 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert44 : certificate 44 293538150768959867051835392 3 521 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert45 : certificate 45 403419269233202332962914304 3 507 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert46 : certificate 46 403419269233202332962914304 2 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert47 : certificate 47 403419269233202332962914304 2 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert48 : certificate 48 23466250619419391491605266432 3 241 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert49 : certificate 49 23466250619419391491605266432 3 747 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert50 : certificate 50 23466250619419391491605266432 2 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert51 : certificate 51 848091478256951159652874190848 3 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert52 : certificate 52 4648704375073721273705734078464 3 361 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert53 : certificate 53 6758639255225509055225529368576 3 787 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert54 : certificate 54 6758639255225509055225529368576 3 929 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert55 : certificate 55 293939415571503777305175514939392 3 643 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert56 : certificate 56 293939415571503777305175514939392 3 881 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert57 : certificate 57 293939415571503777305175514939392 3 627 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert58 : certificate 58 23004583181322385658322318138540032 3 209 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert59 : certificate 59 23004583181322385658322318138540032 3 403 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cert60 : certificate 60 23004583181322385658322318138540032 3 801 = true := by decide +kernel
end DecimalPowerSieve

open DecimalPowerSieve in
theorem OMA.solution : OMA.R_oeis_a082613_R1_H1_R1.H2 := by
  intro n P hn hlo hP _ hpal hd
  interval_cases n
  · exact certified cert41 P hP hpal hd
  · exact certified cert42 P hP hpal hd
  · exact certified cert43 P hP hpal hd
  · exact certified cert44 P hP hpal hd
  · exact certified cert45 P hP hpal hd
  · exact certified cert46 P hP hpal hd
  · exact certified cert47 P hP hpal hd
  · exact certified cert48 P hP hpal hd
  · exact certified cert49 P hP hpal hd
  · exact certified cert50 P hP hpal hd
  · exact certified cert51 P hP hpal hd
  · exact certified cert52 P hP hpal hd
  · exact certified cert53 P hP hpal hd
  · exact certified cert54 P hP hpal hd
  · exact certified cert55 P hP hpal hd
  · exact certified cert56 P hP hpal hd
  · exact certified cert57 P hP hpal hd
  · exact certified cert58 P hP hpal hd
  · exact certified cert59 P hP hpal hd
  · exact certified cert60 P hP hpal hd
