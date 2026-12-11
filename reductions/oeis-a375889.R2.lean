import OMAStatements.S_oeis_a375889

/-!
For the greedy sequence of Scott R. Shannon (https://oeis.org/A375889),
it suffices that two sparse families of binary masks recur. Original Lean
statement by @jarrettbranch.
-/
namespace OMA.R_oeis_a375889_R2
open OMA.S_oeis_a375889

/-- Arbitrarily late, some terms have a terminal zero below arbitrarily many ones. -/
def H1 : Prop := ∀ B : ℕ, ∃ k n : ℕ, B ≤ k ∧ B ≤ n ∧ a n = 2 * (2^k - 1)

/-- Arbitrarily late, all-one masks of factorially indexed lengths occur. -/
def H2 : Prop := ∀ B : ℕ, ∃ k n : ℕ, B ≤ k ∧ B ≤ n ∧ a n = 2^k.factorial - 1

section

private def Compatible (m x : ℕ) : Prop :=
  1 < Nat.gcd m x ∧ m &&& x = min m x

private theorem high_extension (L : List ℕ) (x : ℕ) (hx : 1 < x) :
    ∃ y : ℕ, 0 < y ∧ y ∉ L ∧ Compatible y x := by
  let k := x + L.sum + 1
  let d := 2^k
  have hb : k < d := Nat.lt_two_pow_self
  have hxlt : x < d := by dsimp [k] at hb; omega
  let y := x + d*x
  have hxy : x ≤ y := Nat.le_add_right _ _
  have hdy : d ≤ d*x := by simpa using Nat.mul_le_mul_left d (show 1 ≤ x by omega)
  have hmod : y % 2^k = x := by simp [y,d,Nat.add_mod,Nat.mod_eq_of_lt hxlt]
  have hxmask : x &&& (2^k - 1) = x := Nat.and_two_pow_sub_one_of_lt_two_pow hxlt
  have hbits : y &&& x = x := by
    calc
      y &&& x = y &&& ((2^k - 1) &&& x) := by rw [Nat.and_comm (2^k - 1),hxmask]
      _ = (y &&& (2^k - 1)) &&& x := (Nat.and_assoc ..).symm
      _ = x := by rw [Nat.and_two_pow_sub_one_eq_mod,hmod,Nat.and_self]
  refine ⟨y,by omega,?_,?_,by rwa [min_eq_right hxy]⟩
  · intro hm
    have := List.le_sum_of_mem hm
    dsimp [k] at hb
    dsimp [y] at *
    omega
  · have hd : x ∣ y := by exact dvd_add (dvd_refl x) (dvd_mul_left x d)
    rwa [Nat.gcd_eq_right hd]

private theorem pre_succ (n : ℕ) : pre (n+1) = pre n ++ [a n] := rfl
private theorem pre_len (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre_succ, ih]
private theorem in_pre {m n : ℕ} : m ∈ pre n ↔ ∃ j < n, a j = m := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre_succ,List.mem_append,ih]
    simp only [List.mem_singleton]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨n,by omega,h.symm⟩
    · rintro ⟨j,hj,h⟩
      by_cases hjn : j = n
      · subst j; exact Or.inr h.symm
      · exact Or.inl ⟨j,by omega,h⟩

private theorem next_eq {n : ℕ} (hn : 1 ≤ n) :
    a (n+1) = sInf {m : ℕ | 0 < m ∧ m ∉ pre (n+1) ∧ Compatible m (a n)} := by
  have h0 : pre (n+1) ≠ [] := by intro h; have := congrArg List.length h; simp [pre_len] at this
  have h1 : pre (n+1) ≠ [1] := by
    intro h; have := congrArg List.length h; simp [pre_len] at this; omega
  change next (pre (n+1)) = _
  rw [OMA.S_oeis_a375889.next, if_neg h0, if_neg h1]
  congr 1
  simp [pre_succ,Compatible]

private theorem a_zero : a 0 = 1 := by rfl
private theorem a_one : a 1 = 3 := by decide +kernel
private theorem good (n : ℕ) : 1 < a (n+1) ∧ a (n+1) ∉ pre (n+1) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have ex := high_extension (pre (n+2)) (a (n+1)) ih.1
    have h := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ pre (n+2) ∧ Compatible m (a (n+1))}) ex
    rw [← next_eq (by omega : 1 ≤ n+1)] at h
    obtain ⟨hp,hm,hg,_⟩ := h
    exact ⟨lt_of_lt_of_le hg (Nat.gcd_le_left _ hp), hm⟩

private theorem inj : Function.Injective a := by
  have fresh (n : ℕ) : a n ∉ pre n := by cases n with
    | zero => simp [pre]
    | succ n => exact (good n).2
  intro i j h
  by_contra ht
  rcases Nat.lt_or_gt_of_ne ht with hl | hl
  · exact fresh j (in_pre.mpr ⟨i,hl,h⟩)
  · exact fresh i (in_pre.mpr ⟨j,hl,h.symm⟩)

private theorem capture {m : ℕ} (hm : 0 < m)
    (freq : ∀ B : ℕ, ∃ n ≥ B, Compatible m (a n)) : ∃ n, a n = m := by
  obtain ⟨N,hN⟩ := (Filter.tendsto_atTop.1 inj.nat_tendsto_atTop (m+1)).exists_forall_of_atTop
  obtain ⟨n,hn,he⟩ := freq (max N 1)
  have hn1 : 1 ≤ n := (le_max_right ..).trans hn
  by_contra! h
  have hnot : m ∉ pre (n+1) := fun hi => by
    obtain ⟨j,_,hj⟩ := in_pre.mp hi
    exact h j hj
  have hle : a (n+1) ≤ m := by
    rw [next_eq hn1]
    exact Nat.sInf_le ⟨hm,hnot,he⟩
  have := hN (n+1) (by have := (le_max_left N 1).trans hn; omega)
  omega

private theorem even_ok {m k : ℕ} (hp : 0 < m) (hm : Even m) (hk : m ≤ k) :
    Compatible m (2 * (2^k - 1)) := by
  obtain ⟨u,hu⟩ := hm
  have he : m = u * 2 := by omega
  have hb : k < 2^k := Nat.lt_two_pow_self
  have hult : u < 2^k := by omega
  have hg : 2 ∣ Nat.gcd m (2 * (2^k - 1)) := Nat.dvd_gcd (by omega) (dvd_mul_right ..)
  have hand : (u <<< 1) &&& ((2^k - 1) <<< 1) = u <<< 1 := by
    rw [← Nat.shiftLeft_and_distrib,Nat.and_two_pow_sub_one_of_lt_two_pow hult]
  simp only [Nat.shiftLeft_eq,pow_one] at hand
  refine ⟨?_,?_⟩
  · exact lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp) hg)
  · rw [he,min_eq_left (by omega),Nat.mul_comm 2]
    exact hand

private theorem odd_ok {m k : ℕ} (hm : Odd m) (hm1 : 1 < m) (hk : m ≤ k) :
    Compatible m (2^k.factorial-1) := by
  have ht := Nat.dvd_factorial (Nat.totient_pos.mpr (by omega : 0 < m)) (m.totient_le.trans hk)
  obtain ⟨d,hd⟩ := ht
  have hmod := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)).pow d
  rw [← pow_mul,← hd,one_pow] at hmod
  have hdvd : m ∣ 2^k.factorial - 1 := (Nat.modEq_iff_dvd' (Nat.two_pow_pos k.factorial)).mp hmod.symm
  have hkl := Nat.self_le_factorial k
  have hp : k.factorial < 2^k.factorial := Nat.lt_two_pow_self
  refine ⟨?_,?_⟩
  · rwa [Nat.gcd_eq_left hdvd]
  · rw [Nat.and_two_pow_sub_one_of_lt_two_pow (by omega),min_eq_left (by omega)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375889.main := by
  intro evenMasks oddMasks
  refine ⟨?_,inj,?_⟩
  · intro n
    cases n with
    | zero => rw [a_zero]; decide
    | succ n => exact lt_trans Nat.zero_lt_one (good n).1
  · intro m hm
    by_cases h1 : m = 1
    · exact ⟨0,h1 ▸ a_zero⟩
    apply capture hm
    intro B
    rcases Nat.even_or_odd m with e | o
    · obtain ⟨k,n,hk,hn,han⟩ := evenMasks (max m B)
      refine ⟨n,(le_max_right ..).trans hn,han ▸ ?_⟩
      exact even_ok hm e ((le_max_left ..).trans hk)
    · obtain ⟨k,n,hk,hn,han⟩ := oddMasks (max m B)
      refine ⟨n,(le_max_right ..).trans hn,han ▸ ?_⟩
      exact odd_ok o (by omega) ((le_max_left ..).trans hk)


/-- Coverage forces arbitrarily late hits of any growing family. -/
private theorem late_hits (surj : ∀ m : ℕ, 0 < m → ∃ n, a n = m)
    (f : ℕ → ℕ) (grows : ∀ k, k ≤ f k) (B : ℕ) :
    ∃ k n, B ≤ k ∧ B ≤ n ∧ a n = f k := by
  let k := (pre B).sum + B + 1
  have hk := grows k
  have hkB : B ≤ k := by dsimp [k]; omega
  have hx : (pre B).sum < f k := lt_of_lt_of_le (by dsimp [k]; omega) hk
  obtain ⟨n,ha⟩ := surj (f k) (by omega)
  refine ⟨k,n,hkB,?_,ha⟩
  by_contra! h
  have hs := List.le_sum_of_mem (in_pre.mpr ⟨n,h,ha⟩)
  omega

/-- Both sparse mask conditions are necessary for the permutation conjecture. -/
theorem necessary_of_coverage (surj : ∀ m : ℕ, 0 < m → ∃ n, a n = m) : H1 ∧ H2 := by
  constructor
  · apply late_hits surj
    intro k
    have := @Nat.lt_two_pow_self k
    omega
  · apply late_hits surj
    intro k
    have := @Nat.lt_two_pow_self k.factorial
    have := Nat.self_le_factorial k
    omega


end
end OMA.R_oeis_a375889_R2
