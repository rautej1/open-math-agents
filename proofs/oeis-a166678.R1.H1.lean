import OMAReductions.R_oeis_a166678_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/- Shared modular exponentiation and Lucas soundness lemmas are adapted from
@mushfique-dgist's Apache-2.0 reduction, reductions/oeis-a005115.R1.H1.R1.lean
(upstream commit 4f5c101046a06827723df75e0d1c77857d04c799).
The prime offsets, factor witnesses and interval proof here were produced for A166678. -/
namespace PrimorialWindow
private def modPow (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := modPow (b * b % m) (e / 2) m
    if e % 2 = 0 then half else b * half % m

private lemma modPow_eq : ∀ (e b m : ℕ), modPow b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro b m
    cases e with
    | zero => simp [modPow]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
      have hrec := ih ((k + 1) / 2) hlt (b * b % m) m
      unfold modPow
      rw [if_neg (Nat.succ_ne_zero k)]
      dsimp only
      rw [hrec, ← Nat.pow_mod (b * b) ((k + 1) / 2) m, ← pow_two, ← pow_mul]
      split_ifs with heven
      · have hmul : 2 * ((k + 1) / 2) = k + 1 := by omega
        rw [hmul]
      · have hmul : 2 * ((k + 1) / 2) + 1 = k + 1 := by omega
        rw [Nat.mul_mod_mod, ← pow_succ', hmul]

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma zmod_pow_eq_one_iff {n g e : ℕ} (hn : 1 < n) :
    ((g : ZMod n) ^ e = 1) ↔ modPow g e n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [modPow_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  change g ^ e % n = 1 % n ↔ g ^ e % n = 1
  rw [Nat.mod_eq_of_lt hn]

private lemma checked_lucas_fast (n g : ℕ) (L : List ℕ) (hn : 1 < n)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : modPow g (n - 1) n = 1)
    (rest : ∀ q ∈ L, modPow g ((n - 1) / q) n ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) ((zmod_pow_eq_one_iff hn).mpr one)
  intro q hq dv
  have hmem := prime_mem_product hq L pr (fact ▸ dv)
  exact (mt (zmod_pow_eq_one_iff hn).mp) (rest q hmem)


private def fast : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k+1, b, e, m =>
      if e = 0 then 1 % m else
      ((fast k b (e/256) m)^256 * b^(e%256)) % m

private lemma fast_eq (k b e m : ℕ) (he : e < 256^k) : fast k b e m = modPow b e m := by
  rw [modPow_eq]
  induction k generalizing e with
  | zero =>
    have : e=0 := by simpa using he
    simp [this, fast]
  | succ k ih =>
    by_cases hz : e = 0
    · simp [fast, hz]
    rw [fast, if_neg hz, ih (e/256) (by rw [pow_succ] at he; omega)]
    have modid := ((Nat.mod_modEq (b^(e/256)) m).pow 256).mul_right (b^(e%256))
    have expid : (b^(e/256))^256 * b^(e%256) = b^e := by
      rw [←pow_mul, ←pow_add, Nat.div_add_mod' e 256]
    rw [expid] at modid
    exact modid

private abbrev Entry := {p : ℕ // p.Prime}

private def validEntry (p g : ℕ) (fs : List ℕ) : Bool :=
  1 < p && p < 256^10 && p-1 == fs.prod && fast 10 g (p-1) p == 1 &&
    fs.all fun r => fast 10 g ((p-1)/r) p != 1

private def makeEntry (p g : ℕ) (F : List Entry)
    (h : validEntry p g (F.map Subtype.val) = true) : Entry := ⟨p, by
  simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at h
  have size := h.1.1.1.2
  have one := h.1.2
  rw [fast_eq _ _ _ _ (by omega)] at one
  have primes : ∀ r ∈ F.map Subtype.val, Nat.Prime r := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    exact x.property
  refine checked_lucas_fast _ _ _ h.1.1.1.1 h.1.1.2 primes one ?_
  intro r hr
  have a := h.2 r hr
  rw [fast_eq _ _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at a
  exact a⟩

private lemma count_lower {m b : ℕ} {S : List ℕ} (hb : m ≤ b) (hd : S.Nodup)
    (h : ∀ p ∈ S, m < p ∧ p ≤ b ∧ p.Prime) :
    S.length ≤ b.primeCounting - m.primeCounting := by
  have sub : S.toFinset ⊆ b.primesLE \ m.primesLE := by
    intro p hp
    obtain ⟨lo,hi,prime⟩ := h p (List.mem_toFinset.mp hp)
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hi,prime⟩,fun a => (Nat.not_le.mpr lo) (Nat.mem_primesLE.mp a).1⟩
  have H := Finset.card_le_card sub
  simpa only [List.toFinset_card_of_nodup hd,Finset.card_sdiff_of_subset (Nat.primesLE_mono hb),
    Nat.primesLE_card_eq_primeCounting] using H

private def e0 : Entry := ⟨2,by norm_num⟩
private def e1 : Entry := ⟨3,by norm_num⟩
private def e2 : Entry := ⟨5,by norm_num⟩
private def e3 : Entry := ⟨7,by norm_num⟩
private def e4 : Entry := ⟨11,by norm_num⟩
private def e5 : Entry := ⟨13,by norm_num⟩
private def e6 : Entry := ⟨17,by norm_num⟩
private def e7 : Entry := ⟨19,by norm_num⟩
private def e8 : Entry := ⟨23,by norm_num⟩
private def e9 : Entry := ⟨29,by norm_num⟩
private def e10 : Entry := ⟨31,by norm_num⟩
private def e11 : Entry := ⟨37,by norm_num⟩
private def e12 : Entry := ⟨41,by norm_num⟩
private def e13 : Entry := ⟨43,by norm_num⟩
private def e14 : Entry := ⟨47,by norm_num⟩
private def e15 : Entry := ⟨53,by norm_num⟩
private def e16 : Entry := ⟨59,by norm_num⟩
private def e17 : Entry := ⟨61,by norm_num⟩
private def e18 : Entry := ⟨67,by norm_num⟩
private def e19 : Entry := ⟨71,by norm_num⟩
private def e20 : Entry := ⟨73,by norm_num⟩
private def e21 : Entry := ⟨79,by norm_num⟩
private def e22 : Entry := ⟨83,by norm_num⟩
private def e23 : Entry := ⟨89,by norm_num⟩
private def e24 : Entry := ⟨97,by norm_num⟩
private def e25 : Entry := ⟨101,by norm_num⟩
private def e26 : Entry := ⟨103,by norm_num⟩
private def e27 : Entry := ⟨107,by norm_num⟩
private def e28 : Entry := ⟨109,by norm_num⟩
private def e29 : Entry := ⟨113,by norm_num⟩
private def e30 : Entry := ⟨127,by norm_num⟩
private def e31 : Entry := ⟨131,by norm_num⟩
private def e32 : Entry := ⟨137,by norm_num⟩
private def e33 : Entry := ⟨139,by norm_num⟩
private def e34 : Entry := ⟨149,by norm_num⟩
private def e35 : Entry := ⟨151,by norm_num⟩
private def e36 : Entry := ⟨157,by norm_num⟩
private def e37 : Entry := ⟨163,by norm_num⟩
private def e38 : Entry := ⟨167,by norm_num⟩
private def e39 : Entry := ⟨173,by norm_num⟩
private def e40 : Entry := ⟨179,by norm_num⟩
private def e41 : Entry := ⟨181,by norm_num⟩
private def e42 : Entry := ⟨191,by norm_num⟩
private def e43 : Entry := ⟨193,by norm_num⟩
private def e44 : Entry := ⟨199,by norm_num⟩
private def e45 : Entry := ⟨211,by norm_num⟩
private def e46 : Entry := ⟨223,by norm_num⟩
private def e47 : Entry := ⟨227,by norm_num⟩
private def e48 : Entry := ⟨229,by norm_num⟩
private def e49 : Entry := ⟨233,by norm_num⟩
private def e50 : Entry := ⟨239,by norm_num⟩
private def e51 : Entry := ⟨241,by norm_num⟩
private def e52 : Entry := ⟨263,by norm_num⟩
private def e53 : Entry := ⟨269,by norm_num⟩
private def e54 : Entry := ⟨271,by norm_num⟩
private def e55 : Entry := ⟨277,by norm_num⟩
private def e56 : Entry := ⟨307,by norm_num⟩
private def e57 : Entry := ⟨311,by norm_num⟩
private def e58 : Entry := ⟨313,by norm_num⟩
private def e59 : Entry := ⟨317,by norm_num⟩
private def e60 : Entry := ⟨331,by norm_num⟩
private def e61 : Entry := ⟨337,by norm_num⟩
private def e62 : Entry := ⟨367,by norm_num⟩
private def e63 : Entry := ⟨373,by norm_num⟩
private def e64 : Entry := ⟨379,by norm_num⟩
private def e65 : Entry := ⟨389,by norm_num⟩
private def e66 : Entry := ⟨397,by norm_num⟩
private def e67 : Entry := ⟨401,by norm_num⟩
private def e68 : Entry := ⟨419,by norm_num⟩
private def e69 : Entry := ⟨421,by norm_num⟩
private def e70 : Entry := ⟨431,by norm_num⟩
private def e71 : Entry := ⟨433,by norm_num⟩
private def e72 : Entry := ⟨439,by norm_num⟩
private def e73 : Entry := ⟨457,by norm_num⟩
private def e74 : Entry := ⟨461,by norm_num⟩
private def e75 : Entry := ⟨463,by norm_num⟩
private def e76 : Entry := ⟨467,by norm_num⟩
private def e77 : Entry := ⟨479,by norm_num⟩
private def e78 : Entry := ⟨487,by norm_num⟩
private def e79 : Entry := ⟨491,by norm_num⟩
private def e80 : Entry := ⟨499,by norm_num⟩
private def e81 : Entry := ⟨503,by norm_num⟩
private def e82 : Entry := ⟨509,by norm_num⟩
private def e83 : Entry := ⟨521,by norm_num⟩
private def e84 : Entry := ⟨523,by norm_num⟩
private def e85 : Entry := ⟨541,by norm_num⟩
private def e86 : Entry := ⟨547,by norm_num⟩
private def e87 : Entry := ⟨557,by norm_num⟩
private def e88 : Entry := ⟨563,by norm_num⟩
private def e89 : Entry := ⟨571,by norm_num⟩
private def e90 : Entry := ⟨587,by norm_num⟩
private def e91 : Entry := ⟨593,by norm_num⟩
private def e92 : Entry := ⟨599,by norm_num⟩
private def e93 : Entry := ⟨613,by norm_num⟩
private def e94 : Entry := ⟨619,by norm_num⟩
private def e95 : Entry := ⟨631,by norm_num⟩
private def e96 : Entry := ⟨653,by norm_num⟩
private def e97 : Entry := ⟨691,by norm_num⟩
private def e98 : Entry := ⟨701,by norm_num⟩
private def e99 : Entry := ⟨709,by norm_num⟩
private def e100 : Entry := ⟨727,by norm_num⟩
private def e101 : Entry := ⟨733,by norm_num⟩
private def e102 : Entry := ⟨739,by norm_num⟩
private def e103 : Entry := ⟨751,by norm_num⟩
private def e104 : Entry := ⟨757,by norm_num⟩
private def e105 : Entry := ⟨773,by norm_num⟩
private def e106 : Entry := ⟨787,by norm_num⟩
private def e107 : Entry := ⟨797,by norm_num⟩
private def e108 : Entry := ⟨809,by norm_num⟩
private def e109 : Entry := ⟨811,by norm_num⟩
private def e110 : Entry := ⟨823,by norm_num⟩
private def e111 : Entry := ⟨839,by norm_num⟩
private def e112 : Entry := ⟨877,by norm_num⟩
private def e113 : Entry := ⟨881,by norm_num⟩
private def e114 : Entry := ⟨883,by norm_num⟩
private def e115 : Entry := ⟨907,by norm_num⟩
private def e116 : Entry := ⟨953,by norm_num⟩
private def e117 : Entry := ⟨967,by norm_num⟩
private def e118 : Entry := ⟨971,by norm_num⟩
private def e119 : Entry := ⟨977,by norm_num⟩
private def e120 : Entry := ⟨983,by norm_num⟩
private def e121 : Entry := ⟨991,by norm_num⟩
private def e122 : Entry := ⟨997,by norm_num⟩
set_option maxRecDepth 8192 in
private def e123 : Entry := ⟨1009,by norm_num⟩
set_option maxRecDepth 8192 in
private def e124 : Entry := ⟨1013,by norm_num⟩
set_option maxRecDepth 8192 in
private def e125 : Entry := ⟨1021,by norm_num⟩
set_option maxRecDepth 8192 in
private def e126 : Entry := ⟨1033,by norm_num⟩
set_option maxRecDepth 8192 in
private def e127 : Entry := ⟨1049,by norm_num⟩
set_option maxRecDepth 8192 in
private def e128 : Entry := ⟨1091,by norm_num⟩
set_option maxRecDepth 8192 in
private def e129 : Entry := ⟨1103,by norm_num⟩
set_option maxRecDepth 8192 in
private def e130 : Entry := ⟨1117,by norm_num⟩
set_option maxRecDepth 8192 in
private def e131 : Entry := ⟨1171,by norm_num⟩
set_option maxRecDepth 8192 in
private def e132 : Entry := ⟨1193,by norm_num⟩
set_option maxRecDepth 8192 in
private def e133 : Entry := ⟨1223,by norm_num⟩
set_option maxRecDepth 8192 in
private def e134 : Entry := ⟨1237,by norm_num⟩
set_option maxRecDepth 8192 in
private def e135 : Entry := ⟨1279,by norm_num⟩
set_option maxRecDepth 8192 in
private def e136 : Entry := ⟨1303,by norm_num⟩
set_option maxRecDepth 8192 in
private def e137 : Entry := ⟨1307,by norm_num⟩
set_option maxRecDepth 8192 in
private def e138 : Entry := ⟨1367,by norm_num⟩
set_option maxRecDepth 8192 in
private def e139 : Entry := ⟨1427,by norm_num⟩
set_option maxRecDepth 8192 in
private def e140 : Entry := ⟨1439,by norm_num⟩
set_option maxRecDepth 8192 in
private def e141 : Entry := ⟨1447,by norm_num⟩
set_option maxRecDepth 8192 in
private def e142 : Entry := ⟨1459,by norm_num⟩
set_option maxRecDepth 8192 in
private def e143 : Entry := ⟨1483,by norm_num⟩
set_option maxRecDepth 8192 in
private def e144 : Entry := ⟨1549,by norm_num⟩
set_option maxRecDepth 8192 in
private def e145 : Entry := ⟨1559,by norm_num⟩
set_option maxRecDepth 8192 in
private def e146 : Entry := ⟨1567,by norm_num⟩
set_option maxRecDepth 8192 in
private def e147 : Entry := ⟨1621,by norm_num⟩
set_option maxRecDepth 8192 in
private def e148 : Entry := ⟨1663,by norm_num⟩
set_option maxRecDepth 8192 in
private def e149 : Entry := ⟨1669,by norm_num⟩
set_option maxRecDepth 8192 in
private def e150 : Entry := ⟨1697,by norm_num⟩
set_option maxRecDepth 8192 in
private def e151 : Entry := ⟨1699,by norm_num⟩
set_option maxRecDepth 8192 in
private def e152 : Entry := ⟨1753,by norm_num⟩
set_option maxRecDepth 8192 in
private def e153 : Entry := ⟨1759,by norm_num⟩
set_option maxRecDepth 8192 in
private def e154 : Entry := ⟨1789,by norm_num⟩
set_option maxRecDepth 8192 in
private def e155 : Entry := ⟨1831,by norm_num⟩
set_option maxRecDepth 8192 in
private def e156 : Entry := ⟨1871,by norm_num⟩
set_option maxRecDepth 8192 in
private def e157 : Entry := ⟨1913,by norm_num⟩
set_option maxRecDepth 8192 in
private def e158 : Entry := ⟨1951,by norm_num⟩
set_option maxRecDepth 8192 in
private def e159 : Entry := ⟨1979,by norm_num⟩
set_option maxRecDepth 8192 in
private def e160 : Entry := ⟨2017,by norm_num⟩
set_option maxRecDepth 8192 in
private def e161 : Entry := ⟨2087,by norm_num⟩
set_option maxRecDepth 8192 in
private def e162 : Entry := ⟨2089,by norm_num⟩
set_option maxRecDepth 8192 in
private def e163 : Entry := ⟨2141,by norm_num⟩
set_option maxRecDepth 8192 in
private def e164 : Entry := ⟨2143,by norm_num⟩
set_option maxRecDepth 8192 in
private def e165 : Entry := ⟨2207,by norm_num⟩
set_option maxRecDepth 8192 in
private def e166 : Entry := ⟨2237,by norm_num⟩
set_option maxRecDepth 8192 in
private def e167 : Entry := ⟨2239,by norm_num⟩
set_option maxRecDepth 8192 in
private def e168 : Entry := ⟨2251,by norm_num⟩
set_option maxRecDepth 8192 in
private def e169 : Entry := ⟨2267,by norm_num⟩
set_option maxRecDepth 8192 in
private def e170 : Entry := ⟨2297,by norm_num⟩
set_option maxRecDepth 8192 in
private def e171 : Entry := ⟨2309,by norm_num⟩
set_option maxRecDepth 8192 in
private def e172 : Entry := ⟨2311,by norm_num⟩
set_option maxRecDepth 8192 in
private def e173 : Entry := ⟨2333,by norm_num⟩
set_option maxRecDepth 8192 in
private def e174 : Entry := ⟨2339,by norm_num⟩
set_option maxRecDepth 8192 in
private def e175 : Entry := ⟨2341,by norm_num⟩
set_option maxRecDepth 8192 in
private def e176 : Entry := ⟨2347,by norm_num⟩
set_option maxRecDepth 8192 in
private def e177 : Entry := ⟨2357,by norm_num⟩
set_option maxRecDepth 8192 in
private def e178 : Entry := ⟨2377,by norm_num⟩
set_option maxRecDepth 8192 in
private def e179 : Entry := ⟨2383,by norm_num⟩
set_option maxRecDepth 8192 in
private def e180 : Entry := ⟨2477,by norm_num⟩
set_option maxRecDepth 8192 in
private def e181 : Entry := ⟨2521,by norm_num⟩
set_option maxRecDepth 8192 in
private def e182 : Entry := ⟨2551,by norm_num⟩
set_option maxRecDepth 8192 in
private def e183 : Entry := ⟨2617,by norm_num⟩
set_option maxRecDepth 8192 in
private def e184 : Entry := ⟨2659,by norm_num⟩
set_option maxRecDepth 8192 in
private def e185 : Entry := ⟨2677,by norm_num⟩
set_option maxRecDepth 8192 in
private def e186 : Entry := ⟨2699,by norm_num⟩
set_option maxRecDepth 8192 in
private def e187 : Entry := ⟨2707,by norm_num⟩
set_option maxRecDepth 8192 in
private def e188 : Entry := ⟨2711,by norm_num⟩
set_option maxRecDepth 8192 in
private def e189 : Entry := ⟨2713,by norm_num⟩
set_option maxRecDepth 8192 in
private def e190 : Entry := ⟨2719,by norm_num⟩
set_option maxRecDepth 8192 in
private def e191 : Entry := ⟨2797,by norm_num⟩
set_option maxRecDepth 8192 in
private def e192 : Entry := ⟨2851,by norm_num⟩
set_option maxRecDepth 8192 in
private def e193 : Entry := ⟨2897,by norm_num⟩
set_option maxRecDepth 8192 in
private def e194 : Entry := ⟨2957,by norm_num⟩
set_option maxRecDepth 8192 in
private def e195 : Entry := ⟨3119,by norm_num⟩
set_option maxRecDepth 8192 in
private def e196 : Entry := ⟨3169,by norm_num⟩
set_option maxRecDepth 8192 in
private def e197 : Entry := ⟨3209,by norm_num⟩
set_option maxRecDepth 8192 in
private def e198 : Entry := ⟨3251,by norm_num⟩
set_option maxRecDepth 8192 in
private def e199 : Entry := ⟨3271,by norm_num⟩
set_option maxRecDepth 8192 in
private def e200 : Entry := ⟨3307,by norm_num⟩
set_option maxRecDepth 8192 in
private def e201 : Entry := ⟨3359,by norm_num⟩
set_option maxRecDepth 8192 in
private def e202 : Entry := ⟨3499,by norm_num⟩
set_option maxRecDepth 8192 in
private def e203 : Entry := ⟨3547,by norm_num⟩
set_option maxRecDepth 8192 in
private def e204 : Entry := ⟨3581,by norm_num⟩
set_option maxRecDepth 8192 in
private def e205 : Entry := ⟨3583,by norm_num⟩
set_option maxRecDepth 8192 in
private def e206 : Entry := ⟨3673,by norm_num⟩
set_option maxRecDepth 8192 in
private def e207 : Entry := ⟨3761,by norm_num⟩
set_option maxRecDepth 8192 in
private def e208 : Entry := ⟨3767,by norm_num⟩
set_option maxRecDepth 8192 in
private def e209 : Entry := ⟨3793,by norm_num⟩
set_option maxRecDepth 8192 in
private def e210 : Entry := ⟨3821,by norm_num⟩
set_option maxRecDepth 8192 in
private def e211 : Entry := ⟨3823,by norm_num⟩
set_option maxRecDepth 8192 in
private def e212 : Entry := ⟨3851,by norm_num⟩
set_option maxRecDepth 8192 in
private def e213 : Entry := ⟨3943,by norm_num⟩
set_option maxRecDepth 8192 in
private def e214 : Entry := ⟨4027,by norm_num⟩
set_option maxRecDepth 8192 in
private def e215 : Entry := ⟨4051,by norm_num⟩
set_option maxRecDepth 8192 in
private def e216 : Entry := ⟨4073,by norm_num⟩
set_option maxRecDepth 8192 in
private def e217 : Entry := ⟨4079,by norm_num⟩
set_option maxRecDepth 8192 in
private def e218 : Entry := ⟨4093,by norm_num⟩
set_option maxRecDepth 8192 in
private def e219 : Entry := ⟨4139,by norm_num⟩
set_option maxRecDepth 8192 in
private def e220 : Entry := ⟨4211,by norm_num⟩
set_option maxRecDepth 8192 in
private def e221 : Entry := ⟨4229,by norm_num⟩
set_option maxRecDepth 8192 in
private def e222 : Entry := ⟨4243,by norm_num⟩
set_option maxRecDepth 8192 in
private def e223 : Entry := ⟨4253,by norm_num⟩
set_option maxRecDepth 8192 in
private def e224 : Entry := ⟨4261,by norm_num⟩
set_option maxRecDepth 8192 in
private def e225 : Entry := ⟨4273,by norm_num⟩
set_option maxRecDepth 8192 in
private def e226 : Entry := ⟨4483,by norm_num⟩
set_option maxRecDepth 8192 in
private def e227 : Entry := ⟨4507,by norm_num⟩
set_option maxRecDepth 8192 in
private def e228 : Entry := ⟨4597,by norm_num⟩
set_option maxRecDepth 8192 in
private def e229 : Entry := ⟨4903,by norm_num⟩
set_option maxRecDepth 8192 in
private def e230 : Entry := ⟨4909,by norm_num⟩
set_option maxRecDepth 8192 in
private def e231 : Entry := ⟨4937,by norm_num⟩
set_option maxRecDepth 8192 in
private def e232 : Entry := ⟨4951,by norm_num⟩
set_option maxRecDepth 8192 in
private def e233 : Entry := ⟨5009,by norm_num⟩
set_option maxRecDepth 8192 in
private def e234 : Entry := ⟨5101,by norm_num⟩
set_option maxRecDepth 8192 in
private def e235 : Entry := ⟨5197,by norm_num⟩
set_option maxRecDepth 8192 in
private def e236 : Entry := ⟨5261,by norm_num⟩
set_option maxRecDepth 8192 in
private def e237 : Entry := ⟨5309,by norm_num⟩
set_option maxRecDepth 8192 in
private def e238 : Entry := ⟨5503,by norm_num⟩
set_option maxRecDepth 8192 in
private def e239 : Entry := ⟨5563,by norm_num⟩
set_option maxRecDepth 8192 in
private def e240 : Entry := ⟨6101,by norm_num⟩
set_option maxRecDepth 8192 in
private def e241 : Entry := ⟨6143,by norm_num⟩
set_option maxRecDepth 8192 in
private def e242 : Entry := ⟨6553,by norm_num⟩
set_option maxRecDepth 8192 in
private def e243 : Entry := ⟨6599,by norm_num⟩
set_option maxRecDepth 8192 in
private def e244 : Entry := ⟨6607,by norm_num⟩
set_option maxRecDepth 8192 in
private def e245 : Entry := ⟨6653,by norm_num⟩
set_option maxRecDepth 8192 in
private def e246 : Entry := ⟨6661,by norm_num⟩
set_option maxRecDepth 8192 in
private def e247 : Entry := ⟨6703,by norm_num⟩
set_option maxRecDepth 8192 in
private def e248 : Entry := ⟨6763,by norm_num⟩
set_option maxRecDepth 8192 in
private def e249 : Entry := ⟨6833,by norm_num⟩
set_option maxRecDepth 8192 in
private def e250 : Entry := ⟨7039,by norm_num⟩
set_option maxRecDepth 8192 in
private def e251 : Entry := ⟨7333,by norm_num⟩
set_option maxRecDepth 8192 in
private def e252 : Entry := ⟨7489,by norm_num⟩
set_option maxRecDepth 8192 in
private def e253 : Entry := ⟨7559,by norm_num⟩
set_option maxRecDepth 8192 in
private def e254 : Entry := ⟨7621,by norm_num⟩
set_option maxRecDepth 8192 in
private def e255 : Entry := ⟨7717,by norm_num⟩
set_option maxRecDepth 8192 in
private def e256 : Entry := ⟨7727,by norm_num⟩
set_option maxRecDepth 8192 in
private def e257 : Entry := ⟨7933,by norm_num⟩
set_option maxRecDepth 8192 in
private def e258 : Entry := ⟨8081,by norm_num⟩
set_option maxRecDepth 8192 in
private def e259 : Entry := ⟨8123,by norm_num⟩
set_option maxRecDepth 8192 in
private def e260 : Entry := ⟨8147,by norm_num⟩
set_option maxRecDepth 8192 in
private def e261 : Entry := ⟨8219,by norm_num⟩
set_option maxRecDepth 8192 in
private def e262 : Entry := ⟨8273,by norm_num⟩
set_option maxRecDepth 8192 in
private def e263 : Entry := ⟨8389,by norm_num⟩
set_option maxRecDepth 8192 in
private def e264 : Entry := ⟨8461,by norm_num⟩
set_option maxRecDepth 8192 in
private def e265 : Entry := ⟨8581,by norm_num⟩
set_option maxRecDepth 8192 in
private def e266 : Entry := ⟨8623,by norm_num⟩
set_option maxRecDepth 8192 in
private def e267 : Entry := ⟨8951,by norm_num⟩
set_option maxRecDepth 8192 in
private def e268 : Entry := ⟨8999,by norm_num⟩
set_option maxRecDepth 8192 in
private def e269 : Entry := ⟨9007,by norm_num⟩
set_option maxRecDepth 8192 in
private def e270 : Entry := ⟨9029,by norm_num⟩
set_option maxRecDepth 8192 in
private def e271 : Entry := ⟨9151,by norm_num⟩
set_option maxRecDepth 8192 in
private def e272 : Entry := ⟨9497,by norm_num⟩
set_option maxRecDepth 8192 in
private def e273 : Entry := ⟨9901,by norm_num⟩
set_option maxRecDepth 8192 in
private def e274 := makeEntry 10037 2 [e0,e0,e5,e43] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e275 := makeEntry 10061 3 [e0,e0,e2,e81] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e276 := makeEntry 10211 6 [e0,e2,e125] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e277 := makeEntry 10789 2 [e0,e0,e1,e9,e10] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e278 := makeEntry 10853 2 [e0,e0,e189] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e279 := makeEntry 10993 7 [e0,e0,e0,e0,e1,e48] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e280 := makeEntry 11257 10 [e0,e0,e0,e1,e3,e18] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e281 := makeEntry 11261 2 [e0,e0,e2,e88] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e282 := makeEntry 11383 5 [e0,e1,e3,e54] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e283 := makeEntry 11801 3 [e0,e0,e0,e2,e2,e16] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e284 := makeEntry 11903 5 [e0,e4,e85] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e285 := makeEntry 12041 3 [e0,e0,e0,e2,e3,e13] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e286 := makeEntry 12071 11 [e0,e2,e6,e19] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e287 := makeEntry 12143 10 [e0,e5,e76] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e288 := makeEntry 12203 2 [e0,e240] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e289 := makeEntry 12473 3 [e0,e0,e0,e145] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e290 := makeEntry 13421 10 [e0,e0,e2,e4,e17] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e291 := makeEntry 13469 2 [e0,e0,e3,e5,e11] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e292 := makeEntry 13691 2 [e0,e2,e11,e11] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e293 := makeEntry 14249 3 [e0,e0,e0,e5,e32] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e294 := makeEntry 14293 6 [e0,e0,e1,e1,e66] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e295 := makeEntry 14831 11 [e0,e2,e143] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e296 := makeEntry 15149 2 [e0,e0,e3,e85] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e297 := makeEntry 15173 2 [e0,e0,e209] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e298 := makeEntry 15289 11 [e0,e0,e0,e1,e3,e3,e5] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e299 := makeEntry 15391 12 [e0,e1,e1,e1,e1,e2,e7] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e300 := makeEntry 15649 11 [e0,e0,e0,e0,e0,e1,e37] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e301 := makeEntry 15773 2 [e0,e0,e213] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e302 := makeEntry 17467 3 [e0,e1,e12,e19] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e303 := makeEntry 18059 2 [e0,e270] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e304 := makeEntry 19861 11 [e0,e0,e1,e2,e60] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e305 := makeEntry 19979 2 [e0,e3,e139] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e306 := makeEntry 20113 10 [e0,e0,e0,e0,e1,e68] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e307 := makeEntry 20123 2 [e0,e275] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e308 := makeEntry 20341 2 [e0,e0,e1,e1,e2,e29] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e309 := makeEntry 20399 7 [e0,e3,e10,e14] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e310 := makeEntry 21011 2 [e0,e2,e4,e42] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e311 := makeEntry 21013 2 [e0,e0,e1,e6,e26] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e312 := makeEntry 21521 3 [e0,e0,e0,e0,e2,e53] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e313 := makeEntry 21713 3 [e0,e0,e0,e0,e8,e16] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e314 := makeEntry 22013 2 [e0,e0,e238] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e315 := makeEntry 22067 2 [e0,e4,e6,e16] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e316 := makeEntry 22247 5 [e0,e3,e3,e47] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e317 := makeEntry 22391 13 [e0,e2,e167] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e318 := makeEntry 22453 5 [e0,e0,e1,e156] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e319 := makeEntry 23459 2 [e0,e11,e59] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e320 := makeEntry 23603 2 [e0,e283] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e321 := makeEntry 24083 2 [e0,e285] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e322 := makeEntry 24953 3 [e0,e0,e0,e195] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e323 := makeEntry 25411 7 [e0,e1,e2,e3,e4,e4] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e324 := makeEntry 25717 2 [e0,e0,e1,e164] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e325 := makeEntry 25841 3 [e0,e0,e0,e0,e2,e6,e7] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e326 := makeEntry 26263 3 [e0,e1,e1,e142] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e327 := makeEntry 26431 3 [e0,e1,e2,e113] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e328 := makeEntry 26861 2 [e0,e0,e2,e6,e21] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e329 := makeEntry 27143 5 [e0,e12,e60] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e330 := makeEntry 27337 5 [e0,e0,e0,e1,e6,e18] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e331 := makeEntry 27883 3 [e0,e1,e1,e144] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e332 := makeEntry 28793 3 [e0,e0,e0,e16,e17] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e333 := makeEntry 29363 2 [e0,e15,e55] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e334 := makeEntry 29947 3 [e0,e1,e3,e8,e10] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e335 := makeEntry 30047 5 [e0,e22,e41] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e336 := makeEntry 30059 2 [e0,e3,e7,e29] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e337 := makeEntry 30071 13 [e0,e2,e10,e24] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e338 := makeEntry 30089 3 [e0,e0,e0,e207] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e339 := makeEntry 30091 21 [e0,e1,e2,e6,e16] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e340 := makeEntry 30097 10 [e0,e0,e0,e0,e1,e1,e4,e7] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e341 := makeEntry 31547 2 [e0,e301] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e342 := makeEntry 31991 7 [e0,e2,e3,e73] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e343 := makeEntry 32027 2 [e0,e18,e50] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e344 := makeEntry 32971 11 [e0,e1,e2,e3,e36] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e345 := makeEntry 34213 2 [e0,e0,e1,e192] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e346 := makeEntry 34487 5 [e0,e13,e67] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e347 := makeEntry 39023 5 [e0,e28,e40] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e348 := makeEntry 39791 11 [e0,e2,e8,e39] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e349 := makeEntry 40343 5 [e0,e8,e112] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e350 := makeEntry 41539 3 [e0,e1,e3,e8,e13] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e351 := makeEntry 42391 6 [e0,e1,e1,e1,e2,e36] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e352 := makeEntry 42821 2 [e0,e0,e2,e163] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e353 := makeEntry 46411 3 [e0,e1,e2,e3,e5,e6] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e354 := makeEntry 46549 2 [e0,e0,e1,e1,e1,e70] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e355 := makeEntry 48883 2 [e0,e1,e260] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e356 := makeEntry 49117 2 [e0,e0,e1,e218] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e357 := makeEntry 50047 6 [e0,e1,e7,e72] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e358 := makeEntry 50971 2 [e0,e1,e2,e151] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e359 := makeEntry 51683 2 [e0,e325] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e360 := makeEntry 52121 3 [e0,e0,e0,e2,e136] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e361 := makeEntry 54401 3 [e0,e0,e0,e0,e0,e0,e0,e2,e2,e6] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e362 := makeEntry 57329 3 [e0,e0,e0,e0,e205] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e363 := makeEntry 57331 2 [e0,e1,e1,e2,e3,e3,e5] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e364 := makeEntry 57587 2 [e0,e332] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e365 := makeEntry 57593 3 [e0,e0,e0,e8,e58] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e366 := makeEntry 57839 11 [e0,e4,e4,e50] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e367 := makeEntry 58943 5 [e0,e5,e169] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e368 := makeEntry 59407 3 [e0,e1,e273] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e369 := makeEntry 64817 3 [e0,e0,e0,e0,e215] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e370 := makeEntry 65539 2 [e0,e1,e1,e4,e60] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e371 := makeEntry 67807 3 [e0,e1,e1,e208] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e372 := makeEntry 67819 10 [e0,e1,e23,e30] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e373 := makeEntry 69119 13 [e0,e3,e231] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e374 := makeEntry 69763 2 [e0,e1,e3,e4,e35] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e375 := makeEntry 70141 10 [e0,e0,e1,e2,e3,e38] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e376 := makeEntry 70901 2 [e0,e0,e2,e2,e99] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e377 := makeEntry 72671 7 [e0,e2,e5,e5,e13] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e378 := makeEntry 73483 2 [e0,e1,e11,e60] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e379 := makeEntry 73607 5 [e0,e5,e7,e34] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e380 := makeEntry 74761 19 [e0,e0,e0,e1,e2,e3,e23] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e381 := makeEntry 75683 2 [e0,e21,e77] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e382 := makeEntry 77017 7 [e0,e0,e0,e1,e197] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e383 := makeEntry 77687 5 [e0,e3,e10,e40] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e384 := makeEntry 78049 7 [e0,e0,e0,e0,e0,e1,e1,e54] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e385 := makeEntry 78317 2 [e0,e0,e3,e191] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e386 := makeEntry 80687 5 [e0,e349] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e387 := makeEntry 80831 7 [e0,e2,e16,e32] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e388 := makeEntry 84221 2 [e0,e0,e2,e220] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e389 := makeEntry 85643 2 [e0,e352] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e390 := makeEntry 94651 2 [e0,e1,e2,e2,e95] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e391 := makeEntry 95083 2 [e0,e1,e5,e8,e15] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e392 := makeEntry 98369 3 [e0,e0,e0,e0,e0,e0,e9,e15] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e393 := makeEntry 99277 2 [e0,e0,e1,e262] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e394 := makeEntry 101533 5 [e0,e0,e1,e264] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e395 := makeEntry 103171 14 [e0,e1,e2,e7,e41] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e396 := makeEntry 104849 3 [e0,e0,e0,e0,e242] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e397 := makeEntry 106207 6 [e0,e1,e10,e89] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e398 := makeEntry 106411 2 [e0,e1,e2,e203] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e399 := makeEntry 107377 10 [e0,e0,e0,e0,e1,e166] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e400 := makeEntry 111533 2 [e0,e0,e331] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e401 := makeEntry 114659 2 [e0,e362] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e402 := makeEntry 115679 7 [e0,e366] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e403 := makeEntry 116243 6 [e0,e3,e7,e7,e8] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e404 := makeEntry 118463 5 [e0,e17,e118] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e405 := makeEntry 124489 11 [e0,e0,e0,e1,e1,e3,e5,e7] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e406 := makeEntry 130337 3 [e0,e0,e0,e0,e0,e216] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e407 := makeEntry 131543 5 [e0,e23,e102] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e408 := makeEntry 132403 3 [e0,e1,e315] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e409 := makeEntry 138239 17 [e0,e373] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e410 := makeEntry 141803 2 [e0,e376] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e411 := makeEntry 141937 7 [e0,e0,e0,e0,e1,e194] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e412 := makeEntry 143779 2 [e0,e1,e10,e105] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e413 := makeEntry 156421 7 [e0,e0,e1,e1,e2,e4,e21] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e414 := makeEntry 163193 3 [e0,e0,e0,e309] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e415 := makeEntry 164789 2 [e0,e0,e5,e196] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e416 := makeEntry 166703 5 [e0,e6,e229] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e417 := makeEntry 169649 3 [e0,e0,e0,e0,e8,e74] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e418 := makeEntry 170843 2 [e0,e3,e288] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e419 := makeEntry 192583 3 [e0,e1,e1,e5,e110] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e420 := makeEntry 199831 6 [e0,e1,e2,e246] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e421 := makeEntry 218657 3 [e0,e0,e0,e0,e0,e249] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e422 := makeEntry 231359 7 [e0,e402] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e423 := makeEntry 231379 2 [e0,e1,e3,e3,e106] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e424 := makeEntry 232487 5 [e0,e403] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e425 := makeEntry 242093 2 [e0,e0,e9,e161] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e426 := makeEntry 256721 3 [e0,e0,e0,e0,e2,e197] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e427 := makeEntry 268693 2 [e0,e0,e1,e317] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e428 := makeEntry 281683 2 [e0,e1,e1,e300] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e429 := makeEntry 305023 3 [e0,e1,e9,e152] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e430 := makeEntry 312383 5 [e0,e3,e15,e69] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e431 := makeEntry 332207 5 [e0,e3,e17,e65] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e432 := makeEntry 341687 5 [e0,e418] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e433 := makeEntry 342131 2 [e0,e2,e345] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e434 := makeEntry 366169 17 [e0,e0,e0,e1,e4,e7,e20] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e435 := makeEntry 388903 5 [e0,e1,e369] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e436 := makeEntry 429509 2 [e0,e0,e399] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e437 := makeEntry 436027 2 [e0,e1,e377] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e438 := makeEntry 455827 2 [e0,e1,e3,e278] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e439 := makeEntry 460189 6 [e0,e0,e1,e1,e1,e224] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e440 := makeEntry 464777 3 [e0,e0,e0,e5,e12,e28] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e441 := makeEntry 476863 5 [e0,e1,e7,e14,e23] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e442 := makeEntry 487649 3 [e0,e0,e0,e0,e0,e3,e3,e57] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e443 := makeEntry 491171 2 [e0,e2,e356] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e444 := makeEntry 500471 11 [e0,e2,e357] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e445 := makeEntry 510529 11 [e0,e0,e0,e0,e0,e0,e1,e184] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e446 := makeEntry 510551 41 [e0,e2,e2,e276] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e447 := makeEntry 510553 5 [e0,e0,e0,e1,e1,e3,e124] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e448 := makeEntry 510569 3 [e0,e0,e0,e7,e201] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e449 := makeEntry 510581 2 [e0,e0,e2,e3,e3,e83] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e450 := makeEntry 510583 3 [e0,e1,e13,e159] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e451 := makeEntry 510589 6 [e0,e0,e1,e1,e5,e128] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e452 := makeEntry 536281 13 [e0,e0,e0,e1,e2,e12,e28] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e453 := makeEntry 539141 2 [e0,e0,e2,e3,e212] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e454 := makeEntry 572321 3 [e0,e0,e0,e0,e0,e2,e3,e3,e20] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e455 := makeEntry 597559 3 [e0,e1,e5,e14,e37] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e456 := makeEntry 609199 6 [e0,e1,e394] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e457 := makeEntry 696497 3 [e0,e0,e0,e0,e25,e70] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e458 := makeEntry 703643 2 [e0,e12,e265] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e459 := makeEntry 760891 2 [e0,e1,e2,e5,e158] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e460 := makeEntry 821297 3 [e0,e0,e0,e0,e3,e251] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e461 := makeEntry 851573 2 [e0,e0,e13,e232] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e462 := makeEntry 931529 3 [e0,e0,e0,e5,e5,e5,e15] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e463 := makeEntry 946411 10 [e0,e1,e2,e341] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e464 := makeEntry 966997 2 [e0,e0,e1,e1,e328] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e465 := makeEntry 982343 5 [e0,e443] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e466 := makeEntry 1010899 2 [e0,e1,e1,e3,e19,e29] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e467 := makeEntry 1203193 5 [e0,e0,e0,e1,e1,e6,e120] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e468 := makeEntry 1280921 3 [e0,e0,e0,e2,e10,e126] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e469 := makeEntry 1457887 5 [e0,e1,e6,e294] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e470 := makeEntry 1534787 2 [e0,e4,e374] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e471 := makeEntry 1585603 2 [e0,e1,e1,e1,e333] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e472 := makeEntry 1602761 3 [e0,e0,e0,e2,e6,e177] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e473 := makeEntry 1616621 2 [e0,e0,e2,e387] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e474 := makeEntry 1616627 2 [e0,e4,e378] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e475 := makeEntry 1735967 5 [e0,e11,e319] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e476 := makeEntry 1825003 13 [e0,e1,e1,e15,e157] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e477 := makeEntry 2066017 10 [e0,e0,e0,e0,e0,e1,e312] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e478 := makeEntry 2170897 5 [e0,e0,e0,e0,e1,e3,e3,e5,e19] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e479 := makeEntry 2269849 19 [e0,e0,e0,e1,e3,e16,e48] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e480 := makeEntry 2286301 6 [e0,e0,e1,e2,e2,e254] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e481 := makeEntry 2337317 2 [e0,e0,e80,e131] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e482 := makeEntry 2390431 12 [e0,e1,e2,e3,e282] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e483 := makeEntry 2424937 13 [e0,e0,e0,e1,e8,e8,e42] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e484 := makeEntry 2602367 5 [e0,e5,e25,e121] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e485 := makeEntry 2675737 5 [e0,e0,e0,e1,e1,e3,e237] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e486 := makeEntry 2698331 2 [e0,e2,e22,e198] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e487 := makeEntry 2768677 2 [e0,e0,e1,e14,e230] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e488 := makeEntry 2909161 7 [e0,e0,e0,e1,e1,e2,e258] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e489 := makeEntry 3182923 3 [e0,e1,e1,e1,e367] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e490 := makeEntry 3216091 2 [e0,e1,e2,e8,e16,e21] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e491 := makeEntry 3227009 3 [e0,e0,e0,e0,e0,e0,e0,e6,e143] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e492 := makeEntry 3559961 3 [e0,e0,e0,e2,e17,e142] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e493 := makeEntry 3587657 3 [e0,e0,e0,e7,e320] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e494 := makeEntry 3776867 2 [e0,e68,e227] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e495 := makeEntry 3864347 2 [e0,e70,e226] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e496 := makeEntry 4131353 3 [e0,e0,e0,e8,e318] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e497 := makeEntry 4171423 10 [e0,e1,e10,e12,e86] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e498 := makeEntry 4286629 2 [e0,e0,e1,e1,e1,e7,e162] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e499 := makeEntry 4313129 3 [e0,e0,e0,e453] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e500 := makeEntry 4885523 2 [e0,e8,e397] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e501 := makeEntry 4945651 2 [e0,e1,e2,e2,e344] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e502 := makeEntry 4946399 17 [e0,e37,e297] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e503 := makeEntry 5784869 2 [e0,e0,e8,e47,e55] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e504 := makeEntry 6610561 42 [e0,e0,e0,e0,e0,e0,e0,e1,e2,e4,e58] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e505 := makeEntry 7090151 19 [e0,e2,e2,e410] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e506 := makeEntry 7302271 6 [e0,e1,e2,e7,e8,e87] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e507 := makeEntry 7915573 2 [e0,e0,e1,e1,e3,e25,e57] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e508 := makeEntry 8580497 3 [e0,e0,e0,e0,e452] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e509 := makeEntry 9027877 2 [e0,e0,e1,e4,e5,e236] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e510 := makeEntry 9513877 2 [e0,e0,e1,e71,e155] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e511 := makeEntry 9603119 11 [e0,e3,e3,e9,e10,e28] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e512 := makeEntry 9699713 5 [e0,e0,e0,e0,e0,e0,e0,e4,e22,e22] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e513 := makeEntry 9699727 3 [e0,e1,e473] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e514 := makeEntry 9699731 2 [e0,e2,e94,e146] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e515 := makeEntry 9699733 2 [e0,e0,e1,e1,e3,e17,e95] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e516 := makeEntry 9699749 2 [e0,e0,e483] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e517 := makeEntry 9699763 2 [e0,e1,e474] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e518 := makeEntry 9699769 17 [e0,e0,e0,e1,e1,e5,e13,e51] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e519 := makeEntry 9699773 2 [e0,e0,e11,e370] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e520 := makeEntry 9746587 3 [e0,e1,e1,e10,e302] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e521 := makeEntry 10371719 7 [e0,e3,e111,e114] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e522 := makeEntry 11887091 2 [e0,e2,e8,e359] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e523 := makeEntry 13042333 5 [e0,e0,e1,e1,e6,e25,e45] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e524 := makeEntry 14180303 5 [e0,e505] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e525 := makeEntry 15711923 2 [e0,e127,e252] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e526 := makeEntry 15922201 23 [e0,e0,e0,e1,e2,e2,e3,e6,e46] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e527 := makeEntry 20590027 5 [e0,e1,e6,e61,e92] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e528 := makeEntry 22309297 5 [e0,e0,e0,e0,e1,e440] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e529 := makeEntry 24139523 2 [e0,e4,e53,e217] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e530 := makeEntry 26263751 13 [e0,e2,e2,e2,e2,e310] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e531 := makeEntry 27334961 3 [e0,e0,e0,e0,e2,e432] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e532 := makeEntry 28616051 2 [e0,e2,e2,e454] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e533 := makeEntry 30046229 2 [e0,e0,e21,e391] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e534 := makeEntry 31242539 2 [e0,e206,e223] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e535 := makeEntry 31478081 3 [e0,e0,e0,e0,e0,e0,e2,e392] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e536 := makeEntry 32237047 5 [e0,e1,e1,e23,e307] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e537 := makeEntry 34909933 5 [e0,e0,e1,e488] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e538 := makeEntry 37182163 2 [e0,e1,e6,e6,e12,e84] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e539 := makeEntry 38986349 2 [e0,e0,e520] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e540 := makeEntry 40598401 19 [e0,e0,e0,e0,e0,e0,e0,e1,e2,e2,e221] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e541 := makeEntry 42644333 2 [e0,e0,e79,e313] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e542 := makeEntry 46935799 6 [e0,e1,e3,e5,e10,e14,e16] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e543 := makeEntry 49278421 7 [e0,e0,e1,e1,e2,e8,e284] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e544 := makeEntry 58190053 2 [e0,e0,e1,e20,e41,e62] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e545 := makeEntry 61810033 5 [e0,e0,e0,e0,e1,e10,e350] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e546 := makeEntry 62956163 2 [e0,e535] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e547 := makeEntry 64910711 29 [e0,e2,e17,e398] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e548 := makeEntry 64972423 6 [e0,e1,e1,e1,e467] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e549 := makeEntry 70934989 6 [e0,e0,e1,e15,e400] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e550 := makeEntry 76067701 6 [e0,e0,e1,e2,e2,e47,e130] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e551 := makeEntry 84091771 7 [e0,e1,e1,e1,e1,e2,e3,e295] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e552 := makeEntry 90183311 7 [e0,e2,e3,e7,e371] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e553 := makeEntry 98507117 2 [e0,e0,e59,e383] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e554 := makeEntry 126238661 7 [e0,e0,e2,e7,e431] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e555 := makeEntry 128010851 2 [e0,e2,e2,e4,e6,e292] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e556 := makeEntry 130423331 6 [e0,e2,e523] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e557 := makeEntry 139883981 2 [e0,e0,e2,e17,e401] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e558 := makeEntry 142645093 2 [e0,e0,e1,e522] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e559 := makeEntry 171696307 2 [e0,e1,e532] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e560 := makeEntry 180366623 5 [e0,e552] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e561 := makeEntry 187743197 2 [e0,e0,e542] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e562 := makeEntry 211238971 2 [e0,e1,e2,e12,e52,e96] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e563 := makeEntry 223092907 2 [e0,e1,e11,e52,e210] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e564 := makeEntry 223092917 2 [e0,e0,e8,e28,e316] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e565 := makeEntry 223092923 5 [e0,e5,e508] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e566 := makeEntry 223092937 5 [e0,e0,e0,e1,e1,e4,e428] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e567 := makeEntry 223092949 6 [e0,e0,e1,e5,e101,e158] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e568 := makeEntry 223092971 2 [e0,e2,e528] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e569 := makeEntry 223092979 2 [e0,e1,e538] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e570 := makeEntry 223093001 3 [e0,e0,e0,e2,e2,e2,e5,e31,e31] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e571 := makeEntry 223093063 3 [e0,e1,e1,e1,e496] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e572 := makeEntry 232344649 7 [e0,e0,e0,e1,e1,e491] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e573 := makeEntry 283739957 2 [e0,e0,e549] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e574 := makeEntry 305594881 19 [e0,e0,e0,e0,e0,e0,e0,e0,e0,e1,e2,e348] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e575 := makeEntry 319583899 2 [e0,e1,e1,e10,e75,e134] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e576 := makeEntry 325399579 3 [e0,e1,e3,e21,e25,e118] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e577 := makeEntry 353192101 13 [e0,e0,e1,e2,e2,e76,e181] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e578 := makeEntry 385819123 3 [e0,e1,e5,e502] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e579 := makeEntry 479896181 3 [e0,e0,e2,e132,e306] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e580 := makeEntry 518642587 5 [e0,e1,e1,e3,e4,e10,e286] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e581 := makeEntry 546699221 2 [e0,e0,e2,e531] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e582 := makeEntry 557112473 3 [e0,e0,e0,e3,e13,e422] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e583 := makeEntry 616401859 2 [e0,e1,e165,e354] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e584 := makeEntry 685359617 3 [e0,e0,e0,e0,e0,e0,e0,e0,e0,e18,e305] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e585 := makeEntry 698280637 2 [e0,e0,e1,e544] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e586 := makeEntry 762298169 3 [e0,e0,e0,e24,e465] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e587 := makeEntry 912253487 5 [e0,e43,e87,e222] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e588 := makeEntry 959792363 2 [e0,e579] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e589 := makeEntry 1136755229 10 [e0,e0,e3,e540] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e590 := makeEntry 1265200439 29 [e0,e13,e13,e433] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e591 := makeEntry 1301598317 2 [e0,e0,e576] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e592 := makeEntry 1421337641 3 [e0,e0,e0,e2,e19,e444] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e593 := makeEntry 1938258409 7 [e0,e0,e0,e1,e17,e44,e245] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e594 := makeEntry 2234527553 3 [e0,e0,e0,e0,e0,e0,e12,e461] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e595 := makeEntry 2571288337 5 [e0,e0,e0,e0,e1,e1,e32,e406] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e596 := makeEntry 3234846701 3 [e0,e0,e2,e2,e6,e12,e353] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e597 := makeEntry 3280195327 6 [e0,e1,e581] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e598 := makeEntry 3858191231 11 [e0,e2,e578] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e599 := makeEntry 5996090743 3 [e0,e1,e10,e536] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e600 := makeEntry 6371318651 2 [e0,e2,e2,e6,e23,e388] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e601 := makeEntry 6469693291 3 [e0,e1,e1,e1,e2,e185,e267] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e602 := makeEntry 6469693319 11 [e0,e4,e12,e114,e259] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e603 := makeEntry 6469693327 3 [e0,e1,e1,e244,e361] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e604 := makeEntry 6469693331 2 [e0,e2,e235,e405] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e605 := makeEntry 6469693333 15 [e0,e0,e1,e6,e31,e425] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e606 := makeEntry 6469693381 6 [e0,e0,e1,e1,e2,e16,e456] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e607 := makeEntry 6469693403 2 [e0,e596] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e608 := makeEntry 6469693457 3 [e0,e0,e0,e0,e39,e481] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e609 := makeEntry 6469693469 2 [e0,e0,e3,e6,e153,e256] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e610 := makeEntry 6469693501 6 [e0,e0,e1,e2,e2,e2,e499] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e611 := makeEntry 7544949487 3 [e0,e1,e6,e8,e490] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e612 := makeEntry 8528518177 17 [e0,e0,e0,e0,e0,e1,e13,e477] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e613 := makeEntry 9116385919 6 [e0,e1,e57,e500] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e614 := makeEntry 12192593837 2 [e0,e0,e234,e455] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e615 := makeEntry 15388370183 5 [e0,e6,e12,e13,e426] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e616 := makeEntry 16792415741 2 [e0,e0,e2,e28,e118,e257] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e617 := makeEntry 16872382783 3 [e0,e1,e1,e1,e1,e1,e1,e116,e287] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e618 := makeEntry 16885865063 5 [e0,e4,e109,e463] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e619 := makeEntry 18771403501 2 [e0,e0,e1,e1,e2,e2,e2,e497] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e620 := makeEntry 18931878913 7 [e0,e0,e0,e0,e0,e0,e0,e0,e0,e0,e1,e6,e36,e171] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e621 := makeEntry 27689321399 11 [e0,e107,e168,e255] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e622 := makeEntry 28050296111 13 [e0,e2,e9,e15,e476] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e623 := makeEntry 33906754487 5 [e0,e4,e16,e38,e413] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e624 := makeEntry 35065535851 3 [e0,e1,e1,e1,e1,e2,e2,e17,e411] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e625 := makeEntry 39429660433 10 [e0,e0,e0,e0,e1,e56,e485] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e626 := makeEntry 44171060327 5 [e0,e296,e469] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e627 := makeEntry 44703241777 5 [e0,e0,e0,e0,e1,e1,e15,e16,e393] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e628 := makeEntry 46921316977 7 [e0,e0,e0,e0,e1,e1,e22,e43,e308] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e629 := makeEntry 46965163537 5 [e0,e0,e0,e0,e1,e1,e8,e524] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e630 := makeEntry 49838052697 5 [e0,e0,e0,e1,e272,e421] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e631 := makeEntry 55378642799 7 [e0,e621] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e632 := makeEntry 58940927063 5 [e0,e13,e584] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e633 := makeEntry 59969675231 7 [e0,e2,e13,e17,e480] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e634 := makeEntry 62765620871 7 [e0,e2,e7,e21,e44,e311] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e635 := makeEntry 63027866651 10 [e0,e2,e2,e3,e80,e82,e99] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e636 := makeEntry 80065858823 5 [e0,e31,e574] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e637 := makeEntry 82452645943 3 [e0,e1,e13,e575] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e638 := makeEntry 100280245067 2 [e0,e43,e63,e457] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e639 := makeEntry 100280245193 3 [e0,e0,e0,e23,e271,e299] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e640 := makeEntry 100294312403 2 [e0,e149,e533] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e641 := makeEntry 113591273479 3 [e0,e1,e620] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e642 := makeEntry 115949033359 3 [e0,e1,e6,e589] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e643 := makeEntry 123231616477 2 [e0,e0,e1,e190,e494] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e644 := makeEntry 135826010503 5 [e0,e1,e3,e3,e5,e100,e355] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e645 := makeEntry 169024459711 6 [e0,e1,e2,e18,e551] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e646 := makeEntry 200560490131 34 [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e647 := makeEntry 200560490197 2 [e0,e0,e1,e4,e57,e500] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e648 := makeEntry 200560490213 2 [e0,e0,e82,e553] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e649 := makeEntry 200560490219 2 [e0,e4,e613] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e650 := makeEntry 200560490239 3 [e0,e1,e412,e424] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e651 := makeEntry 200560490243 5 [e0,e3,e243,e478] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e652 := makeEntry 200560490261 3 [e0,e0,e2,e5,e269,e389] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e653 := makeEntry 200560490281 13 [e0,e0,e0,e1,e1,e2,e582] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e654 := makeEntry 200560490287 5 [e0,e1,e5,e595] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e655 := makeEntry 200560490359 3 [e0,e1,e7,e211,e439] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e656 := makeEntry 200560490387 2 [e0,e639] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e657 := makeEntry 297700844939 2 [e0,e3,e12,e580] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e658 := makeEntry 313997862259 2 [e0,e1,e1,e1,e1,e593] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e659 := makeEntry 316927357841 3 [e0,e0,e0,e0,e2,e90,e138,e231] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e660 := makeEntry 361012194373 2 [e0,e0,e1,e8,e46,e131,e233] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e661 := makeEntry 464092649303 5 [e0,e6,e6,e8,e537] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e662 := makeEntry 543304042013 2 [e0,e0,e644] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e663 := makeEntry 742073813491 2 [e0,e1,e2,e293,e475] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e664 := makeEntry 910928932717 2 [e0,e0,e1,e4,e360,e408] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e665 := makeEntry 1009810659997 5 [e0,e0,e1,e1,e622] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e666 := makeEntry 1248674256899 2 [e0,e486,e423] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e667 := makeEntry 1793141629889 3 [e0,e0,e0,e0,e0,e0,e3,e46,e140,e289] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e668 := makeEntry 2158908308317 2 [e0,e0,e1,e1,e633] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e669 := makeEntry 2194248192859 2 [e0,e1,e1,e33,e61,e484] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e670 := makeEntry 2218169096587 2 [e0,e1,e1,e643] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e671 := makeEntry 2644726849987 2 [e0,e1,e5,e623] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e672 := makeEntry 2682824023573 13 [e0,e0,e1,e3,e4,e8,e554] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e673 := makeEntry 2844210104947 2 [e0,e1,e1,e1,e3,e43,e539] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e674 := makeEntry 3060584171573 2 [e0,e0,e69,e89,e489] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e675 := makeEntry 6568898310907 2 [e0,e1,e58,e228,e459] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e676 := makeEntry 7420738134871 3 [e0,e1,e1,e2,e637] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e677 := makeEntry 7420738134911 19 [e0,e2,e663] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e678 := makeEntry 7420738134913 5 [e0,e0,e0,e0,e0,e0,e0,e1,e6,e589] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e679 := makeEntry 7420738134937 10 [e0,e0,e0,e1,e3,e626] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e680 := makeEntry 7420738134941 2 [e0,e0,e2,e5,e145,e187,e248] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e681 := makeEntry 7420738134959 7 [e0,e11,e638] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e682 := makeEntry 7420738134967 3 [e0,e1,e5,e29,e54,e137,e178] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e683 := makeEntry 7420738134977 3 [e0,e0,e0,e0,e0,e0,e642] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e684 := makeEntry 7420738134983 5 [e0,e22,e627] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e685 := makeEntry 7420738135039 3 [e0,e1,e7,e13,e48,e504] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e686 := makeEntry 7420738135049 3 [e0,e0,e0,e3,e6,e322,e430] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e687 := makeEntry 7420738135067 2 [e0,e18,e631] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e688 := makeEntry 7604670219149 2 [e0,e0,e420,e510] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e689 := makeEntry 7778098294691 2 [e0,e2,e61,e314,e396] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e690 := makeEntry 8451396209101 2 [e0,e0,e1,e2,e2,e5,e27,e107,e323] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e691 := makeEntry 11961132647281 7 [e0,e0,e0,e0,e1,e2,e630] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e692 := makeEntry 13861934492561 3 [e0,e0,e0,e0,e2,e3,e4,e65,e503] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e693 := makeEntry 14409678069659 2 [e0,e61,e78,e199,e290] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e694 := makeEntry 18689659045243 3 [e0,e1,e21,e625] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e695 := makeEntry 26028601215439 15 [e0,e1,e298,e573] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e696 := makeEntry 34061897954951 17 [e0,e2,e2,e23,e117,e507] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e697 := makeEntry 35152522537213 2 [e0,e0,e1,e1,e1,e48,e592] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e698 := makeEntry 43333650435329 3 [e0,e0,e0,e0,e0,e0,e0,e0,e4,e615] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e699 := makeEntry 50708377254607 6 [e0,e1,e690] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e700 := makeEntry 76062565881943 5 [e0,e1,e10,e304,e527] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e701 := makeEntry 109581697390651 2 [e0,e1,e2,e2,e6,e15,e30,e115,e250] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e702 := makeEntry 110318589037177 21 [e0,e0,e0,e1,e5,e9,e614] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e703 := makeEntry 135674580767923 2 [e0,e1,e1,e1,e3,e7,e16,e24,e133,e186] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e704 := makeEntry 146243896629431 17 [e0,e2,e49,e634] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e705 := makeEntry 171852929734067 2 [e0,e3,e3,e3,e429,e460] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e706 := makeEntry 201735492975227 2 [e0,e3,e693] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e707 := makeEntry 204418145807347 2 [e0,e1,e7,e667] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e708 := makeEntry 304250263527281 6 [e0,e0,e0,e0,e2,e3,e662] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e709 := makeEntry 304250263527317 2 [e0,e0,e92,e160,e546] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e710 := makeEntry 304250263527361 13 [e0,e0,e0,e0,e0,e0,e1,e2,e659] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e711 := makeEntry 304250263527401 3 [e0,e0,e0,e2,e2,e7,e636] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e712 := makeEntry 304250263527421 6 [e0,e0,e1,e1,e2,e3,e3,e73,e247,e281] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e713 := makeEntry 304250263527433 5 [e0,e0,e0,e1,e11,e41,e324,e379] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e714 := makeEntry 304250263527479 11 [e0,e38,e664] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e715 := makeEntry 304250263527481 11 [e0,e0,e0,e1,e2,e347,e548] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e716 := makeEntry 304250263527643 3 [e0,e1,e699] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e717 := makeEntry 304250263527653 2 [e0,e0,e5,e6,e427,e468] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e718 := makeEntry 304250263527659 6 [e0,e3,e20,e657] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e719 := makeEntry 304250263527733 2 [e0,e0,e1,e9,e291,e547] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e720 := makeEntry 304250263527773 2 [e0,e0,e700] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e721 := makeEntry 419234498907373 6 [e0,e0,e1,e1,e1,e1,e14,e43,e558] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e722 := makeEntry 695985789798751 7 [e0,e1,e2,e2,e2,e2,e4,e617] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e723 := makeEntry 962342517594701 2 [e0,e0,e2,e2,e4,e180,e577] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e724 := makeEntry 1607422611851611 10 [e0,e1,e2,e59,e645] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e725 := makeEntry 1727218490417111 23 [e0,e2,e122,e123,e559] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e726 := makeEntry 2114805871329659 2 [e0,e5,e109,e640] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e727 := makeEntry 2673433837341269 2 [e0,e0,e561,e492] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e728 := makeEntry 3014165600923979 2 [e0,e24,e214,e598] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e729 := makeEntry 4636285566536971 7 [e0,e1,e1,e1,e2,e11,e661] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e730 := makeEntry 5396797369498079 17 [e0,e495,e585] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e731 := makeEntry 6028331201847959 7 [e0,e728] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e732 := makeEntry 11811247572503569 13 [e0,e0,e0,e0,e1,e3,e697] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e733 := makeEntry 13082761331670077 2 [e0,e0,e8,e8,e170,e346,e384] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e734 := makeEntry 13082761331670097 10 [e0,e0,e0,e0,e1,e1,e4,e204,e334,e382] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e735 := makeEntry 13082761331670101 2 [e0,e0,e2,e2,e3,e694] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e736 := makeEntry 13082761331670109 2 [e0,e0,e1,e5,e23,e27,e303,e442] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e737 := makeEntry 13082761331670127 5 [e0,e1,e120,e670] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e738 := makeEntry 13082761331670179 2 [e0,e11,e493,e543] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e739 := makeEntry 13082761331670209 3 [e0,e0,e0,e0,e0,e0,e707] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e740 := makeEntry 13082761331670211 2 [e0,e1,e2,e97,e202,e560] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e741 := makeEntry 13082761331670263 5 [e0,e9,e9,e689] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e742 := makeEntry 13082761331670293 2 [e0,e0,e205,e363,e526] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e743 := makeEntry 13082761331670301 2 [e0,e0,e1,e2,e2,e37,e126,e200,e385] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e744 := makeEntry 13082761331670313 5 [e0,e0,e0,e1,e1,e321,e611] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e745 := makeEntry 13082761331670347 2 [e0,e364,e641] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e746 := makeEntry 13082761331670473 5 [e0,e0,e0,e5,e6,e98,e329,e435] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e747 := makeEntry 18379213003336631 17 [e0,e2,e25,e45,e66,e261,e327] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e748 := makeEntry 18761194065853831 7 [e0,e1,e2,e10,e108,e126,e529] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e749 := makeEntry 46464535039000391 19 [e0,e2,e5,e14,e688] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e750 := makeEntry 48117125879735051 2 [e0,e2,e2,e723] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e751 := makeEntry 74180569064591537 3 [e0,e0,e0,e0,e729] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e752 := makeEntry 101504616502501061 2 [e0,e0,e2,e7,e25,e671] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e753 := makeEntry 187294014236724397 5 [e0,e0,e1,e19,e39,e77,e239,e441] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e754 := makeEntry 258644114898333691 2 [e0,e1,e2,e466,e612] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e755 := makeEntry 440394033475541147 2 [e0,e20,e351,e437,e414] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e756 := makeEntry 614889782588491517 2 [e0,e0,e23,e725] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e757 := makeEntry 614889782588491519 3 [e0,e1,e534,e597] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e758 := makeEntry 614889782588491591 11 [e0,e1,e2,e372,e436,e458] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e759 := makeEntry 614889782588491651 2 [e0,e1,e1,e2,e2,e129,e417,e506] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e760 := makeEntry 614889782588491727 5 [e0,e154,e705] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e761 := makeEntry 614889782588491757 2 [e0,e0,e241,e404,e562] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e762 := makeEntry 614889782588491777 7 [e0,e0,e0,e0,e0,e0,e0,e0,e0,e0,e0,e1,e1,e31,e368,e498] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e763 := makeEntry 614889782588491819 2 [e0,e1,e6,e731] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e764 := makeEntry 614889782588491829 2 [e0,e0,e4,e7,e280,e462,e375] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e765 := makeEntry 614889782588491841 3 [e0,e0,e0,e0,e0,e0,e2,e13,e99,e635] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e766 := makeEntry 614889782588491853 2 [e0,e0,e5,e6,e59,e669] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e767 := makeEntry 614889782588491871 19 [e0,e2,e8,e727] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e768 := makeEntry 614889782588491897 5 [e0,e0,e0,e1,e30,e706] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e769 := makeEntry 614889782588491901 3 [e0,e0,e2,e2,e3,e24,e43,e628] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e770 := makeEntry 614889782588491931 2 [e0,e2,e5,e148,e673] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e771 := makeEntry 664395421615139129 3 [e0,e0,e0,e501,e616] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e772 := makeEntry 975582091424399213 2 [e0,e0,e5,e748] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e773 := makeEntry 1443513776392051531 2 [e0,e1,e2,e750] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e774 := makeEntry 2080909469863866493 5 [e0,e0,e1,e1,e150,e696] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e775 := makeEntry 5431526412865007467 2 [e0,e1,e4,e103,e701] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e776 := makeEntry 10682001945301181329 11 [e0,e0,e0,e0,e1,e1,e751] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e777 := makeEntry 19620003573002169791 11 [e0,e2,e40,e95,e193,e599] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e778 := makeEntry 32589158477190044789 2 [e0,e0,e9,e17,e18,e277,e600] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e779 := makeEntry 32589158477190044803 2 [e0,e1,e775] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e780 := makeEntry 32589158477190044879 7 [e0,e11,e755] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e781 := makeEntry 32589158477190044887 3 [e0,e1,e1,e1,e1,e5,e29,e93,e386,e487] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e782 := makeEntry 32589158477190044903 5 [e0,e13,e330,e692] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e783 := makeEntry 32589158477190044911 3 [e0,e1,e2,e17,e188,e675] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e784 := makeEntry 32589158477190044959 11 [e0,e1,e1,e7,e541,e594] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e785 := makeEntry 32589158477190044969 3 [e0,e0,e0,e3,e6,e342,e395,e521] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e786 := makeEntry 32589158477190045011 2 [e0,e2,e3,e3,e16,e266,e365,e479] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e787 := makeEntry 32589158477190045067 5 [e0,e1,e1,e3,e754] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e788 := makeEntry 32589158477190045079 3 [e0,e1,e9,e753] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e789 := makeEntry 32589158477190045109 2 [e0,e0,e1,e3,e3,e135,e698] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e790 := makeEntry 32589158477190045179 2 [e0,e3,e407,e409,e555] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e791 := makeEntry 32589158477190045191 19 [e0,e2,e8,e18,e726] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e792 := makeEntry 32589158477190045197 2 [e0,e0,e572,e624] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e793 := makeEntry 32589158477190045229 2 [e0,e0,e1,e1,e381,e691] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e794 := makeEntry 77367006173751300121 21 [e0,e0,e0,e1,e2,e225,e525,e511] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e795 := makeEntry 320460058359035439847 3 [e0,e1,e17,e587,e588] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e796 := makeEntry 1922760350154212639131 2 [e0,e1,e1,e2,e590,e618] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e797 := makeEntry 1922760350154212639159 11 [e0,e4,e253,e343,e660] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e798 := makeEntry 1922760350154212639171 2 [e0,e2,e44,e147,e464,e583] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e799 := makeEntry 1922760350154212639221 2 [e0,e0,e1,e1,e2,e776] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e800 := makeEntry 1922760350154212639243 2 [e0,e13,e415,e703] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e801 := makeEntry 1922760350154212639269 6 [e0,e0,e1,e4,e4,e33,e104,e263,e268,e416] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e802 := makeEntry 1922760350154212639293 2 [e0,e0,e1,e1,e11,e773] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e803 := makeEntry 1922760350154212639327 5 [e0,e141,e771] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e804 := makeEntry 1922760350154212639443 2 [e0,e1,e10,e17,e509,e619] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e805 := makeEntry 1922760350154212639453 2 [e0,e0,e23,e183,e471,e591] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e806 := makeEntry 1922760350154212639519 7 [e0,e3,e3,e777] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e807 := makeEntry 1922760350154212639533 2 [e0,e0,e1,e3,e4,e774] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e808 := makeEntry 1922760350154212639537 3 [e0,e0,e0,e0,e380,e724] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e809 := makeEntry 1922760350154212639669 2 [e0,e0,e5,e8,e279,e704] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e810 := makeEntry 1922760350154212639687 5 [e0,e3,e4,e17,e29,e111,e668] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e811 := makeEntry 1922760350154212639797 6 [e0,e0,e1,e1,e1,e4,e472,e665] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e812 := makeEntry 1922760350154212639933 2 [e0,e0,e20,e91,e219,e672] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e813 := makeEntry 117288381359406970983379 2 [e0,e1,e419,e752] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e814 := makeEntry 117288381359406970983437 2 [e0,e0,e64,e794] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e815 := makeEntry 117288381359406970983449 3 [e0,e0,e0,e62,e470,e695] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e816 := makeEntry 117288381359406970983509 3 [e0,e0,e3,e6,e18,e358,e390,e586] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e817 := makeEntry 117288381359406970983527 5 [e0,e629,e666] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e818 := makeEntry 117288381359406970983581 2 [e0,e0,e2,e10,e545,e674] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e819 := makeEntry 117288381359406970983583 5 [e0,e1,e1,e5,e39,e326,e702] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e820 := makeEntry 117288381359406970983713 5 [e0,e0,e0,e0,e0,e5,e6,e6,e772] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e821 := makeEntry 117288381359406970983719 7 [e0,e3,e438,e747] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e822 := makeEntry 117288381359406970983731 2 [e0,e2,e8,e20,e274,e722] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e823 := makeEntry 117288381359406970983733 2 [e0,e0,e1,e3,e4,e4,e119,e732] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e824 := makeEntry 117288381359406970983827 2 [e0,e557,e721] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e825 := makeEntry 117288381359406970983841 17 [e0,e0,e0,e0,e0,e1,e2,e7,e179,e730] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e826 := makeEntry 117288381359406970983857 3 [e0,e0,e0,e0,e40,e556,e658] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e827 := makeEntry 117288381359406970984003 2 [e0,e1,e17,e795] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e828 := makeEntry 117288381359406970984079 7 [e0,e182,e482,e434,e530] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e829 := makeEntry 117288381359406970984081 17 [e0,e0,e0,e0,e1,e2,e28,e550,e632] (by decide +kernel)
set_option maxRecDepth 8192 in
private def e830 := makeEntry 117288381359406970984097 3 [e0,e0,e0,e0,e0,e3,e16,e42,e749] (by decide +kernel)
private def rows : List (List Entry) := [
  [],
  [e1],
  [e3,e4],
  [e10,e11,e12],
  [e45,e46,e47,e48],
  [e172,e173,e174,e175,e176],
  [e335,e336,e337,e338,e339,e340],
  [e445,e446,e447,e448,e449,e450,e451],
  [e512,e513,e514,e515,e516,e517,e518,e519],
  [e563,e564,e565,e566,e567,e568,e569,e570,e571],
  [e601,e602,e603,e604,e605,e606,e607,e608,e609,e610],
  [e646,e647,e648,e649,e650,e651,e652,e653,e654,e655,e656],
  [e676,e677,e678,e679,e680,e681,e682,e683,e684,e685,e686,e687],
  [e708,e709,e710,e711,e712,e713,e714,e715,e716,e717,e718,e719,e720],
  [e733,e734,e735,e736,e737,e738,e739,e740,e741,e742,e743,e744,e745,e746],
  [e756,e757,e758,e759,e760,e761,e762,e763,e764,e765,e766,e767,e768,e769,e770],
  [e778,e779,e780,e781,e782,e783,e784,e785,e786,e787,e788,e789,e790,e791,e792,e793],
  [e796,e797,e798,e799,e800,e801,e802,e803,e804,e805,e806,e807,e808,e809,e810,e811,e812],
  [e813,e814,e815,e816,e817,e818,e819,e820,e821,e822,e823,e824,e825,e826,e827,e828,e829,e830]]
private def primorials : List ℕ := [1,2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130,7420738134810,304250263527210,13082761331670030,614889782588491410,32589158477190044730,1922760350154212639070,117288381359406970983270]
private def firstPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

private theorem first_correct {i : ℕ} (hi : i < 18) :
    Nat.nth Nat.Prime i = firstPrimes[i]?.getD 0 := by
  have check : ∀ j : Fin 18, let p := firstPrimes[j.val]?.getD 0
      Nat.Prime p ∧ Nat.count Nat.Prime p = j.val := by decide +kernel
  obtain ⟨hp,hc⟩ := check ⟨_,hi⟩
  have eq := Nat.nth_count hp
  rw [hc] at eq
  exact eq

private theorem primorial_correct {n : ℕ} (hn : n ≤ 18) :
    OMA.S_oeis_a166678.P n = primorials[n]?.getD 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have update : ∀ i : Fin 18, primorials[i.val]?.getD 0 * firstPrimes[i.val]?.getD 0 =
        primorials[i.val+1]?.getD 0 := by decide +kernel
    rw [OMA.S_oeis_a166678.P,Finset.prod_range_succ,←OMA.S_oeis_a166678.P,
      ih (by omega), first_correct (by omega)]
    exact update ⟨n,by omega⟩


private def row (n : ℕ) := ((rows[n]?).getD []).map Subtype.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem valid_rows : ∀ i : Fin 19,
    let m := primorials[i.val]?.getD 0
    let b := min (m+4*i.val^2) (m+1+Nat.sqrt (4*m))
    (row i).Nodup ∧ (row i).length = i.val ∧ ((row i).all fun p => m < p && p ≤ b) = true := by
  decide +kernel

/-- Every one of the first eighteen primorials has n succeeding primes before both
the conjectured endpoint and the substantially closer endpoint P(n)+4n². -/
theorem quadratic_window {n : ℕ} (hn : n ≤ 18) :
    let m := OMA.S_oeis_a166678.P n
    n ≤ (min (m+4*n^2) (m+1+Nat.sqrt (4*m))).primeCounting - m.primeCounting := by
  dsimp only
  rw [primorial_correct hn]
  obtain ⟨hd,len,hps⟩ := valid_rows ⟨n,by omega⟩
  rw [List.all_eq_true] at hps
  apply (show n = (row n).length from len.symm).le.trans
  apply count_lower (le_min (Nat.le_add_right _ _) (by omega)) hd
  intro p hp
  have h := hps p hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨h.1,h.2,x.property⟩

end PrimorialWindow

theorem OMA.solution : OMA.R_oeis_a166678_R1.H1 := by
  intro n _ hn
  have h := PrimorialWindow.quadratic_window hn
  exact h.trans (Nat.sub_le_sub_right (Nat.monotone_primeCounting (min_le_right _ _)) _)
