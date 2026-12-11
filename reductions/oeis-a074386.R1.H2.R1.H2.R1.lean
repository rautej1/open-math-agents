import OMAReductions.R_oeis_a074386_R1_H2_R1

/-!
# Excluding seven-digit collisions between prime repunits

OEIS A074386 was proposed by Labos Elemer. This reduction of the
seven-and-longer child of @Guria (PR #168896) eliminates the shortest
remaining length.

For a seven-digit collision, the two square roots of one modulo the larger
prime lift to a congruence modulo its cube. Comparing squares bounds that
prime by sixteen times the cube of the smaller base. This leaves four possible
lengths for the other prime repunit. For lengths thirteen and nineteen we trap
a scaled larger base between consecutive integers. For seventeen, the lifted
square excludes a whole interval containing the larger base. For eleven, a
sixth root of one modulo the smaller prime bounds the search by two positive
integers whose product is at most 1450.

Bennett, Garbuz and Marten, *Goormaghtigh’s equation: small parameters*,
Theorem 4, covers the four fixed pairs in the literature. This file gives
direct elementary proofs of all four, including its finite certificates.
-/

namespace OMA.SevenRepunit
open Finset

theorem repunit_composition (b d m : ℕ) :
    (∑ i ∈ range (d*m),b^i) = (∑ i ∈ range d,b^i)*(∑ j ∈ range m,(b^d)^j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add]
    simp only [pow_add,← mul_sum,pow_mul]
    ring

theorem prime_digits {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n)
    (h : (∑ i ∈ range n, p^i).Prime) : n.Prime := by
  by_contra hnp
  obtain ⟨d,hdvd,hd,hlt⟩ := Nat.exists_dvd_of_not_prime2 hn hnp
  obtain ⟨m,he⟩ := hdvd
  have hm : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all
  rw [he,repunit_composition] at h
  have hbase : 2 ≤ p^d := by
    calc
      2 ≤ p := hp
      _ = p^1 := (pow_one _).symm
      _ ≤ p^d := pow_le_pow_right₀ (by omega) (by omega)
  have hl := OMA.R_oeis_a074386_R1_H2_R1.two_le_repunit hp hd
  have hr := OMA.R_oeis_a074386_R1_H2_R1.two_le_repunit hbase hm
  rcases Nat.prime_mul_iff.mp h with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
end OMA.SevenRepunit

namespace OMA.SevenRepunit
open Finset

private def sumSeven (q : ℕ) := q^6+q^5+q^4+q^3+q^2+q+1

theorem sumSeven_mono : Monotone sumSeven := by
  intro q r h
  dsimp [sumSeven]
  gcongr

private def bracket (T : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | m+1, lo, hi =>
    if hi ≤ lo+1 then lo else
    let mid := (lo+hi)/2
    if sumSeven mid < T then bracket T m mid hi else bracket T m lo mid

private def certificate (p k : ℕ) : Bool :=
  if 11 ≤ k ∧ p.Prime ∧ p^k < 12288*p^9 then
    let T := (p^(k+k+1)-1)/(p-1)
    let b := bracket T 192 0 (p^k+1)
    decide (sumSeven b < T ∧ T < sumSeven (b+1))
  else true

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem small_table : ∀ p : Fin 111, ∀ k : Fin 23, certificate p.val k.val = true := by
  decide +kernel

theorem seven_length_bound {p q k : ℕ} (hp : p.Prime) (hpq : p < q) (hb : q < 16*p^3)
    (he : (∑ i ∈ range (k+k+1), p^i) = (∑ i ∈ range 7, q^i)) : k ≤ 10 := by
  have hp0 := hp.pos
  have hq1 : 1 ≤ q := by omega
  have hmax : p^(k+k) ≤ ∑ i ∈ range (k+k+1), p^i :=
    single_le_sum (f:=fun i => p^i) (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hhi : (∑ i ∈ range 7, q^i) ≤ 7*q^6 := by
    calc
      _ ≤ ∑ _i ∈ range 7, q^6 := by
        apply sum_le_sum
        intro i hi
        exact pow_le_pow_right₀ hq1 (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  rw [he,pow_add] at hmax
  have hw : p^k < 3*q^3 := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    have hh := hmax.trans hhi
    nlinarith [show 0<q^6 by positivity]
  have hw' : p^k < 12288*p^9 := by
    have h := pow_le_pow_left' hb.le 3
    calc
      _ < 3*q^3 := hw
      _ ≤ 3*(16*p^3)^3 := Nat.mul_le_mul_left 3 h
      _ = _ := by ring
  have hk : k < 23 := by
    by_contra! h
    have hbig := pow_le_pow_right₀ (Nat.one_le_of_lt hp0) h
    have hbase := pow_le_pow_left' hp.two_le 14
    have hr := Nat.mul_le_mul_left (p^9) hbase
    have hpos : 0 < p^9 := by positivity
    rw [show (23:ℕ)=9+14 by decide,pow_add] at hbig
    norm_num at hr
    omega
  by_contra! hk'
  have hk11 : 11 ≤ k := hk'
  have hpp : p < 111 := by
    by_contra! h
    have hm := Nat.mul_self_le_mul_self h
    have hpow := pow_le_pow_right₀ (Nat.one_le_of_lt hp0) hk11
    have hfac : 12288 ≤ p^2 := by nlinarith
    have := Nat.mul_le_mul_left (p^9) hfac
    rw [show (11:ℕ)=9+2 by decide,pow_add] at hpow
    omega
  have ht := small_table ⟨p,hpp⟩ ⟨k,hk⟩
  simp only [certificate, hk11, hp, hw', and_self, if_true, decide_eq_true_eq] at ht
  have hgeom := geom_sum_mul_of_one_le (x:=p) (by omega : 1 ≤ p) (k+k+1)
  have he' : (p^(k+k+1)-1)/(p-1) = sumSeven q := by
    dsimp [sumSeven]
    rw [← hgeom, Nat.mul_div_cancel _ (by have := hp.two_le; omega),he]
    norm_num [Finset.sum_range_succ]
    ring
  let b := bracket ((p^(k+k+1)-1)/(p-1)) 192 0 (p^k+1)
  change sumSeven b < (p^(k+k+1)-1)/(p-1) ∧ (p^(k+k+1)-1)/(p-1) < sumSeven (b+1) at ht
  rw [he'] at ht
  by_cases h : q ≤ b
  · exact (not_lt_of_ge (sumSeven_mono h)) ht.1
  · exact (not_lt_of_ge (sumSeven_mono (by omega : b+1 ≤ q))) ht.2

end OMA.SevenRepunit

namespace OMA.SevenRepunit
private def S (q : ℤ) := q^6+q^5+q^4+q^3+q^2+q+1
private def R (p q : ℤ) := (p-1)*(3*p+1)*q^2+4*p*(p-1)*q+8*p^2

theorem lift_square {p q x : ℤ} (hp : 2 ≤ p) (hpq : p < q) (hq : Prime q)
    (hx : p*x^2=1+(p-1)*S q) :
    ∃ B s : ℤ, (s=1 ∨ s= -1) ∧ 8*p^2*x=B*q^3+s*R p q := by
  let A := 8*p^2*x
  have hd : q^3 ∣ (A-R p q)*(A+R p q) := by
    refine ⟨64*p^3*(p-1)*(q^3+q^2)+(55*p^4-52*p^3+2*p^2-4*p-1)*q+
      (40*p^4-24*p^3-8*p^2-8*p), ?_⟩
    dsimp [A,R,S] at *
    linear_combination 64*p^3*hx
  by_cases hm : q ∣ A-R p q
  · have hn : ¬q ∣ A+R p q := by
      intro hh
      have hR : q ∣ 2*R p q := by
        have hz : (A+R p q)-(A-R p q)=2*R p q := by ring
        rw [← hz]
        exact dvd_sub hh hm
      have h16 : q ∣ 16*p^2 := by
        obtain ⟨u,hu⟩ := hR
        refine ⟨u-2*((p-1)*(3*p+1)*q+4*p*(p-1)), ?_⟩
        dsimp [R] at hu
        linear_combination hu
      have hsplit : q ∣ (2:ℤ)^4 ∨ q ∣ p^2 := hq.dvd_mul.mp (show q ∣ (2:ℤ)^4*p^2 by norm_num; exact h16)
      rcases hsplit with h | h
      · exact (not_le.mpr (by omega : 2<q)) (Int.le_of_dvd (by decide : (0:ℤ)<2) (hq.dvd_of_dvd_pow h))
      · exact (not_le.mpr hpq) (Int.le_of_dvd (by omega) (hq.dvd_of_dvd_pow h))
    obtain ⟨B,hB⟩ := hq.pow_dvd_of_dvd_mul_right 3 hn hd
    exact ⟨B,1,Or.inl rfl,by dsimp [A] at hB; linear_combination hB⟩
  · obtain ⟨B,hB⟩ := hq.pow_dvd_of_dvd_mul_left 3 hm hd
    exact ⟨B,-1,Or.inr rfl,by dsimp [A] at hB; linear_combination hB⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem squeeze (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let p := 2+a
    let q := 16*p^3+b
    let L := (8*p^2-4*p-2)*q^3+R p q
    let U := (8*p^2-4*p-1)*q^3-R p q
    let Z := 64*p^3*(1+(p-1)*S q)
    L^2 < Z ∧ Z < U^2 ∧ 0 < U := by
  dsimp only [R,S]
  constructor
  · rw [← sub_pos]
    ring_nf
    positivity
  constructor
  · rw [← sub_pos]
    ring_nf
    positivity
  · ring_nf
    positivity

theorem seven_base_bound {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq : q.Prime)
    {x : ℤ} (hpos : 0 ≤ x) (hx : (p:ℤ)*x^2=1+((p:ℤ)-1)*S q) : q < 16*p^3 := by
  by_contra! h
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp
  have hpq' : (p:ℤ) < q := by exact_mod_cast hpq
  have h' : (16:ℤ)*p^3 ≤ q := by exact_mod_cast h
  have hq' : (0:ℤ) < q := by omega
  obtain ⟨B,s,hs,hB⟩ := lift_square hp' hpq' (Nat.prime_iff_prime_int.mp hq) hx
  obtain ⟨hl,hu,hu'⟩ := squeeze ((p:ℤ)-2) ((q:ℤ)-16*p^3) (by omega) (by omega)
  simp only [show 2+((p:ℤ)-2)=p by omega,show 16*(p:ℤ)^3+((q:ℤ)-16*p^3)=q by omega] at hl hu hu'
  have he : (8*(p:ℤ)^2*x)^2=64*p^3*(1+((p:ℤ)-1)*S q) := by linear_combination 64*(p:ℤ)^3*hx
  rw [← he] at hl hu
  have hpx : 0 ≤ 8*(p:ℤ)^2*x := by positivity
  have hL : (8*(p:ℤ)^2-4*p-2)*(q:ℤ)^3+R p q < 8*(p:ℤ)^2*x := by
    by_contra! hle
    exact (not_le.mpr hl) (pow_le_pow_left₀ hpx hle 2)
  have hU : 8*(p:ℤ)^2*x < (8*(p:ℤ)^2-4*p-1)*(q:ℤ)^3-R p q := by
    by_contra! hle
    exact (not_le.mpr hu) (pow_le_pow_left₀ hu'.le hle 2)
  have hR : 0 ≤ R p q := by
    dsimp [R]
    have : 0 ≤ (p:ℤ)-1 := by omega
    positivity
  have hq3 : 0 ≤ (q:ℤ)^3 := by positivity
  have hBL : 8*(p:ℤ)^2-4*p-2 < B := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_right hh hq3
    rcases hs with rfl | rfl <;> linarith
  have hBU : B < 8*(p:ℤ)^2-4*p-1 := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_right hh hq3
    rcases hs with rfl | rfl <;> linarith
  omega

end OMA.SevenRepunit

namespace OMA.SevenRepunit
open Finset

private def scaled (d y : ℤ) := y^6+d*y^5+d^2*y^4+d^3*y^3+d^4*y^2+d^5*y+d^6

private theorem scaled_mono {d u v : ℤ} (hd : 0 ≤ d) (hu : 0 ≤ u) (h : u ≤ v) :
    scaled d u ≤ scaled d v := by
  dsimp [scaled]
  gcongr

private theorem gap {d q A T : ℤ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hA : 0 ≤ A) (he : scaled d (d*q)=T)
    (hl : scaled d A < T) (hu : T < scaled d (A+1)) : False := by
  have hh : A < d*q := by
    by_contra! h
    exact (not_lt_of_ge (scaled_mono hd (mul_nonneg hd hq) h)) (he ▸ hl)
  have hh' : d*q < A+1 := by
    by_contra! h
    exact (not_lt_of_ge (scaled_mono hd (by omega) h)) (he ▸ hu)
  omega

set_option maxHeartbeats 1000000 in
private theorem thirteen_bounds (a : ℤ) (ha : 0 ≤ a) :
    let p := 2+a
    let A := 6*p^2+p-1
    let T := 6^6 * (∑ i ∈ range 13, p^i)
    scaled 6 A < T ∧ T < scaled 6 (A+1) := by
  dsimp only [scaled]
  constructor <;> rw [← sub_pos] <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] <;> ring_nf <;> positivity

set_option maxHeartbeats 2000000 in
private theorem nineteen_bounds (a : ℤ) (ha : 0 ≤ a) :
    let p := 5+a
    let A := 72*p^3+12*p^2+7*p-7
    let T := 72^6*(∑ i ∈ range 19,p^i)
    scaled 72 A < T ∧ T < scaled 72 (A+1) := by
  dsimp only [scaled]
  constructor <;> rw [← sub_pos] <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] <;> ring_nf <;> positivity

theorem no_thirteen {p q : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ range 13, p^i) ≠ (∑ i ∈ range 7, q^i) := by
  intro h
  have he : (∑ i ∈ range 13,(p:ℤ)^i)=(∑ i ∈ range 7,(q:ℤ)^i) := by exact_mod_cast h
  have hz : scaled 6 (6*(q:ℤ))=6^6*(∑ i ∈ range 13,(p:ℤ)^i) := by
    rw [he]; norm_num [scaled,Finset.sum_range_succ]; ring
  obtain ⟨hl,hu⟩ := thirteen_bounds ((p:ℤ)-2) (by omega)
  simp only [show 2+((p:ℤ)-2)=p by omega] at hl hu
  exact gap (by decide) (by positivity) (by have := sq_nonneg (p:ℤ); omega) hz hl hu

set_option maxHeartbeats 1200000 in
theorem no_nineteen {p q : ℕ} (hp : 2 ≤ p) :
    (∑ i ∈ range 19, p^i) ≠ (∑ i ∈ range 7, q^i) := by
  intro h
  by_cases hp5 : 5 ≤ p
  · have he : (∑ i ∈ range 19,(p:ℤ)^i)=(∑ i ∈ range 7,(q:ℤ)^i) := by exact_mod_cast h
    have hz : scaled 72 (72*(q:ℤ))=72^6*(∑ i ∈ range 19,(p:ℤ)^i) := by
      rw [he]; norm_num [scaled,Finset.sum_range_succ]; ring
    obtain ⟨hl,hu⟩ := nineteen_bounds ((p:ℤ)-5) (by omega)
    simp only [show 5+((p:ℤ)-5)=p by omega] at hl hu
    have hA : 0 ≤ 72*(p:ℤ)^3+12*(p:ℤ)^2+7*(p:ℤ)-7 := by
      clear * - hp5
      have hsq := sq_nonneg (p:ℤ)
      have hcube : 0 ≤ (p:ℤ)^3 := by positivity
      omega
    exact gap (d:=72) (q:=(q:ℤ)) (by decide) (Int.natCast_nonneg q) hA hz hl hu
  · have hsmall : p=2 ∨ p=3 ∨ p=4 := by omega
    have hm : Monotone (fun u : ℕ => ∑ i ∈ range 7, u^i) := by
      intro u v huv
      exact sum_le_sum (fun i _ => Nat.pow_le_pow_left huv i)
    rcases hsmall with rfl | rfl | rfl
    · by_cases hq : q ≤ 8
      · have ht := hm hq
        dsimp only at ht
        rw [← h] at ht
        norm_num [sum_range_succ] at ht
      · have ht := hm (show 9 ≤ q by omega)
        dsimp only at ht
        rw [← h] at ht
        norm_num [sum_range_succ] at ht
    · by_cases hq : q ≤ 28
      · have ht := hm hq
        dsimp only at ht
        rw [← h] at ht
        norm_num [sum_range_succ] at ht
      · have ht := hm (show 29 ≤ q by omega)
        dsimp only at ht
        rw [← h] at ht
        norm_num [sum_range_succ] at ht
    · by_cases hq : q ≤ 66
      · have ht := hm hq
        dsimp only at ht
        rw [← h] at ht
        norm_num [sum_range_succ] at ht
      · have ht := hm (show 67 ≤ q by omega)
        dsimp only at ht
        rw [← h] at ht
        norm_num [sum_range_succ] at ht

end OMA.SevenRepunit

namespace OMA.SeventeenRepunit
open OMA.SevenRepunit

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem squeeze (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let p := 2+a
    let q := 16*p^2+b
    let L := (8*p^2-4*p-1)*q^3+R p q
    let U := (8*p^2-4*p)*q^3-R p q
    let Z := 64*p^3*(1+(p-1)*S q)
    0 < Z-L^2-(8*p+1)*q^5*(p^3-q) ∧ Z < U^2 ∧ 0 < U := by
  dsimp only [R,S]
  constructor
  · ring_nf
    positivity
  constructor
  · rw [← sub_pos]
    ring_nf
    positivity
  · ring_nf
    positivity

theorem square_interval_exclusion {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hq : q.Prime)
    {x : ℤ} (hpos : 0 ≤ x) (hx : (p:ℤ)*x^2=1+((p:ℤ)-1)*S q) (h : 16*p^2 ≤ q) (huq : q ≤ p^3) : False := by
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp
  have hpq' : (p:ℤ) < q := by exact_mod_cast hpq
  have h' : (16:ℤ)*p^2 ≤ q := by exact_mod_cast h
  have hq' : (0:ℤ) < q := by omega
  obtain ⟨B,s,hs,hB⟩ := lift_square hp' hpq' (Nat.prime_iff_prime_int.mp hq) hx
  obtain ⟨hl0,hu,hu'⟩ := squeeze ((p:ℤ)-2) ((q:ℤ)-16*p^2) (by omega) (by omega)
  simp only [show 2+((p:ℤ)-2)=p by omega,show 16*(p:ℤ)^2+((q:ℤ)-16*p^2)=q by omega] at hl0 hu hu'
  have he : (8*(p:ℤ)^2*x)^2=64*p^3*(1+((p:ℤ)-1)*S q) := by linear_combination 64*(p:ℤ)^3*hx
  have hqp : (q:ℤ) ≤ (p:ℤ)^3 := by exact_mod_cast huq
  have hterm : 0 ≤ (8*(p:ℤ)+1)*(q:ℤ)^5*((p:ℤ)^3-q) := by
    have := sub_nonneg.mpr hqp
    positivity
  have hl : ((8*(p:ℤ)^2-4*p-1)*(q:ℤ)^3+R p q)^2 <
      64*(p:ℤ)^3*(1+((p:ℤ)-1)*S q) := by linarith only [hl0,hterm]
  rw [← he] at hl hu
  have hpx : 0 ≤ 8*(p:ℤ)^2*x := by positivity
  have hL : (8*(p:ℤ)^2-4*p-1)*(q:ℤ)^3+R p q < 8*(p:ℤ)^2*x := by
    by_contra! hle
    exact (not_le.mpr hl) (pow_le_pow_left₀ hpx hle 2)
  have hU : 8*(p:ℤ)^2*x < (8*(p:ℤ)^2-4*p)*(q:ℤ)^3-R p q := by
    by_contra! hle
    exact (not_le.mpr hu) (pow_le_pow_left₀ hu'.le hle 2)
  have hR : 0 ≤ R p q := by
    dsimp [R]
    have : 0 ≤ (p:ℤ)-1 := by omega
    positivity
  have hq3 : 0 ≤ (q:ℤ)^3 := by positivity
  have hBL : 8*(p:ℤ)^2-4*p-1 < B := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_right hh hq3
    rcases hs with rfl | rfl <;> linarith
  have hBU : B < 8*(p:ℤ)^2-4*p := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_right hh hq3
    rcases hs with rfl | rfl <;> linarith
  omega

end OMA.SeventeenRepunit

namespace OMA.ElevenRepunit
open OMA.SevenRepunit

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private theorem eleven_squeeze (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let p := 3+a
    let q := p+1+b
    let A := 8*p^2-4*p
    let L := (A+1)*q^3+R p q
    let U := A*q^3+8*p^2*q^2-R p q
    let Z := 64*p^3*(1+(p-1)*S q)
    0 < 4*(Z-L^2)-(32*p^2-8*p+1)*q^5*(p^2-4*q) ∧ Z < U^2 ∧ 0 < U := by
  dsimp only [R,S]
  constructor
  · ring_nf
    positivity
  constructor
  · rw [← sub_pos]
    ring_nf
    positivity
  · ring_nf
    positivity

theorem eleven_coefficient {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) (hq : q.Prime)
    {x : ℤ} (hpos : 0 ≤ x) (hx : (p:ℤ)*x^2=1+((p:ℤ)-1)*S q) (hsmall : 4*q ≤ p^2) :
    ∃ (z : ℕ) (s : ℤ), 2 ≤ z ∧ z*q < 8*p^2 ∧ (s=1 ∨ s= -1) ∧
      8*(p:ℤ)^2*x=((z:ℤ)+8*(p:ℤ)^2-4*p)*(q:ℤ)^3+s*R p q := by
  have hp' : (3:ℤ) ≤ p := by exact_mod_cast hp
  have hpq' : (p:ℤ) < q := by exact_mod_cast hpq
  have hq' : (0:ℤ) < q := by omega
  obtain ⟨B,s,hs,hB⟩ := lift_square (by omega : (2:ℤ) ≤ p) hpq' (Nat.prime_iff_prime_int.mp hq) hx
  obtain ⟨hl0,hu,hu'⟩ := eleven_squeeze ((p:ℤ)-3) ((q:ℤ)-p-1) (by omega) (by omega)
  simp only [show 3+((p:ℤ)-3)=p by omega,show (p:ℤ)+1+((q:ℤ)-p-1)=q by omega] at hl0 hu hu'
  have hqp : (4:ℤ)*q ≤ (p:ℤ)^2 := by exact_mod_cast hsmall
  have hC : 0 ≤ 32*(p:ℤ)^2-8*p+1 := by nlinarith [sq_nonneg ((p:ℤ)-1)]
  have hterm : 0 ≤ (32*(p:ℤ)^2-8*p+1)*(q:ℤ)^5*((p:ℤ)^2-4*q) := by
    have := sub_nonneg.mpr hqp
    positivity
  have hl : ((8*(p:ℤ)^2-4*p+1)*(q:ℤ)^3+R p q)^2 <
      64*(p:ℤ)^3*(1+((p:ℤ)-1)*S q) := by linarith only [hl0,hterm]
  have he : (8*(p:ℤ)^2*x)^2=64*p^3*(1+((p:ℤ)-1)*S q) := by linear_combination 64*(p:ℤ)^3*hx
  rw [← he] at hl hu
  have hpx : 0 ≤ 8*(p:ℤ)^2*x := by positivity
  have hL : (8*(p:ℤ)^2-4*p+1)*(q:ℤ)^3+R p q < 8*(p:ℤ)^2*x := by
    by_contra! hle
    exact (not_le.mpr hl) (pow_le_pow_left₀ hpx hle 2)
  have hU : 8*(p:ℤ)^2*x < (8*(p:ℤ)^2-4*p)*(q:ℤ)^3+8*(p:ℤ)^2*(q:ℤ)^2-R p q := by
    by_contra! hle
    exact (not_le.mpr hu) (pow_le_pow_left₀ hu'.le hle 2)
  have hR : 0 ≤ R p q := by
    dsimp [R]
    have : 0 ≤ (p:ℤ)-1 := by omega
    positivity
  let z := B-(8*(p:ℤ)^2-4*p)
  have hz : 1 < z := by
    by_contra! h
    have h' : B ≤ 8*(p:ℤ)^2-4*p+1 := by dsimp [z] at h; omega
    have hh := mul_le_mul_of_nonneg_right h' (show 0 ≤ (q:ℤ)^3 by positivity)
    rcases hs with rfl | rfl <;> linarith
  have hzq : z*(q:ℤ)<8*(p:ℤ)^2 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (q:ℤ))
    dsimp [z] at hh
    rcases hs with rfl | rfl <;> linarith
  refine ⟨z.toNat,s,by omega,?_,hs,?_⟩
  · have hh : (z.toNat:ℤ)*(q:ℤ)<8*(p:ℤ)^2 := by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ z)] using hzq
    exact_mod_cast hh
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ z)]
    dsimp [z]
    linear_combination hB

end OMA.ElevenRepunit

namespace OMA.SeventeenCases
open Finset OMA.SevenRepunit

private def crit (p : ℕ) : Bool :=
  if 2 ≤ p then
    let T := (p^17-1)/(p-1)
    let b := bracket T 64 0 (p^8+1)
    decide (sumSeven b < T ∧ T < sumSeven (b+1))
  else true

set_option maxHeartbeats 600000 in
private theorem small_table : ∀ p : Fin 128, crit p.val = true := by decide +kernel

theorem small_seventeen {p q : ℕ} (hp : 2 ≤ p) (hsmall : p < 128) :
    (∑ i ∈ range 17,p^i) ≠ (∑ i ∈ range 7,q^i) := by
  intro he
  have ht := small_table ⟨p,hsmall⟩
  simp only [crit, hp, if_true, decide_eq_true_eq] at ht
  have hg := geom_sum_mul_of_one_le (by omega : 1 ≤ p) 17
  have he' : (p^17-1)/(p-1) = sumSeven q := by
    dsimp [sumSeven]
    rw [← hg,Nat.mul_div_cancel _ (by omega),he]
    norm_num [Finset.sum_range_succ]
    ring
  let b := bracket ((p^17-1)/(p-1)) 64 0 (p^8+1)
  change sumSeven b < (p^17-1)/(p-1) ∧ (p^17-1)/(p-1) < sumSeven (b+1) at ht
  rw [he'] at ht
  by_cases h : q ≤ b
  · exact (not_lt_of_ge (sumSeven_mono h)) ht.1
  · exact (not_lt_of_ge (sumSeven_mono (by omega : b+1 ≤ q))) ht.2

private theorem large_range (a : ℕ) :
    let p := 128+a
    (∑ i ∈ range 7,(16*p^2)^i) < (∑ i ∈ range 17,p^i) ∧
      (∑ i ∈ range 17,p^i) < (∑ i ∈ range 7,(p^3)^i) := by
  dsimp only
  constructor <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,pow_zero] <;> ring_nf <;> omega

theorem seventeen_interval {p q : ℕ} (hp : 128 ≤ p)
    (he : (∑ i ∈ range 17,p^i) = (∑ i ∈ range 7,q^i)) : 16*p^2 ≤ q ∧ q ≤ p^3 := by
  have hm : Monotone (fun u : ℕ => ∑ i ∈ range 7, u^i) := by
    intro u v huv
    exact sum_le_sum (fun i _ => Nat.pow_le_pow_left huv i)
  obtain ⟨hl,hu⟩ := large_range (p-128)
  simp only [Nat.add_sub_of_le hp] at hl hu
  rw [he] at hl hu
  constructor
  · by_contra! h
    exact (not_lt_of_ge (hm h.le)) hl
  · by_contra! h
    exact (not_lt_of_ge (hm h.le)) hu
end OMA.SeventeenCases

namespace OMA.ElevenTable
open Finset OMA.SevenRepunit

private def checkBase (p : ℕ) : Bool :=
  if 2 ≤ p then
    let T := (p^11-1)/(p-1)
    let b := bracket T 128 0 (p^5+1)
    decide (sumSeven b < T ∧ T < sumSeven (b+1))
  else true

private def checkDivisor (z d v : ℕ) : Bool :=
  if 2 ≤ z ∧ d ≠ 0 ∧ v%d=0 ∧ z^3 < 725*(v/d) then checkBase (v/d) else true

private def checkPair (z d : ℕ) : Bool :=
  checkDivisor z d (z-1) && checkDivisor z d (z+1) &&
    checkDivisor z d (z^2-z+1) && checkDivisor z d (z^2+z+1)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem table : ∀ z : Fin 1451, ∀ d : Fin (1450/z.val+1),
    checkPair z.val d.val = true := by decide +kernel

private theorem base_sound {p q : ℕ} (hp : 2 ≤ p) (hcheck : checkBase p = true) :
    (∑ i ∈ range 11,p^i) ≠ (∑ i ∈ range 7,q^i) := by
  intro he
  simp only [checkBase,hp,if_true,decide_eq_true_eq] at hcheck
  have hg := geom_sum_mul_of_one_le (by omega : 1 ≤ p) 11
  have he' : (p^11-1)/(p-1)=sumSeven q := by
    dsimp [sumSeven]
    rw [← hg,Nat.mul_div_cancel _ (by omega),he]
    norm_num [Finset.sum_range_succ]
    ring
  let b := bracket ((p^11-1)/(p-1)) 128 0 (p^5+1)
  change sumSeven b < (p^11-1)/(p-1) ∧ (p^11-1)/(p-1) < sumSeven (b+1) at hcheck
  rw [he'] at hcheck
  by_cases h : q ≤ b
  · exact (not_lt_of_ge (sumSeven_mono h)) hcheck.1
  · exact (not_lt_of_ge (sumSeven_mono (by omega : b+1 ≤ q))) hcheck.2

private theorem little_table : ∀ p : Fin 128, checkBase p.val = true := by decide +kernel

theorem small_eleven {p q : ℕ} (hp : 2 ≤ p) (hsmall : p < 128) :
    (∑ i ∈ range 11,p^i) ≠ (∑ i ∈ range 7,q^i) :=
  base_sound hp (little_table ⟨p,hsmall⟩)

theorem table_exclusion {p q z v d : ℕ} (hp : 2 ≤ p) (hz : 2 ≤ z) (hd : 0 < d)
    (hv : v = p*d) (hzd : z*d ≤ 1450) (hsize : z^3 < 725*p)
    (hcase : v=z-1 ∨ v=z+1 ∨ v=z^2-z+1 ∨ v=z^2+z+1) :
    (∑ i ∈ range 11,p^i) ≠ (∑ i ∈ range 7,q^i) := by
  have hzl : z < 1451 := by
    have := Nat.mul_le_mul_left z hd
    omega
  have hdl : d < 1450/z+1 := by
    have h' := (Nat.le_div_iff_mul_le (by omega : 0<z)).mpr (by simpa [Nat.mul_comm] using hzd : d*z ≤ 1450)
    omega
  have hh := table ⟨z,hzl⟩ ⟨d,hdl⟩
  simp only [checkPair,Bool.and_eq_true] at hh
  have hcheck : checkDivisor z d v = true := by
    rcases hcase with rfl | rfl | rfl | rfl
    · exact hh.1.1.1
    · exact hh.1.1.2
    · exact hh.1.2
    · exact hh.2
  rw [hv] at hcheck
  simpa [checkDivisor,hz,hd.ne',Nat.mul_div_cancel _ hd,hsize] using (base_sound (q:=q) hp (by
    simpa [checkDivisor,hz,hd.ne',Nat.mul_div_cancel _ hd,hsize] using hcheck))
end OMA.ElevenTable

namespace OMA.ElevenSize
open Finset

private theorem upper11 (a : ℕ) :
    (∑ i ∈ range 11,(2+a)^i) ≤ 2*(2+a)^10 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero]
  ring_nf
  omega

private theorem upper7 (a : ℕ) :
    (∑ i ∈ range 7,(2+a)^i) ≤ 2*(2+a)^6 := by
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero]
  ring_nf
  omega

theorem eleven_range {p q : ℕ} (hp : 128 ≤ p) (hq : 2 ≤ q)
    (he : (∑ i ∈ range 11,p^i) = (∑ i ∈ range 7,q^i)) :
    4*q ≤ p^2 ∧ p^10 ≤ 2*q^6 := by
  have up := upper11 (p-2)
  have uq := upper7 (q-2)
  simp only [Nat.add_sub_of_le (by omega : 2≤p)] at up
  simp only [Nat.add_sub_of_le hq] at uq
  have h1 : p^10 ≤ ∑ i ∈ range 11,p^i :=
    single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by decide))
  have h2 : q^6 ≤ ∑ i ∈ range 7,q^i :=
    single_le_sum (f:=fun i => q^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by decide))
  rw [← he] at h2
  rw [he] at h1
  refine ⟨?_,h1.trans uq⟩
  have h := h2.trans up
  have h128 := Nat.mul_self_le_mul_self hp
  have hlarge : 8192 ≤ p^2 := by nlinarith only [h128]
  have hpow : (4*q)^6 ≤ (p^2)^6 := calc
    _ = 4096*q^6 := by ring
    _ ≤ 4096*(2*p^10) := Nat.mul_le_mul_left _ h
    _ = 8192*p^10 := by ring
    _ ≤ p^2*p^10 := Nat.mul_le_mul_right _ hlarge
    _ = _ := by ring
  by_contra! hh
  exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_left hh (by decide))

theorem lifted_size {p q z : ℕ} (hzq : z*q<8*p^2) (hsmall : p^10≤2*q^6) :
    z^3 < 725*p := by
  have hzq6 := Nat.pow_lt_pow_left hzq (by decide : 6≠0)
  have hchain : z^6*p^10 < (524288*p^2)*p^10 := calc
    _ ≤ z^6*(2*q^6) := Nat.mul_le_mul_left _ hsmall
    _ = 2*(z*q)^6 := by ring
    _ < 2*(8*p^2)^6 := Nat.mul_lt_mul_of_pos_left hzq6 (by decide)
    _ = _ := by ring
  have hz6 := Nat.lt_of_mul_lt_mul_right hchain
  by_contra! h
  have hh := Nat.mul_self_le_mul_self h
  nlinarith only [hh,hz6,sq_nonneg p]

theorem limited_cofactor {p z : ℕ} (hz : 2≤z) (hsize : z^3<725*p)
    (hf : p ∣ z-1 ∨ p ∣ z+1 ∨ p ∣ z^2-z+1 ∨ p ∣ z^2+z+1) :
    ∃ v d : ℕ, 0<d ∧ v=p*d ∧ z*d≤1450 ∧ (v=z-1 ∨ v=z+1 ∨ v=z^2-z+1 ∨ v=z^2+z+1) := by
  have hzz : z+1 ≤ z^2 := by nlinarith [Nat.mul_self_le_mul_self hz,sq_nonneg (z-1)]
  have he : ∃ v, p ∣ v ∧ (v=z-1 ∨ v=z+1 ∨ v=z^2-z+1 ∨ v=z^2+z+1) := by
    rcases hf with h | h | h | h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr (Or.inl rfl)⟩
    · exact ⟨_,h,Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_,h,Or.inr (Or.inr (Or.inr rfl))⟩
  obtain ⟨v,⟨d,hd⟩,hv⟩ := he
  have hvb : 0<v ∧ v≤2*z^2 := by rcases hv with rfl | rfl | rfl | rfl <;> omega
  have hdpos : 0<d := by
    by_contra! h
    have hzero : d=0 := by omega
    rw [hzero,Nat.mul_zero] at hd
    omega
  have hc : (z*d)*z^2 < 1450*z^2 := calc
    _ = z^3*d := by ring
    _ < (725*p)*d := Nat.mul_lt_mul_of_pos_right hsize hdpos
    _ = 725*v := by rw [hd]; ring
    _ ≤ 725*(2*z^2) := Nat.mul_le_mul_left _ hvb.2
    _ = _ := by ring
  exact ⟨v,d,hdpos,hd,(Nat.lt_of_mul_lt_mul_right hc).le,hv⟩
end OMA.ElevenSize

namespace OMA.ElevenArithmetic
open Finset

theorem factor_options {p q z : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hz : 2 ≤ z)
    (he : (∑ i ∈ range 11,p^i) = (∑ i ∈ range 7,q^i)) {s x : ℤ} (hs : s=1 ∨ s= -1)
    (hB : 8*(p:ℤ)^2*x=((z:ℤ)+8*(p:ℤ)^2-4*p)*(q:ℤ)^3+
      s*(((p:ℤ)-1)*(3*p+1)*(q:ℤ)^2+4*(p:ℤ)*((p:ℤ)-1)*q+8*(p:ℤ)^2)) :
    p ∣ z-1 ∨ p ∣ z+1 ∨ p ∣ z^2-z+1 ∨ p ∣ z^2+z+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (q : ZMod p) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h) with h | h <;> have := hp.two_le <;> omega
  have hh := congrArg (Nat.castRingHom (ZMod p)) he
  simp only [map_sum,map_pow] at hh
  norm_num [Finset.sum_range_succ] at hh
  have hq6 : (q:ZMod p)^6=1 := by
    apply mul_left_cancel₀ hn
    linear_combination (1-(q:ZMod p))*hh
  have hc := congrArg (fun t : ℤ => (t : ZMod p)) hB

  push_cast at hc
  simp only [ZMod.natCast_self] at hc
  have hzs : (z:ZMod p)*(q:ZMod p) = (s:ZMod p) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    linear_combination -hc
  have hz6 : (z:ZMod p)^6=1 := by
    calc
      _ = (z:ZMod p)^6*(q:ZMod p)^6 := by rw [hq6,mul_one]
      _ = ((z:ZMod p)*(q:ZMod p))^6 := (mul_pow _ _ _).symm
      _ = 1 := by rw [hzs]; rcases hs with rfl | rfl <;> norm_num
  have hh' : ((z:ZMod p)-1)*((z:ZMod p)+1)*((z:ZMod p)^2-z+1)*((z:ZMod p)^2+z+1)=0 := by
    linear_combination hz6
  have hzz : z ≤ z^2 := by nlinarith
  rcases mul_eq_zero.mp hh' with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; apply (ZMod.natCast_eq_zero_iff _ _).mp
        simpa [Nat.cast_sub (by omega : 1 ≤ z)] using h
      · right; left; apply (ZMod.natCast_eq_zero_iff _ _).mp
        simpa using h
    · right; right; left; apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa [Nat.cast_sub hzz] using h
  · right; right; right; apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using h

end OMA.ElevenArithmetic

namespace OMA.ElevenRepunit
open Finset
theorem no_eleven {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (∑ i ∈ range 11,p^i) ≠ (∑ i ∈ range 7,q^i) := by
  intro h
  by_cases small : p < 128
  · exact OMA.ElevenTable.small_eleven hp.two_le small h
  obtain ⟨h4,hp10⟩ := OMA.ElevenSize.eleven_range (by omega) hq.two_le h
  have he : (∑ i ∈ range 11,(p:ℤ)^i)=(∑ i ∈ range 7,(q:ℤ)^i) := by exact_mod_cast h
  have he' : (∑ i ∈ range 11,(p:ℤ)^i)=(q:ℤ)^6+q^5+q^4+q^3+q^2+q+1 := by
    rw [he]; norm_num [Finset.sum_range_succ]; ring
  have hg := geom_sum_mul (p:ℤ) 11
  rw [he'] at hg
  obtain ⟨z,s,hz,hzq,hs,hB⟩ := eleven_coefficient (p:=p) (q:=q) (x:=(p:ℤ)^5) (by omega) hpq hq
    (by positivity) (by
      change (p:ℤ)*((p:ℤ)^5)^2=1+((p:ℤ)-1)*((q:ℤ)^6+q^5+q^4+q^3+q^2+q+1)
      linear_combination -hg) h4
  have hsize := OMA.ElevenSize.lifted_size hzq hp10
  have hf := OMA.ElevenArithmetic.factor_options hp hq hpq hz h hs hB
  obtain ⟨v,d,hd,hv,hzd,hcase⟩ := OMA.ElevenSize.limited_cofactor hz hsize hf
  exact OMA.ElevenTable.table_exclusion hp.two_le hz hd hv hzd hsize hcase h
end OMA.ElevenRepunit

namespace OMA.SeventeenCases
open Finset
theorem no_seventeen {p q : ℕ} (hp : 2 ≤ p) (hq : q.Prime) (hpq : p < q) :
    (∑ i ∈ range 17,p^i) ≠ (∑ i ∈ range 7,q^i) := by
  intro h
  by_cases hsmall : p < 128
  · exact small_seventeen hp hsmall h
  obtain ⟨hl,hu⟩ := seventeen_interval (by omega) h
  have he : (∑ i ∈ range 17, (p:ℤ)^i) = (∑ i ∈ range 7,(q:ℤ)^i) := by exact_mod_cast h
  have he' : (∑ i ∈ range 17,(p:ℤ)^i) = (q:ℤ)^6+q^5+q^4+q^3+q^2+q+1 := by
    rw [he]; norm_num [Finset.sum_range_succ]; ring
  have hgeom := geom_sum_mul (p:ℤ) 17
  rw [he'] at hgeom
  apply OMA.SeventeenRepunit.square_interval_exclusion hp hpq hq (x:=(p:ℤ)^8) (by positivity) _ hl hu
  change (p:ℤ)*((p:ℤ)^8)^2=1+((p:ℤ)-1)*((q:ℤ)^6+q^5+q^4+q^3+q^2+q+1)
  linear_combination -hgeom
end OMA.SeventeenCases

namespace OMA.SevenRepunit
open Finset

theorem half_power_sign {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h : (∑ i ∈ range (k+k+1),p^i)=(∑ i ∈ range (l+l+1),q^i)) :
    q ∣ p^k-1 ∨ q ∣ p^k+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (p:ZMod q) ≠ 0 := by
    intro hh
    rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p q).mp hh) with he | he <;>
      have := hq.two_le <;> omega
  have hh := congrArg (Nat.castRingHom (ZMod q)) h
  simp only [map_sum,map_pow] at hh
  change (∑ i ∈ range (k+k+1), (p:ZMod q)^i)=(∑ i ∈ range (l+l+1), (q:ZMod q)^i) at hh
  have hzero : (∑ i ∈ range (l+l+1),(q:ZMod q)^i)=1 := by
    rw [geom_sum_succ,ZMod.natCast_self,zero_mul,zero_add]
  rw [hzero] at hh
  have hg := geom_sum_mul (p:ZMod q) (k+k+1)
  rw [hh,pow_add,pow_add,pow_one] at hg
  have hroot : ((p:ZMod q)^k-1)*((p:ZMod q)^k+1)=0 := by
    apply mul_left_cancel₀ hn
    linear_combination -hg
  rcases mul_eq_zero.mp hroot with hminus | hplus
  · left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hpos : 1 ≤ p^k := Nat.one_le_of_lt (pow_pos hp.pos _)
    simpa [Nat.cast_sub hpos] using hminus
  · right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using hplus

end OMA.SevenRepunit

namespace OMA.R_oeis_a074386_R1_H2_R1_H2_R1
open Finset
open OMA.SevenRepunit

/-- The shorter prime repunit has eleven digits. -/
def H1 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → p < q → 5 < k → (k+k+1).Prime →
    (q ∣ p^k-1 ∨ q ∣ p^k+1) → (p ∣ q^5-1 ∨ p ∣ q^5+1) →
    (∑ i ∈ range 11,q^i).Prime →
    (∑ i ∈ range (k+k+1),p^i) ≠ (∑ i ∈ range 11,q^i)

/-- The shorter prime repunit has prime length at least thirteen. -/
def H2 : Prop :=
  ∀ p q k l : ℕ, p.Prime → q.Prime → p < q → 6 ≤ l → l < k →
    (k+k+1).Prime → (l+l+1).Prime → (q ∣ p^k-1 ∨ q ∣ p^k+1) →
    (p ∣ q^l-1 ∨ p ∣ q^l+1) → (∑ i ∈ range (l+l+1),q^i).Prime →
    (∑ i ∈ range (k+k+1),p^i) ≠ (∑ i ∈ range (l+l+1),q^i)

theorem base_bound_for_collision {p q k : ℕ} (hp : 2 ≤ p) (hq : q.Prime) (hpq : p < q)
    (h : (∑ i ∈ range (k+k+1), p^i) = (∑ i ∈ range 7, q^i)) : q < 16*p^3 := by
  have he : (∑ i ∈ range (k+k+1), (p:ℤ)^i) = (∑ i ∈ range 7,(q:ℤ)^i) := by exact_mod_cast h
  have he' : (∑ i ∈ range (k+k+1), (p:ℤ)^i) = (q:ℤ)^6+q^5+q^4+q^3+q^2+q+1 := by
    rw [he]; norm_num [Finset.sum_range_succ]; ring
  have hgeom := geom_sum_mul (p:ℤ) (k+k+1)
  rw [he',pow_add,pow_add,pow_one] at hgeom
  apply seven_base_bound hp hpq hq (x:=(p:ℤ)^k) (by positivity)
  change (p:ℤ)*((p:ℤ)^k)^2=1+((p:ℤ)-1)*((q:ℤ)^6+q^5+q^4+q^3+q^2+q+1)
  linear_combination -hgeom

/-- An odd-length repunit in a smaller prime base cannot equal a prime
seven-digit repunit in the larger prime base. -/
theorem no_seven {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hk3 : 3 < k)
    (hpr : (∑ i ∈ range 7,q^i).Prime) :
    (∑ i ∈ range (k+k+1),p^i) ≠ (∑ i ∈ range 7,q^i) := by
  intro he
  have hlen := prime_digits hp.two_le (by omega : 2≤k+k+1) (he ▸ hpr)
  have hb := base_bound_for_collision hp.two_le hq hpq he
  have hk := seven_length_bound hp hpq hb he
  have cases : k=5 ∨ k=6 ∨ k=8 ∨ k=9 := by
    clear * - hk hk3 hlen
    interval_cases k <;> norm_num at *
  rcases cases with rfl | rfl | rfl | rfl
  · exact OMA.ElevenRepunit.no_eleven hp hq hpq he
  · exact no_thirteen hp.two_le he
  · exact OMA.SeventeenCases.no_seventeen hp.two_le hq hpq he
  · exact no_nineteen hp.two_le he

theorem main : H1 → H2 → OMA.R_oeis_a074386_R1_H2_R1.H2 := by
  intro h1 h2 p q k l hp hq hpq hl hkl hpr he
  have hlen := prime_digits hp.two_le (by omega : 2≤k+k+1) (he ▸ hpr)
  have hlen' := prime_digits hq.two_le (by omega : 2≤l+l+1) hpr
  have hpSign := half_power_sign hp hq hpq.ne he
  have hqSign := half_power_sign hq hp hpq.ne.symm he.symm
  by_cases h6 : 6 ≤ l
  · exact h2 p q k l hp hq hpq h6 hkl hlen hlen' hpSign hqSign hpr he
  have cases : l=3 ∨ l=5 := by
    clear * - h6 hl hlen'
    interval_cases l <;> norm_num at *
  rcases cases with rfl | rfl
  · exact no_seven hp hq hpq hkl hpr he
  · exact h1 p q k hp hq hpq hkl hlen hpSign hqSign hpr he

end OMA.R_oeis_a074386_R1_H2_R1_H2_R1
