import OMAReductions.R_wpc_four_prime_squares_R1

/-!
Four prime squares, first progression. Credit: @rautej1 (Codex, gpt-6.3-astra).
Based on the parent statement and reduction by @LAPRAI.

Fix m ≥ 5 and use the exact finite Fourier grid q = m(n+1). The m characters
of order dividing m contribute m times the number of ordered prime tuples
with the required sum of squares modulo m. Given a primitive local solution,
Dirichlet's theorem makes that number exceed any fixed bound, uniformly in n.
The remaining characters are tested together, with signs. H2 asks for their
total real contribution to be bounded below by a fixed constant for some m.
This is a sufficient estimate. No assumption of cancellation in absolute
value is made. As q exceeds 4n, positivity of the full moment gives genuine
integer equality, without wraparound.

The separate proof of H1 uses Cauchy–Davenport twice for primes at least 5,
a one-digit lift (starting at 8 for the prime 2), and Chinese remaindering.
https://lefttoask.com/contribute/8b56029836bc638f92af
-/

open Finset
namespace OMA.R_wpc_four_prime_squares_R1_H1_R1
/-- Uniformly over all unit classes modulo a fixed modulus, choose primes
above a prescribed threshold but still bounded by a common constant. -/
theorem uniform_primes (m : ℕ) (hm : 0 < m) (B : ℕ) :
    ∃ K : ℕ, ∀ a : ℕ, a.Coprime m →
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ K ∧ p ≡ a [MOD m] := by
  classical
  have chooseP (a : ℕ) : ∃ p : ℕ,
      a.Coprime m → p.Prime ∧ B < p ∧ p ≡ a [MOD m] := by
    by_cases h : a.Coprime m
    · obtain ⟨p, hp, hh, he⟩ := Nat.forall_exists_prime_gt_and_modEq B hm.ne' h
      exact ⟨p, fun _ => ⟨hh, hp, he⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using chooseP
  obtain ⟨t, _, ht⟩ := exists_max_image (range m) f (nonempty_range_iff.mpr hm.ne')
  refine ⟨f t, fun a ha => ?_⟩
  have ha' : (a % m).Coprime m := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha
  obtain ⟨hp, hb, he⟩ := hf _ ha'
  exact ⟨f (a%m), hp, hb, ht _ (mem_range.mpr (Nat.mod_lt _ hm)), he.trans (Nat.mod_modEq _ _)⟩

/-- Simultaneous lower bounds for the multiplicities of all unit classes.
No rate for primes in progressions is needed. -/
theorem supply (m : ℕ) (hm : 0 < m) (J : ℕ) :
    ∃ K : ℕ, ∀ a : ℕ, a.Coprime m →
      ∃ s : Finset ℕ, s.card = J ∧ ∀ x ∈ s, x.Prime ∧ x ≤ K ∧ x ≡ a [MOD m] := by
  induction J with
  | zero => exact ⟨0, fun _ _ => ⟨∅, rfl, by simp⟩⟩
  | succ J ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨K,hK⟩ := uniform_primes m hm B
    refine ⟨K, fun a ha => ?_⟩
    obtain ⟨s,hc,hs⟩ := hB a ha
    obtain ⟨p,hp,hb,hk,he⟩ := hK a ha
    have hn : p ∉ s := fun h => (not_le_of_gt hb) (hs _ h).2.1
    refine ⟨insert p s, by rw [card_insert_of_notMem hn, hc], ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hy
    · exact ⟨hp,hk,he⟩
    · obtain ⟨hx,hb',ha'⟩ := hs _ hy
      exact ⟨hx,by omega,ha'⟩

/-- Each ordered quadruple of primitive residues supplies a whole box of
prime quadruples. The cutoff on n is independent of the residues. -/
theorem grow_local (m : ℕ) (hm : 0 < m) (J : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ a b c d : ℕ, a.Coprime m ∧ b.Coprime m ∧ c.Coprime m ∧
        d.Coprime m ∧ a^2+b^2+c^2+d^2 ≡ n [MOD m]) →
      let P := (range (n+1)).filter (fun p => p.Prime ∧ p^2 ≤ n)
      J^4 ≤ ((P ×ˢ P ×ˢ P ×ˢ P).filter (fun x =>
        x.1^2+x.2.1^2+x.2.2.1^2+x.2.2.2^2 ≡ n [MOD m])).card := by
  obtain ⟨K,hK⟩ := supply m hm J
  refine ⟨K^2, ?_⟩
  rintro n hn ⟨a,b,c,d,ha,hb,hc,hd,he⟩ P
  obtain ⟨A,ca,hA⟩ := hK a ha
  obtain ⟨B,cb,hB⟩ := hK b hb
  obtain ⟨C,cc,hC⟩ := hK c hc
  obtain ⟨D,cd,hD⟩ := hK d hd
  have inside (p : ℕ) (hp : p.Prime) (hk : p ≤ K) : p ∈ P := by
    have hs := (Nat.pow_le_pow_left hk 2).trans hn
    have hle : p ≤ p^2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hs⟩
  have count : (A ×ˢ B ×ˢ C ×ˢ D).card = J^4 := by
    simp only [card_product,ca,cb,cc,cd]
    ring
  rw [← count]
  apply card_le_card
  rintro ⟨p,q,r,s⟩ hx
  simp only [mem_product] at hx
  obtain ⟨hp,kp,ep⟩ := hA p hx.1
  obtain ⟨hq,kq,eq⟩ := hB q hx.2.1
  obtain ⟨hr,kr,er⟩ := hC r hx.2.2.1
  obtain ⟨hs,ks,es⟩ := hD s hx.2.2.2
  simp only [mem_filter, mem_product]
  exact ⟨⟨inside p hp kp, inside q hq kq, inside r hr kr, inside s hs ks⟩,
    ((((ep.pow 2).add (eq.pow 2)).add (er.pow 2)).add (es.pow 2)).trans he⟩

/-- The fourth Fourier moment is the modulus times the number of ordered
quadruples, with repetitions, in one given residue class of the sum of squares. -/
theorem moment (n q : ℕ) [NeZero q] (P : Finset ℕ) :
    (∑ t : ZMod q, (∑ p ∈ P, ZMod.stdAddChar (t * (p : ZMod q)^2))^4 *
      ZMod.stdAddChar (-(t * (n : ZMod q)))) =
    (q : ℂ) * (((P ×ˢ P ×ˢ P ×ˢ P).filter (fun x =>
      x.1^2 + x.2.1^2 + x.2.2.1^2 + x.2.2.2^2 ≡ n [MOD q])).card : ℂ) := by
  let T := P ×ˢ P ×ˢ P ×ˢ P
  let w : ℕ × ℕ × ℕ × ℕ → ℕ := fun x => x.1^2+x.2.1^2+x.2.2.1^2+x.2.2.2^2
  have expand (t : ZMod q) :
      (∑ p ∈ P, ZMod.stdAddChar (t * (p : ZMod q)^2))^4 *
        ZMod.stdAddChar (-(t * (n : ZMod q))) =
      ∑ x ∈ T, ZMod.stdAddChar (t * ((w x : ZMod q) - (n : ZMod q))) := by
    have four (z : ℂ) : z^4 = z*z*z*z := by ring
    rw [four]
    simp only [T, w, Finset.sum_product, Finset.sum_mul, Finset.mul_sum,
      Nat.cast_add, Nat.cast_pow, sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    ac_rfl
  have orth (x : ℕ × ℕ × ℕ × ℕ) :
      ∑ t : ZMod q, ZMod.stdAddChar (t * ((w x : ZMod q) - (n : ZMod q))) =
        if w x ≡ n [MOD q] then (q : ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff, ZMod.card]
    split <;> simp
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [orth]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The order-dividing-m characters of Z/(mL) are indexed injectively
by the characters of Z/m, via multiplication by L. -/
theorem fiber_inj (m L : ℕ) [NeZero m] [NeZero L] :
    Function.Injective (fun t : ZMod m => ((t.val * L : ℕ) : ZMod (m*L))) := by
  intro t u he
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have ht := Nat.mul_lt_mul_of_pos_right t.val_lt hL
  have hu := Nat.mul_lt_mul_of_pos_right u.val_lt hL
  have h := (ZMod.natCast_eq_natCast_iff (t.val*L) (u.val*L) (m*L)).mp he
  rw [Nat.ModEq, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] at h
  have e := Nat.eq_of_mul_eq_mul_right hL h
  exact ZMod.val_injective m e

theorem fiber_char (m L : ℕ) [NeZero m] [NeZero L] (t : ZMod m) (x : ℤ) :
    ZMod.stdAddChar (((t.val*L : ℕ) : ZMod (m*L)) * (x : ZMod (m*L))) =
    ZMod.stdAddChar (t * (x : ZMod m)) := by
  have h₁ := ZMod.stdAddChar_coe (N := m*L) (((t.val : ℤ)*L)*x)
  have h₂ := ZMod.stdAddChar_coe (N := m) ((t.val : ℤ)*x)
  push_cast at h₁ h₂ ⊢
  rw [ZMod.natCast_zmod_val] at h₂
  rw [h₁, h₂]
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp

theorem low_block (n m L : ℕ) [NeZero m] [NeZero L] (P : Finset ℕ) :
    (∑ t ∈ univ.image (fun s : ZMod m => ((s.val*L : ℕ) : ZMod (m*L))),
      (∑ p ∈ P, ZMod.stdAddChar (t * (p : ZMod (m*L))^2))^4 *
        ZMod.stdAddChar (-(t * (n : ZMod (m*L))))) =
    (∑ s : ZMod m, (∑ p ∈ P, ZMod.stdAddChar (s * (p : ZMod m)^2))^4 *
        ZMod.stdAddChar (-(s * (n : ZMod m)))) := by
  rw [sum_image (fiber_inj m L).injOn]
  refine sum_congr rfl fun s _ => ?_
  have h (p : ℕ) :
      ZMod.stdAddChar (((s.val*L : ℕ) : ZMod (m*L)) * (p : ZMod (m*L))^2) =
      ZMod.stdAddChar (s * (p : ZMod m)^2) := by
    have e := fiber_char m L s ((p : ℤ)^2)
    simp only [Int.cast_pow, Int.cast_natCast] at e
    exact e
  have hn := fiber_char m L s (-(n : ℤ))
  simp only [Int.cast_neg, Int.cast_natCast, mul_neg] at hn
  simp only [h, hn]

/-- Local arithmetic. The modulus can have arbitrary prime-power factors. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 24 = 4 → ∀ m : ℕ, 0 < m →
    ∃ a b c d : ℕ, a.Coprime m ∧ b.Coprime m ∧ c.Coprime m ∧
      d.Coprime m ∧ a^2+b^2+c^2+d^2 ≡ n [MOD m]

/-- A one-sided signed fourth-moment estimate on complementary frequencies.
The modulus m and allowed deficit C are fixed independently of n. -/
def H2 : Prop :=
  ∃ (m : ℕ) (_ : NeZero m), 5 ≤ m ∧ ∃ C N : ℕ,
    ∀ n : ℕ, N ≤ n → n % 48 = 4 →
      let P := (range (n+1)).filter (fun p => p.Prime ∧ p^2 ≤ n)
      (-(C : ℝ)) ≤ (∑ t ∈ univ \ univ.image (fun s : ZMod m => ((s.val*(n+1) : ℕ) : ZMod (m*(n+1)))),
        (∑ p ∈ P, ZMod.stdAddChar (t * (p : ZMod (m*(n+1)))^2))^4 *
          ZMod.stdAddChar (-(t * (n : ZMod (m*(n+1)))))).re

/-- With no wraparound in the full group, the coarse block pays any
fixed loss on the complementary block once it contains enough tuples. -/
theorem transfer (n m C : ℕ) [NeZero m] (hm : 5 ≤ m)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p^2 ≤ n)
    (hl : C < m * ((P ×ˢ P ×ˢ P ×ˢ P).filter (fun x =>
      x.1^2+x.2.1^2+x.2.2.1^2+x.2.2.2^2 ≡ n [MOD m])).card)
    (hh : -(C : ℝ) ≤ (∑ t ∈ univ \ univ.image (fun s : ZMod m => ((s.val*(n+1) : ℕ) : ZMod (m*(n+1)))),
        (∑ p ∈ P, ZMod.stdAddChar (t * (p : ZMod (m*(n+1)))^2))^4 *
          ZMod.stdAddChar (-(t * (n : ZMod (m*(n+1)))))).re) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = p^2 + q^2 + r^2 + s^2 := by
  let S := univ.image (fun s : ZMod m => ((s.val*(n+1) : ℕ) : ZMod (m*(n+1))))
  let f := fun t : ZMod (m*(n+1)) =>
      (∑ p ∈ P, ZMod.stdAddChar (t * (p : ZMod (m*(n+1)))^2))^4 *
        ZMod.stdAddChar (-(t * (n : ZMod (m*(n+1)))))
  have lo : (C : ℝ) < (∑ t ∈ S, f t).re := by
    unfold S f
    rw [low_block, moment, ← Nat.cast_mul, Complex.natCast_re]
    exact_mod_cast hl
  have pos : 0 < (∑ t, f t).re := by
    rw [← sum_sdiff S.subset_univ, Complex.add_re]
    change -(C : ℝ) ≤ (∑ t ∈ univ \ S, f t).re at hh
    linarith
  unfold f at pos
  rw [moment, ← Nat.cast_mul, Complex.natCast_re, Nat.cast_pos] at pos
  obtain ⟨⟨p,q,r,s⟩, hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  simp only [mem_filter, mem_product] at hx
  obtain ⟨⟨hp,hq,hr,hs⟩, h⟩ := hx
  obtain ⟨pp,lp⟩ := hP _ hp
  obtain ⟨pq,lq⟩ := hP _ hq
  obtain ⟨pr,lr⟩ := hP _ hr
  obtain ⟨ps,ls⟩ := hP _ hs
  have hw : 4*n < m*(n+1) := by nlinarith
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : p^2+q^2+r^2+s^2 < m*(n+1)),
    Nat.mod_eq_of_lt (by omega : n < m*(n+1))] at h
  exact ⟨p,q,r,s,pp,pq,pr,ps,h.symm⟩

theorem main : H1 → H2 → OMA.R_wpc_four_prime_squares_R1.H1 := by
  rintro h₁ ⟨m, hm0, hm, C, M, hh⟩
  obtain ⟨N, hl⟩ := grow_local m (by omega) (C+1)
  refine ⟨max N M, ?_⟩
  intro n hn hmod
  have h24 : n % 24 = 4 := by omega
  let P := (range (n+1)).filter (fun p => p.Prime ∧ p^2 ≤ n)
  refine transfer n m C hm P (fun _ hp => (mem_filter.mp hp).2) ?_ (hh n (by omega) hmod)
  have hc := hl n (by omega) (h₁ n h24 m (by omega))
  exact lt_of_lt_of_le (Nat.lt_succ_self C) ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
    (hc.trans (Nat.le_mul_of_pos_left _ (by omega))))

end OMA.R_wpc_four_prime_squares_R1_H1_R1
