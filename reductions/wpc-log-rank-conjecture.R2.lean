import OMAStatements.S_wpc_log_rank_conjecture

/-!
# Log-rank via overlapping rectangles of half rank

A zero cover in the Lovász–Saks protocol consists of rectangles on which
the matrix vanishes. Here a covering rectangle may contain both colours,
may overlap other rectangles arbitrarily, and need only have rank at most
half the rank of the whole matrix. No lower bound on its size is imposed.
The cover can be chosen afresh at every recursive call.

H1 is the Frobenius rank inequality. By using diagonal projections it
implies that at least one side of each rectangle, with no restriction
on the other side, has rank at most three quarters of the old rank.
Alice or Bob reports such a side containing their own input. If neither
can do so then the input is a one. Recursing with the unused rows or
columns zeroed keeps the two input types fixed.

H2 bounds the bit length d of a cover index at each rank scale n.
For positive n and rank below 2^n the resulting deterministic protocol
has depth at most 3n(d+2). The converse uses the zero leaves of an
ordinary protocol, so the relaxed cover problem is equivalent to log-rank
once H1 is supplied.
-/

namespace OMA.R_wpc_log_rank_conjecture_R2

open OMA.S_wpc_log_rank_conjecture

/-- Frobenius rank inequality. -/
def H1 : Prop :=
  ∀ (I J X Y : Type) [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    (P : Matrix I X ℝ) (M : Matrix X Y ℝ) (Q : Matrix Y J ℝ),
    (P * M).rank + (M * Q).rank ≤ M.rank + (P * (M * Q)).rank

/-- Every zero is covered. Only the rank of each rectangle is constrained.
We use zero padding to express the rank of a restriction. -/
def H2 : Prop :=
  ∃ k C : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool), (commMatrix f).rank < 2 ^ n →
    ∃ (A : (Fin (C * n ^ k) → Bool) → X → Bool) (B : (Fin (C * n ^ k) → Bool) → Y → Bool),
      (∀ x y, f x y = false → ∃ i, A i x = true ∧ B i y = true) ∧
      ∀ i, 2 * (commMatrix fun x y => A i x && f x y && B i y).rank ≤ (commMatrix f).rank

section Protocols
variable {X Y : Type}

lemma sendBits (d b : ℕ) (g : X → Y → Fin d → Bool)
    (localBit : ∀ i, (∃ a : X → Bool, ∀ x y, g x y i = a x) ∨
                     (∃ a : Y → Bool, ∀ x y, g x y i = a y))
    (K : (Fin d → Bool) → Protocol X Y) (hk : ∀ i, (K i).depth ≤ b) :
    ∃ p : Protocol X Y, p.depth ≤ d + b ∧ ∀ x y, p.eval x y = (K (g x y)).eval x y := by
  induction d with
  | zero =>
    let i : Fin 0 → Bool := fun _ => false
    refine ⟨K i, by simpa using hk i, ?_⟩
    intro x y
    rw [show g x y = i by funext j; exact Fin.elim0 j]
  | succ d ih =>
    have branch (v : Bool) :=
      ih (fun x y => Fin.tail (g x y)) (fun i => localBit i.succ)
        (fun i => K (Fin.cons v i)) (fun i => hk _)
    obtain ⟨p,hp,ep⟩ := branch false
    obtain ⟨q,hq,eq⟩ := branch true
    rcases localBit 0 with ⟨a,ha⟩ | ⟨a,ha⟩
    · refine ⟨.alice a p q, by simp only [Protocol.depth]; omega, ?_⟩
      intro x y
      rw [Protocol.eval, ← ha x y, ep, eq]
      cases h : g x y 0 <;> simp [← h, Fin.cons_self_tail]
    · refine ⟨.bob a p q, by simp only [Protocol.depth]; omega, ?_⟩
      intro x y
      rw [Protocol.eval, ← ha x y, ep, eq]
      cases h : g x y 0 <;> simp [← h, Fin.cons_self_tail]

/-- At most two control bits and one index are sent. If no side applies,
coverage of the zeros allows the players to return true immediately. -/
lemma dispatch (d b : ℕ) (f : X → Y → Bool)
    (A : (Fin d → Bool) → X → Prop) (B : (Fin d → Bool) → Y → Prop)
    (cover : ∀ x y, f x y = false → ∃ i, A i x ∨ B i y)
    (rows : ∀ i, ∃ p : Protocol X Y, p.depth ≤ b ∧ ∀ x y, A i x → p.eval x y = f x y)
    (cols : ∀ i, ∃ p : Protocol X Y, p.depth ≤ b ∧ ∀ x y, B i y → p.eval x y = f x y) :
    ∃ p : Protocol X Y, p.depth ≤ d + b + 2 ∧ ∀ x y, p.eval x y = f x y := by
  classical
  choose L ld le using rows
  choose R rd re using cols
  let g (x : X) : Fin d → Bool :=
    if h : ∃ i, A i x then h.choose else fun _ => false
  let h (y : Y) : Fin d → Bool :=
    if t : ∃ i, B i y then t.choose else fun _ => false
  obtain ⟨p,hp,ep⟩ := sendBits d b (fun x _ => g x)
    (fun i => Or.inl ⟨fun x => g x i, fun _ _ => rfl⟩) L ld
  obtain ⟨q,hq,eq⟩ := sendBits d b (fun _ y => h y)
    (fun i => Or.inr ⟨fun y => h y i, fun _ _ => rfl⟩) R rd
  refine ⟨.alice (fun x => decide (∃ i, A i x))
          (.bob (fun y => decide (∃ i, B i y)) (.leaf true) q) p,
        by simp only [Protocol.depth]; omega, ?_⟩
  intro x y
  by_cases ha : ∃ i, A i x
  · have hg : A (g x) x := by simpa [g, ha] using ha.choose_spec
    simpa [Protocol.eval, ha] using (ep x y).trans (le (g x) x y hg)
  by_cases hb : ∃ i, B i y
  · have hh : B (h y) y := by simpa [h, hb] using hb.choose_spec
    simpa [Protocol.eval, ha, hb] using (eq x y).trans (re (h y) x y hh)
  have ht : f x y = true := by
    cases t : f x y with
    | true => rfl
    | false =>
      obtain ⟨i,hi⟩ := cover x y t
      exact False.elim (hi.elim (fun h => ha ⟨i,h⟩) (fun h => hb ⟨i,h⟩))
  simp [Protocol.eval, ha, hb, ht]

end Protocols

lemma zero_false {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y → Bool) (h : (commMatrix f).rank = 0) (x : X) (y : Y) :
    f x y = false := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  have e := LinearMap.congr_fun h (Pi.single y 1)
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at e
  have g := congrFun e x
  change (if f x y then (1:ℝ) else 0) = 0 at g
  simpa using g

section Descent
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma rankSide (lin : H1) (f : X → Y → Bool) (a : X → Bool) (b : Y → Bool)
    (low : 2 * (commMatrix fun x y => a x && f x y && b y).rank ≤ (commMatrix f).rank) :
    4 * (commMatrix fun x y => a x && f x y).rank ≤ 3 * (commMatrix f).rank ∨
    4 * (commMatrix fun x y => f x y && b y).rank ≤ 3 * (commMatrix f).rank := by
  let P := Matrix.diagonal fun x => if a x then (1:ℝ) else 0
  let Q := Matrix.diagonal fun y => if b y then (1:ℝ) else 0
  have r : P * commMatrix f = commMatrix (fun x y => a x && f x y) := by
    ext x y
    rw [Matrix.diagonal_mul]
    cases ha : a x <;> simp [commMatrix,ha]
  have c : commMatrix f * Q = commMatrix (fun x y => f x y && b y) := by
    ext x y
    rw [Matrix.mul_diagonal]
    cases hb : b y <;> simp [commMatrix,hb]
  have rect : P * (commMatrix f * Q) = commMatrix (fun x y => a x && f x y && b y) := by
    rw [← Matrix.mul_assoc, r]
    ext x y
    rw [Matrix.mul_diagonal]
    cases hb : b y <;> simp [commMatrix,hb]
  have h := lin _ _ _ _ P (commMatrix f) Q
  rw [rect, r, c] at h
  omega

lemma descent (lin : H1) (n d : ℕ)
    (cover : ∀ f : X → Y → Bool, (commMatrix f).rank < 2 ^ n →
      ∃ (A : (Fin d → Bool) → X → Bool) (B : (Fin d → Bool) → Y → Bool),
        (∀ x y, f x y = false → ∃ i, A i x = true ∧ B i y = true) ∧
        ∀ i, 2 * (commMatrix fun x y => A i x && f x y && B i y).rank ≤ (commMatrix f).rank)
    (t : ℕ) (f : X → Y → Bool)
    (hn : (commMatrix f).rank < 2 ^ n) (ht : (commMatrix f).rank * 3 ^ t < 4 ^ t) :
    ∃ p : Protocol X Y, p.depth ≤ t * (d+2) ∧ ∀ x y, p.eval x y = f x y := by
  induction t generalizing f with
  | zero =>
    have hz : (commMatrix f).rank = 0 := by simpa using ht
    exact ⟨.leaf false, by simp [Protocol.depth], fun x y => (zero_false f hz x y).symm⟩
  | succ t ih =>
    obtain ⟨A,B,hcov,hsmall⟩ := cover f hn
    have recurse (g : X → Y → Bool) (hg : 4 * (commMatrix g).rank ≤ 3 * (commMatrix f).rank) :
        ∃ p : Protocol X Y, p.depth ≤ t * (d+2) ∧ ∀ x y, p.eval x y = g x y := by
      apply ih g (by omega)
      rw [pow_succ, pow_succ] at ht
      nlinarith only [ht, Nat.mul_le_mul_right (3 ^ t) hg]
    let L (i : Fin d → Bool) (x : X) :=
      A i x = true ∧ 4 * (commMatrix fun u v => A i u && f u v).rank ≤ 3 * (commMatrix f).rank
    let R (i : Fin d → Bool) (y : Y) :=
      B i y = true ∧ 4 * (commMatrix fun u v => f u v && B i v).rank ≤ 3 * (commMatrix f).rank
    have sides (x y) (hxy : f x y = false) : ∃ i, L i x ∨ R i y := by
      obtain ⟨i,ha,hb⟩ := hcov x y hxy
      refine ⟨i,?_⟩
      rcases rankSide lin f (A i) (B i) (hsmall i) with h | h
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨hb,h⟩
    rw [Nat.succ_mul, show t * (d+2) + (d+2) = d + t * (d+2) + 2 by omega]
    apply dispatch d (t * (d+2)) f L R sides
    · intro i
      by_cases good : 4 * (commMatrix fun u v => A i u && f u v).rank ≤ 3 * (commMatrix f).rank
      · obtain ⟨p,hp,ep⟩ := recurse (fun u v => A i u && f u v) good
        exact ⟨p,hp,fun x y h => by simpa [h.1] using ep x y⟩
      · exact ⟨.leaf false, Nat.zero_le _, fun _ _ h => False.elim (good h.2)⟩
    · intro i
      by_cases good : 4 * (commMatrix fun u v => f u v && B i v).rank ≤ 3 * (commMatrix f).rank
      · obtain ⟨p,hp,ep⟩ := recurse (fun u v => f u v && B i v) good
        exact ⟨p,hp,fun x y h => by simpa [h.1] using ep x y⟩
      · exact ⟨.leaf false, Nat.zero_le _, fun _ _ h => False.elim (good h.2)⟩

end Descent

lemma scale (r : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ r < 2 ^ n ∧ (n : ℝ) ≤ Real.logb 2 r + 1 := by
  by_cases hr : r = 0
  · subst r
    exact ⟨1,by norm_num,by norm_num,by norm_num⟩
  have hp : (0:ℝ) < r := by positivity
  have hn := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ r by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)
  let n := ⌊Real.logb 2 r⌋₊ + 1
  refine ⟨n, Nat.succ_pos _, ?_, ?_⟩
  · have hs : Real.logb 2 r < (n : ℝ) := by
      simpa [n] using Nat.lt_floor_add_one (Real.logb 2 r)
    have h := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) hp).mp hs
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  · simpa [n] using add_le_add_left (Nat.floor_le hn) (1:ℝ)

lemma scale_three (r n : ℕ) (hr : r < 2 ^ n) : r * 3 ^ (3*n) < 4 ^ (3*n) := by
  apply (Nat.mul_lt_mul_of_pos_right hr (by positivity : 0 < 3 ^ (3*n))).trans_le
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by decide : 2 * 3 ^ 3 ≤ 4 ^ 3) n

lemma absorb (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y+1) :
    x ^ k ≤ 2 ^ k * (y ^ k + 1) := by
  rcases le_total y 1 with h1 | h1
  · calc
      _ ≤ 2 ^ k := pow_le_pow_left₀ hx (by linarith) _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hy k])
  · calc
      _ ≤ (2*y) ^ k := pow_le_pow_left₀ hx (by linarith) _
      _ = 2 ^ k * y ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma logRank_nonneg (r : ℕ) : 0 ≤ Real.logb 2 r := by
  by_cases hr : r = 0
  · simp [hr]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)

section Converse
variable {X Y : Type}

/-- Split a nonempty transcript into its head and tail. -/
lemma bitsEx (d : ℕ) (R : (Fin (d+1) → Bool) → Prop) :
    (∃ i, R i) ↔ (∃ i, R (Fin.cons false i)) ∨ ∃ i, R (Fin.cons true i) := by
  constructor
  · rintro ⟨i,hi⟩
    rw [← Fin.cons_self_tail i] at hi
    cases t : i 0 with
    | false => exact Or.inl ⟨Fin.tail i, by rw [← t]; exact hi⟩
    | true => exact Or.inr ⟨Fin.tail i, by rw [← t]; exact hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩) <;> exact ⟨_,hi⟩

/-- A zero leaf of a protocol gives a zero rectangle. Padding transcripts
lets us index all such rectangles by the same number of bits. -/
lemma leafCover (d : ℕ) (p : Protocol X Y) (fit : p.depth ≤ d) :
    ∃ (A : (Fin d → Bool) → X → Bool) (B : (Fin d → Bool) → Y → Bool),
      ∀ x y, p.eval x y = false ↔ ∃ i, A i x = true ∧ B i y = true := by
  induction p generalizing d with
  | leaf b =>
    refine ⟨fun _ _ => !b, fun _ _ => true, ?_⟩
    intro x y
    cases b <;> simp [Protocol.eval]
  | alice g p q ihp ihq =>
    cases d with
    | zero => simp [Protocol.depth] at fit
    | succ d =>
      simp only [Protocol.depth] at fit
      obtain ⟨Ap,Bp,hp⟩ := ihp d (by omega)
      obtain ⟨Aq,Bq,hq⟩ := ihq d (by omega)
      refine ⟨(fun i x => if i 0 then g x && Aq (Fin.tail i) x else !g x && Ap (Fin.tail i) x),
              (fun i y => if i 0 then Bq (Fin.tail i) y else Bp (Fin.tail i) y), ?_⟩
      intro x y
      rw [bitsEx]
      cases hg : g x <;> simp [Protocol.eval,hg,hp,hq]
  | bob g p q ihp ihq =>
    cases d with
    | zero => simp [Protocol.depth] at fit
    | succ d =>
      simp only [Protocol.depth] at fit
      obtain ⟨Ap,Bp,hp⟩ := ihp d (by omega)
      obtain ⟨Aq,Bq,hq⟩ := ihq d (by omega)
      refine ⟨(fun i x => if i 0 then Aq (Fin.tail i) x else Ap (Fin.tail i) x),
              (fun i y => if i 0 then g y && Bq (Fin.tail i) y else !g y && Bp (Fin.tail i) y), ?_⟩
      intro x y
      rw [bitsEx]
      cases hg : g y <;> simp [Protocol.eval,hg,hp,hq]

/-- Send one truth-table row to see that the infimum is attained. -/
lemma best [Fintype Y] (f : X → Y → Bool) :
    ∃ p : Protocol X Y, p.depth = commComplexity f ∧ ∀ x y, p.eval x y = f x y := by
  let e := Fintype.equivFin Y
  let K (i : Fin (Fintype.card Y) → Bool) : Protocol X Y :=
    .bob (fun y => i (e y)) (.leaf false) (.leaf true)
  obtain ⟨p,_,ep⟩ := sendBits (Fintype.card Y) 1 (fun x _ i => f x (e.symm i))
    (fun i => Or.inl ⟨fun x => f x (e.symm i),fun _ _ => rfl⟩) K
    (by intro i; simp [K,Protocol.depth])
  apply Nat.sInf_mem (s := {d | ∃ q : Protocol X Y,
    q.depth = d ∧ ∀ x y, q.eval x y = f x y})
  exact ⟨p.depth,p,rfl,fun x y => by simpa [K,Protocol.eval] using ep x y⟩

lemma converse (hyp : ∃ (k : ℕ) (C : ℝ), ∀ (X Y : Type)
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool),
    (commComplexity f : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C) : H2 := by
  obtain ⟨k,C,h⟩ := hyp
  refine ⟨k,2*⌈C⌉₊,?_⟩
  intro n hn X Y _ _ _ _ f hr
  have lg : Real.logb 2 (commMatrix f).rank ≤ n := by
    by_cases hz : (commMatrix f).rank = 0
    · simp [hz]
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast hr.le
  have cost : commComplexity f ≤ 2 * ⌈C⌉₊ * n ^ k := by
    have hc := Nat.le_ceil C
    have hpow : (1:ℝ) ≤ (n:ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hn)
    have hlg := logRank_nonneg (commMatrix f).rank
    have realcost : (commComplexity f : ℝ) ≤ 2 * (⌈C⌉₊:ℝ) * (n:ℝ) ^ k := by
      calc
        _ ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C := h X Y f
        _ ≤ (⌈C⌉₊:ℝ) * Real.logb 2 (commMatrix f).rank ^ k + ⌈C⌉₊ := by gcongr
        _ ≤ (⌈C⌉₊:ℝ) * (n:ℝ) ^ k + (⌈C⌉₊:ℝ) * (n:ℝ) ^ k := by
          apply add_le_add
          · gcongr
          · exact le_mul_of_one_le_right (by positivity) hpow
        _ = _ := by ring
    exact_mod_cast realcost
  obtain ⟨p,hp,ep⟩ := best f
  obtain ⟨A,B,hcover⟩ := leafCover _ p (hp.le.trans cost)
  refine ⟨A,B,fun x y hxy => (hcover x y).mp ((ep x y).trans hxy), ?_⟩
  intro i
  have hz : (commMatrix fun x y => A i x && f x y && B i y) = 0 := by
    ext x y
    by_cases ha : A i x = true
    · by_cases hb : B i y = true
      · have hf := (ep x y).symm.trans ((hcover x y).mpr ⟨i,ha,hb⟩)
        simp [commMatrix,hf]
      · simp [commMatrix,hb]
    · simp [commMatrix,ha]
  simp [hz]

end Converse

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro lin ⟨k,C,h⟩
  refine ⟨k+1, 3 * ((C:ℝ)+2) * 2 ^ (k+1), ?_⟩
  intro X Y _ _ _ _ f
  obtain ⟨n,hn,hr,hlog⟩ := scale (commMatrix f).rank
  obtain ⟨p,hp,ep⟩ := descent lin n (C*n^k) (h n hn X Y) (3*n) f hr (scale_three _ _ hr)
  have hc : commComplexity f ≤ 3 * (C+2) * n ^ (k+1) := by
    have hpow : 1 ≤ n ^ k := one_le_pow₀ hn
    calc
      _ ≤ p.depth := Nat.sInf_le (s := {d | ∃ q : Protocol X Y,
        q.depth = d ∧ ∀ x y, q.eval x y = f x y}) ⟨p,rfl,ep⟩
      _ ≤ 3*n*(C*n^k+2) := hp
      _ ≤ 3*n*((C+2)*n^k) := by
        apply Nat.mul_le_mul_left
        rw [add_mul]
        omega
      _ = 3 * (C+2) * n ^ (k+1) := by ring
  have hcast : (commComplexity f:ℝ) ≤ 3 * ((C:ℝ)+2) * (n:ℝ) ^ (k+1) := by
    exact_mod_cast hc
  apply hcast.trans
  apply (mul_le_mul_of_nonneg_left (absorb (k+1) (by positivity)
    (logRank_nonneg _) hlog) (by positivity : (0:ℝ) ≤ 3 * (C+2:ℝ))).trans
  exact le_of_eq (by ring)

end OMA.R_wpc_log_rank_conjecture_R2
