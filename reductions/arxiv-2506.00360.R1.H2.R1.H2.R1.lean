import OMAReductions.R_arxiv_2506_00360_R1_H2_R1

/-!
For the transposition-only tiling problem, the registered parent uses the
positive-content partition criterion of Teng Fang and Binzhou Xia,
Corollary 1.8: https://arxiv.org/html/2506.00360v3 .

For n ≥ 2 and w > 0 we prove the exact width threshold for the existence of
a positive-content Young diagram on n boxes with rows of length at most w:
n+2 ≤ w². A packed rectangle attains the bound. Comparing each row with
the w by w square proves sharpness. Applying the criterion now restricts a
prime divisor p of n(n−1)/2 just above √(n+1) to four explicit quadratic
families of n. The other degrees have all such primes at most √(n+1).

The packing and partition formulations are from @ordinarybob’s registered
parent. Rothaus and Thompson observed the large-prime obstruction at
p ≥ √n+2, as noted by Fang and Xia before Theorem 1.7.
-/

namespace OMA.PartitionWidth

private def contentAt (i : ℕ) : List ℕ → ℤ
  | [] => 0
  | a :: L => (a:ℤ)*(a-2*(i:ℤ)-1) + contentAt (i+1) L

private theorem contentAt_zip (L : List ℕ) (i : ℕ) :
    contentAt i L = ((L.zipIdx i).map
      (fun p => (p.1:ℤ)*((p.1:ℤ)-2*(p.2:ℤ)-1))).sum := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih => simp [contentAt, List.zipIdx_cons, ih]

private theorem contentAt_append (L M : List ℕ) (i : ℕ) :
    contentAt i (L++M) = contentAt i L + contentAt (i+L.length) M := by
  induction L generalizing i with
  | nil => simp [contentAt]
  | cons a L ih => simp [contentAt,ih,Nat.add_comm,add_assoc]

private theorem contentAt_rect (w h i : ℕ) :
    contentAt i (List.replicate h w) = (h:ℤ)*w*(w-2*(i:ℤ)-h) := by
  induction h generalizing i with
  | zero => simp [contentAt]
  | succ h ih =>
    rw [List.replicate_succ, contentAt, ih]
    push_cast
    ring

private def packed (w h r : ℕ) := List.replicate h w ++ (if r=0 then [] else [r])

private theorem packed_content (w h r : ℕ) :
    contentAt 0 (packed w h r) = (h:ℤ)*w*(w-(h:ℤ)) + (r:ℤ)*(r-2*(h:ℤ)-1) := by
  rw [packed,contentAt_append,contentAt_rect]
  by_cases hr : r=0 <;> simp [hr,contentAt]

private theorem packed_sorted {w h r : ℕ} (hr : r<w) :
    (packed w h r).Pairwise (· ≥ ·) := by
  simp only [packed,List.pairwise_append]
  constructor
  · exact List.pairwise_replicate.mpr (Or.inr (by omega))
  split <;> simp_all; omega

private theorem packed_sum (w h r : ℕ) : (packed w h r).sum=h*w+r := by
  by_cases hr : r=0 <;> simp [packed,hr]

private theorem packed_mem {w h r a : ℕ} (hw : 0<w) (hr : r<w) (ha : a ∈ packed w h r) :
    0<a ∧ a≤w := by
  simp only [packed,List.mem_append] at ha
  rcases ha with ha|ha
  · obtain rfl := List.eq_of_mem_replicate ha
    omega
  · split at ha <;> simp_all; omega

private theorem packed_positive {w h r : ℕ} (_hr : r<w) (hn : 2≤h*w+r)
    (hw : h*w+r+2≤w^2) : 0<contentAt 0 (packed w h r) := by
  rw [packed_content]
  have hl : h<w := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_right w hle]
  by_cases h0 : h=0
  · subst h
    have hr2 : 2≤r := by simpa using hn
    simp only [Nat.cast_zero,sub_zero,zero_mul,zero_add,mul_zero]
    exact mul_pos (by omega) (by omega)
  have hI : (0:ℤ) < h := by omega
  have one : (0:ℤ) ≤ ((r:ℤ)-h)*((r:ℤ)-h-1) := by
    by_cases hle : r≤h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  by_cases hlast : h+1=w
  · have hsmall : r<h := by
      rw [← hlast] at _hr hw
      nlinarith
    have hpos : (0:ℤ) < ((h:ℤ)-r)*(h-r+1) := mul_pos (by omega) (by omega)
    rw [← hlast]
    push_cast
    nlinarith only [hpos]
  · have hpos : (0:ℤ) < (h:ℤ)*(w+1)*(w-h-1) :=
      mul_pos (mul_pos hI (by omega)) (by omega)
    nlinarith only [hpos,one]

/-- Every box wide enough for a positive-content diagram contains one of the
    required size. Pack complete rows of width w followed by at most one short row. -/
theorem exists_positive_diagram {n w : ℕ} (hn : 2≤n) (hw : n+2≤w^2) :
    ∃ L : List ℕ, L.Pairwise (· ≥ ·) ∧ L.sum=n ∧ (∀ a∈L, 0<a ∧ a≤w) ∧
      0 < (L.zipIdx.map (fun p => (p.1:ℤ)*((p.1:ℤ)-2*(p.2:ℤ)-1))).sum := by
  have hw0 : 0<w := by cases w with | zero => simp at hw | succ w => omega
  let h := n/w
  let r := n%w
  have hr : r<w := Nat.mod_lt _ hw0
  have hN : h*w+r=n := by simpa [h,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n w
  refine ⟨packed w h r,packed_sorted hr,(packed_sum _ _ _).trans hN,fun _ ha =>
    packed_mem hw0 hr ha,?_⟩
  rw [← contentAt_zip]
  exact packed_positive hr (hN ▸ hn) (hN ▸ hw)

open Finset

private def row (L : List ℕ) (i : ℕ) : ℕ := L[i]?.getD 0

private theorem row_anti {L : List ℕ} (h : L.Pairwise (· ≥ ·)) : Antitone (row L) := by
  intro i j hij
  by_cases hj : j<L.length
  · have hi : i<L.length := by omega
    rcases eq_or_lt_of_le hij with rfl | lt
    · rfl
    · simpa [row,List.getElem?_eq_getElem,hi,hj] using
        List.pairwise_iff_getElem.mp h i j hi hj lt
  · simp [row,List.getElem?_eq_none (by omega : L.length≤j)]

private theorem padded_sum (L : List ℕ) (k i : ℕ) (hk : L.length≤k)
    (f : ℕ → ℕ → ℤ) (hf : ∀ j, f j 0=0) :
    ∑ j ∈ range k, f (i+j) (row L j) =
      ((L.zipIdx i).map (fun p => f p.2 p.1)).sum := by
  induction k generalizing L i with
  | zero =>
    have h : L=[] := List.length_eq_zero_iff.mp (by omega)
    simp [h]
  | succ k ih =>
    cases L with
    | nil => simp [row,hf]
    | cons a L =>
      have h := ih L (i+1) (by simpa using hk)
      rw [sum_range_succ',List.zipIdx_cons,List.map_cons,List.sum_cons]
      simpa [row,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,add_comm] using
        congrArg (fun z => z+f i a) h

private def weight (i a : ℕ) : ℤ := (a:ℤ)*(a-2*(i:ℤ)-1)

private theorem row_count (L : List ℕ) {k : ℕ} (hk : L.length≤k) :
    ∑ j ∈ range k, (row L j:ℤ) = L.sum := by
  have h := padded_sum L k 0 hk (fun _ a => (a:ℤ)) (by simp)
  have H : (L.zipIdx.map (fun p => (p.1:ℤ))) = L.map Nat.cast := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 L,List.map_map]
    rfl
  rw [H] at h
  simpa using h

private theorem row_content (L : List ℕ) {k : ℕ} (hk : L.length≤k) :
    ∑ j ∈ range k, weight j (row L j) =
      (L.zipIdx.map (fun p => (p.1:ℤ)*((p.1:ℤ)-2*(p.2:ℤ)-1))).sum := by
  simpa [weight] using padded_sum L k 0 hk weight (by simp [weight])

private theorem square_content (w i : ℕ) :
    (((List.replicate w w).zipIdx i).map (fun p => weight p.2 p.1)).sum =
      (w:ℤ)*w*(-2*(i:ℤ)) := by
  suffices hh : ∀ h j : ℕ, (((List.replicate h w).zipIdx j).map
      (fun p => weight p.2 p.1)).sum = (h:ℤ)*w*(w-2*(j:ℤ)-h) by
    rw [hh]; ring
  intro h
  induction h with
  | zero => simp
  | succ h ih =>
    intro j
    rw [List.replicate_succ,List.zipIdx_cons,List.map_cons,List.sum_cons,ih]
    simp only [weight,Nat.cast_succ]
    ring

/-- Every sorted partition of n of width w and positive total content satisfies
    n ≤ w²−2. Compare its rows with the w by w square. The shortest row in
    the square separates the content of all missing cells from all outer cells. -/
theorem positive_diagram_width {L : List ℕ} {w : ℕ} (hw : 0<w)
    (hs : L.Pairwise (· ≥ ·)) (hwidth : ∀ a∈L, a≤w)
    (hpos : 0 < (L.zipIdx.map (fun p => (p.1:ℤ)*((p.1:ℤ)-2*(p.2:ℤ)-1))).sum) :
    L.sum+2 ≤ w^2 := by
  let k := max L.length w
  let S := List.replicate w w
  let c := row L (w-1)
  let T : ℤ := (c:ℤ)-w
  have hL : L.length≤k := le_max_left _ _
  have hS : S.length≤k := by simp [S,k]
  have hlast : w-1<k := by have := le_max_right L.length w; dsimp [k]; omega
  have size (i : ℕ) : row L i ≤ w := by
    by_cases hi : i<L.length
    · simpa [row,hi] using hwidth L[i] (List.getElem_mem hi)
    · simp [row,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  have hT : T≤0 := by dsimp [T,c]; have := size (w-1); omega
  have step (i : ℕ) : weight i (row L i) ≤ weight i (row S i) +
      T*((row L i:ℤ)-(row S i:ℤ)) + (if w-1=i then T else 0) := by
    by_cases hi : i<w
    · have hrow : row S i=w := by simp [row,S,hi]
      rw [hrow]
      have hlow : c≤row L i := row_anti hs (by omega : i≤w-1)
      have hg := size i
      have hcoef : T+1 ≤ (row L i:ℤ)+w-2*(i:ℤ)-1 := by dsimp [T]; omega
      have hmul := mul_le_mul_of_nonpos_left hcoef (show (row L i:ℤ)-w≤0 by omega)
      by_cases last : w-1=i
      · rw [if_pos last]
        have he : row L i=c := by rw [← last]
        dsimp [T,weight] at *
        nlinarith only [hmul,show (row L i:ℤ)=c by exact_mod_cast he]
      · rw [if_neg last]
        dsimp [weight]
        nlinarith only [hmul,show (row L i:ℤ)≤w by exact_mod_cast hg]
    · have hrow : row S i=0 := by simp [row,S,hi]
      have hle : row L i≤c := row_anti hs (show w - 1 ≤ i by omega)
      have hcoef : (row L i:ℤ)-2*(i:ℤ)-1≤T := by dsimp [T]; omega
      have hm := mul_le_mul_of_nonneg_left hcoef (show (0:ℤ)≤row L i by positivity)
      rw [hrow,if_neg (by omega)]
      simpa [weight,mul_comm] using hm
  have sum := sum_le_sum (s:=range k) (fun i _ => step i)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at sum
  rw [row_content L hL,row_content S hS,row_count L hL,row_count S hS] at sum
  have hc : (S.zipIdx.map (fun p => (p.1:ℤ)*((p.1:ℤ)-2*(p.2:ℤ)-1))).sum=0 := by
    simpa [weight,S] using square_content w 0
  have hSingle : (∑ i ∈ range k, if w-1=i then T else 0)=T := by simp [hlast]
  rw [hc,hSingle] at sum
  have he : S.sum=w*w := by simp [S]
  rw [he] at sum
  simp only [Nat.cast_mul] at sum
  by_contra! hsmall
  have hnon : 0≤(L.sum:ℤ)-(w:ℤ)*w+1 := by
    have hn : w*w≤L.sum+1 := by simpa [sq] using (show w^2≤L.sum+1 by omega)
    have hI : (w:ℤ)*w≤L.sum+1 := by exact_mod_cast hn
    linarith
  nlinarith only [sum,hpos,mul_nonpos_of_nonpos_of_nonneg hT hnon]

/-- The box-width threshold is necessary and sufficient. -/
theorem positive_diagram_iff {n w : ℕ} (hn : 2≤n) (hw : 0<w) :
    (∃ L : List ℕ, L.Pairwise (· ≥ ·) ∧ L.sum=n ∧ (∀ a∈L, 0<a ∧ a≤w) ∧
      0 < (L.zipIdx.map (fun p => (p.1:ℤ)*((p.1:ℤ)-2*(p.2:ℤ)-1))).sum) ↔ n+2≤w^2 := by
  constructor
  · rintro ⟨L,hL,rfl,ha,hpos⟩
    exact positive_diagram_width hw hL (fun a h => (ha a h).2) hpos
  · exact exists_positive_diagram hn

private def tests (n : ℕ) : Prop := ∀ L : List ℕ, L.Pairwise (· ≥ ·) → L.sum=n →
    (∀ a∈L, 0<a) →
    0 < (L.zipIdx.map (fun p => (p.1:ℤ)*((p.1:ℤ)-2*(p.2:ℤ)-1))).sum →
    n*(n-1)/2 ∣ (L.map Nat.factorial).prod

private theorem product_primes {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (h : p ∣ (L.map Nat.factorial).prod) : ∃ a∈L, p≤a := by
  induction L with
  | nil => simp [hp.ne_one] at h
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,hp.dvd_mul] at h
    rcases h with ha|hL
    · exact ⟨a,by simp,hp.dvd_factorial.mp ha⟩
    · obtain ⟨b,hb,hp'⟩ := ih hL
      exact ⟨b,by simp [hb],hp'⟩

/-- Every prime divisor of the size of the transposition class must pass
    the sharp Young-diagram width test. -/
theorem transposition_prime_bound {n p : ℕ} (hn : 2≤n) (ht : tests n)
    (hp : p.Prime) (hd : p∣n*(n-1)/2) : (p-1)^2≤n+1 := by
  by_contra! h
  obtain ⟨L,hL,hSum,hEntries,hContent⟩ := exists_positive_diagram hn (by omega : n+2≤(p-1)^2)
  have hit := ht L hL hSum (fun a ha => (hEntries a ha).1) hContent
  obtain ⟨a,ha,hle⟩ := product_primes hp L (dvd_trans hd hit)
  have := (hEntries a ha).2
  have := hp.pos
  omega

private theorem four_families {n p : ℕ} (hn : 2≤n) (hp : p.Prime)
    (hd : p∣n*(n-1)/2) (hlo : (p-1)^2≤n+1) (hhi : n+1<p^2) :
    n=p*(p-2) ∨ n=p*(p-2)+1 ∨ n=p*(p-1) ∨ n=p*(p-1)+1 := by
  have hd' : p∣n*(n-1) := dvd_trans hd (Nat.div_dvd_of_dvd n.even_mul_pred_self.two_dvd)
  obtain ⟨q,r,hr,he⟩ : ∃ q r : ℕ, r≤1 ∧ n=p*q+r := by
    rcases hp.dvd_mul.mp hd' with ⟨q,hq⟩|⟨q,hq⟩
    · exact ⟨q,0,by decide,by omega⟩
    · exact ⟨q,1,by decide,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : ℕ,p=b+2 := ⟨p-2,by have := hp.two_le; omega⟩
  rw [hb] at hlo hhi he ⊢
  rw [show b+2-1=b+1 by omega] at hlo ⊢
  simp only [Nat.add_sub_cancel] at *
  have hmid : b≤q := by
    by_contra! bad
    have hmul := Nat.mul_le_mul_left (b+2) (show q+1≤b by omega)
    nlinarith
  have hmid' : q<b+2 := by
    by_contra! bad
    have hmul := Nat.mul_le_mul_left (b+2) bad
    nlinarith
  have hr' : r=0 ∨ r=1 := by omega
  have hq' : q=b ∨ q=b+1 := by omega
  rcases hq' with rfl|e <;> rcases hr' with rfl|rfl <;> simp_all

end OMA.PartitionWidth

namespace OMA.R_arxiv_2506_00360_R1_H2_R1_H2_R1

open OMA.S_arxiv_2506_00360 OMA.PartitionWidth Finset Classical

private def packingBound (n : ℕ) : Prop :=
    ∀ E : Finset (SymmetricGroup n), 1∈E → (∀ y∈E, Equiv.Perm.sign y=1) →
      (∀ a∈E, ∀ b∈E, a≠b →
        ∀ t∈(univ.filter (· ∈ transpositions n)), ∀ s∈(univ.filter (· ∈ transpositions n)),
          t*a≠s*b) → E.card<(n-2).factorial

/-- Boundary degrees. The prime just above the square root forces the quotient
    of n or n−1 by p to be either p−2 or p−1. -/
def H1 : Prop := ∀ n p : ℕ, 10≤n → ¬n.Prime → p.Prime →
    (n=p*(p-2) ∨ n=p*(p-2)+1 ∨ n=p*(p-1) ∨ n=p*(p-1)+1) →
    n∣2*(n-2).factorial → tests n → packingBound n

/-- Interior degrees. Every prime factor of the number of transpositions is at
    most the square root of n+1. -/
def H2 : Prop := ∀ n : ℕ, 10≤n → ¬n.Prime →
    (∀ p : ℕ, p.Prime → p∣n*(n-1)/2 → p^2≤n+1) →
    n∣2*(n-2).factorial → tests n → packingBound n

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R1_H2_R1.H2 := by
  intro boundary interior n hn hcomp hfac hpart
  change tests n at hpart
  change packingBound n
  by_cases h : ∀ p : ℕ, p.Prime → p∣n*(n-1)/2 → p^2≤n+1
  · exact interior n hn hcomp h hfac hpart
  push Not at h
  obtain ⟨p,hp,hd,hgt⟩ := h
  have hlo := transposition_prime_bound (by omega : 2≤n) hpart hp hd
  exact boundary n p hn hcomp hp (four_families (by omega) hp hd hlo hgt) hfac hpart

end OMA.R_arxiv_2506_00360_R1_H2_R1_H2_R1
