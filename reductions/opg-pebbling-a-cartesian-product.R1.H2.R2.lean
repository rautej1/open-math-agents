import OMAReductions.R_opg_pebbling_a_cartesian_product_R1

/-!
For Graham's conjecture, route disjoint budgets along arbitrary, possibly
intersecting walks. A sufficiently large projection onto either target
fiber suffices. Both projections must therefore be deficient in any
counterexample. Credit: @rautej1.
-/

namespace OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R2

open SimpleGraph Finset Relation OMA.S_opg_pebbling_a_cartesian_product

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Send n units across an edge without disturbing an arbitrary reserve. -/
lemma push {a b : V} (hab : G.Adj a b) (n : ℕ) (R D : V → ℕ)
    (h : ∀ z, R z + (if a = z then 2 * n else 0) ≤ D z) :
    ∃ E, ReflTransGen (PebbleStep G) D E ∧
      ∀ z, R z + (if b = z then n else 0) ≤ E z := by
  induction n generalizing R D with
  | zero => exact ⟨D, .refl, by simpa using h⟩
  | succ n ih =>
    let F := Function.update (Function.update D a (D a - 2)) b (D b + 1)
    have ha := h a
    simp at ha
    have hs : PebbleStep G D F := ⟨a, b, hab, by omega, rfl⟩
    obtain ⟨E, hp, he⟩ := ih (fun z => R z + if b = z then 1 else 0) F (by
      intro z
      have hz := h z
      by_cases hza : z = a
      · subst z
        simp [F, hab.ne, hab.ne.symm]
        omega
      by_cases hzb : z = b
      · subst z
        simp [F, hab.ne] at hz ⊢
        omega
      simp [F, hza, hzb, Ne.symm hza, Ne.symm hzb] at hz ⊢
      exact hz)
    refine ⟨E, .head hs hp, fun z => ?_⟩
    have hz := he z
    split_ifs at * <;> omega

lemma along {a b : V} (p : G.Walk a b) (n : ℕ) (R D : V → ℕ)
    (h : ∀ z, R z + (if a = z then 2 ^ p.length * n else 0) ≤ D z) :
    ∃ E, ReflTransGen (PebbleStep G) D E ∧
      ∀ z, R z + (if b = z then n else 0) ≤ E z := by
  induction p generalizing D with
  | nil => exact ⟨D, .refl, by simpa using h⟩
  | cons ha p ih =>
    obtain ⟨F, hF, hf⟩ := push ha (2 ^ p.length * n) R D (by
      simpa only [Walk.length_cons, pow_succ', mul_assoc] using h)
    obtain ⟨E, hE, he⟩ := ih F hf
    exact ⟨E, hF.trans hE, he⟩

/-- Only the budgets must be disjoint. The walks may intersect arbitrarily. -/
theorem route {I : Type} (s : Finset I) (a b : I → V) (p : ∀ i, G.Walk (a i) (b i))
    (n : I → ℕ) (R D : V → ℕ)
    (h : ∀ z, R z + (∑ i ∈ s, if a i = z then 2 ^ (p i).length * n i else 0) ≤ D z) :
    ∃ E, ReflTransGen (PebbleStep G) D E ∧
      ∀ z, R z + (∑ i ∈ s, if b i = z then n i else 0) ≤ E z := by
  classical
  induction s using Finset.induction_on generalizing R D with
  | empty => exact ⟨D, .refl, by simpa using h⟩
  | @insert i s hi ih =>
    obtain ⟨F, hF, hf⟩ := along (p i) (n i)
      (fun z => R z + ∑ j ∈ s, if a j = z then 2 ^ (p j).length * n j else 0) D (by
        intro z
        simpa only [sum_insert hi, add_assoc, add_comm, add_left_comm] using h z)
    obtain ⟨E, hE, he⟩ := ih (fun z => R z + if b i = z then n i else 0) F (by
      intro z
      simpa only [add_assoc, add_comm, add_left_comm] using hf z)
    exact ⟨E, hF.trans hE, fun z => by simpa only [sum_insert hi, add_assoc] using he z⟩

/-- Lift a sequence of moves to an injectively embedded graph. Extra pebbles
at vertices in the image are harmless. -/
theorem liftPath (f : V → W) (hf : Function.Injective f)
    (edge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {A B : V → ℕ} (h : ReflTransGen (PebbleStep G) A B)
    (D : W → ℕ) (hD : ∀ z, A z ≤ D (f z)) :
    ∃ E, ReflTransGen (PebbleStep H) D E ∧ ∀ z, B z ≤ E (f z) := by
  induction h with
  | refl => exact ⟨D, .refl, hD⟩
  | @tail A' B' _ hs ih =>
    obtain ⟨F, hF, hle⟩ := ih
    rcases hs with ⟨a, b, hab, ha, rfl⟩
    refine ⟨_, .tail hF ⟨f a, f b, edge a b hab, ha.trans (hle a), rfl⟩, ?_⟩
    intro z
    by_cases hzb : z = b
    · subst z
      simpa using hle b
    by_cases hza : z = a
    · subst z
      simpa [hzb, hf.ne hzb] using Nat.sub_le_sub_right (hle a) 2
    simpa [hza, hzb, hf.ne hza, hf.ne hzb] using hle z

variable [Fintype V]

lemma trimMass (D : V → ℕ) (k : ℕ) (h : k ≤ ∑ v, D v) :
    ∃ A : V → ℕ, (∑ v, A v) = k ∧ ∀ v, A v ≤ D v := by
  induction k with
  | zero => exact ⟨fun _ => 0, by simp, fun _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨A, hm, ha⟩ := ih (by omega)
    have hex : ∃ v, A v < D v := by
      by_contra! hle
      have := Finset.sum_le_sum (s := univ) (fun v _ => hle v)
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨fun v => A v + if i = v then 1 else 0, ?_, ?_⟩
    · simp [sum_add_distrib, hm]
    · intro v
      by_cases hvi : i = v
      · subst v
        simpa using hi
      simpa [hvi] using ha v

lemma atThreshold (hc : G.Connected) : Solvable G (pebblingNumber G) := by
  apply Nat.sInf_mem (s := {k : ℕ | Solvable G k})
  refine ⟨∑ r, ∑ v, (2:ℕ) ^ G.dist v r, ?_⟩
  intro D hD r
  have : Nonempty V := ⟨r⟩
  have hm : (∑ v, 2 ^ G.dist v r) ≤ ∑ v, D v := by
    rw [hD]
    exact single_le_sum (f := fun y => ∑ v, (2:ℕ) ^ G.dist v y)
      (fun _ _ => Nat.zero_le _) (mem_univ r)
  obtain ⟨u, -, hu⟩ := exists_le_of_sum_le univ_nonempty hm
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u r
  obtain ⟨E, hE, he⟩ := along p 1 (fun _ => 0) D (by
    intro z
    by_cases h : u = z
    · subst z
      simpa [hp] using hu
    simp [h])
  exact ⟨E, hE, by simpa using he r⟩

theorem recover (hc : G.Connected) (f : V → W) (hf : Function.Injective f)
    (edge : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (D : W → ℕ) (hD : pebblingNumber G ≤ ∑ v, D (f v)) (r : V) :
    ∃ E, ReflTransGen (PebbleStep H) D E ∧ 1 ≤ E (f r) := by
  obtain ⟨A, hm, ha⟩ := trimMass (fun v => D (f v)) _ hD
  obtain ⟨B, hp, hb⟩ := atThreshold hc A hm r
  obtain ⟨E, hE, he⟩ := liftPath f hf edge hp D ha
  exact ⟨E, hE, hb.trans (he r)⟩

variable [Fintype W]

/-- Collect all independently affordable units on an embedded copy of another
graph. The sources can project onto that copy by any system of walks. -/
def H1 : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.Connected →
    ∀ f : V → W, Function.Injective f →
    (∀ a b, G.Adj a b → H.Adj (f a) (f b)) →
    ∀ (u : W → V) (p : ∀ i, H.Walk i (f (u i))) (D : W → ℕ),
      pebblingNumber G ≤ (∑ i, D i / 2 ^ (p i).length) →
      ∀ r : V, ∃ E, ReflTransGen (PebbleStep H) D E ∧ 1 ≤ E (f r)

theorem transport : H1 := by
  intro V W _ _ _ _ G H hc f hf edge u p D hD r
  let n := fun i => D i / 2 ^ (p i).length
  obtain ⟨F, hF, hfiber⟩ := route univ id (fun i => f (u i)) p n (fun _ => 0) D (by
    intro z
    simpa [n] using Nat.mul_div_le (D z) (2 ^ (p z).length))
  have hm : pebblingNumber G ≤ ∑ v, F (f v) := by
    refine hD.trans ?_
    have heq : (∑ v, ∑ i, if f (u i) = f v then n i else 0) = ∑ i, n i := by
      rw [sum_comm]
      simp [hf.eq_iff]
    change (∑ i, n i) ≤ _
    rw [← heq]
    exact sum_le_sum (fun v _ => by simpa using hfiber (f v))
  obtain ⟨E, hE, he⟩ := recover hc f hf edge F hm r
  exact ⟨E, hF.trans hE, he⟩

theorem fiber (h : H1) (hg : G.Connected) (hh : H.Connected)
    (D : V × W → ℕ) (x : V) (y : W)
    (hc : pebblingNumber H ≤ ∑ z : V × W, D z / 2 ^ G.dist z.1 x) :
    ∃ E, ReflTransGen (PebbleStep (G □ H)) D E ∧ 1 ≤ E (x,y) := by
  choose p hp using fun v => hg.exists_walk_length_eq_dist v x
  let f (w : W) : G →g (G □ H) :=
    ⟨fun v => (v,w), fun {_ _} ha => boxProd_adj.mpr (.inl ⟨ha,rfl⟩)⟩
  let q : ∀ z : V × W, (G □ H).Walk z (x,z.2) := fun z => (p z.1).map (f z.2)
  refine h W (V × W) H (G □ H) hh (fun v => (x,v))
    (fun _ _ he => congrArg Prod.snd he)
    (fun _ _ ha => boxProd_adj.mpr (.inr ⟨ha,rfl⟩)) Prod.snd q D ?_ y
  simpa only [q, Walk.length_map, hp] using hc

theorem fiber' (h : H1) (hg : G.Connected) (hh : H.Connected)
    (D : V × W → ℕ) (x : V) (y : W)
    (hc : pebblingNumber G ≤ ∑ z : V × W, D z / 2 ^ H.dist z.2 y) :
    ∃ E, ReflTransGen (PebbleStep (G □ H)) D E ∧ 1 ≤ E (x,y) := by
  choose p hp using fun w => hh.exists_walk_length_eq_dist w y
  let f (v : V) : H →g (G □ H) :=
    ⟨fun w => (v,w), fun {_ _} ha => boxProd_adj.mpr (.inr ⟨ha,rfl⟩)⟩
  let q : ∀ z : V × W, (G □ H).Walk z (z.1,y) := fun z => (p z.2).map (f z.1)
  refine h V (V × W) G (G □ H) hg (fun v => (v,y))
    (fun _ _ he => congrArg Prod.fst he)
    (fun _ _ ha => boxProd_adj.mpr (.inl ⟨ha,rfl⟩)) Prod.fst q D ?_ x
  simpa only [q, Walk.length_map, hp] using hc

/- A single pile can pay the whole cost of a path through both coordinates. -/
omit [Fintype V] [Fintype W] in
lemma direct (hg : G.Connected) (hh : H.Connected)
    (D : V × W → ℕ) (x : V) (y : W) (z : V × W)
    (h : 2 ^ (G.dist z.1 x + H.dist z.2 y) ≤ D z) :
    ∃ E, ReflTransGen (PebbleStep (G □ H)) D E ∧ 1 ≤ E (x,y) := by
  obtain ⟨p, hp⟩ := hg.exists_walk_length_eq_dist z.1 x
  obtain ⟨q, hq⟩ := hh.exists_walk_length_eq_dist z.2 y
  let f : G →g (G □ H) :=
    ⟨fun v => (v,z.2), fun {_ _} ha => boxProd_adj.mpr (.inl ⟨ha,rfl⟩)⟩
  let g : H →g (G □ H) :=
    ⟨fun w => (x,w), fun {_ _} ha => boxProd_adj.mpr (.inr ⟨ha,rfl⟩)⟩
  let path : (G □ H).Walk z (x,y) := (p.map f).append (q.map g)
  obtain ⟨E, hE, he⟩ := along path 1 (fun _ => 0) D (by
    intro w
    by_cases hw : z = w
    · subst w
      simpa [path, hp, hq] using h
    simp [hw])
  exact ⟨E, hE, by simpa using he (x,y)⟩

/-- A failed configuration is simultaneously deficient in both projections. -/
theorem necessary (h : H1) (hg : G.Connected) (hh : H.Connected)
    (D : V × W → ℕ) (x : V) (y : W)
    (hn : ¬∃ E, ReflTransGen (PebbleStep (G □ H)) D E ∧ 1 ≤ E (x,y)) :
    (∀ z, D z < 2 ^ (G.dist z.1 x + H.dist z.2 y)) ∧
    (∑ z, D z / 2 ^ G.dist z.1 x) < pebblingNumber H ∧
    (∑ z, D z / 2 ^ H.dist z.2 y) < pebblingNumber G :=
  ⟨fun z => lt_of_not_ge (fun ha => hn (direct hg hh D x y z ha)),
    lt_of_not_ge (fun ha => hn (fiber h hg hh D x y ha)),
    lt_of_not_ge (fun ha => hn (fiber' h hg hh D x y ha))⟩

/-- Dual certificate. Assign prices A and B to the two projections. C z
covers the largest unpaid remainder at vertex z up to the direct cost.
The right side therefore bounds the mass of any failed configuration. -/
theorem total_bound (hg : G.Connected) (hh : H.Connected)
    (D : V × W → ℕ) (x : V) (y : W)
    (hn : ¬∃ E, ReflTransGen (PebbleStep (G □ H)) D E ∧ 1 ≤ E (x,y))
    (A B : ℕ) (C : V × W → ℕ)
    (hc : ∀ z : V × W, ∀ m : ℕ, m < 2 ^ (G.dist z.1 x + H.dist z.2 y) →
      m ≤ C z + A * (m / 2 ^ G.dist z.1 x) + B * (m / 2 ^ H.dist z.2 y)) :
    (∑ z, D z) ≤ (∑ z, C z) + A * (pebblingNumber H - 1) + B * (pebblingNumber G - 1) := by
  obtain ⟨h0,h1,h2⟩ := necessary transport hg hh D x y hn
  have hp := sum_le_sum (s := univ) (fun z _ => hc z (D z) (h0 z))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hp
  exact hp.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left A
    (Nat.le_sub_one_of_lt h1)) _) (Nat.mul_le_mul_left B (Nat.le_sub_one_of_lt h2)))

/-- Only configurations that survive all three tests before and after each
possible opening move remain. All inequalities involve finite sums or
distances in the original factors. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected → 2 ≤ Fintype.card V → 2 ≤ Fintype.card W →
    G ≠ ⊤ → H ≠ ⊤ →
    ∀ (D : V × W → ℕ) (x : V) (y : W),
      (∑ z, D z) = pebblingNumber G * pebblingNumber H →
      (∀ F : V × W → ℕ, D = F ∨ PebbleStep (G □ H) D F →
        (∀ z, F z < 2 ^ (G.dist z.1 x + H.dist z.2 y)) ∧
        (∑ z, F z / 2 ^ G.dist z.1 x) < pebblingNumber H ∧
        (∑ z, F z / 2 ^ H.dist z.2 y) < pebblingNumber G) →
      ∃ E, ReflTransGen (PebbleStep (G □ H)) D E ∧ 1 ≤ E (x,y)

theorem main : H1 → H2 → OMA.R_opg_pebbling_a_cartesian_product_R1.H2 := by
  intro h1 h2 V W _ _ _ _ G H hg hh hv hw ng nh
  apply Nat.sInf_le (s := {k : ℕ | Solvable (G □ H) k})
  rintro D hd ⟨x,y⟩
  by_contra hn
  apply hn
  apply h2 V W G H hg hh hv hw ng nh D x y hd
  intro F hF
  apply necessary h1 hg hh F x y
  rintro ⟨E, hE, he⟩
  apply hn
  rcases hF with rfl | hs
  · exact ⟨E, hE, he⟩
  exact ⟨E, .head hs hE, he⟩

/-- A sufficient criterion on the two factor metrics. The certificate for
each target is checked one pile size at a time, independently at each vertex. -/
theorem metric_certificate (hg : G.Connected) (hh : H.Connected)
    (N : ℕ) (h : ∀ x : V, ∀ y : W, ∃ (A B : ℕ) (C : V × W → ℕ),
      (∑ z, C z) + A * (pebblingNumber H - 1) + B * (pebblingNumber G - 1) < N ∧
      ∀ z : V × W, ∀ m : ℕ, m < 2 ^ (G.dist z.1 x + H.dist z.2 y) →
        m ≤ C z + A * (m / 2 ^ G.dist z.1 x) + B * (m / 2 ^ H.dist z.2 y)) :
    pebblingNumber (G □ H) ≤ N := by
  apply Nat.sInf_le (s := {k : ℕ | Solvable (G □ H) k})
  rintro D hd ⟨x,y⟩
  obtain ⟨A,B,C,hN,hc⟩ := h x y
  by_contra hn
  have ht := total_bound hg hh D x y hn A B C hc
  rw [hd] at ht
  exact hN.not_ge ht

/-- In particular, this suffices for Graham whenever the distance cost and
the two pebbling numbers meet a single explicit numerical inequality. -/
theorem distance_criterion (hg : G.Connected) (hh : H.Connected)
    (k : ℕ) (hk : ∀ a b, 2 ^ G.dist a b ≤ k)
    (hle : Fintype.card V * Fintype.card W * (k-1) + k * (pebblingNumber H - 1) <
      pebblingNumber G * pebblingNumber H) :
    pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H := by
  refine metric_certificate hg hh _ (fun x y => ⟨k,0,fun _ => k-1,?_,?_⟩)
  · simpa [Fintype.card_prod] using hle
  · intro z m _
    have hmod := Nat.mod_lt m (show 0 < 2 ^ G.dist z.1 x by positivity)
    have hmul := Nat.mul_le_mul_right (m / 2 ^ G.dist z.1 x) (hk z.1 x)
    have hsum := Nat.mod_add_div m (2 ^ G.dist z.1 x)
    have := hk z.1 x
    simp only [zero_mul, add_zero]
    omega

end OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R2
