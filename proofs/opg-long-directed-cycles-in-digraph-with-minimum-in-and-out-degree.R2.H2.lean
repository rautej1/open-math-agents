import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2

/-!
# Jackson's conjecture at order 2d+2

Choose a longest directed cycle C. Every vertex outside C has a unique
nonneighbor on C. For an outside arc x → y, the cyclic shift of the
incoming positions of x together with its gap is contained in the
corresponding set for y. Equality forces consecutive gaps. This makes
an outside triangle impossible, since all three vertices could then
be inserted together. A source and a sink of the outside tournament
give the semidegree bound.
-/

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
open Finset
namespace OMA.NearTournament

variable {V : Type} {G : Digraph V}

/-- A simple path with an extra arc leaving its last vertex. -/
def Chain {n : ℕ} (G : Digraph V) (p : Fin (n+1) → V) (z : V) : Prop :=
  Function.Injective p ∧ (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) ∧ G.Adj (p (Fin.last n)) z

lemma Chain.push {n : ℕ} {p : Fin (n+1) → V} {u z : V}
    (h : Chain G p z) (hu : u ∉ Set.range p) (e : G.Adj u (p 0)) :
    Chain G (n := n+1) (Fin.cons u p) z := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨hu,h.1⟩, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using e
    · simpa only [Fin.castSucc_succ, Fin.cons_succ] using h.2.1 j
  · simpa only [← Fin.succ_last, Fin.cons_succ] using h.2.2

lemma Chain.tail {n : ℕ} {p : Fin (n+2) → V} {z : V}
    (h : Chain G p z) : Chain G (n := n) (Fin.tail p) z := by
  refine ⟨fun _ _ he => Fin.succ_injective _ (h.1 he), ?_, ?_⟩
  · intro i
    simpa only [Fin.tail, Fin.castSucc_succ] using h.2.1 i.succ
  · simpa only [Fin.tail, Fin.succ_last] using h.2.2

lemma Chain.loop {n : ℕ} {p : Fin (n+1) → V} (h : Chain G p (p 0)) :
    HasDirectedCycleOfLength G (n+1) := by
  refine ⟨p,h.1,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last]
    exact h.2.2
  · rw [show finRotate (n+1) j.castSucc = j.succ from finRotate_of_lt j.isLt]
    exact h.2.1 j

lemma outside_cons {n : ℕ} {p : Fin n → V} {x y : V}
    (h : x ∉ Set.range p) (ne : x ≠ y) : x ∉ Set.range (Fin.cons (α := fun _ => V) y p) := by
  rintro ⟨i,hi⟩
  cases i using Fin.cases with
  | zero => exact ne (by simpa using hi.symm)
  | succ i => exact h ⟨i,by simpa using hi⟩

lemma cut {n : ℕ} {c : Fin (n+1) → V}
    (hc : Function.Injective c) (he : ∀ i, G.Adj (c i) (c (finRotate _ i)))
    (i : Fin (n+1)) {x : V} (e : G.Adj (c i) x) :
    ∃ p : Fin (n+1) → V, Chain G p x ∧ Set.range p ⊆ Set.range c ∧
      p 0 = c (finRotate _ i) ∧ ∀ j, p (finRotate _ j) = c (finRotate _ (j + finRotate _ i)) := by
  let a := finRotate (n+1) i
  let p := fun j => c (j+a)
  have last : Fin.last n + a = i := by
    have e' : Fin.last n + 1 = (0 : Fin (n+1)) := by simp
    change Fin.last n + finRotate _ i = i
    rw [finRotate_apply, add_left_comm, e', add_zero]
  have next (j : Fin (n+1)) : p (finRotate _ j) = c (finRotate _ (j+a)) := by
    simp only [p, finRotate_apply]
    rw [add_right_comm]
  refine ⟨p, ⟨fun _ _ h => add_right_cancel (hc h), ?_, by simpa only [p,last] using e⟩,
    ?_, by simp [p,a], next⟩
  · intro j
    have h := next j.castSucc
    rw [show finRotate (n+1) j.castSucc = j.succ from finRotate_of_lt j.isLt] at h
    rw [h]
    exact he _
  · rintro _ ⟨j,rfl⟩
    exact ⟨j+a,rfl⟩

/-- A longest cycle rules out insertion of one, two or three vertices,
and replacing one cycle vertex by two new ones. -/
structure Long {m : ℕ} (G : Digraph V) (c : Fin m → V) : Prop where
  size : 2 ≤ m
  inj : Function.Injective c
  edge : ∀ i, G.Adj (c i) (c (finRotate m i))
  bound : ∀ n, HasDirectedCycleOfLength G n → n ≤ m

section Splice
variable {m : ℕ} {c : Fin m → V} {x y z : V}

lemma one (h : Long G c) (hx : x ∉ Set.range c)
    (i : Fin m) (inX : G.Adj (c i) x) : ¬ G.Adj x (c (finRotate _ i)) := by
  intro outX
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨p,hp,sub,start,_⟩ := cut h.inj h.edge i inX
    have q := hp.push (fun hx' => hx (sub hx')) (by rw [start]; exact outX)
    have t := h.bound _ q.loop
    omega

lemma two (h : Long G c) (hx : x ∉ Set.range c) (hy : y ∉ Set.range c)
    (ne : x ≠ y) (i : Fin m) (inX : G.Adj (c i) x) (xy : G.Adj x y) :
    ¬ G.Adj y (c (finRotate _ i)) ∧ ¬ G.Adj y (c (finRotate _ (finRotate _ i))) := by
  have hm := h.size
  obtain _ | _ | n := m
  · omega
  · omega
  obtain ⟨p,hp,sub,start,next⟩ := cut h.inj h.edge i inX
  constructor
  · intro outY
    have q := hp.push (fun hy' => hy (sub hy')) (by rw [start]; exact outY)
    have r := q.push (outside_cons (fun hx' => hx (sub hx')) ne) xy
    have t := h.bound _ r.loop
    omega
  · intro outY
    have tailSub : Set.range (Fin.tail p) ⊆ Set.range c := by
      rintro _ ⟨j,rfl⟩
      exact sub ⟨j.succ,rfl⟩
    have start' : Fin.tail p 0 = c (finRotate _ (finRotate _ i)) := by
      have ha := next 0
      rw [zero_add, show finRotate (n+2) 0 = (0 : Fin (n+1)).succ from finRotate_of_lt (Nat.succ_pos n)] at ha
      exact ha
    have q := hp.tail.push (fun hy' => hy (tailSub hy')) (by rw [start']; exact outY)
    have r := q.push (outside_cons (fun hx' => hx (tailSub hx')) ne) xy
    have t := h.bound _ r.loop
    omega

lemma three (h : Long G c) (hx : x ∉ Set.range c) (hy : y ∉ Set.range c)
    (hz : z ∉ Set.range c) (nxy : x ≠ y) (nyz : y ≠ z) (nxz : x ≠ z)
    (i : Fin m) (inX : G.Adj (c i) x) (xy : G.Adj x y) (yz : G.Adj y z) :
    ¬ G.Adj z (c (finRotate _ i)) := by
  intro outZ
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨p,hp,sub,start,_⟩ := cut h.inj h.edge i inX
    have q := hp.push (fun hz' => hz (sub hz')) (by rw [start]; exact outZ)
    have r := q.push (outside_cons (fun hy' => hy (sub hy')) nyz) yz
    have s := r.push (outside_cons (outside_cons (fun hx' => hx (sub hx')) nxz) nxy) xy
    have t := h.bound _ s.loop
    omega
end Splice

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/arxiv-1804.07104.R1.H1.lean#L86-L92 (via LTS Wiki)
lemma finRotate_val {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    (finRotate N k).val = (k.val + 1) % N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [finRotate_apply, Fin.val_add]
  have h1 : (1 : Fin (m + 2)).val = 1 := by
    simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
  rw [h1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a138004.R1.lean#L80-L86 (via LTS Wiki)
lemma finRotate_iterate_val {k : ℕ} (hk : 2 ≤ k) (t : ℕ) (i : Fin k) :
    ((finRotate k)^[t] i).val = (i.val + t) % k := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRotate_val hk, ih, Nat.mod_add_mod, add_assoc]

/-- Every nonempty proper subset of the positions has a last member in
some run of consecutive members. -/
lemma leave {k : ℕ} (hk : 2 ≤ k) (p : Fin k → Prop) {i j : Fin k} (hi : p i) (hj : ¬ p j) :
    ∃ a, p a ∧ ¬ p (finRotate k a) := by
  by_contra! h
  have every (t : ℕ) : p ((finRotate k)^[t] i) := by
    induction t with
    | zero => exact hi
    | succ t ih => rw [Function.iterate_succ_apply']; exact h _ ih
  have e : (finRotate k)^[k-i.val+j.val] i = j := by
    ext
    rw [finRotate_iterate_val hk, show i.val + (k-i.val+j.val) = k+j.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  exact hj (e ▸ every _)

-- Adapt the finite successor-walk argument to the present convention for cycles.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/opg-caccetta-haggkvist-conjecture.R2.H2.R1.H1.lean#L94-L125 (via LTS Wiki)
lemma exists_cycle [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (o : IsOriented G) (hdegree : ∀ v, 1 ≤ outdegree G v) :
    ∃ m, 2 ≤ m ∧ HasDirectedCycleOfLength G m := by
  classical
  have hnext : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := hdegree v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose next hnext using hnext
  let start : V := Classical.choice inferInstance
  let f : ℕ → V := fun i => next^[i] start
  have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) => f i.val) :=
    Fintype.not_injective_of_card_lt _ (by simp)
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
  have repeatAt (a b : ℕ) (lt : a < b) (eq : f a = f b) :
      ∃ x, x ∈ Function.periodicPts next := by
    refine ⟨f a, Function.mk_mem_periodicPts (show 0 < b-a by omega) ?_⟩
    change next^[b-a] (next^[a] start) = f a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]
    exact eq.symm
  obtain ⟨x,hx⟩ : ∃ x, x ∈ Function.periodicPts next := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact repeatAt _ _ h heq
    · exact repeatAt _ _ h heq.symm
  let m := Function.minimalPeriod next x
  have hp : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hm : 2 ≤ m := by
    by_contra! h
    have h1 : m = 1 := by omega
    have e : next^[m] x = x := Function.iterate_minimalPeriod
    rw [h1, Function.iterate_one] at e
    have l := hnext x
    rw [e] at l
    exact o _ _ l l
  refine ⟨m,hm,fun i => next^[i.val] x,?_,?_⟩
  · intro a b eq
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.isLt b.isLt eq)
  · intro a
    change G.Adj (next^[a.val] x) (next^[(finRotate m a).val] x)
    rw [finRotate_val hm]
    change G.Adj _ (next^[(a.val+1) % Function.minimalPeriod next x] x)
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    exact hnext _

lemma longest [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (o : IsOriented G) (hdegree : ∀ v, 1 ≤ outdegree G v) :
    ∃ m, ∃ c : Fin m → V, Long G c := by
  classical
  let s := (range (Fintype.card V + 1)).filter (fun k => 2 ≤ k ∧ HasDirectedCycleOfLength G k)
  have size (k : ℕ) (h : HasDirectedCycleOfLength G k) : k < Fintype.card V + 1 := by
    obtain ⟨c,hc,_⟩ := h
    exact Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective c hc)
  obtain ⟨k,hk,hc⟩ := exists_cycle o hdegree
  obtain ⟨m,hm,hmax⟩ := s.exists_max_image id
    ⟨k, mem_filter.mpr ⟨mem_range.mpr (size k hc),hk,hc⟩⟩
  obtain ⟨_,hm,c,inj,edge⟩ := mem_filter.mp hm
  refine ⟨m,c,hm,inj,edge,?_⟩
  intro n hn
  by_cases hn' : 2 ≤ n
  · exact hmax n (mem_filter.mpr ⟨mem_range.mpr (size n hn),hn',hn⟩)
  · omega

def Gap (G : Digraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x

def Sparse (G : Digraph V) : Prop := ∀ ⦃x y z⦄, Gap G x y → Gap G x z → y = z

lemma sparse [Fintype V] [DecidableRel G.Adj] {d : ℕ} (o : IsOriented G)
    (degree : ∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v) (hn : Fintype.card V = 2*d+2) :
    Sparse G := by
  classical
  intro x y z hy hz
  by_contra ne
  let I := univ.filter (fun v => G.Adj v x)
  let O := univ.filter (fun v => G.Adj x v)
  have disj : Disjoint I O := by
    exact disjoint_left.mpr fun _ h h' => o _ _ (mem_filter.mp h).2 (mem_filter.mp h').2
  have sub : ({x,y,z} : Finset V) ⊆ (I ∪ O)ᶜ := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    have nl : ¬ G.Adj x x := fun e => o x x e e
    rcases hw with rfl | rfl | rfl <;>
      simp [I, O, nl, hy.2.1, hy.2.2, hz.2.1, hz.2.2]
  have low := card_le_card sub
  have three : ({x,y,z} : Finset V).card = 3 := by simp [hy.1, hz.1, ne]
  have total := card_add_card_compl (I ∪ O)
  rw [card_union_of_disjoint disj] at total
  have hI : d ≤ I.card := (degree x).1
  have hO : d ≤ O.card := (degree x).2
  omega

section Outside
variable {m : ℕ} {c : Fin m → V} {x y z : V}

lemma neigh_distinct (h : Long G c) (o : IsOriented G) (i : Fin m) :
    c i ≠ c (finRotate _ i) := by
  intro eq
  have e := h.edge i
  rw [eq] at e
  exact o _ _ e e

/-- In a two-edge detour x → y off C, the existence of an exit
from y forces some arc from C to x near that exit. -/
lemma incoming (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) : ∃ i, G.Adj (c i) x := by
  by_contra! hno
  have prop (w : V) (r : Relation.ReflTransGen G.Adj w x) :
      w ∉ Set.range c ∧ ∀ i, ¬ G.Adj (c i) w := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨hx,hno⟩
    | @head u v uv _ ih =>
      have hu : u ∉ Set.range c := by rintro ⟨i,rfl⟩; exact ih.2 i uv
      refine ⟨hu, ?_⟩
      intro i e
      have ne : u ≠ v := by rintro rfl; exact o _ _ uv uv
      have a := two h hu ih.1 ne i e uv
      have g (j : Fin m) (hj : ¬ G.Adj v (c j)) : Gap G v (c j) :=
        ⟨fun eq => ih.1 ⟨j,eq.symm⟩,hj,ih.2 j⟩
      exact neigh_distinct h o _ (s (g _ a.1) (g _ a.2))
  let i : Fin m := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) h.size⟩
  exact (prop _ (strong (c i) x)).1 ⟨i,rfl⟩

lemma outgoing (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) : ∃ i, G.Adj x (c i) := by
  by_contra! hno
  have prop (w : V) (r : Relation.ReflTransGen G.Adj x w) :
      w ∉ Set.range c ∧ ∀ i, ¬ G.Adj w (c i) := by
    induction r with
    | refl => exact ⟨hx,hno⟩
    | @tail u v _ uv ih =>
      have hv : v ∉ Set.range c := by rintro ⟨i,rfl⟩; exact ih.2 i uv
      refine ⟨hv, ?_⟩
      intro i e
      have ne : u ≠ v := by rintro rfl; exact o _ _ uv uv
      obtain ⟨j,rfl⟩ := (finRotate m).surjective i
      obtain ⟨k,rfl⟩ := (finRotate m).surjective j
      have g (j : Fin m) (hj : ¬ G.Adj (c j) u) : Gap G u (c j) :=
        ⟨fun eq => ih.1 ⟨j,eq.symm⟩,ih.2 j,hj⟩
      exact neigh_distinct h o k (s (g _ fun a => (two h ih.1 hv ne k a uv).2 e)
        (g _ fun a => (two h ih.1 hv ne _ a uv).1 e))
  let i : Fin m := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) h.size⟩
  exact (prop _ (strong x (c i))).1 ⟨i,rfl⟩

/-- Each gap has an incoming predecessor and an outgoing successor. -/
lemma gap (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) :
    ∃ a : Fin m, G.Adj (c a) x ∧ Gap G x (c (finRotate _ a)) ∧
      G.Adj x (c (finRotate _ (finRotate _ a))) := by
  obtain ⟨i,hi⟩ := incoming h o s strong hx
  obtain ⟨j,hj⟩ := outgoing h o s strong hx
  obtain ⟨a,ha,ha'⟩ := leave h.size (fun i => G.Adj (c i) x) hi (o _ _ hj)
  have ga : Gap G x (c (finRotate _ a)) :=
    ⟨fun e => hx ⟨_,e.symm⟩,one h hx a ha,ha'⟩
  obtain ⟨b,hb,hb'⟩ := leave h.size (fun i => ¬ G.Adj x (c i)) (o _ _ hi)
    (not_not.mpr hj)
  have gb : Gap G x (c b) :=
    ⟨fun e => hx ⟨_,e.symm⟩,hb,fun e => hb' (one h hx b e)⟩
  have eq := h.inj (s ga gb)
  exact ⟨a,ha,ga,by rw [eq]; exact not_not.mp hb'⟩
end Outside

section Order
variable {m : ℕ} {c : Fin m → V} {x y z : V}

lemma distinct (o : IsOriented G) (xy : G.Adj x y) : x ≠ y := by
  rintro rfl
  exact o _ _ xy xy

lemma outside_complete (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (ne : x ≠ y) : G.Adj x y ∨ G.Adj y x := by
  by_contra! no
  obtain ⟨i,_,g,_⟩ := gap h o s strong hx
  exact hy ⟨_,s g ⟨ne,no.1,no.2⟩⟩

variable [DecidableRel G.Adj]

/-- Positions pointing into x together with the missing position. -/
def before (G : Digraph V) [DecidableRel G.Adj] (c : Fin m → V) (x : V) : Finset (Fin m) :=
  univ.filter (fun i => ¬ G.Adj x (c i))

lemma mem_before {i : Fin m} : i ∈ before G c x ↔ ¬ G.Adj x (c i) := by
  simp [before]

lemma shift (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (xy : G.Adj x y) :
    (before G c x).image (finRotate m) ⊆ before G c y := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  apply mem_before.mpr
  by_cases e : G.Adj (c i) x
  · exact (two h hx hy (distinct o xy) i e xy).1
  obtain ⟨a,ha,ga,_⟩ := gap h o s strong hx
  have gi : Gap G x (c i) := ⟨fun eq => hx ⟨_,eq.symm⟩,mem_before.mp hi,e⟩
  rw [h.inj (s gi ga)]
  exact (two h hx hy (distinct o xy) a ha xy).2

lemma monotone (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (xy : G.Adj x y) :
    (before G c x).card ≤ (before G c y).card := by
  have e := card_le_card (shift h o s strong hx hy xy)
  rwa [card_image_of_injective _ (finRotate m).injective] at e

/-- Equality in the shift inclusion forces the gap of y to come
immediately after the gap of x. In particular x points to that gap. -/
lemma tie (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (xy : G.Adj x y)
    (le : (before G c y).card ≤ (before G c x).card)
    {q : Fin m} (g : Gap G y (c q)) : G.Adj x (c q) := by
  have eq := eq_of_subset_of_card_le (shift h o s strong hx hy xy)
    (by rwa [card_image_of_injective _ (finRotate m).injective])
  have step (i : Fin m) : finRotate m i ∈ before G c y ↔ i ∈ before G c x := by
    rw [← eq, mem_image]
    constructor
    · rintro ⟨j,hj,e⟩
      exact (finRotate m).injective e ▸ hj
    · exact fun hi => ⟨i,hi,rfl⟩
  obtain ⟨a,_,ga,next⟩ := gap h o s strong hx
  let p := finRotate m a
  have ng : ¬ G.Adj y (c (finRotate m p)) :=
    mem_before.mp ((step p).mpr (mem_before.mpr ga.2.1))
  have no : ¬ G.Adj (c (finRotate m p)) y := by
    intro e
    exact (mem_before.mp ((step _).mp (mem_before.mpr (one h hy _ e)))) next
  have g' : Gap G y (c (finRotate m p)) := ⟨fun e => hy ⟨_,e.symm⟩,ng,no⟩
  rw [s g g']
  exact next

lemma triangle (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (hz : z ∉ Set.range c)
    (xy : G.Adj x y) (yz : G.Adj y z) : ¬ G.Adj z x := by
  intro zx
  have le := (monotone h o s strong hx hy xy).trans (monotone h o s strong hy hz yz)
  obtain ⟨a,ha,g,_⟩ := gap h o s strong hx
  exact three h hx hy hz (distinct o xy) (distinct o yz) (distinct o zx).symm a ha xy yz
    (tie h o s strong hz hx zx le g)

lemma outside_trans (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (hz : z ∉ Set.range c)
    (xy : G.Adj x y) (yz : G.Adj y z) : G.Adj x z := by
  have ne : x ≠ z := by rintro rfl; exact o _ _ xy yz
  exact (outside_complete h o s strong hx hz ne).resolve_right (triangle h o s strong hx hy hz xy yz)

end Order

-- Restrict the cone argument to a relation transitive and irreflexive on S.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/opg-monochromatic-reachability-vs-rainbow-triangles.R1.H1.lean#L25-L42 (via LTS Wiki)
lemma source_in [Fintype V] (S : Set V) (hn : S.Nonempty)
    (R : V → V → Prop) (hr : ∀ u, ¬ R u u)
    (ht : ∀ ⦃u v w⦄, u ∈ S → v ∈ S → w ∈ S → R u v → R v w → R u w) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ R y x := by
  classical
  let cone (x : V) := univ.filter (fun z => z ∈ S ∧ R x z)
  obtain ⟨x,hx,hmax⟩ := (univ.filter (fun x => x ∈ S)).exists_max_image (fun x => (cone x).card)
    (by obtain ⟨u,hu⟩ := hn; exact ⟨u, by simpa using hu⟩)
  have xs := (mem_filter.mp hx).2
  refine ⟨x,xs,?_⟩
  intro y hy hyx
  have sub : cone x ⊆ cone y := by
    intro z hz
    obtain ⟨h,hs,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h,hs,ht hy xs hs hyx e⟩
  have strict : cone x ⊂ cone y := (ssubset_iff_of_subset sub).mpr
    ⟨x, mem_filter.mpr ⟨mem_univ _,xs,hyx⟩,fun h => hr x (mem_filter.mp h).2.2⟩
  exact (card_lt_card strict).not_ge (hmax y (by simpa using hy))

lemma low_source [Fintype V] [DecidableRel G.Adj] {m : ℕ} {c : Fin m → V}
    (h : Long G c) (o : IsOriented G) (s : Sparse G) (strong : IsStrong G)
    {x : V} (hx : x ∉ Set.range c) (src : ∀ v, v ∉ Set.range c → ¬ G.Adj v x) :
    indegree G x + 1 ≤ (before G c x).card := by
  classical
  obtain ⟨i,_,g,_⟩ := gap h o s strong hx
  let I := univ.filter (fun v => G.Adj v x)
  have miss : c (finRotate m i) ∉ I := fun hmem => g.2.2 (mem_filter.mp hmem).2
  have sub : insert (c (finRotate m i)) I ⊆ (before G c x).image c := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_image_of_mem c (mem_before.mpr g.2.1)
    have wx := (mem_filter.mp hw).2
    have mem : w ∈ Set.range c := by by_contra ng; exact src w ng wx
    obtain ⟨j,rfl⟩ := mem
    exact mem_image_of_mem c (mem_before.mpr (o _ _ wx))
  have ineq := card_le_card sub
  rw [card_insert_of_notMem miss, card_image_of_injective _ h.inj] at ineq
  exact ineq

lemma low_sink [Fintype V] [DecidableRel G.Adj] {m : ℕ} {c : Fin m → V}
    (h : Long G c) {y : V} (snk : ∀ v, v ∉ Set.range c → ¬ G.Adj y v) :
    outdegree G y + (before G c y).card ≤ m := by
  classical
  let O := univ.filter (fun v => G.Adj y v)
  have sub : O ⊆ (before G c y)ᶜ.image c := by
    intro w hw
    have yw := (mem_filter.mp hw).2
    have mem : w ∈ Set.range c := by by_contra ng; exact snk w ng yw
    obtain ⟨j,rfl⟩ := mem
    exact mem_image_of_mem c (mem_compl.mpr (fun hm => mem_before.mp hm yw))
  have ineq : outdegree G y ≤ (before G c y)ᶜ.card := by
    have e := card_le_card sub
    rw [card_image_of_injective _ h.inj] at e
    exact e
  have total := card_add_card_compl (before G c y)
  rw [Fintype.card_fin] at total
  omega

/-- If a longest cycle misses any vertices, the source and sink
in the remaining transitive tournament bound its length from below. -/
theorem main [Fintype V] [Nonempty V] [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (o : IsOriented G) (strong : IsStrong G) (deg : ∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v)
    (hn : Fintype.card V = 2*d+2) :
    ∃ k, 2*d+1 ≤ k ∧ HasDirectedCycleOfLength G k := by
  classical
  obtain ⟨m,c,h⟩ := longest o (fun v => hd.trans (deg v).2)
  refine ⟨m,?_,c,h.inj,h.edge⟩
  have s := sparse o deg hn
  let S := (Set.range c)ᶜ
  by_cases hs : S.Nonempty
  · have irr : ∀ x, ¬ G.Adj x x := fun x e => o x x e e
    obtain ⟨x,hx,src⟩ := source_in S hs G.Adj irr
      (fun _ _ _ a b e => outside_trans h o s strong a b e)
    obtain ⟨y,hy,snk⟩ := source_in S hs (fun u v => G.Adj v u) irr
      (fun _ _ _ a b e uv vw => outside_trans h o s strong e b a vw uv)
    have le : (before G c x).card ≤ (before G c y).card := by
      by_cases ne : x = y
      · exact le_of_eq (by rw [ne])
      · exact monotone h o s strong hx hy ((outside_complete h o s strong hx hy ne).resolve_right (src y hy))
    have L := (low_source h o s strong hx src).trans le
    have U := low_sink h snk
    have I := (deg x).1
    have O := (deg y).2
    omega
  · have sur : Function.Surjective c := by
      intro x
      by_contra bad
      exact hs ⟨x,bad⟩
    have high := Fintype.card_le_of_surjective c sur
    rw [Fintype.card_fin] at high
    omega

end OMA.NearTournament

theorem OMA.solution : OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2.H2 := by
  intro V _ _ G _ d hd o strong deg hn
  exact OMA.NearTournament.main hd o strong deg hn
