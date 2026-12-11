import OMAReductions.R_arxiv_2605_12793_R1

/- Credit: @rautej1. A surjective one-generator presentation of an infinite
group numbers its elements by the integers. Count a returning word by its
positive positions, then use the central binomial recurrence to obtain the
normalized quadratic equation for the complete formal return series. -/
namespace CyclicWalk
open Finset PowerSeries OMA.S_arxiv_2605_12793
variable {G : Type} [Group G] (p : FreeGroup (Fin 1) →* G)

theorem mark [Infinite G] (onto : Function.Surjective p) :
    Function.Injective (fun n : ℤ => (p (FreeGroup.of (0 : Fin 1)))^n) ∧ VirtuallyFree G := by
  let e := FreeGroup.equivIntOfUnique (α:=Fin 1)
  let a := FreeGroup.of (0 : Fin 1)
  have form (w : FreeGroup (Fin 1)) : a ^ (e w) = w := e.left_inv w
  have all (x : G) : x ∈ Subgroup.zpowers (p a) := by
    obtain ⟨w,rfl⟩ := onto x
    exact ⟨e w,by change p a ^ e w = p w; rw [← map_zpow,form]⟩
  have inf := Infinite.orderOf_eq_zero_of_forall_mem_zpowers all
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp inf)
  refine ⟨inj,?_⟩
  have mono : Function.Injective p := by
    intro x y he
    apply e.injective
    apply inj
    change p a ^ e x = p a ^ e y
    rwa [← map_zpow,← map_zpow,form,form]
  exact ⟨⊤,inferInstance,Fin 1,⟨Subgroup.topEquiv.trans (MulEquiv.ofBijective p ⟨mono,onto⟩).symm⟩⟩

def positions (n : ℕ) : (Fin n → Fin 1 × Bool) ≃ Finset (Fin n) where
  toFun w := univ.filter fun i => (w i).2 = true
  invFun s i := (0,decide (i ∈ s))
  left_inv w := by
    funext i
    apply Prod.ext (Subsingleton.elim _ _)
    cases h : (w i).2 <;> simp [h]
  right_inv s := by ext i; simp

theorem product (g : G) (l : List ℤ) : (l.map (fun k => g^k)).prod = g^l.sum := by
  induction l with
  | nil => simp
  | cons k ks ih => simp [ih,zpow_add]

theorem exponent {n : ℕ} (w : Fin n → Fin 1 × Bool) :
    (List.ofFn fun i => letterValue p (w i)).prod =
    (p (FreeGroup.of (0 : Fin 1))) ^ (2*((positions n w).card : ℤ)-n) := by
  let weight (i : Fin n) : ℤ := if (w i).2 then 1 else -1
  let g := p (FreeGroup.of (0 : Fin 1))
  have at_i (i : Fin n) : letterValue p (w i) = g ^ weight i := by
    have one : (w i).1 = 0 := Subsingleton.elim _ _
    cases h : (w i).2 <;> simp [letterValue,g,weight,h,one]
  simp_rw [at_i]
  have words : (List.ofFn fun i => g^weight i) = (List.ofFn weight).map (fun k => g^k) := by
    rw [List.map_ofFn]; rfl
  rw [words,product,List.sum_ofFn]
  have hweight (i : Fin n) : weight i = 2 * (if (w i).2 then (1:ℤ) else 0)-1 := by
    cases h : (w i).2 <;> simp [weight,h]
  have hsum : ∑ i : Fin n, (if (w i).2 then (1:ℤ) else 0) = ((positions n w).card : ℤ) :=
    sum_boole (R:=ℤ) _ _
  simp_rw [hweight]
  rw [sum_sub_distrib,←mul_sum,hsum]
  simp [g]

theorem count [Infinite G] (onto : Function.Surjective p) (n : ℕ) :
    coeff n (cogrowthSeries p) = ∑ s : Finset (Fin n), if 2*s.card = n then (1:ℚ) else 0 := by
  classical
  let a := p (FreeGroup.of (0 : Fin 1))
  have eq (w : Fin n → Fin 1 × Bool) :
      (List.ofFn fun i => letterValue p (w i)).prod = 1 ↔ 2*(positions n w).card = n := by
    rw [exponent]
    have inj := (mark p onto).1
    constructor
    · intro h
      have e := inj (show a^(2*((positions n w).card : ℤ)-n) = a^(0:ℤ) by simpa [a] using h)
      omega
    · intro h
      have e : 2*((positions n w).card : ℤ)-n = 0 := by omega
      rw [e,zpow_zero]
  rw [cogrowthSeries,coeff_mk,natCast_card_filter]
  simp_rw [eq]
  exact Equiv.sum_comp (positions n) (fun s => if 2*s.card=n then (1:ℚ) else 0)

theorem even_count [Infinite G] (onto : Function.Surjective p) (k : ℕ) :
    coeff (2*k) (cogrowthSeries p) = (Nat.centralBinom k : ℚ) := by
  classical
  rw [count p onto]
  simp only [Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0)]
  rw [sum_boole]
  have h : (univ.filter fun s : Finset (Fin (2*k)) => s.card=k) = univ.powersetCard k := by
    ext s; simp
  rw [h,card_powersetCard]
  simp [Nat.centralBinom]

theorem odd_count [Infinite G] (onto : Function.Surjective p) (k : ℕ) :
    coeff (2*k+1) (cogrowthSeries p) = 0 := by
  rw [count p onto]
  apply sum_eq_zero
  intro s _
  exact if_neg (by omega)

theorem coefficients [Infinite G] (onto : Function.Surjective p) (n : ℕ) :
    coeff (n+2) (cogrowthSeries p) * ((n:ℚ)+2) =
      4*((n:ℚ)+1)*coeff n (cogrowthSeries p) := by
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' n
  · subst n
    rw [show 2*k+2 = 2*(k+1) by omega,even_count p onto,even_count p onto]
    have h : ((k:ℚ)+1)*(Nat.centralBinom (k+1):ℚ) =
        2*(2*(k:ℚ)+1)*(Nat.centralBinom k:ℚ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast
    linarith
  · subst n
    rw [show 2*k+1+2 = 2*(k+1)+1 by omega,odd_count p onto,odd_count p onto]
    ring

theorem equation [Infinite G] (onto : Function.Surjective p) :
    (1-4*(X : PowerSeries ℚ)^2)*cogrowthSeries p^2 = 1 := by
  let F := cogrowthSeries p
  let Δ := derivative ℚ
  have zero : coeff 0 F = 1 := by simpa [F] using even_count p onto 0
  have one : coeff 1 F = 0 := by simpa [F] using odd_count p onto 0
  have four (m : ℕ) (s : PowerSeries ℚ) : coeff m (4*s) = 4*(coeff m s) := by
    rw [show (4:PowerSeries ℚ) = C (4:ℚ) by exact (map_natCast (C : ℚ →+* PowerSeries ℚ) 4).symm,coeff_C_mul]
  have ode : (1-4*X^2)*Δ F = 4*X*F := by
    rw [show (1-4*X^2)*Δ F = Δ F - 4*(X*(X*Δ F)) by ring, mul_assoc]
    ext n
    cases n with
    | zero => simp [Δ,map_sub,four,coeff_derivative,one]
    | succ n =>
      cases n with
      | zero =>
        simp only [map_sub,four,coeff_succ_X_mul,coeff_zero_X_mul,Δ,coeff_derivative,zero]
        have h := coefficients p onto 0
        change coeff (0+2) F * _ = _ * coeff 0 F at h
        rw [zero] at h
        norm_num at h ⊢
        linarith
      | succ n =>
        simp only [map_sub,four,coeff_succ_X_mul,Δ,coeff_derivative]
        have h := coefficients p onto (n+1)
        change coeff (n+1+2) F * _ = _ * coeff (n+1) F at h
        push_cast at h ⊢
        linarith
  let H := (1-4*X^2)*F^2
  have dh : Δ H = 0 := by
    dsimp only [H,Δ]
    simp only [Derivation.leibniz,Derivation.leibniz_pow,map_sub,derivative_one,derivative_X,
      smul_eq_mul,nsmul_eq_mul,show derivative ℚ (4 : PowerSeries ℚ) = 0 from (derivative ℚ).map_natCast 4,
      Nat.reduceSub,pow_one]
    dsimp only [Δ] at ode
    linear_combination 2*F*ode
  change H = 1
  ext n
  cases n with
  | zero =>
    have h : constantCoeff F = 1 := by simpa [coeff_zero_eq_constantCoeff_apply] using zero
    simp [H,coeff_zero_eq_constantCoeff_apply,h]
  | succ n =>
    have h := congrArg (coeff n) dh
    change coeff n (derivative ℚ H) = coeff n (0 : PowerSeries ℚ) at h
    rw [coeff_derivative,map_zero] at h
    have hn : (n:ℚ)+1 ≠ 0 := by positivity
    simpa using (mul_eq_zero.mp h).resolve_right hn

end CyclicWalk

theorem OMA.solution : OMA.R_arxiv_2605_12793_R1.H2 := by
  intro G _ _ p hp
  exact ⟨(CyclicWalk.mark p hp).2,CyclicWalk.equation p hp⟩
