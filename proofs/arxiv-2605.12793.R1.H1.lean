import OMAReductions.R_arxiv_2605_12793_R1

/- Credit: @rautej1. Finite-group cogrowth is a finite-state return series.
The transfer matrix counts labelled transitions with multiplicity. Its
determinant and a principal cofactor give the normalized denominator and
numerator for every presentation map, including a non-surjective one. -/
namespace FiniteReturn
open Finset Matrix OMA.S_arxiv_2605_12793
open scoped BigOperators Matrix Polynomial
variable {G L : Type} [Group G] [Fintype L] (v : L → G)

def value {n : ℕ} (w : Fin n → L) := (List.ofFn fun i => v (w i)).prod

noncomputable def count (g : G) (n : ℕ) : ℚ := by
  classical exact ∑ w : Fin n → L, if value v w = g then 1 else 0

noncomputable def returns (g : G) : PowerSeries ℚ := PowerSeries.mk (count v g)

theorem step (g : G) (n : ℕ) : count v g (n+1) = ∑ l : L, count v ((v l)⁻¹*g) n := by
  classical
  let e := Fin.consEquiv (n:=n) (fun _ => L)
  let F (w : Fin (n+1) → L) : ℚ := if value v w = g then 1 else 0
  change ∑ w, F w = _
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro w _
  have val : value v (e (l,w)) = v l * value v w := by
    change (List.ofFn fun i => v (Fin.cons (α:=fun _ => L) l w i)).prod = _
    rw [List.ofFn_succ]
    simp [value]
  simp only [F,val,eq_inv_mul_iff_mul_eq]

theorem recurrence [DecidableEq G] (g : G) :
    returns v g = (if g=1 then 1 else 0) +
      PowerSeries.X * ∑ l : L, returns v ((v l)⁻¹*g) := by
  classical
  ext n
  cases n with
  | zero =>
    by_cases h : g=1 <;> simp [returns,count,value,h,eq_comm]
  | succ n =>
    by_cases h : g=1 <;> simp [returns,h,PowerSeries.coeff_succ_X_mul,step]

noncomputable def system [DecidableEq G] : Matrix G G (Polynomial ℚ) :=
  fun g h => (if g = h then 1 else 0) -
    ∑ l : L, if h = (v l)⁻¹*g then Polynomial.X else 0

theorem determinant_zero [DecidableEq G] [Fintype G] : (system v).det.coeff 0 = 1 := by
  let z : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0
  have reduced : z.mapMatrix (system v) = 1 := by
    ext g h
    change z ((if g=h then 1 else 0) - ∑ l : L, if h=(v l)⁻¹*g then Polynomial.X else 0) = _
    simp [z,map_sub,map_sum,apply_ite,Matrix.one_apply]
  calc (system v).det.coeff 0 = z (system v).det := Polynomial.coeff_zero_eq_eval_zero _
       _ = (z.mapMatrix (system v)).det := z.map_det _
       _ = 1 := by rw [reduced,det_one]

theorem denominator [DecidableEq G] [Fintype G] :
    ((system v).det : PowerSeries ℚ) * returns v 1 = ((system v).adjugate 1 1 : PowerSeries ℚ) := by
  classical
  let φ : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  let D := system v
  let A := φ.mapMatrix D
  have eqn : A *ᵥ returns v = Pi.single 1 1 := by
    funext g
    change (∑ h : G, φ ((if g = h then 1 else 0) -
      ∑ l : L, if h = (v l)⁻¹*g then Polynomial.X else 0) * returns v h) = _
    simp only [map_sub,map_sum,apply_ite,map_one,map_zero,sub_mul,sum_sub_distrib,sum_mul,
      ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm (f:=fun h l => if h = (v l)⁻¹*g then φ Polynomial.X * returns v h else 0)]
    simp only [sum_ite_eq,mem_univ,if_true,sum_ite_eq',← Finset.mul_sum]
    have seriesEq := recurrence v g
    rw [show φ Polynomial.X = PowerSeries.X by simp [φ]]
    rw [sub_eq_iff_eq_add,seriesEq]
    by_cases h : g=1 <;> simp [Pi.single_apply,h,eq_comm]
  have out := congrArg (fun s : G → PowerSeries ℚ => (A.adjugate *ᵥ s) 1) eqn
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,
    mulVec_single_one] at out
  have numer := congrArg (fun m : Matrix G G (PowerSeries ℚ) => m 1 1) (φ.map_adjugate D)
  have det := φ.map_det D
  change φ D.det * returns v 1 = φ (D.adjugate 1 1)
  rw [det]
  exact out.trans numer.symm

end FiniteReturn

open FiniteReturn OMA.S_arxiv_2605_12793 in
theorem OMA.solution : OMA.R_arxiv_2605_12793_R1.H1 := by
  intro G _ _ a p
  classical
  letI := Fintype.ofFinite G
  let v := letterValue p
  have same : returns v 1 = cogrowthSeries p := by
    ext n
    simp only [returns,count,value,v,cogrowthSeries,PowerSeries.coeff_mk]
    exact Finset.sum_boole (R:=ℚ) _ _
  exact ⟨(system v).det,(system v).adjugate 1 1,determinant_zero v,
    same ▸ denominator v⟩
