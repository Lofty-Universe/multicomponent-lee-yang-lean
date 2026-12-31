import LeeYangHeatAlgebra
import Mathlib.Tactic
open BigOperators Finset
namespace LeeYangPolyGrowth
open LeeYangLineDeriv LeeYangHeatAlgebra
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_eval_bound (p:Poly (ι:=ι)):
    ∃C:ℝ,0≤C∧∃N:ℕ,∀(x:ι→ℝ)(R:ℝ),1≤R→(∀i,|x i|≤R)→|MvPolynomial.eval x p|≤C*R^N:=by
  induction p using MvPolynomial.induction_on with
  | C a=>exact ⟨|a|,abs_nonneg _,0,fun x R hR hx=>by simp⟩
  | add p q hp hq=>
    obtain ⟨C,hC,N,hN⟩:=hp
    obtain ⟨D,hD,M,hM⟩:=hq
    refine ⟨C+D,add_nonneg hC hD,max N M,fun x R hR hx=>?_⟩
    rw [map_add]
    calc
      |MvPolynomial.eval x p+MvPolynomial.eval x q|≤ |MvPolynomial.eval x p|+|MvPolynomial.eval x q|:=abs_add_le _ _
      _≤C*R^N+D*R^M:=add_le_add (hN x R hR hx) (hM x R hR hx)
      _≤C*R^(max N M)+D*R^(max N M):=add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) hC) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) hD)
      _=(C+D)*R^(max N M):=by ring
  | mul_X p i hp=>
    obtain ⟨C,hC,N,hN⟩:=hp
    refine ⟨C,hC,N+1,fun x R hR hx=>?_⟩
    rw [map_mul,MvPolynomial.eval_X,abs_mul,pow_succ,←mul_assoc]
    exact mul_le_mul (hN x R hR hx) (hx i) (abs_nonneg _) (by positivity)
theorem source_finite_sum {α:Type}(S:Finset α)(p:α→Poly (ι:=ι))(a:α→ℝ→ℝ)(B:α→ℝ)(hB:∀j∈S,0≤B j)
    (T:Set ℝ)(ha:∀j∈S,∀s∈T,|a j s|≤B j):
    ∃C:ℝ,0≤C∧∃N:ℕ,∀s∈T,∀(x:ι→ℝ)(R:ℝ),1≤R→(∀i,|x i|≤R)→
      |MvPolynomial.eval x (∑j∈S,MvPolynomial.C (a j s)*p j)|≤C*R^N:=by
  classical
  choose C hC N hN using fun j=>source_eval_bound (p j)
  refine ⟨∑j∈S,B j*C j,Finset.sum_nonneg (fun j hj=>mul_nonneg (hB j hj) (hC j)),S.sup N,?_⟩
  intro s hs x R hR hx
  simp_rw [map_sum,map_mul,MvPolynomial.eval_C]
  calc
    |∑j∈S,a j s*MvPolynomial.eval x (p j)|≤∑j∈S,|a j s*MvPolynomial.eval x (p j)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j∈S,B j*C j*R^(S.sup N):=by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,mul_assoc]
      apply mul_le_mul (ha j hj s hs) _ (abs_nonneg _) (hB j hj)
      exact (hN j x R hR hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Finset.le_sup hj)) (hC j))
    _=(∑j∈S,B j*C j)*R^(S.sup N):=by rw [Finset.sum_mul]
#print axioms source_eval_bound
#print axioms source_finite_sum
end
end LeeYangPolyGrowth
