import LeeYangComplexLine
import LeeYangExpAlgebra
open MeasureTheory ProbabilityTheory BigOperators Finset
namespace LeeYangGaussianExpSingle
open LeeYangLineDeriv LeeYangOperator LeeYangComplexLine LeeYangExpAlgebra
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_single (z:ι→ℂ)(v:ι→ℝ)(p:Poly (ι:=ι))(c:ℂ)(s:ℝ)(hs:c^2/2=(s:ℂ))(q:ℕ)(hp:p.totalDegree<2*(q+1)):
    (∫t:ℝ,evalC (fun i=>z i+c*(t:ℂ)*(v i:ℂ)) p ∂gaussianReal 0 1)=evalC z (expFin q s ((Dlin v)^2) p):=by
  rw [LeeYangComplexLine.source_average z v p c q hp]
  unfold expFin
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,MvPolynomial.smul_eq_C_mul,map_sum,map_mul,source_eval_C,hs]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←pow_mul,source_pow_apply]
  push_cast
  rfl
#print axioms source_single
end
end LeeYangGaussianExpSingle

