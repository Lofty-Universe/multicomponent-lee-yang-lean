import LeeYangHeatFlow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
open BigOperators Finset
namespace LeeYangHeatEval
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangDegree LeeYangHeatFlow
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_L_add {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p q:Poly (ι:=ι)):L v u (p+q)=L v u p+L v u q:=by
  unfold L
  simp_rw [source_add,Finset.sum_add_distrib]
  abel
theorem source_L_sum {α:Type}{m:ℕ}(s:Finset α)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:α→Poly (ι:=ι)):
    L v u (∑a∈s,p a)=∑a∈s,L v u (p a):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [source_L0]
  | @insert a s ha hs=>simp only [Finset.sum_insert ha,source_L_add,hs]
theorem source_iter_comm {m:ℕ}(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(j:ℕ):
    L v u (((L v u)^[j]) p)=((L v u)^[j]) (L v u p):=by
  exact (Function.iterate_succ_apply' (L v u) j p).symm.trans (Function.iterate_succ_apply (L v u) j p)
theorem source_L_E {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    L v u (E s q v u p)=E s q v u (L v u p):=by
  unfold E
  rw [source_L_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [source_L_smul,source_iter_comm]
theorem source_time_derivative {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(h:p.totalDegree<2*(q+1)):
    Polynomial.derivative (timePoly q v u p)=timePoly q v u (L v u p):=by
  ext j
  rw [source_heat_coeff _ _ _ _ h,source_coeff,source_coeff]
  split
  · rw [source_L_smul,source_iter_comm]
  · rw [source_L0]
def timeReal {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(x:ι→ℝ):Polynomial ℝ:=
  Polynomial.map (MvPolynomial.eval x) (timePoly q v u p)
theorem source_time_eval {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(x:ι→ℝ):
    (timeReal q v u p x).eval s=MvPolynomial.eval x (E s q v u p):=by
  unfold timeReal timePoly E
  simp_rw [Polynomial.map_sum,Polynomial.map_monomial,Polynomial.eval_finset_sum,Polynomial.eval_monomial,map_sum,map_mul,MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_eq_mul_inv]
  ring
theorem source_time_hasDeriv {m:ℕ}(s:ℝ)(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(x:ι→ℝ)(h:p.totalDegree<2*(q+1)):
    HasDerivAt (fun r:ℝ=>MvPolynomial.eval x (E r q v u p)) (MvPolynomial.eval x (L v u (E s q v u p))) s:=by
  have hD:HasDerivAt (fun r:ℝ=>(timeReal q v u p x).eval r) ((timeReal q v u p x).derivative.eval s) s:=(timeReal q v u p x).hasDerivAt s
  have hEq:(timeReal q v u p x).derivative=timeReal q v u (L v u p) x:=by
    unfold timeReal
    rw [Polynomial.derivative_map,source_time_derivative _ _ _ _ h]
  rw [hEq,source_time_eval,←source_L_E] at hD
  simpa only [source_time_eval] using hD
#print axioms source_time_derivative
#print axioms source_time_eval
#print axioms source_time_hasDeriv
end
end LeeYangHeatEval
