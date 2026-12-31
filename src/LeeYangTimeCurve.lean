import LeeYangCurve
open BigOperators Finset
namespace LeeYangTimeCurve
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatEval LeeYangSpatialEval LeeYangCurve
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
def coefficient (j:ℕ)(s:ℝ):ℝ:=s^j/(j.factorial:ℝ)
def coefficientD (j:ℕ)(s:ℝ):ℝ:=j*s^(j-1)/(j.factorial:ℝ)
theorem source_coefficient (j:ℕ)(s:ℝ):
    HasDerivAt (coefficient j) (coefficientD j s) s:=
  (hasDerivAt_pow j s).div_const (j.factorial:ℝ)
theorem source_E_eval {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(x:ι→ℝ):
    MvPolynomial.eval x (E s q v u p)=∑j∈range (q+1),coefficient j s*MvPolynomial.eval x (((L v u)^[j]) p):=by
  unfold E coefficient
  simp_rw [map_sum,map_mul,MvPolynomial.eval_C]
theorem source_E_D_eval {m:ℕ}(q:ℕ)(v w:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(x:ι→ℝ):
    MvPolynomial.eval x (D w (E s q v u p))=∑j∈range (q+1),coefficient j s*MvPolynomial.eval x (D w (((L v u)^[j]) p)):=by
  unfold E coefficient
  rw [source_D_sum]
  simp_rw [source_D_smul,map_sum,map_mul,MvPolynomial.eval_C]
theorem source_time_coeff_sum {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(x:ι→ℝ)(h:p.totalDegree<2*(q+1)):
    (∑j∈range (q+1),coefficientD j s*MvPolynomial.eval x (((L v u)^[j]) p))=MvPolynomial.eval x (L v u (E s q v u p)):=by
  have hh:HasDerivAt (fun r=>∑j∈range (q+1),coefficient j r*MvPolynomial.eval x (((L v u)^[j]) p))
      (∑j∈range (q+1),coefficientD j s*MvPolynomial.eval x (((L v u)^[j]) p)) s:=by
    apply HasDerivAt.fun_sum
    intro j _
    exact (source_coefficient j s).mul_const _
  simp_rw [←source_E_eval] at hh
  exact hh.unique (source_time_hasDeriv s q v u p x h)
theorem source_time_curve {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)
    (z:ℝ→ι→ℝ)(dz:ι→ℝ)(hz:∀i,HasDerivAt (fun r=>z r i) (dz i) s)(h:p.totalDegree<2*(q+1)):
    HasDerivAt (fun r=>MvPolynomial.eval (z r) (E r q v u p))
      (MvPolynomial.eval (z s) (L v u (E s q v u p))+
        MvPolynomial.eval (z s) (D dz (E s q v u p))) s:=by
  have hh:HasDerivAt (fun r=>∑j∈range (q+1),coefficient j r*MvPolynomial.eval (z r) (((L v u)^[j]) p))
      (∑j∈range (q+1),(coefficientD j s*MvPolynomial.eval (z s) (((L v u)^[j]) p)+
          coefficient j s*MvPolynomial.eval (z s) (D dz (((L v u)^[j]) p)))) s:=by
    apply HasDerivAt.fun_sum
    intro j _
    exact ((source_coefficient j s).mul (source_curve (((L v u)^[j]) p) z dz s hz)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r=>rfl)
  rw [Finset.sum_add_distrib,source_time_coeff_sum _ _ _ _ _ _ h,←source_E_D_eval] at hh
  simpa only [source_E_eval] using hh
theorem source_time_critical {m:ℕ}(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(x:ι→ℝ)
    (ρ:ℝ→ℝ)(ρ':ℝ)(hρ:HasDerivAt ρ ρ' s)(h:p.totalDegree<2*(q+1))
    (h0:MvPolynomial.eval (fun i=>x i+ρ s*v i) (D v (E s q v u p))=0):
    HasDerivAt (fun r=>MvPolynomial.eval (fun i=>x i+ρ r*v i) (E r q v u p))
      (MvPolynomial.eval (fun i=>x i+ρ s*v i) (L v u (E s q v u p))) s:=by
  have hZ(i:ι):HasDerivAt (fun r=>x i+ρ r*v i) (ρ'*v i) s:=by
    have hh:=(hasDerivAt_const s (x i)).add (hρ.mul_const (v i))
    rw [zero_add] at hh
    exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r=>rfl)
  have hh:=source_time_curve q v u p s (fun r i=>x i+ρ r*v i) (fun i=>ρ'*v i) hZ h
  rwa [source_D_scale,map_mul,MvPolynomial.eval_C,h0,mul_zero,add_zero] at hh
#print axioms source_time_curve
#print axioms source_time_critical
end
end LeeYangTimeCurve
