import LeeYangCurve
import LeeYangGaussianWeight
open BigOperators Finset
namespace LeeYangCriticalSecond
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangCurve
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_critical_second (p:Poly (ι:=ι))(x v w:ι→ℝ)(ρ ρD:ℝ→ℝ)(s:ℝ)
    (hρ:∀r,HasDerivAt ρ (ρD r) r)
    (h0:∀r,MvPolynomial.eval (fun i=>x i+r*w i+ρ r*v i) (D v p)=0):
    HasDerivAt (deriv fun r=>MvPolynomial.eval (fun i=>x i+r*w i+ρ r*v i) p)
       (MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D w (D w p))-
         (ρD s)^2*MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D v (D v p))) s:=by
  have h1(r:ℝ):deriv (fun r=>MvPolynomial.eval (fun i=>x i+r*w i+ρ r*v i) p) r=
      MvPolynomial.eval (fun i=>x i+r*w i+ρ r*v i) (D w p):=
    (source_critical_path p x v w ρ r (ρD r) (hρ r) (h0 r)).deriv
  have hh:=source_path (D w p) x v w ρ s (ρD s) (hρ s)
  have hc:=source_critical_constraint p x v w ρ s (ρD s) (hρ s) h0
  rw [source_D_comm v w,hc] at hh
  have hEq: (MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D w (D w p))+
      ρD s*(-ρD s*MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D v (D v p))))=
      MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D w (D w p))-
         (ρD s)^2*MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D v (D v p)):=by ring
  rw [hEq] at hh
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall h1)
theorem source_sum {m:ℕ}(Ftt:ℝ)(g:Fin m→ℝ)(A:Fin m→ℝ):
    (∑i:Fin m,(A i-(g i)^2*Ftt))=(∑i:Fin m,A i)-LeeYangGaussianWeight.normSq g*Ftt:=by
  unfold LeeYangGaussianWeight.normSq LeeYangEdge.dot
  simp_rw [Finset.sum_sub_distrib,←Finset.sum_mul,pow_two]
#print axioms source_critical_second
#print axioms source_sum
end
end LeeYangCriticalSecond
