import Mathlib.Data.Real.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
open BigOperators Finset
namespace LeeYangLineDeriv
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
abbrev Poly:=MvPolynomial ι ℝ
def line(x v:ι→ℝ):Poly (ι:=ι)→+* Polynomial ℝ:=
  MvPolynomial.eval₂Hom Polynomial.C (fun i=>Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X)
def D(v:ι→ℝ)(p:Poly (ι:=ι)):Poly (ι:=ι):=∑i,MvPolynomial.C (v i)*MvPolynomial.pderiv i p
theorem source_add(v:ι→ℝ)(p q:Poly (ι:=ι)):D v (p+q)=D v p+D v q:=by
  unfold D
  simp_rw [map_add,mul_add,Finset.sum_add_distrib]
theorem source_C(v:ι→ℝ)(a:ℝ):D v (MvPolynomial.C a)=0:=by
  simp [D,MvPolynomial.pderiv_C]
theorem source_X(v:ι→ℝ)(i:ι):D v (MvPolynomial.X i)=MvPolynomial.C (v i):=by
  unfold D
  simp [MvPolynomial.pderiv_X,Pi.single_apply]
theorem source_mul(v:ι→ℝ)(p q:Poly (ι:=ι)):D v (p*q)=D v p*q+p*D v q:=by
  unfold D
  simp_rw [MvPolynomial.pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  apply congrArg₂ (·+·)<;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
theorem source_line_C(x v:ι→ℝ)(a:ℝ):line x v (MvPolynomial.C a)=Polynomial.C a:=by simp [line]
theorem source_line_X(x v:ι→ℝ)(i:ι):line x v (MvPolynomial.X i)=Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X:=by simp [line]
theorem source_derivative(x v:ι→ℝ)(p:Poly (ι:=ι)):
    Polynomial.derivative (line x v p)=line x v (D v p):=by
  induction p using MvPolynomial.induction_on with
  | C a=>rw [source_C,(line x v).map_zero,source_line_C];simp
  | add p q hp hq=>rw [source_add,(line x v).map_add,(line x v).map_add,Polynomial.derivative_add,hp,hq]
  | mul_X p i hp=>
    rw [source_mul,source_X,(line x v).map_add,(line x v).map_mul,(line x v).map_mul,(line x v).map_mul,Polynomial.derivative_mul,hp,source_line_C]
    rw [source_line_X,Polynomial.derivative_add,Polynomial.derivative_C,Polynomial.derivative_C_mul_X,zero_add]
#print axioms source_derivative
end
end LeeYangLineDeriv
