import LeeYangGaussianPolynomial
import LeeYangHeatAlgebra
import LeeYangTopLine
open Polynomial Finset
namespace LeeYangComplexLine
open LeeYangLineDeriv LeeYangHeatAlgebra
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
def evalC (x:ι→ℂ):Poly (ι:=ι)→+*ℂ:=MvPolynomial.eval₂Hom Complex.ofRealHom x
def lineC (x:ι→ℂ)(v:ι→ℝ):Poly (ι:=ι)→+*Polynomial ℂ:=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Complex.ofRealHom) (fun i=>C (x i)+C (v i:ℂ)*X)
theorem source_C(x:ι→ℂ)(v:ι→ℝ)(a:ℝ):lineC x v (MvPolynomial.C a)=C (a:ℂ):=by simp [lineC]
theorem source_X(x:ι→ℂ)(v:ι→ℝ)(i:ι):lineC x v (MvPolynomial.X i)=C (x i)+C (v i:ℂ)*X:=by simp [lineC]
theorem source_eval_C (x:ι→ℂ)(a:ℝ):evalC x (MvPolynomial.C a)=(a:ℂ):=by simp [evalC]
theorem source_eval_X (x:ι→ℂ)(i:ι):evalC x (MvPolynomial.X i)=x i:=by simp [evalC]
theorem source_eval (x:ι→ℂ)(v:ι→ℝ)(p:Poly (ι:=ι))(t:ℂ):
    (lineC x v p).eval t=evalC (fun i=>x i+t*(v i:ℂ)) p:=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [source_C,source_eval_C]
  | add p q hp hq=>rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp=>rw [map_mul,Polynomial.eval_mul,hp,source_X,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,map_mul,source_eval_X];ring
theorem source_derivative (x:ι→ℂ)(v:ι→ℝ)(p:Poly (ι:=ι)):
    derivative (lineC x v p)=lineC x v (D v p):=by
  induction p using MvPolynomial.induction_on with
  | C a=>rw [LeeYangLineDeriv.source_C,map_zero,source_C];simp
  | add p q hp hq=>rw [LeeYangLineDeriv.source_add,(lineC x v).map_add,(lineC x v).map_add,derivative_add,hp,hq]
  | mul_X p i hp=>
    rw [source_mul,LeeYangLineDeriv.source_X,(lineC x v).map_add,(lineC x v).map_mul,(lineC x v).map_mul,(lineC x v).map_mul,derivative_mul,hp,source_C]
    rw [source_X,derivative_add,derivative_C,derivative_C_mul_X,zero_add]
theorem source_iterate (x:ι→ℂ)(v:ι→ℝ)(p:Poly (ι:=ι))(k:ℕ):
    (derivative^[k]) (lineC x v p)=lineC x v ((D v)^[k] p):=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,source_derivative]
theorem source_monomial_degree (x:ι→ℂ)(v:ι→ℝ)(a:ι→₀ℕ)(b:ℝ):
    (lineC x v (MvPolynomial.monomial a b)).natDegree≤a.degree:=by
  unfold lineC
  rw [MvPolynomial.eval₂Hom_monomial]
  refine natDegree_mul_le.trans ?_
  simp only [RingHom.comp_apply,natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  unfold Finsupp.degree
  apply Finset.sum_le_sum
  intro i hi
  have hd:(C (x i)+C (v i:ℂ)*X:Polynomial ℂ).natDegree≤1:=natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
  simpa only [mul_one] using natDegree_pow_le_of_le (a i) hd
theorem source_degree (x:ι→ℂ)(v:ι→ℝ)(p:Poly (ι:=ι)):(lineC x v p).natDegree≤p.totalDegree:=by
  conv_lhs=>rw [p.as_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  exact (source_monomial_degree x v a _).trans (MvPolynomial.le_totalDegree ha)
theorem source_average (x:ι→ℂ)(v:ι→ℝ)(p:Poly (ι:=ι))(c:ℂ)(q:ℕ)(h:p.totalDegree<2*(q+1)):
    (∫t:ℝ,evalC (fun i=>x i+c*(t:ℂ)*(v i:ℂ)) p ∂ProbabilityTheory.gaussianReal 0 1)=
      ∑j∈range (q+1),(c^2/2)^j/(j.factorial:ℂ)*evalC x ((D v)^[2*j] p):=by
  simp_rw [←source_eval]
  rw [LeeYangGaussianPolynomial.source_integral (lineC x v p) c q ((source_degree x v p).trans_lt h)]
  apply Finset.sum_congr rfl
  intro j _
  rw [source_iterate,source_eval]
  simp
#print axioms source_eval
#print axioms source_derivative
#print axioms source_degree
#print axioms source_average
end
end LeeYangComplexLine
