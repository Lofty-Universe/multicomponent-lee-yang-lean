import LeeYangHeatEval
open BigOperators Finset
namespace LeeYangSpatialEval
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatEval
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_line_eval (x v:ι→ℝ)(p:Poly (ι:=ι))(t:ℝ):
    (line x v p).eval t=MvPolynomial.eval (fun i=>x i+t*v i) p:=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [source_line_C]
  | add p q hp hq=>rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp=>rw [map_mul,Polynomial.eval_mul,hp,source_line_X,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,map_mul,MvPolynomial.eval_X];ring
theorem source_line_hasDeriv (x v:ι→ℝ)(p:Poly (ι:=ι))(t:ℝ):
    HasDerivAt (fun r:ℝ=>MvPolynomial.eval (fun i=>x i+r*v i) p)
      (MvPolynomial.eval (fun i=>x i+t*v i) (D v p)) t:=by
  have h:HasDerivAt (fun r:ℝ=>(line x v p).eval r) ((line x v p).derivative.eval t) t:=(line x v p).hasDerivAt t
  rw [source_derivative,source_line_eval] at h
  simpa only [source_line_eval] using h
def point {m:ℕ}(x v:ι→ℝ)(u:Fin m→ι→ℝ)(y:Fin m→ℝ)(t:ℝ):ι→ℝ:=fun i=>x i+(∑j,u j i*y j)+t*v i
def F {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(y:Fin m→ℝ)(t:ℝ):ℝ:=
  MvPolynomial.eval (point x v u y t) (E s q v u p)
def Ft {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(y:Fin m→ℝ)(t:ℝ):ℝ:=
  MvPolynomial.eval (point x v u y t) (D v (E s q v u p))
def Ftt {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(y:Fin m→ℝ)(t:ℝ):ℝ:=
  MvPolynomial.eval (point x v u y t) (D v (D v (E s q v u p)))
theorem source_Ft {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(y:Fin m→ℝ)(t:ℝ):
    HasDerivAt (F q x v u p s y) (Ft q x v u p s y t) t:=
  source_line_hasDeriv (fun i=>x i+∑j,u j i*y j) v (E s q v u p) t
theorem source_Ftt {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(y:Fin m→ℝ)(t:ℝ):
    HasDerivAt (Ft q x v u p s y) (Ftt q x v u p s y t) t:=
  source_line_hasDeriv (fun i=>x i+∑j,u j i*y j) v (D v (E s q v u p)) t
theorem source_Fs {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(s:ℝ)(y:Fin m→ℝ)(t:ℝ)(h:p.totalDegree<2*(q+1)):
    HasDerivAt (fun s=>F q x v u p s y t)
      ((∑j,MvPolynomial.eval (point x v u y t) (D (u j) (D (u j) (E s q v u p))))-Ftt q x v u p s y t) s:=by
  have hD:=source_time_hasDeriv s q v u p (point x v u y t) h
  unfold L at hD
  simpa only [map_sub,map_sum,F,Ftt] using hD
#print axioms source_line_eval
#print axioms source_Ft
#print axioms source_Ftt
#print axioms source_Fs
end
end LeeYangSpatialEval
