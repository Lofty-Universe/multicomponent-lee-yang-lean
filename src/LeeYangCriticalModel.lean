import LeeYangTimeCurve
import LeeYangCriticalSecond
import LeeYangHeatPositive
open BigOperators Finset
namespace LeeYangCriticalModel
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatEval LeeYangSpatialEval LeeYangCurve LeeYangTimeCurve LeeYangHeatInterpolation
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι] {m:ℕ}
def rootPoint (x v:ι→ℝ)(u:Fin m→ι→ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(r:ℝ)(y:Fin m→ℝ):ι→ℝ:=
  point x v u y (ρ r y)
def M(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(r:ℝ)(y:Fin m→ℝ):ℝ:=
  sign*MvPolynomial.eval (rootPoint x v u ρ r y) (E r q v u p)
def Mr(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(r:ℝ)(y:Fin m→ℝ):ℝ:=
  sign*MvPolynomial.eval (rootPoint x v u ρ r y) (L v u (E r q v u p))
def My(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(i:Fin m)(r:ℝ)(y:Fin m→ℝ):ℝ:=
  sign*MvPolynomial.eval (rootPoint x v u ρ r y) (D (u i) (E r q v u p))
def Myy(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(grad:ℝ→(Fin m→ℝ)→Fin m→ℝ)(i:Fin m)(r:ℝ)(y:Fin m→ℝ):ℝ:=
  sign*(MvPolynomial.eval (rootPoint x v u ρ r y) (D (u i) (D (u i) (E r q v u p)))-
   (grad r y i)^2*MvPolynomial.eval (rootPoint x v u ρ r y) (D v (D v (E r q v u p))))
theorem source_direction_sum {α:Type}(S:Finset α)(w:α→ι→ℝ)(p:Poly (ι:=ι)):
    D (fun i=>∑j∈S,w j i) p=∑j∈S,D (w j) p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [D]
  | @insert a S ha ih=>
    simp only [Finset.sum_insert ha]
    change D (w a+(fun i=>∑j∈S,w j i)) p=_
    rw [source_D_add,ih]
theorem source_direction_lin (u:Fin m→ι→ℝ)(c:Fin m→ℝ)(p:Poly (ι:=ι)):
    D (fun i=>∑j,c j*u j i) p=∑j,MvPolynomial.C (c j)*D (u j) p:=by
  rw [source_direction_sum]
  apply Finset.sum_congr rfl;intro j _
  exact source_D_scale (c j) (u j) p
theorem source_rootpoint_derivative (s r:ℝ)(h:r<s)(y G:Fin m→ℝ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)
    (ρ:ℝ→(Fin m→ℝ)→ℝ)(ρ':ℝ)
    (hρ:HasDerivAt (fun t=>ρ t (shift s t y G)) ρ' r):
    ∀i,HasDerivAt (fun t=>rootPoint x v u ρ t (shift s t y G) i)
      ((∑j,(-(sigma s r)⁻¹*G j)*u j i)+ρ'*v i) r:=by
  intro i
  have hShift(j:Fin m):HasDerivAt (fun t=>shift s t y G j) (-(sigma s r)⁻¹*G j) r:=by
    exact ((source_sigma_deriv s r h).mul_const (G j)).const_add (y j)
  have hSum:HasDerivAt (fun t=>∑j,u j i*shift s t y G j)
      (∑j,u j i*(-(sigma s r)⁻¹*G j)) r:=HasDerivAt.fun_sum fun j _=>(hShift j).const_mul (u j i)
  have hh:=((hSum.const_add (x i)).add (hρ.mul_const (v i)))
  have he:(∑j,u j i*(-(sigma s r)⁻¹*G j))=∑j,(-(sigma s r)⁻¹*G j)*u j i:=by apply Finset.sum_congr rfl;intro j _;ring
  rw [he] at hh
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>by rfl)
theorem source_model_interpolation_derivative (s r:ℝ)(h:r<s)(y G:Fin m→ℝ)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)
    (p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(ρ':ℝ)
    (hp:p.totalDegree<2*(q+1))
    (hρ:HasDerivAt (fun t=>ρ t (shift s t y G)) ρ' r)
    (hz:MvPolynomial.eval (rootPoint x v u ρ r (shift s r y G)) (D v (E r q v u p))=0):
    HasDerivAt (fun t=>M q x v u p sign ρ t (shift s t y G))
      (Mr q x v u p sign ρ r (shift s r y G)-(sigma s r)⁻¹*∑j,G j*My q x v u p sign ρ j r (shift s r y G)) r:=by
  let z:=fun t=>rootPoint x v u ρ t (shift s t y G)
  let dz:ι→ℝ:=fun i=>(∑j,(-(sigma s r)⁻¹*G j)*u j i)+ρ'*v i
  have hD:=source_time_curve q v u p r z dz (source_rootpoint_derivative s r h y G x v u ρ ρ' hρ) hp
  have he:dz=(fun i=>∑j,(-(sigma s r)⁻¹*G j)*u j i)+(fun i=>ρ'*v i):=rfl
  rw [he,source_D_add,source_direction_lin,source_D_scale,map_add,map_sum,map_mul,MvPolynomial.eval_C] at hD
  have hZero:MvPolynomial.eval (z r) (D v (E r q v u p))=0:=hz
  rw [hZero,mul_zero,add_zero] at hD
  have hM:=hD.const_mul sign
  simp_rw [map_mul,MvPolynomial.eval_C] at hM
  have he':
      sign*(MvPolynomial.eval (z r) (L v u (E r q v u p))+
        ∑j, (-(sigma s r)⁻¹*G j)*MvPolynomial.eval (z r) (D (u j) (E r q v u p)))=
      Mr q x v u p sign ρ r (shift s r y G)-(sigma s r)⁻¹*∑j,G j*My q x v u p sign ρ j r (shift s r y G):=by
    unfold Mr My z
    rw [Finset.mul_sum]
    rw [mul_add,Finset.mul_sum]
    rw [sub_eq_add_neg,←Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he'] at hM
  exact hM.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>rfl)
#print axioms source_direction_lin
#print axioms source_model_interpolation_derivative
end
end LeeYangCriticalModel
