import LeeYangCriticalModel
open BigOperators Finset
namespace LeeYangCriticalCoordinate
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangSpatialEval LeeYangCurve LeeYangCriticalModel
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι] {m:ℕ}
def move(y:Fin m→ℝ)(j:Fin m)(a:ℝ):Fin m→ℝ:=fun k=>y k+(if k=j then a else 0)
theorem source_point_move (x v:ι→ℝ)(u:Fin m→ι→ℝ)(y:Fin m→ℝ)(j:Fin m)(a z:ℝ):
    point x v u (move y j a) z=fun i=>x i+(∑k,u k i*y k)+a*u j i+z*v i:=by
  funext i
  unfold point move
  simp_rw [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  have hsum:(∑k:Fin m,if k=j then u k i*a else 0)=u j i*a:=by simp
  rw [hsum]
  ring
theorem source_My_derivative (q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)
    (ρ:ℝ→(Fin m→ℝ)→ℝ)(grad:ℝ→(Fin m→ℝ)→Fin m→ℝ)(r:ℝ)(y:Fin m→ℝ)(j:Fin m)(a:ℝ)
    (hρ:∀b,HasDerivAt (fun c=>ρ r (move y j c)) (grad r (move y j b) j) b)
    (h0:∀b,MvPolynomial.eval (rootPoint x v u ρ r (move y j b)) (D v (E r q v u p))=0):
    HasDerivAt (fun c=>My q x v u p sign ρ j r (move y j c))
      (Myy q x v u p sign ρ grad j r (move y j a)) a:=by
  let x':ι→ℝ:=fun i=>x i+∑k,u k i*y k
  let ρb:ℝ→ℝ:=fun b=>ρ r (move y j b)
  have hZ(b:ℝ):rootPoint x v u ρ r (move y j b)=fun i=>x' i+b*u j i+ρb b*v i:=source_point_move x v u y j b _
  have hC:∀b,MvPolynomial.eval (fun i=>x' i+b*u j i+ρb b*v i) (D v (E r q v u p))=0:=by
    intro b
    rw [←hZ]
    exact h0 b
  have hc:=source_critical_constraint (E r q v u p) x' v (u j) ρb a (grad r (move y j a) j) (hρ a) hC
  have hD:=source_path (D (u j) (E r q v u p)) x' v (u j) ρb a (grad r (move y j a) j) (hρ a)
  rw [source_D_comm v (u j),hc] at hD
  have he: (MvPolynomial.eval (fun i=>x' i+a*u j i+ρb a*v i) (D (u j) (D (u j) (E r q v u p)))+
      grad r (move y j a) j*(-grad r (move y j a) j*MvPolynomial.eval (fun i=>x' i+a*u j i+ρb a*v i) (D v (D v (E r q v u p)))))=
      MvPolynomial.eval (fun i=>x' i+a*u j i+ρb a*v i) (D (u j) (D (u j) (E r q v u p)))-
      (grad r (move y j a) j)^2*MvPolynomial.eval (fun i=>x' i+a*u j i+ρb a*v i) (D v (D v (E r q v u p))):=by ring
  rw [he,←hZ] at hD
  have hh:=hD.const_mul sign
  change HasDerivAt (fun c=>My q x v u p sign ρ j r (move y j c)) _ a
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b=>by change sign*MvPolynomial.eval (rootPoint x v u ρ r (move y j b)) _=sign*MvPolynomial.eval (fun i=>x' i+b*u j i+ρb b*v i) _;rw [hZ b])
#print axioms source_point_move
#print axioms source_My_derivative
end
end LeeYangCriticalCoordinate
