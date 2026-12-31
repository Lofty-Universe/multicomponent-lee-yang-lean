import LeeYangTopLine
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Polynomial Finset
namespace LeeYangQuadraticSplit
noncomputable section
theorem source_quadratic (a b c t:ℝ)(ha:a<0)(ht:0<a*t^2+b*t+c):
    let p:Polynomial ℝ:=Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c
    p.Splits∧p.natDegree=2:=by
  intro p
  have hD:0<b^2-4*a*c:=by
    have h1:0<(-4*a)*(a*t^2+b*t+c):=mul_pos (by linarith) ht
    nlinarith [sq_nonneg (2*a*t+b)]
  let D:=Real.sqrt (b^2-4*a*c)
  have hD2:D^2=b^2-4*a*c:=Real.sq_sqrt hD.le
  let r:=(-b+D)/(2*a)
  let s:=(-b-D)/(2*a)
  have hsum:r+s=-b/a:=by unfold r s;field_simp [ha.ne] <;> ring
  have hprod:r*s=c/a:=by
    unfold r s
    field_simp [ha.ne]
    nlinarith [hD2]
  have he:p=Polynomial.C a*(Polynomial.X-Polynomial.C r)*(Polynomial.X-Polynomial.C s):=by
    unfold p
    have hSum:a*(r+s)=-b:=by rw [hsum];field_simp [ha.ne]
    have hProd:a*(r*s)=c:=by rw [hprod,←mul_div_assoc,mul_comm a c,mul_div_cancel_right₀ _ ha.ne]
    calc
      _=Polynomial.C a*Polynomial.X^2-Polynomial.C (a*(r+s))*Polynomial.X+Polynomial.C (a*(r*s)):=by rw [hSum,hProd,map_neg];ring
      _=_:=by simp [map_mul,map_add];ring
  rw [he]
  refine ⟨(Polynomial.splits_C a).mul (Polynomial.splits_X_sub_C r) |>.mul (Polynomial.splits_X_sub_C s),?_⟩
  rw [natDegree_mul (mul_ne_zero (by simp [ha.ne]) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),natDegree_mul (by simp [ha.ne]) (X_sub_C_ne_zero _)]
  simp
#print axioms source_quadratic
end
end LeeYangQuadraticSplit

