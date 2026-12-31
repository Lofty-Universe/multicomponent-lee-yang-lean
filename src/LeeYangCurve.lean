import LeeYangSpatialEval
open BigOperators Finset
namespace LeeYangCurve
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangSpatialEval
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_curve (p:Poly (ι:=ι))(z:ℝ→ι→ℝ)(dz:ι→ℝ)(s:ℝ)
    (h:∀i,HasDerivAt (fun r=>z r i) (dz i) s):
    HasDerivAt (fun r=>MvPolynomial.eval (z r) p) (MvPolynomial.eval (z s) (D dz p)) s:=by
  induction p using MvPolynomial.induction_on with
  | C a=>simpa only [source_C,map_zero,MvPolynomial.eval_C] using hasDerivAt_const s a
  | add p q hp hq=>
    rw [source_add,map_add]
    exact (hp.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r=>by simp [map_add])
  | mul_X p i hp=>
    rw [source_mul,source_X,map_add,map_mul,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    exact (hp.mul (h i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r=>by simp [map_mul,MvPolynomial.eval_X])
theorem source_D_add (v w:ι→ℝ)(p:Poly (ι:=ι)):D (v+w) p=D v p+D w p:=by
  unfold D
  simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
theorem source_D_scale (c:ℝ)(v:ι→ℝ)(p:Poly (ι:=ι)):D (fun i=>c*v i) p=MvPolynomial.C c*D v p:=by
  unfold D
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,mul_assoc]
theorem source_path (p:Poly (ι:=ι))(x v w:ι→ℝ)(ρ:ℝ→ℝ)(s ρ':ℝ)
    (hρ:HasDerivAt ρ ρ' s):
    HasDerivAt (fun r=>MvPolynomial.eval (fun i=>x i+r*w i+ρ r*v i) p)
       (MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D w p) + ρ'*MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D v p)) s:=by
  have hZ(i:ι):HasDerivAt (fun r=>x i+r*w i+ρ r*v i) (w i+ρ'*v i) s:=by
    have hh:=((hasDerivAt_const s (x i)).add ((hasDerivAt_id s).mul_const (w i))).add (hρ.mul_const (v i))
    rw [zero_add,one_mul] at hh
    exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r=>rfl)
  have hD:=source_curve p _ _ s hZ
  have he:(fun i=>w i+ρ'*v i)=w+(fun i=>ρ'*v i):=rfl
  rw [he,source_D_add,source_D_scale,map_add,map_mul,MvPolynomial.eval_C] at hD
  exact hD
theorem source_critical_path (p:Poly (ι:=ι))(x v w:ι→ℝ)(ρ:ℝ→ℝ)(s ρ':ℝ)
    (hρ:HasDerivAt ρ ρ' s)(h0:MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D v p)=0):
    HasDerivAt (fun r=>MvPolynomial.eval (fun i=>x i+r*w i+ρ r*v i) p)
       (MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D w p)) s:=by
  simpa [h0] using source_path p x v w ρ s ρ' hρ
theorem source_critical_constraint (p:Poly (ι:=ι))(x v w:ι→ℝ)(ρ:ℝ→ℝ)(s ρ':ℝ)
    (hρ:HasDerivAt ρ ρ' s)
    (h0:∀r,MvPolynomial.eval (fun i=>x i+r*w i+ρ r*v i) (D v p)=0):
    MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D w (D v p)) =-ρ'*MvPolynomial.eval (fun i=>x i+s*w i+ρ s*v i) (D v (D v p)):=by
  have hD:=source_path (D v p) x v w ρ s ρ' hρ
  simp_rw [h0] at hD
  have he:=hD.unique (hasDerivAt_const s (0:ℝ))
  linarith [he]
#print axioms source_curve
#print axioms source_path
#print axioms source_critical_path
#print axioms source_critical_constraint
end
end LeeYangCurve
