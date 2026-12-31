import LeeYangSphereComplexODE
open MeasureTheory Set
namespace LeeYangSphereComplexIBP
open LeeYangSphereComplexODE
noncomputable section
set_option maxHeartbeats 1000000
theorem source_eq (k:ℕ)(w:ℂ):
 w*(J k w+J2 k w)+2*((k:ℂ)+1)*J1 k w=0:=by
 let f:=fun x:ℝ=>Complex.sin (w*(x:ℂ))*(1-(x:ℂ)^2)^(k+1)
 let df:=fun x:ℝ=>w*Complex.cos (w*(x:ℂ))*(1-(x:ℂ)^2)^(k+1)-2*((k:ℂ)+1)*(x:ℂ)*Complex.sin (w*(x:ℂ))*(1-(x:ℂ)^2)^k
 have hD:∀x,HasDerivAt f (df x) x:=by
   intro x
   have h0:HasDerivAt (fun y:ℂ=>1-y^2) (-2*(x:ℂ)) (x:ℂ):=by
     convert! (hasDerivAt_const (x:ℂ) (1:ℂ)).sub ((hasDerivAt_id (x:ℂ)).pow 2) using 1
     all_goals first | rfl | (norm_num [id_eq] <;> ring)
   have H:=(((Complex.hasDerivAt_sin (w*(x:ℂ))).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).const_mul w)).mul (h0.pow (k+1))).comp_ofReal
   convert! H using 1
   all_goals first | rfl | (funext y;rfl) | (unfold df; simp [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ];ring)
 have hI:IntervalIntegrable df volume (-1) 1:=Continuous.intervalIntegrable (by unfold df;fun_prop) _ _
 have he:∫x in (-1:ℝ)..1,df x=0:=by
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>hD x) hI]
   simp [f,zero_pow (show k+1≠0 by omega)]
 have hEq:df=(fun x:ℝ=>w*(Complex.cos (w*(x:ℂ))*(1-(x:ℂ)^2)^k + -Complex.cos (w*(x:ℂ))*(x:ℂ)^2*(1-(x:ℂ)^2)^k)+2*((k:ℂ)+1)*(-Complex.sin (w*(x:ℂ))*(x:ℂ)*(1-(x:ℂ)^2)^k)):=by funext x;unfold df;rw [pow_succ];ring
 rw [hEq,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
     intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul] at he
 exact he
#print axioms source_eq
end
end LeeYangSphereComplexIBP
