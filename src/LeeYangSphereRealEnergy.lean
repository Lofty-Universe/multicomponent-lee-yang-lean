import LeeYangSphereCosODE
import LeeYangSphereCosActual
open MeasureTheory Set Filter Metric
open scoped Topology
namespace LeeYangSphereRealEnergy
open LeeYangSphereCosODE LeeYangSphereSliceMoments
noncomputable section
set_option maxHeartbeats 1000000
def f(k:ℕ)(w t:ℝ):ℝ:=J k (w*t)
def f1(k:ℕ)(w t:ℝ):ℝ:=w*J1 k (w*t)
def f2(k:ℕ)(w t:ℝ):ℝ:=w^2*J2 k (w*t)
theorem source_f1(k:ℕ)(w t:ℝ):HasDerivAt (f k w) (f1 k w t) t:=by
 have H:=(source_deriv k (w*t)).comp t ((hasDerivAt_id t).const_mul w)
 convert! H using 1
 all_goals first | rfl | (funext x;rfl) | (unfold f1;norm_num [id_eq];ring)
theorem source_f2(k:ℕ)(w t:ℝ):HasDerivAt (f1 k w) (f2 k w t) t:=by
 have H:=((source_deriv2 k (w*t)).comp t ((hasDerivAt_id t).const_mul w)).const_mul w
 convert! H using 1
 all_goals first | rfl | (funext x;rfl) | (unfold f2;norm_num [id_eq];ring)
theorem source_ode(k:ℕ)(w t:ℝ):
 t*(f2 k w t+w^2*f k w t)+2*((k:ℝ)+1)*f1 k w t=0:=by
 have H:=congrArg (fun x:ℝ=>w*x) (source_eq k (w*t))
 simp only [mul_zero] at H
 unfold f f1 f2
 linear_combination H
def flux(k:ℕ)(w t:ℝ):ℝ:=t^(2*k+2)*f k w t*f1 k w t
def df(k:ℕ)(w t:ℝ):ℝ:=t^(2*k+2)*(f1 k w t)^2-w^2*t^(2*k+2)*(f k w t)^2
theorem source_pow(k:ℕ)(t:ℝ):HasDerivAt (fun x:ℝ=>x^(2*k+2)) (2*((k:ℝ)+1)*t^(2*k+1)) t:=by
 convert! (hasDerivAt_id t).pow (2*k+2) using 1
 all_goals first | rfl | (norm_num [id_eq,Nat.cast_add,Nat.cast_mul,show 2*k+2-1=2*k+1 by omega] <;> ring <;> simp)
theorem source_flux(k:ℕ)(w t:ℝ):HasDerivAt (flux k w) (df k w t) t:=by
 have H:=(((source_pow k t).mul (source_f1 k w t)).mul (source_f2 k w t))
 have hD:df k w t=
    (2*((k:ℝ)+1)*t^(2*k+1)*f k w t+t^(2*k+2)*f1 k w t)*f1 k w t+t^(2*k+2)*f k w t*f2 k w t:=by
   unfold df
   have he:t^(2*k+2)=t^(2*k+1)*t:=by rw [←pow_succ]
   rw [he]
   have H:=congrArg (fun x:ℝ=>x*t^(2*k+1)*f k w t) (source_ode k w t)
   simp only [zero_mul] at H
   linear_combination -H
 rw [hD]
 convert! H using 1
 all_goals first | rfl | (funext x;rfl) | ring
def flux2(k:ℕ)(w t:ℝ):ℝ:=t^(2*k+3)*((f1 k w t)^2+w^2*(f k w t)^2)
def df2(k:ℕ)(w t:ℝ):ℝ:=(-(2*(k:ℝ)+1))*t^(2*k+2)*(f1 k w t)^2+(2*(k:ℝ)+3)*w^2*t^(2*k+2)*(f k w t)^2
theorem source_flux2(k:ℕ)(w t:ℝ):HasDerivAt (flux2 k w) (df2 k w t) t:=by
 have hA:HasDerivAt (fun x:ℝ=>x^(2*k+3)) ((2*(k:ℝ)+3)*t^(2*k+2)) t:=by
   convert! (hasDerivAt_id t).pow (2*k+3) using 1
   all_goals first | rfl | (norm_num [id_eq,Nat.cast_add,Nat.cast_mul,show 2*k+3-1=2*k+2 by omega] <;> ring <;> simp)
 have H:=hA.mul (((source_f2 k w t).pow 2).add (((source_f1 k w t).pow 2).const_mul (w^2)))
 have hD:df2 k w t=(2*(k:ℝ)+3)*t^(2*k+2)*((f1 k w t)^2+w^2*(f k w t)^2)+t^(2*k+3)*(2*f1 k w t*f2 k w t+w^2*(2*f k w t*f1 k w t)):=by
   unfold df2
   have he:t^(2*k+3)=t^(2*k+2)*t:=by rw [←pow_succ]
   rw [he]
   have H:=congrArg (fun x:ℝ=>x*(2*t^(2*k+2)*f1 k w t)) (source_ode k w t)
   simp only [zero_mul] at H
   linear_combination -H
 rw [hD]
 convert! H using 1
 all_goals first | rfl | (funext x;rfl) | (norm_num <;> ring <;> simp)
theorem source_f_zero(k:ℕ)(w:ℝ):f k w 0=I k 0:=by simp [f,J,I]
theorem source_simple(k:ℕ)(w:ℝ)(hw:0<w)(h0:f k w 1=0):
 0<(f1 k w 1)^2:=by
 let A:=∫t in (0:ℝ)..1,t^(2*k+2)*(f k w t)^2
 let B:=∫t in (0:ℝ)..1,t^(2*k+2)*(f1 k w t)^2
 have hc:Continuous (f k w):=continuous_iff_continuousAt.mpr (fun t=>(source_f1 k w t).continuousAt)
 have hd:Continuous (f1 k w):=continuous_iff_continuousAt.mpr (fun t=>(source_f2 k w t).continuousAt)
 have H1:∫t in (0:ℝ)..1,df k w t=0:=by
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>source_flux k w t) (by apply Continuous.intervalIntegrable;unfold df;fun_prop)]
   simp [flux,h0,zero_pow (show 2*k+2≠0 by omega)]
 have H2:∫t in (0:ℝ)..1,df2 k w t=(f1 k w 1)^2:=by
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>source_flux2 k w t) (by apply Continuous.intervalIntegrable;unfold df2;fun_prop)]
   simp [flux2,h0,zero_pow (show 2*k+3≠0 by omega)]
 have he1:(df k w)=(fun t=>t^(2*k+2)*(f1 k w t)^2-w^2*(t^(2*k+2)*(f k w t)^2)):=by funext x;unfold df;ring
 have he2:(df2 k w)=(fun t=>(-(2*(k:ℝ)+1))*(t^(2*k+2)*(f1 k w t)^2)+((2*(k:ℝ)+3)*w^2)*(t^(2*k+2)*(f k w t)^2)):=by funext x;unfold df2;ring
 rw [he1,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul] at H1
 rw [he2,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H2
 change B-w^2*A=0 at H1
 change (-(2*(k:ℝ)+1))*B+((2*(k:ℝ)+3)*w^2)*A=(f1 k w 1)^2 at H2
 have hA:0<A:=by
   apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
   · intro t ht;exact mul_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)
   · have hf0:f k w 0≠0:=by rw [source_f_zero];exact (source_pos k).ne'
     have ho:IsOpen {t:ℝ|f k w t≠0}:=isOpen_compl_singleton.preimage hc
     obtain ⟨ε,hε,hs⟩:=Metric.isOpen_iff.mp ho 0 hf0
     let t:=min (ε/2) (1/2)
     have ht:0<t:=lt_min (by linarith) (by norm_num)
     have ht':t≤1/2:=min_le_right _ _
     have htε:t<ε:=(min_le_left _ _).trans_lt (by linarith)
     have hn:f k w t≠0:=hs (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos ht];exact htε)
     exact ⟨t,⟨ht.le,by linarith⟩,mul_pos (pow_pos ht _) (sq_pos_of_ne_zero hn)⟩
 have hEq:(f1 k w 1)^2=2*w^2*A:=by linear_combination -(2*(k:ℝ)+1)*H1-H2
 rw [hEq]
 positivity
#print axioms source_simple
end
end LeeYangSphereRealEnergy
