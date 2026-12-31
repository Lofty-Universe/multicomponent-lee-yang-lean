import LeeYangSphereComplexActual
open MeasureTheory Set Filter Metric
open scoped Topology
namespace LeeYangSphereEnergy
open LeeYangSphereComplexODE LeeYangSphereComplexIBP LeeYangSphereComplexActual LeeYangSphereSliceMoments LeeYangShellActualSphere LeeYangShellFreeFunction
noncomputable section
set_option maxHeartbeats 1000000
def f(k:ℕ)(w:ℂ)(t:ℝ):ℂ:=J k (w*(t:ℂ))
def f1(k:ℕ)(w:ℂ)(t:ℝ):ℂ:=w*J1 k (w*(t:ℂ))
def f2(k:ℕ)(w:ℂ)(t:ℝ):ℂ:=w^2*J2 k (w*(t:ℂ))
theorem source_f1(k:ℕ)(w:ℂ)(t:ℝ):HasDerivAt (f k w) (f1 k w t) t:=by
 have H:=((source_deriv k (w*(t:ℂ))).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul w)).comp_ofReal
 convert! H using 1
 all_goals first | rfl | (funext x;rfl) | (unfold f1;ring)
theorem source_f2(k:ℕ)(w:ℂ)(t:ℝ):HasDerivAt (f1 k w) (f2 k w t) t:=by
 have H:=((((source_deriv2 k (w*(t:ℂ))).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul w))).const_mul w).comp_ofReal
 convert! H using 1
 all_goals first | rfl | (funext x;rfl) | (unfold f2;ring)
theorem source_ode(k:ℕ)(w:ℂ)(t:ℝ):
 (t:ℂ)*(f2 k w t+w^2*f k w t)+(2*((k:ℂ)+1))*f1 k w t=0:=by
 have H:=congrArg (fun x:ℂ=>w*x) (source_eq k (w*(t:ℂ)))
 simp only [mul_zero] at H
 unfold f f1 f2
 linear_combination H
def flux(k:ℕ)(w:ℂ)(t:ℝ):ℂ:=(t:ℂ)^(2*k+2)*star (f k w t)*f1 k w t
def ds(k:ℕ)(w:ℂ)(t:ℝ):ℂ:=(t:ℂ)^(2*k+2)*(Complex.normSq (f1 k w t):ℂ)-w^2*(t:ℂ)^(2*k+2)*(Complex.normSq (f k w t):ℂ)
theorem source_flux(k:ℕ)(w:ℂ)(t:ℝ):HasDerivAt (flux k w) (ds k w t) t:=by
 have hA:HasDerivAt (fun x:ℝ=>(x:ℂ)^(2*k+2)) ((2*((k:ℂ)+1))*(t:ℂ)^(2*k+1)) t:=by
   have H:=((hasDerivAt_id (t:ℂ)).pow (2*k+2)).comp_ofReal
   convert! H using 1
   all_goals first | rfl | (funext x;rfl) | (norm_num [id_eq,Nat.cast_add,Nat.cast_mul,show 2*k+2-1=2*k+1 by omega] <;> ring <;> simp)
 have hB:HasDerivAt (fun x=>star (f k w x)) (star (f1 k w t)) t:=by
   exact (Complex.conjCLE : ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt t (source_f1 k w t)
 have H:HasDerivAt (flux k w)
    ((2*((k:ℂ)+1))*(t:ℂ)^(2*k+1)*star (f k w t)*f1 k w t
      +(t:ℂ)^(2*k+2)*star (f1 k w t)*f1 k w t
      +(t:ℂ)^(2*k+2)*star (f k w t)*f2 k w t) t:=by
   convert! ((hA.mul hB).mul (source_f2 k w t)) using 1
   all_goals first | rfl | (simp only [Pi.mul_apply];ring)
 have hD:ds k w t=
   (2*((k:ℂ)+1))*(t:ℂ)^(2*k+1)*star (f k w t)*f1 k w t
      +(t:ℂ)^(2*k+2)*star (f1 k w t)*f1 k w t
      +(t:ℂ)^(2*k+2)*star (f k w t)*f2 k w t:=by
   unfold ds
   rw [←Complex.mul_conj,←Complex.mul_conj]
   have he:(t:ℂ)^(2*k+2)=(t:ℂ)^(2*k+1)*(t:ℂ):=by rw [←pow_succ]
   rw [he]
   have H:=congrArg (fun x:ℂ=>x*(t:ℂ)^(2*k+1)*star (f k w t)) (source_ode k w t)
   simp only [zero_mul] at H
   linear_combination -H
 rw [hD]
 exact H
theorem source_f_zero(k:ℕ)(w:ℂ):f k w 0=(I k 0:ℂ):=by
 unfold f J I
 have he:(fun x:ℝ=>Complex.cos (w*((0:ℝ):ℂ)*(x:ℂ))*(1-(x:ℂ)^2)^k)=(fun x:ℝ=>((x^0*(1-x^2)^k:ℝ):ℂ)):=by
   funext x
   push_cast
   simp
 rw [he,intervalIntegral.integral_ofReal]
theorem source_energy(k:ℕ)(w:ℂ)(h0:f k w 1=0):
 let A:=∫t in (0:ℝ)..1,t^(2*k+2)*Complex.normSq (f k w t)
 let B:=∫t in (0:ℝ)..1,t^(2*k+2)*Complex.normSq (f1 k w t)
 (B:ℂ)=w^2*(A:ℂ)∧0<A∧0≤B:=by
 let A:=∫t in (0:ℝ)..1,t^(2*k+2)*Complex.normSq (f k w t)
 let B:=∫t in (0:ℝ)..1,t^(2*k+2)*Complex.normSq (f1 k w t)
 have hc:Continuous (f k w):=continuous_iff_continuousAt.mpr (fun t=>(source_f1 k w t).continuousAt)
 have hd:Continuous (f1 k w):=continuous_iff_continuousAt.mpr (fun t=>(source_f2 k w t).continuousAt)
 have hInt:IntervalIntegrable (ds k w) volume 0 1:=Continuous.intervalIntegrable (by unfold ds;fun_prop) _ _
 have H:∫t in (0:ℝ)..1,ds k w t=0:=by
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>source_flux k w t) hInt]
   simp [flux,h0,zero_pow (show 2*k+2≠0 by omega)]
 have hEq:(fun t:ℝ=>ds k w t)=(fun t:ℝ=>(t^(2*k+2)*Complex.normSq (f1 k w t):ℝ)-w^2*(t^(2*k+2)*Complex.normSq (f k w t):ℝ)):=by
   funext t;unfold ds;push_cast;ring
 rw [hEq,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
     intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal] at H
 have hB:0≤B:=intervalIntegral.integral_nonneg (by norm_num) (fun t ht=>mul_nonneg (pow_nonneg ht.1 _) (Complex.normSq_nonneg _))
 have hA:0<A:=by
   apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
   · intro t ht;exact mul_nonneg (pow_nonneg ht.1.le _) (Complex.normSq_nonneg _)
   · have hf0:f k w 0≠0:=by rw [source_f_zero];exact_mod_cast (source_pos k).ne'
     have ho:IsOpen {t:ℝ|f k w t≠0}:=isOpen_compl_singleton.preimage hc
     obtain ⟨ε,hε,hs⟩:=Metric.isOpen_iff.mp ho 0 hf0
     let t:=min (ε/2) (1/2)
     have ht:0<t:=lt_min (by linarith) (by norm_num)
     have ht':t≤1/2:=min_le_right _ _
     have htε:t<ε:=(min_le_left _ _).trans_lt (by linarith)
     have hn:f k w t≠0:=hs (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos ht];exact htε)
     exact ⟨t,⟨ht.le,by linarith⟩,mul_pos (pow_pos ht _) (Complex.normSq_pos.mpr hn)⟩
 exact ⟨sub_eq_zero.mp H,hA,hB⟩
#print axioms source_energy
end
end LeeYangSphereEnergy
