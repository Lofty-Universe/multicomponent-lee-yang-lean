import LeeYangSphereCosActual
open MeasureTheory Set
namespace LeeYangSphereWODE
open LeeYangSphereSliceMoments LeeYangSphereCosODE LeeYangSphereCosActual LeeYangShellActualSphere LeeYangShellFreeFunction
noncomputable section
def W (k:ℕ)(t:ℝ):ℝ:=t^(k+1)*J k t/I k 0
def Wp (k:ℕ)(t:ℝ):ℝ:=(((k:ℝ)+1)*t^k*J k t+t^(k+1)*J1 k t)/I k 0
def Wpp (k:ℕ)(t:ℝ):ℝ:=(((k:ℝ)+1)*k*t^(k-1)*J k t+2*((k:ℝ)+1)*t^k*J1 k t+t^(k+1)*J2 k t)/I k 0
theorem source_Wp(k:ℕ)(t:ℝ):HasDerivAt (W k) (Wp k t) t:=by
 have hp:HasDerivAt (fun t:ℝ=>t^(k+1)) (((k:ℝ)+1)*t^k) t:=by
   convert! (hasDerivAt_id t).pow (k+1) using 1 <;> norm_num [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
 convert! (hp.mul (source_deriv k t)).div_const (I k 0) using 1
 all_goals first | rfl | (unfold Wp;ring)
theorem source_Wpp(k:ℕ)(t:ℝ):HasDerivAt (Wp k) (Wpp k t) t:=by
 have hp:HasDerivAt (fun t:ℝ=>t^(k+1)) (((k:ℝ)+1)*t^k) t:=by
   convert! (hasDerivAt_id t).pow (k+1) using 1 <;> norm_num [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
 have hq:HasDerivAt (fun t:ℝ=>t^k) ((k:ℝ)*t^(k-1)) t:=by
   convert! (hasDerivAt_id t).pow k using 1 <;> norm_num [id_eq,mul_one]
 have H:= ((((hq.const_mul ((k:ℝ)+1)).mul (source_deriv k t)).add (hp.mul (source_deriv2 k t))).div_const (I k 0))
 convert! H using 1
 all_goals first | rfl | (unfold Wpp;ring)
theorem source_ode (k:ℕ)(hk:1≤k)(t:ℝ)(ht:0<t):
 Wpp k t= -(1-(k:ℝ)*(k+1)/t^2)*W k t:=by
 have hP:t^(k+1)=t^(k-1)*t^2:=by rw [←pow_add,show k-1+2=k+1 by omega]
 have hP1:t^k=t^(k-1)*t:=by rw [←pow_succ,show k-1+1=k by omega]
 have hI:=source_pos k
 unfold W Wpp
 rw [hP,hP1]
 field_simp [ht.ne',hI.ne']
 have hE:=congrArg (fun x:ℝ=>x*t) (source_eq k t)
 simp only [zero_mul] at hE
 nlinarith [hE]
theorem source_W_G(m:ℕ)(hm:1000000≤m)(t:ℝ):
 W (k m) t=t^(k m+1)*(G m ((t:ℂ)^2)).re:=by rw [source_G_cos m hm];unfold W;ring
#print axioms source_Wp
#print axioms source_Wpp
#print axioms source_ode
#print axioms source_W_G
end
end LeeYangSphereWODE
