import LeeYangSphereWODE
import LeeYangSphereCosThird
namespace LeeYangSphereWActualODE
open LeeYangSphereSliceMoments LeeYangSphereCosODE LeeYangSphereCosThird LeeYangSphereCosActual LeeYangSphereWODE LeeYangShellActualSphere LeeYangShellFreeFunction
open LeeYangShellMomentFinal (L source_L)
noncomputable section
theorem source_Wpp_cont(k:ℕ):Continuous (Wpp k):=by
 have hJ:Continuous (J k):=continuous_iff_continuousAt.mpr (fun t=>(source_deriv k t).continuousAt)
 have h1:Continuous (J1 k):=continuous_iff_continuousAt.mpr (fun t=>(source_deriv2 k t).continuousAt)
 have h2:Continuous (J2 k):=continuous_iff_continuousAt.mpr (fun t=>(source_deriv3 k t).continuousAt)
 unfold Wpp
 fun_prop
theorem source_original (m:ℕ)(hm:1000000≤m):
 (∀x,W (k m) x=x^(k m+1)*(G m ((x:ℂ)^2)).re) ∧
 (∀x,HasDerivAt (W (k m)) (Wp (k m) x) x) ∧
 (∀x,HasDerivAt (Wp (k m)) (Wpp (k m) x) x) ∧
 Continuous (Wpp (k m)) ∧
 (∀x>0,Wpp (k m) x= -(1-(L m:ℝ)^2*((L m:ℝ)^2+1)/x^2)*W (k m) x):=by
 have hk:1≤k m:=by
   have h:0<L m:=by have H:=source_L m hm;omega
   unfold k
   exact Nat.succ_le_of_lt (pow_pos h _)
 refine ⟨source_W_G m hm,source_Wp (k m),source_Wpp (k m),source_Wpp_cont (k m),?_⟩
 intro x hx
 rw [source_ode (k m) hk x hx]
 unfold k
 push_cast
 rfl
#print axioms source_original
end
end LeeYangSphereWActualODE
