import LeeYangCriticalSign
import LeeYangRootFactor
import Mathlib.Order.Interval.Finset.Fin
open Polynomial Finset LeeYangRootFactor LeeYangCriticalSign
open scoped Classical BigOperators
namespace LeeYangCriticalScaleSign
noncomputable section
theorem source_signed_deriv {n:ℕ}(ρ:Fin n→ℝ)(h:StrictMono ρ)(k:Fin n)(c:ℝ)(hc:0 < c):
 let V:ℝ:=(derivative (C c*poly ρ)).eval (ρ k)
 (-1:ℝ)^(n-k.val)*(-V) = |V| ∧ 0 < |V| := by
 dsimp
 let z:=∏j∈univ.erase k,(ρ k-ρ j)
 obtain ⟨hz,hSign⟩:=source_root_sign ρ h k
 have he:univ.filter (fun j:Fin n=>k<j)=Finset.Ioi k:=by ext j;simp
 rw [he,Fin.card_Ioi] at hSign
 have hV:(derivative (C c*poly ρ)).eval (ρ k)=c*z:=by
   rw [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C]
   exact congrArg (fun t:ℝ=>c*t) (source_deriv_root ρ k)
 rw [hV,abs_mul,abs_of_pos hc]
 refine ⟨?_,mul_pos hc (abs_pos.mpr hz)⟩
 have hS:(-1:ℝ)^(n-1-k.val)*z=|z|:=by
   calc
     _=(-1:ℝ)^(n-1-k.val)*((-1:ℝ)^(n-1-k.val)*|z|):=congrArg (fun t:ℝ=>(-1:ℝ)^(n-1-k.val)*t) hSign
     _=|z|:=by rw [←mul_assoc,←mul_pow];simp
 calc
   _=c*((-1:ℝ)^(n-1-k.val)*z):=by rw [show n-k.val=n-1-k.val+1 by omega,pow_succ];ring
   _=_:=by rw [hS]
#print axioms source_signed_deriv
end
end LeeYangCriticalScaleSign


