import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
open Set
namespace LeeYangShellLog
noncomputable section
theorem source_upper(v:ℝ)(hv:0≤v)(hv1:v<1):Real.log (1-v)≤-v-v^2/2:=by
 let f:=fun x:ℝ=>-x-x^2/2-Real.log (1-x)
 have hDeriv:∀x∈Icc 0 v,HasDerivAt f (x^2/(1-x)) x:=by
   intro x hx
   have h1:0<1-x:=by linarith [hx.2]
   have hL:= (Real.hasDerivAt_log h1.ne').comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
   have hP:=(((hasDerivAt_id x).neg).sub (((hasDerivAt_id x).pow 2).div_const 2)).sub hL
   convert! hP using 1 <;> try rfl
   simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, zero_sub]
   field_simp [h1.ne'];ring
 have hMono:MonotoneOn f (Icc 0 v):=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
   (fun x hx=>(hDeriv x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(hDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
   (fun x hx=>by rw [(hDeriv x (interior_subset hx)).deriv];exact div_nonneg (sq_nonneg _) (by have H:= (interior_subset hx : x∈Icc 0 v).2;linarith))
 have H:=hMono (show (0:ℝ)∈Icc 0 v from ⟨le_rfl,hv⟩) (show v∈Icc 0 v from ⟨hv,le_rfl⟩) hv
 norm_num [f] at H
 linarith
theorem source_lower(v:ℝ)(hv:0≤v)(hv1:v≤1/2):-v-v^2≤Real.log (1-v):=by
 let f:=fun x:ℝ=>Real.log (1-x)+x+x^2
 have hDeriv:∀x∈Icc 0 v,HasDerivAt f (x*(1-2*x)/(1-x)) x:=by
   intro x hx
   have h1:0<1-x:=by linarith [hx.2]
   have hL:= (Real.hasDerivAt_log h1.ne').comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
   have hP:=(hL.add (hasDerivAt_id x)).add ((hasDerivAt_id x).pow 2)
   convert! hP using 1 <;> try rfl
   simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, zero_sub]
   field_simp [h1.ne'];ring
 have hMono:MonotoneOn f (Icc 0 v):=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
   (fun x hx=>(hDeriv x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(hDeriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
   (fun x hx=>by
     have hh: x∈Icc 0 v:=interior_subset hx
     rw [(hDeriv x hh).deriv]
     exact div_nonneg (mul_nonneg hh.1 (by linarith [hh.2])) (by linarith [hh.2]))
 have H:=hMono (show (0:ℝ)∈Icc 0 v from ⟨le_rfl,hv⟩) (show v∈Icc 0 v from ⟨hv,le_rfl⟩) hv
 norm_num [f] at H
 linarith
#print axioms source_upper
#print axioms source_lower
end
end LeeYangShellLog
