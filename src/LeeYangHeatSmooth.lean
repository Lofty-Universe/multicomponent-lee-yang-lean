import LeeYangTimeCurve
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
open LeeYangLineDeriv LeeYangSpatialEval LeeYangTimeCurve LeeYangHeatAlgebra
open scoped Classical BigOperators ContDiff
namespace LeeYangHeatSmooth
noncomputable section
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_eval_smooth {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E](n:ℕ∞ω)(p:Poly (ι:=ι))(z:E→ι→ℝ)
 (hz:∀i,ContDiff ℝ n (fun a=>z a i)):
 ContDiff ℝ n (fun a=>MvPolynomial.eval (z a) p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>simp only [MvPolynomial.eval_C];exact contDiff_const
 | add p q hp hq=>simp only [map_add];exact hp.add hq
 | mul_X p i hp=>simp only [map_mul,MvPolynomial.eval_X];exact hp.mul (hz i)
abbrev Param(m:ℕ):=ℝ×(Fin m→ℝ)
abbrev Full(m:ℕ):=Param m×ℝ
def equation {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Full m):ℝ:=
 Ft q x v u p a.1.1 a.1.2 a.2
theorem source_point_smooth {m:ℕ}(n:ℕ∞ω)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(i:ι):
 ContDiff ℝ n (fun a:Full m=>point x v u a.1.2 a.2 i):=by
 have hy:∀j:Fin m,ContDiff ℝ n (fun a:Full m=>a.1.2 j):=fun j=>(contDiff_apply ℝ ℝ j).comp (contDiff_snd.comp contDiff_fst)
 have hsum:ContDiff ℝ n (fun a:Full m=>∑j,u j i*a.1.2 j):=ContDiff.sum fun j _=>contDiff_const.mul (hy j)
 have ht:ContDiff ℝ n (fun a:Full m=>a.2*v i):=contDiff_snd.mul contDiff_const
 exact (contDiff_const.add hsum).add ht
theorem source_equation_smooth {m:ℕ}(n:ℕ∞ω)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
 ContDiff ℝ n (equation q x v u p):=by
 unfold equation Ft
 simp_rw [source_E_D_eval]
 apply ContDiff.sum
 intro j hj
 have hs:ContDiff ℝ n (fun a:Full m=>a.1.1):=contDiff_fst.comp contDiff_fst
 have hc:ContDiff ℝ n (fun a:Full m=>coefficient j a.1.1):=(hs.pow j).div_const _
 have he:=source_eval_smooth n (D v (((L v u)^[j]) p)) (fun a:Full m=>point x v u a.1.2 a.2) (source_point_smooth n x v u)
 exact hc.mul he
theorem source_equation_partial {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m)(t:ℝ):
 fderiv ℝ (equation q x v u p) (a,t) (0,1)=Ftt q x v u p a.1 a.2 t:=by
 have hf:DifferentiableAt ℝ (equation q x v u p) (a,t):=(source_equation_smooth 1 q x v u p).differentiable_one.differentiableAt
 have ht:HasDerivAt (fun z:ℝ=>(a,z)) (0,1) t:=(hasDerivAt_const t a).prodMk (hasDerivAt_id t)
 have H:=hf.hasFDerivAt.comp_hasDerivAt t ht
 exact H.unique (source_Ftt q x v u p a.1 a.2 t)
#print axioms source_equation_smooth
#print axioms source_equation_partial
end
end LeeYangHeatSmooth


