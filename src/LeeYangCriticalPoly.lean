import LeeYangHeatSmooth
import LeeYangLineContinuity
import LeeYangHeatTop
import LeeYangHeatTruncation
import LeeYangDirectionLimit
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatTop LeeYangHeatSmooth LeeYangSpatialEval LeeYangTimeCurve LeeYangTopLine LeeYangDirectionLimit Polynomial Finset
open scoped Classical BigOperators Topology
namespace LeeYangCriticalPoly
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
def raw {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m):Polynomial ℝ:=
 line (point x v u a.2 0) v (D v (E a.1 q v u p))
def norm {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m):Polynomial ℝ:=
 C ((p.totalDegree:ℝ)⁻¹)*raw q x v u p a
theorem source_raw_eval {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m)(t:ℝ):
 (raw q x v u p a).eval t=Ft q x v u p a.1 a.2 t:=by
 unfold raw Ft
 rw [source_line_eval]
 simp only [point,zero_mul,add_zero]
 rfl
theorem source_raw_deriv {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m)(t:ℝ):
 (raw q x v u p a).derivative.eval t=Ftt q x v u p a.1 a.2 t:=by
 unfold raw Ftt
 rw [source_derivative,source_line_eval]
 simp only [point,zero_mul,add_zero]
 rfl
theorem source_raw_coeff {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m)(k:ℕ):
 (raw q x v u p a).coeff k=∑j∈range (q+1),coefficient j a.1*(line (point x v u a.2 0) v (D v (((L v u)^[j]) p))).coeff k:=by
 unfold raw E
 rw [source_D_sum,map_sum,Polynomial.finset_sum_coeff]
 apply Finset.sum_congr rfl
 intro j _
 rw [source_D_smul,map_mul,source_line_C,coeff_C_mul]
 rfl
attribute [local irreducible] LeeYangLineDeriv.line
theorem source_raw_cont {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(k:ℕ):
 Continuous (fun a:Param m=>(raw q x v u p a).coeff k):=by
 have hPoint:Continuous (fun a:Param m=>point x v u a.2 0):=by
   apply continuous_pi
   intro i
   unfold point
   simp only [zero_mul,add_zero]
   exact continuous_const.add (continuous_finset_sum _ fun j _=>continuous_const.mul ((continuous_apply j).comp continuous_snd))
 let z:Param m→(ι→ℝ)×(ι→ℝ):=fun a=>(point x v u a.2 0,v)
 have hz:Continuous z:=hPoint.prodMk continuous_const
 have hEq:(fun a:Param m=>(raw q x v u p a).coeff k)=(fun a:Param m=>∑j∈range (q+1),coefficient j a.1*(line (point x v u a.2 0) v (D v (((L v u)^[j]) p))).coeff k):=funext fun a=>source_raw_coeff q x v u p a k
 rw [hEq]
 apply continuous_finset_sum
 intro j hj
 have hCoeff:Continuous (fun a:Param m=>coefficient j a.1):=by unfold coefficient;exact (continuous_fst.pow j).div_const _
 let f:((ι→ℝ)×(ι→ℝ))→ℝ:=fun b=>(line b.1 b.2 (D v (((L v u)^[j]) p))).coeff k
 have hf:Continuous f:=LeeYangLineContinuity.source_coeff_cont _ k
 have hComp:Continuous (fun a:Param m=>(line (point x v u a.2 0) v (D v (((L v u)^[j]) p))).coeff k):=hf.comp hz
 exact hCoeff.mul hComp
theorem source_norm_cont {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(k:ℕ):
 Continuous (fun a:Param m=>(norm q x v u p a).coeff k):=by
 simp only [norm,coeff_C_mul]
 exact continuous_const.mul (source_raw_cont q x v u p k)
theorem source_orig_monic {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m)
 (hp:0<p.totalDegree)(hNorm:MvPolynomial.eval v (top p)=1):
 (line (point x v u a.2 0) v (E a.1 q v u p)).Monic∧
 (line (point x v u a.2 0) v (E a.1 q v u p)).natDegree=p.totalDegree:=by
 have hTop:top p≠0:=by intro ht;rw [ht,map_zero] at hNorm;norm_num at hNorm
 obtain ⟨hd,he⟩:=source_E_top a.1 q v u p hp hTop
 have hn:MvPolynomial.eval v (top (E a.1 q v u p))=1:=he ▸ hNorm
 exact ⟨source_monic _ _ _ hn,(source_degree_exact _ _ _ (by rw [hn];norm_num)).trans hd⟩
theorem source_norm_monic {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m)
 (hp:0<p.totalDegree)(hNorm:MvPolynomial.eval v (top p)=1):
 (norm q x v u p a).Monic∧(norm q x v u p a).natDegree=p.totalDegree-1:=by
 obtain ⟨hm,hd⟩:=source_orig_monic q x v u p a hp hNorm
 have hpR:0<(p.totalDegree:ℝ):=by exact_mod_cast hp
 unfold norm raw
 rw [←source_derivative]
 constructor
 · unfold Monic
   rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_derivative,hm.leadingCoeff,hd,one_mul,inv_mul_cancel₀ hpR.ne']
 · rw [natDegree_C_mul (inv_ne_zero hpR.ne'),natDegree_derivative,hd]
#print axioms source_raw_cont
#print axioms source_norm_monic
end
end LeeYangCriticalPoly


