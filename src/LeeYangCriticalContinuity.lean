import LeeYangCriticalModel
import LeeYangOperator
import Mathlib.Topology.Algebra.MvPolynomial
open BigOperators Finset Set
namespace LeeYangCriticalContinuity
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatEval LeeYangOperator LeeYangSpatialEval LeeYangCriticalModel
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι] {m:ℕ}
theorem source_operator_cont (T:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι))(q:ℕ)(v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι)):
    Continuous (fun z:ℝ×(ι→ℝ)=>MvPolynomial.eval z.2 (T (E z.1 q v u p))) := by
  have hEq(z:ℝ×(ι→ℝ)):MvPolynomial.eval z.2 (T (E z.1 q v u p))=
      ∑j∈range (q+1),(z.1^j/(j.factorial:ℝ))*MvPolynomial.eval z.2 (T (((L v u)^[j]) p)):=by
    unfold E
    rw [map_sum]
    simp_rw [←MvPolynomial.smul_eq_C_mul,map_smul,MvPolynomial.smul_eq_C_mul,map_sum,map_mul,MvPolynomial.eval_C]
  simp_rw [hEq]
  apply continuous_finset_sum
  intro j _
  exact ((continuous_fst.pow j).div_const _).mul ((MvPolynomial.continuous_eval (T (((L v u)^[j]) p))).comp continuous_snd)
theorem source_point_cont (D:Set ℝ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)
    (hρ:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>ρ z.1 z.2) (D×ˢuniv)):
    ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>rootPoint x v u ρ z.1 z.2) (D×ˢuniv):=by
  rw [continuousOn_pi]
  intro i
  unfold rootPoint point
  have h1:Continuous (fun z:ℝ×(Fin m→ℝ)=>∑j,u j i*z.2 j):=by
    apply continuous_finset_sum
    intro j _
    exact continuous_const.mul ((continuous_apply j).comp continuous_snd)
  exact (continuousOn_const.add h1.continuousOn).add (hρ.mul continuousOn_const)
theorem source_operator_root_cont (D:Set ℝ)(T:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι))(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(ρ:ℝ→(Fin m→ℝ)→ℝ)
    (hρ:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>ρ z.1 z.2) (D×ˢuniv)):
    ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>MvPolynomial.eval (rootPoint x v u ρ z.1 z.2) (T (E z.1 q v u p))) (D×ˢuniv):=by
  let g:ℝ×(Fin m→ℝ)→ℝ×(ι→ℝ):=fun z=>(z.1,rootPoint x v u ρ z.1 z.2)
  have hg:ContinuousOn g (D×ˢuniv):=continuous_fst.continuousOn.prodMk (source_point_cont D x v u ρ hρ)
  have hf:=source_operator_cont T q v u p
  have hh:=hf.comp_continuousOn hg
  exact hh.congr (fun z hz=>rfl)
theorem source_M_cont (D:Set ℝ)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)
    (hρ:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>ρ z.1 z.2) (D×ˢuniv)):
    ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>M q x v u p sign ρ z.1 z.2) (D×ˢuniv) :=by
  have hc:ContinuousOn (fun _ :ℝ×(Fin m→ℝ)=>sign) (D×ˢuniv):=continuousOn_const
  have hh:=hc.mul (source_operator_root_cont D (LinearMap.id:Poly (ι:=ι)→ₗ[ℝ]Poly (ι:=ι)) q x v u p ρ hρ)
  exact hh.congr (fun z hz=>rfl)
theorem source_Mr_cont (D:Set ℝ)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)
    (hρ:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>ρ z.1 z.2) (D×ˢuniv)):
    ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>Mr q x v u p sign ρ z.1 z.2) (D×ˢuniv) :=by
  have hc:ContinuousOn (fun _ :ℝ×(Fin m→ℝ)=>sign) (D×ˢuniv):=continuousOn_const
  have hh:=hc.mul (source_operator_root_cont D (Llin v u) q x v u p ρ hρ)
  apply hh.congr
  intro z hz
  simp only [Mr,Pi.mul_apply,source_Llin_apply]
theorem source_My_cont (D:Set ℝ)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(i:Fin m)
    (hρ:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>ρ z.1 z.2) (D×ˢuniv)):
    ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>My q x v u p sign ρ i z.1 z.2) (D×ˢuniv) :=by
  have hc:ContinuousOn (fun _ :ℝ×(Fin m→ℝ)=>sign) (D×ˢuniv):=continuousOn_const
  have hh:=hc.mul (source_operator_root_cont D (Dlin (u i)) q x v u p ρ hρ)
  exact hh.congr (fun z hz=>rfl)
theorem source_Myy_cont (D:Set ℝ)(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin m→ℝ)→ℝ)(grad:ℝ→(Fin m→ℝ)→Fin m→ℝ)(i:Fin m)
    (hρ:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>ρ z.1 z.2) (D×ˢuniv))
    (hg:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>grad z.1 z.2 i) (D×ˢuniv)):
    ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>Myy q x v u p sign ρ grad i z.1 z.2) (D×ˢuniv) :=by
  have h1:=source_operator_root_cont D ((Dlin (u i))^2) q x v u p ρ hρ
  have h2:=source_operator_root_cont D ((Dlin v)^2) q x v u p ρ hρ
  have hc:ContinuousOn (fun _ :ℝ×(Fin m→ℝ)=>sign) (D×ˢuniv):=continuousOn_const
  have hh:=hc.mul (h1.sub ((hg.pow 2).mul h2))
  apply hh.congr
  intro z hz
  simp only [Myy,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,pow_two,Module.End.mul_apply,source_Dlin_apply]
#print axioms source_operator_cont
#print axioms source_point_cont
#print axioms source_M_cont
#print axioms source_Myy_cont
end
end LeeYangCriticalContinuity
