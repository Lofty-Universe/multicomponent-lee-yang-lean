import LeeYangRhoRegular
import LeeYangCriticalContinuity
import LeeYangCriticalPDE
open Set
namespace LeeYangCriticalZero
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangSpatialEval LeeYangCriticalModel LeeYangGradient LeeYangCriticalContinuity LeeYangCriticalPDE LeeYangHeatInterpolation LeeYangGaussianWeight
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_positive_zero (S:ℝ)(hS:0<S)(q:ℕ)(x v:ι→ℝ)(u:Fin 0→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin 0→ℝ)→ℝ)(y:Fin 0→ℝ)
    (hp:p.totalDegree<2*(q+1))
    (hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain 0))
    (hCont:ContinuousOn (ρfun ρ) (Set.Icc 0 S×ˢSet.univ))
    (hCrit:∀r,0≤r→∀z,MvPolynomial.eval (rootPoint x v u ρ r z) (D v (E r q v u p))=0)
    (hSign:∀r,0<r→∀z,-sign*MvPolynomial.eval (rootPoint x v u ρ r z) (D v (D v (E r q v u p)))=|MvPolynomial.eval (rootPoint x v u ρ r z) (D v (D v (E r q v u p)))|)
    (hNonzero:∀r,0<r→∀z,MvPolynomial.eval (rootPoint x v u ρ r z) (D v (D v (E r q v u p)))≠0)
    (h0:∀z,0≤M q x v u p sign ρ 0 z):
    0<M q x v u p sign ρ S y:=by
  let f:=fun r=>M q x v u p sign ρ r y
  let df:=fun r=>Mr q x v u p sign ρ r y
  let g:ℝ→ℝ×(Fin 0→ℝ):=fun r=>(r,y)
  have hg:ContinuousOn g (Icc 0 S):=continuousOn_id.prodMk continuousOn_const
  have hc0:=source_M_cont _ q x v u p sign ρ hCont
  have hC:ContinuousOn f (Icc 0 S):=(hc0.comp hg (fun r hr=>⟨hr,Set.mem_univ _⟩)).congr (fun r hr=>rfl)
  have hD:∀r∈Ioo 0 S,HasDerivAt f (df r) r:=by
    intro r hr
    have hEmpty(t:ℝ):shift S t y y=y:=Subsingleton.elim _ _
    obtain ⟨a,ha⟩:=LeeYangRhoRegular.source_path ρ hρ S r hr.1 hr.2 y y
    have hD:=source_model_interpolation_derivative S r hr.2 y y q x v u p sign ρ a hp ha (hCrit r hr.1.le _)
    simp only [hEmpty,Finset.univ_eq_empty,Finset.sum_empty,mul_zero,sub_zero] at hD
    exact hD
  have hPos(r:ℝ)(hr:r∈Ioo 0 S):0<df r:=by
    have hG:normSq (grad ρ r y)<1:=by simp [normSq,LeeYangEdge.dot]
    simpa [df] using source_PDE q x v u p sign ρ (grad ρ) r y (hSign r hr.1 y) hG (hNonzero r hr.1 y)
  exact source_positive S hS f df hC hD hPos (h0 y)
#print axioms source_positive_zero
end
end LeeYangCriticalZero
