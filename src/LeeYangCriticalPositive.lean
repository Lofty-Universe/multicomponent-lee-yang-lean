import LeeYangRhoRegular
import LeeYangActualSlope
import LeeYangCriticalContinuity
import LeeYangCriticalGrowth
import LeeYangCriticalPDE
import LeeYangShiftContinuity
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace LeeYangCriticalPositive
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangSpatialEval LeeYangCriticalModel LeeYangGradient LeeYangRootGrowth LeeYangGrowthAlgebra LeeYangCriticalGrowth LeeYangCriticalContinuity LeeYangCriticalPDE LeeYangHeatInterpolation LeeYangHeatPositive LeeYangShiftContinuity LeeYangGaussianMGF LeeYangGaussianWeight
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_positive_succ {n:ℕ}(S:ℝ)(hS:0<S)(q:ℕ)(x v:ι→ℝ)(u:Fin (n+1)→ι→ℝ)(p:Poly (ι:=ι))(sign:ℝ)(ρ:ℝ→(Fin (n+1)→ℝ)→ℝ)(y:Fin (n+1)→ℝ)
    (hp:p.totalDegree<2*(q+1))
    (hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain (n+1)))
    (hCont:ContinuousOn (ρfun ρ) (Set.Icc 0 S×ˢSet.univ))
    (hCrit:∀r,0≤r→∀z,MvPolynomial.eval (rootPoint x v u ρ r z) (D v (E r q v u p))=0)
    (hSlope:∀r,0<r→∀z,normSq (grad ρ r z)<1)
    (hSign:∀r,0<r→∀z,-sign*MvPolynomial.eval (rootPoint x v u ρ r z) (D v (D v (E r q v u p)))=|MvPolynomial.eval (rootPoint x v u ρ r z) (D v (D v (E r q v u p)))|)
    (hNonzero:∀r,0<r→∀z,MvPolynomial.eval (rootPoint x v u ρ r z) (D v (D v (E r q v u p)))≠0)
    (h0:∀z,0≤M q x v u p sign ρ 0 z):
    0<M q x v u p sign ρ S y:=by
  let M0:=M q x v u p sign ρ
  let M1:=Mr q x v u p sign ρ
  let M2:=My q x v u p sign ρ
  let M3:=Myy q x v u p sign ρ (grad ρ)
  let P:=fun r z=>M1 r z-∑i,M3 i r z
  have hρ':ContinuousOn (ρfun ρ) (Set.Ioc 0 S×ˢSet.univ):=
    hCont.mono (fun z hz=>⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩)
  have hgc(i:Fin (n+1)):ContinuousOn (fun z:ℝ×(Fin (n+1)→ℝ)=>grad ρ z.1 z.2 i) (Set.Ioc 0 S×ˢSet.univ):=
    (source_grad_cont ρ hρ i).mono (fun z hz=>⟨hz.1.1,hz.2⟩)
  have c0:ContinuousOn (fun z:ℝ×(Fin (n+1)→ℝ)=>M0 z.1 z.2) (Set.Icc 0 S×ˢSet.univ):=source_M_cont _ q x v u p sign ρ hCont
  have c1:ContinuousOn (fun z:ℝ×(Fin (n+1)→ℝ)=>M1 z.1 z.2) (Set.Icc 0 S×ˢSet.univ):=source_Mr_cont _ q x v u p sign ρ hCont
  have c2(i:Fin (n+1)):ContinuousOn (fun z:ℝ×(Fin (n+1)→ℝ)=>M2 i z.1 z.2) (Set.Icc 0 S×ˢSet.univ):=source_My_cont _ q x v u p sign ρ i hCont
  have c3(i:Fin (n+1)):ContinuousOn (fun z:ℝ×(Fin (n+1)→ℝ)=>M3 i z.1 z.2) (Set.Ioc 0 S×ˢSet.univ):=source_Myy_cont _ q x v u p sign ρ (grad ρ) i hρ' (hgc i)
  obtain ⟨C,hC,hCb⟩:=LeeYangRhoRegular.source_uniform ρ hρ S hS hCont (fun r hr z=>(hSlope r hr.1 z).le)
  obtain ⟨g0,g1,g2,g3⟩:=source_model_growth S hS.le q x v u p sign ρ (grad ρ) y C hC hCb (fun r hr z=>(hSlope r hr.1 z).le)
  have hInt0(r:ℝ)(hr:r∈Set.Icc 0 S):Integrable (fun G=>M0 r (shift S r y G)) standard:=
    source_integrable g0 r hr (source_space_slice _ S r hr M0 y c0).aestronglyMeasurable
  have hInt1(r:ℝ)(hr:r∈Set.Icc 0 S):Integrable (fun G=>M1 r (shift S r y G)) standard:=
    source_integrable g1 r hr (source_space_slice _ S r hr M1 y c1).aestronglyMeasurable
  have hInt2(i:Fin (n+1))(r:ℝ)(hr:r∈Set.Icc 0 S):Integrable (fun G=>M2 i r (shift S r y G)) standard:=
    source_integrable (g2 i) r hr (source_space_slice _ S r hr (M2 i) y (c2 i)).aestronglyMeasurable
  have hIntG2(i:Fin (n+1))(r:ℝ)(hr:r∈Set.Icc 0 S):Integrable (fun G=>G i*M2 i r (shift S r y G)) standard:=
    source_integrable (source_mul (source_coord (Set.Icc 0 S) i) (g2 i)) r hr ((continuous_apply i).mul (source_space_slice _ S r hr (M2 i) y (c2 i))).aestronglyMeasurable
  have hInt3(i:Fin (n+1))(r:ℝ)(hr:r∈Set.Ioc 0 S):Integrable (fun G=>M3 i r (shift S r y G)) standard:=
    source_integrable (g3 i) r hr (source_space_slice _ S r hr (M3 i) y (c3 i)).aestronglyMeasurable
  obtain ⟨bound,hBound,hDom⟩:=source_dominator g0
  have hInterp:ContinuousOn (interp S M0 y) (Set.Icc 0 S):=
    source_continuous S M0 y bound (fun r hr=>(source_space_slice _ S r hr M0 y c0).aestronglyMeasurable)
      hDom hBound (fun G=>source_time_slice _ S M0 y G c0)
  have hI(r:ℝ)(hr:r∈Set.Ioo 0 S):Integrable (fun G=>P r (shift S r y G)) standard:=
    (hInt1 r ⟨hr.1.le,hr.2.le⟩).sub (integrable_finsetSum _ (fun i _=>hInt3 i r ⟨hr.1,hr.2.le⟩))
  apply source_heat_positive S hS M0 y P hInterp _ hI (fun r hr z=>source_PDE q x v u p sign ρ (grad ρ) r z (hSign r hr.1 z) (hSlope r hr.1 z) (hNonzero r hr.1 z)) h0
  intro r hr
  let b:ℝ:=(r+S)/2
  let J:Set ℝ:=Set.Ioo (r/2) b
  have hb:b<S:=by dsimp [b];linarith [hr.2]
  have hJ:J∈𝓝 r:=Ioo_mem_nhds (by linarith [hr.1]) (by dsimp [b];linarith [hr.2])
  have hJsub:J⊆Set.Icc 0 S:=fun t ht=>⟨by linarith [ht.1,hr.1],ht.2.le.trans hb.le⟩
  have hInv:Growth J (fun t (G:Fin (n+1)→ℝ)=>(sigma S t)⁻¹):=
    source_bound _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (fun t ht G=>source_sigma_bound S b hb t ht.2.le)
  have hSum:=LeeYangGrowthAlgebra.source_sum (Finset.univ:Finset (Fin (n+1))) (fun i t G=>G i*M2 i t (shift S t y G))
    (fun i _=>source_mul (source_coord J i) (source_restrict (g2 i) hJsub))
  have hAll:=source_sub (source_restrict g1 hJsub) (source_mul hInv hSum)
  obtain ⟨B,hB,hDom'⟩:=source_dominator hAll
  have hMeas:∀ᶠ t in 𝓝 r,AEStronglyMeasurable (fun G=>M0 t (shift S t y G)) standard:=
    mem_of_superset hJ (fun t ht=>(source_space_slice _ S t (hJsub ht) M0 y c0).aestronglyMeasurable)
  have hrc:r∈Set.Icc 0 S:=⟨hr.1.le,hr.2.le⟩
  apply source_derivative S r hr.2 M0 M1 M2 M3 y J hJ B hMeas (hInt0 r hrc) (hInt1 r hrc) (fun i=>hInt2 i r hrc)
    (fun i=>hIntG2 i r hrc) (fun i=>hInt3 i r ⟨hr.1,hr.2.le⟩) hB _ _ _
  · intro G t ht
    have ht0:0<t:=by linarith [ht.1,hr.1]
    have htS:t<S:=ht.2.trans hb
    obtain ⟨a,ha⟩:=LeeYangRhoRegular.source_path ρ hρ S t ht0 htS y G
    exact source_model_interpolation_derivative S t htS y G q x v u p sign ρ a hp ha (hCrit t ht0.le _)
  · intro G t ht
    exact hDom' t ht G
  · intro i z t
    exact source_coord_gauss q x v u p sign ρ (grad ρ) S r y i z t (fun w a=>LeeYangGradient.source_coord ρ hρ r hr.1 w i a) (hCrit r hr.1.le)
#print axioms source_positive_succ
end
end LeeYangCriticalPositive
