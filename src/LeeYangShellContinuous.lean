import LeeYangShellComplexF
open Set MeasureTheory
namespace LeeYangShellContinuous
noncomputable section
open LeeYangShellComplexF LeeYangShellRatio LeeYangShellWeightsExact
theorem source_continuous (L m:ℝ)(G:ℂ→ℂ)(hm:0≤m)(hc:Continuous G):Continuous (Fc L m G):=by
  have hr:Continuous (r L):=continuous_iff_continuousAt.mpr (fun u=>(rDeriv L u).continuousAt)
  have hpc:Continuous (p L):=by unfold p; fun_prop
  have hf:Continuous (Function.uncurry (fun z:ℂ=>fun u:ℝ=>(p L u:ℂ)*G ((r L u)^2*z))) :=by
    unfold Function.uncurry
    fun_prop
  have hi:Continuous (fun z:ℂ=>∫u in Icc 0 m,(p L u:ℂ)*G ((r L u)^2*z)):=
    continuous_parametric_integral_of_continuous (μ:=volume) hf isCompact_Icc
  have he: (fun z:ℂ=>∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*z))=
      (fun z:ℂ=>∫u in Icc 0 m,(p L u:ℂ)*G ((r L u)^2*z)):=by
    funext z
    rw [intervalIntegral.integral_of_le hm,integral_Icc_eq_integral_Ioc]
  unfold Fc
  rw [show (fun z:ℂ=>(G z+(∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*z)))/((1+∫u in 0..m,p L u):ℝ))=
      (fun z:ℂ=>(G z+(∫u in Icc 0 m,(p L u:ℂ)*G ((r L u)^2*z)))/((1+∫u in 0..m,p L u):ℝ)) by funext z; rw [congrFun he z]]
  exact (hc.add hi).div_const _
#print axioms source_continuous
end
end LeeYangShellContinuous
