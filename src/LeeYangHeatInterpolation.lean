import LeeYangGaussianPiIBP
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open MeasureTheory Filter Set Finset
open scoped Topology
namespace LeeYangHeatInterpolation
open LeeYangGaussianMGF LeeYangGaussianPiIBP
noncomputable section
def sigma(s r:ℝ):ℝ:=Real.sqrt (2*(s-r))
def shift {m:ℕ}(s r:ℝ)(y G:Fin m→ℝ):Fin m→ℝ:=fun i=>y i+sigma s r*G i
theorem source_sigma_deriv (s r:ℝ)(h:r<s):HasDerivAt (sigma s) (-(sigma s r)⁻¹) r:=by
  have hp:0<2*(s-r):=by linarith
  have hinner:HasDerivAt (fun r:ℝ=>2*(s-r)) (-2) r:=by
    have hh:=((hasDerivAt_const r s).sub (hasDerivAt_id r)).const_mul 2
    norm_num at hh
    exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r=>rfl)
  have hh:=(Real.hasDerivAt_sqrt hp.ne').comp r hinner
  have hs:0<sigma s r:=Real.sqrt_pos.2 hp
  have he:1/(2*Real.sqrt (2*(s-r)))*(-2)=-(sigma s r)⁻¹:=by unfold sigma;field_simp
  rw [he] at hh
  exact hh
def interp {m:ℕ}(s:ℝ)(M:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ)(r:ℝ):ℝ:=
  ∫G:Fin m→ℝ,M r (shift s r y G) ∂standard
theorem source_derivative {n:ℕ}(s r:ℝ)(h:r<s)(M Mr:ℝ→(Fin (n+1)→ℝ)→ℝ)
    (My Myy:Fin (n+1)→ℝ→(Fin (n+1)→ℝ)→ℝ)(y:Fin (n+1)→ℝ)
    (J:Set ℝ)(hJ:J∈𝓝 r)(bound:(Fin (n+1)→ℝ)→ℝ)
    (hMeas:∀ᶠ t in 𝓝 r,AEStronglyMeasurable (fun G=>M t (shift s t y G)) standard)
    (hM:Integrable (fun G=>M r (shift s r y G)) standard)
    (hMr:Integrable (fun G=>Mr r (shift s r y G)) standard)
    (hMy:∀i,Integrable (fun G=>My i r (shift s r y G)) standard)
    (hGM:∀i,Integrable (fun G=>G i*My i r (shift s r y G)) standard)
    (hMyy:∀i,Integrable (fun G=>Myy i r (shift s r y G)) standard)
    (hbound:Integrable bound standard)
    (hDerivative:∀G,∀t∈J,HasDerivAt (fun a=>M a (shift s a y G))
      (Mr t (shift s t y G)-(sigma s t)⁻¹*(∑i,G i*My i t (shift s t y G))) t)
    (hDominates:∀G,∀t∈J,‖Mr t (shift s t y G)-(sigma s t)⁻¹*(∑i,G i*My i t (shift s t y G))‖≤bound G)
    (hCoord:∀i,∀z:Fin n→ℝ,∀t,HasDerivAt (fun a=>My i r (shift s r y (i.insertNth a z))) (sigma s r*Myy i r (shift s r y (i.insertNth t z))) t):
    HasDerivAt (interp s M y)
      (∫G:Fin (n+1)→ℝ,(Mr r (shift s r y G)-∑i,Myy i r (shift s r y G)) ∂standard) r:=by
  letI:IsProbabilityMeasure (standard (I:=Fin (n+1))) := source_prob
  let F':ℝ→(Fin (n+1)→ℝ)→ℝ:=fun t G=>Mr t (shift s t y G)-(sigma s t)⁻¹*(∑i,G i*My i t (shift s t y G))
  have hSum:Integrable (fun G=>∑i,G i*My i r (shift s r y G)) standard:=integrable_finset_sum _ fun i _=>hGM i
  have hF':Integrable (F' r) standard:=hMr.sub (hSum.const_mul _)
  have hD:= (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F':=F') hJ hMeas hM hF'.aestronglyMeasurable (ae_of_all _ hDominates) hbound (ae_of_all _ hDerivative)).2
  have hI(i:Fin (n+1)):(∫G:Fin (n+1)→ℝ,G i*My i r (shift s r y G) ∂standard)=sigma s r*(∫G:Fin (n+1)→ℝ,Myy i r (shift s r y G) ∂standard):=by
    rw [←integral_const_mul]
    exact source_pi_ibp i (fun G=>My i r (shift s r y G)) (fun G=>sigma s r*Myy i r (shift s r y G)) (hCoord i) (hMy i) ((hMyy i).const_mul _) (hGM i)
  have hp:0<sigma s r:=Real.sqrt_pos.2 (by linarith)
  have he:(∫G:Fin (n+1)→ℝ,F' r G ∂standard)=(∫G:Fin (n+1)→ℝ,Mr r (shift s r y G)-∑i,Myy i r (shift s r y G) ∂standard):=by
    unfold F'
    rw [integral_sub hMr (hSum.const_mul _),integral_const_mul,integral_finsetSum _ (fun i _=>hGM i)]
    rw [integral_sub hMr (integrable_finset_sum _ (fun i _=>hMyy i)),integral_finsetSum _ (fun i _=>hMyy i)]
    simp_rw [hI,←Finset.mul_sum]
    rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  rwa [he] at hD
theorem source_positive (s:ℝ)(hs:0<s)(F f':ℝ→ℝ)(hCont:ContinuousOn F (Icc 0 s))
    (hD:∀r∈Ioo 0 s,HasDerivAt F (f' r) r)(hPos:∀r∈Ioo 0 s,0<f' r)(h0:0≤F 0):0<F s:=by
  have hMono:StrictMonoOn F (Icc 0 s):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont
    intro r hr
    rw [interior_Icc] at hr
    rw [(hD r hr).deriv];exact hPos r hr
  exact h0.trans_lt (hMono ⟨le_rfl,hs.le⟩ ⟨hs.le,le_rfl⟩ hs)
#print axioms source_sigma_deriv
#print axioms source_derivative
#print axioms source_positive
end
end LeeYangHeatInterpolation
