import LeeYangHeatInterpolation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology
namespace LeeYangHeatPositive
open LeeYangGaussianMGF LeeYangHeatInterpolation
noncomputable section
theorem source_continuous {m:ℕ}(s:ℝ)(M:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ)(bound:(Fin m→ℝ)→ℝ)
    (hMeas:∀r∈Icc 0 s,AEStronglyMeasurable (fun G=>M r (shift s r y G)) standard)
    (hBound:∀r∈Icc 0 s,∀G,‖M r (shift s r y G)‖≤bound G)(hI:Integrable bound standard)
    (hCont:∀G,ContinuousOn (fun r=>M r (shift s r y G)) (Icc 0 s)):
    ContinuousOn (interp s M y) (Icc 0 s):=by
  intro r hr
  unfold interp
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact mem_of_superset self_mem_nhdsWithin (fun t ht=>hMeas t ht)
  · exact mem_of_superset self_mem_nhdsWithin (fun t ht=>ae_of_all _ (hBound t ht))
  · exact hI
  · exact ae_of_all _ (fun G=>hCont G r hr)
theorem source_endpoint {m:ℕ}(s:ℝ)(M:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ):
    interp s M y s=M s y:=by
  letI:IsProbabilityMeasure (standard (I:=Fin m)):=source_prob
  have hS(G:Fin m→ℝ):shift s s y G=y:=by funext i;simp [shift,sigma]
  unfold interp
  simp_rw [hS]
  simp
theorem source_initial {m:ℕ}(s:ℝ)(M:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ)(h:∀x,0≤M 0 x):
    0 ≤ interp s M y 0:=integral_nonneg (fun G=>h _)
theorem source_integral_positive {m:ℕ}(f:(Fin m→ℝ)→ℝ)(hF:Integrable f standard)(hPos:∀G,0<f G):
    0<∫G:Fin m→ℝ,f G ∂standard:=by
  letI:IsProbabilityMeasure (standard (I:=Fin m)):=source_prob
  rw [integral_pos_iff_support_of_nonneg (fun G=>(hPos G).le) hF]
  have hs:Function.support f=univ:=by ext G;simp [Function.mem_support,(hPos G).ne']
  rw [hs,measure_univ];norm_num
theorem source_heat_positive {m:ℕ}(s:ℝ)(hs:0<s)(M:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ)
    (P:ℝ→(Fin m→ℝ)→ℝ)
    (hCont:ContinuousOn (interp s M y) (Icc 0 s))
    (hDiff:∀r∈Ioo 0 s,HasDerivAt (interp s M y) (∫G:Fin m→ℝ,P r (shift s r y G) ∂standard) r)
    (hI:∀r∈Ioo 0 s,Integrable (fun G=>P r (shift s r y G)) standard)
    (hPos:∀r∈Ioo 0 s,∀x,0<P r x)(h0:∀x,0≤M 0 x):0<M s y:=by
  rw [←source_endpoint s M y]
  exact source_positive s hs (interp s M y) (fun r=>∫G:Fin m→ℝ,P r (shift s r y G) ∂standard) hCont hDiff
    (fun r hr=>source_integral_positive _ (hI r hr) (fun G=>hPos r hr _)) (source_initial s M y h0)
#print axioms source_continuous
#print axioms source_heat_positive
end
end LeeYangHeatPositive
