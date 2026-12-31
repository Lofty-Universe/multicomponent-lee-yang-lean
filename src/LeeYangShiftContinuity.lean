import LeeYangHeatInterpolation
open Set
namespace LeeYangShiftContinuity
open LeeYangHeatInterpolation
variable {m:ℕ}
theorem source_time (S:ℝ)(y G:Fin m→ℝ):Continuous (fun r=> (r,shift S r y G)):=by
  apply continuous_id.prodMk
  apply continuous_pi
  intro i
  unfold shift sigma
  fun_prop
theorem source_space (S r:ℝ)(y:Fin m→ℝ):Continuous (fun G:Fin m→ℝ=>(r,shift S r y G)):=by
  apply continuous_const.prodMk
  apply continuous_pi
  intro i
  unfold shift
  fun_prop
theorem source_time_slice (D:Set ℝ)(S:ℝ)(M:ℝ→(Fin m→ℝ)→ℝ)(y G:Fin m→ℝ)
    (hM:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>M z.1 z.2) (D×ˢuniv)):
    ContinuousOn (fun r=>M r (shift S r y G)) D:=
  hM.comp (source_time S y G).continuousOn (fun r hr=>⟨hr,mem_univ _⟩)
theorem source_space_slice (D:Set ℝ)(S r:ℝ)(hr:r∈D)(M:ℝ→(Fin m→ℝ)→ℝ)(y:Fin m→ℝ)
    (hM:ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>M z.1 z.2) (D×ˢuniv)):
    Continuous (fun G:Fin m→ℝ=>M r (shift S r y G)):=by
  rw [←continuousOn_univ]
  exact hM.comp (source_space S r y).continuousOn (fun _ _=>⟨hr,mem_univ _⟩)
#print axioms source_time_slice
#print axioms source_space_slice
end LeeYangShiftContinuity
