import LeeYangSphereFirstZero
import Mathlib.Topology.Order.Monotone
open MeasureTheory Set
namespace LeeYangSphereLeastZero
open LeeYangSphereSource LeeYangSphereGenericODE LeeYangSphereGenericPositive LeeYangBoundedPSeries
noncomputable section
theorem source_least {n:ℕ}(hn:2≤n)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](a:Fin n)(R:ℝ)(hR:0<R)(hS:sphere μ R):
    ∃x:ℝ,0<x∧P (proj μ a) (x:ℂ)=0∧∀y:ℝ,P (proj μ a) (y:ℂ)=0→x≤y:=by
  let ν:=proj μ a
  letI:=source_proj_prob μ a
  let S:Set ℝ:={x|P ν (x:ℂ)=0}
  have hB:=source_proj_bound μ a R hR.le hS
  have hc:Continuous (P ν):=(LeeYangBoundedPSeries.source_entire ν R hR.le hB).continuousOn |> continuousOn_univ.mp
  have hClosed:IsClosed S:=isClosed_singleton.preimage (hc.comp Complex.continuous_ofReal)
  have hNon:S.Nonempty:=by obtain ⟨x,hx,hr⟩:=LeeYangSphereFirstZero.source_exists hn μ a R hR hS;exact ⟨x,hr⟩
  have hLow:BddBelow S:=⟨0,fun x hx=>by have H:=source_positive hn μ a R hR hS (x:ℂ) hx; simpa using H.1.le⟩
  have hr:=hClosed.csInf_mem hNon hLow
  refine ⟨sInf S,?_,hr,fun y hy=>csInf_le hLow hy⟩
  have H:=source_positive hn μ a R hR hS ((sInf S:ℝ):ℂ) hr
  simpa using H.1
#print axioms source_least
end
end LeeYangSphereLeastZero
