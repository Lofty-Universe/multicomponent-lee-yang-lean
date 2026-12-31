import LeeYangRadialUnconditional
import LeeYangWeightClosed
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Monotone
open MeasureTheory Set Filter
namespace LeeYangWeightInterval
open LeeYangWeightGrowth LeeYangRadialDirection
noncomputable section
variable {n:ℕ}
def W (μ:Measure (Fin n→ℝ))(a:Fin n):Set ℝ:={c|0≤c∧∀t:ℂ,t.re≠0→transform μ a c t≠0}
theorem source_closed(μ:Measure (Fin n→ℝ))(hμ:μ≠0)(δ:ℝ)(hδ:0<δ)(hM:Integrable (fun x=>Real.exp (δ*sqNorm x)) μ)(a:Fin n):IsClosed (W μ a):=by
  rw [←isSeqClosed_iff_isClosed]
  intro c C hc hlim
  have hc0:∀m,0≤c m:=fun m=>(hc m).1
  have hC:0≤C:=ge_of_tendsto' hlim hc0
  exact ⟨hC,LeeYangWeightClosed.source_closed μ hμ δ hδ hM a c C hc0 hC hlim (fun m=> (hc m).2)⟩
theorem source_down (μ:Measure (Fin n→ℝ))[SigmaFinite μ](hμ:μ≠0)(hRad:radial μ)(δ:ℝ)(hδ:0<δ)(hM:Integrable (fun x=>Real.exp (δ*sqNorm x)) μ)(a:Fin n):
    ∀c∈W μ a,∀b:ℝ,0≤b→b≤c→b∈W μ a:=by
  intro c hc b hb hbc
  exact ⟨hb,LeeYangRadialUnconditional.source_weights μ hμ hRad δ c hδ hc.1 hM a hc.2 b hb hbc⟩
theorem source_interval (μ:Measure (Fin n→ℝ))[SigmaFinite μ](hμ:μ≠0)(hRad:radial μ)(δ:ℝ)(hδ:0<δ)(hM:Integrable (fun x=>Real.exp (δ*sqNorm x)) μ)(a:Fin n)
    (h0:0∈W μ a)(C:ℝ)(hC:0≤C)(hFail:C∉W μ a):
    W μ a=Icc 0 (sSup (W μ a)) ∧ sSup (W μ a)<C:=by
  have hClosed:=source_closed μ hμ δ hδ hM a
  have hDown:=source_down μ hμ hRad δ hδ hM a
  have hB:BddAbove (W μ a):= ⟨C,fun c hc=>by by_contra! hh;exact hFail (hDown c hc C hC hh.le)⟩
  have hSup:sSup (W μ a)∈W μ a:=hClosed.csSup_mem ⟨0,h0⟩ hB
  refine ⟨?_,lt_of_le_of_ne (csSup_le ⟨0,h0⟩ (fun c hc=>by by_contra! hh;exact hFail (hDown c hc C hC hh.le))) (fun he=>hFail (he ▸ hSup))⟩
  ext b
  exact ⟨fun hb=>⟨hb.1,le_csSup hB hb⟩,fun hb=>hDown _ hSup b hb.1 hb.2⟩
#print axioms source_closed
#print axioms source_down
#print axioms source_interval
end
end LeeYangWeightInterval
