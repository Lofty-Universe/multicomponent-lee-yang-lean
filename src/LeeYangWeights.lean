import LeeYangWeightClass
import LeeYangWeightDown
import LeeYangWeightClosed
open MeasureTheory Filter
open scoped Topology
namespace LeeYangWeights
open LeeYangWeightClass LeeYangWeightDown LeeYangWeightGrowth LeeYangWeightTransform LeeYangRadialDirection LeeYangHadamardGap
theorem source_weights {n:ℕ} (hHad:OrderOneFactorization) (μ:Measure (Fin n→ℝ)) [SigmaFinite μ] (hμ:μ≠0) (hRad:radial μ)
    (δ c:ℝ) (hδ:0<δ) (hc:0≤c) (hMom:Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0:Fin n)
    (hLY:∀ t:ℂ,t.re≠0→transform μ a0 c t≠0) :
    ∀ b:ℝ,0≤b→b≤c→∀ t:ℂ,t.re≠0→transform μ a0 b t≠0 := by
  obtain ⟨C,α,B,hC,hα,hB,hpos,hPhi⟩:=source_class hHad μ hμ hRad δ c hδ hc hMom a0 hLY
  intro b hb hcb
  exact source_down_from_class μ hRad δ c b hδ hb hcb hMom a0 C α B hC hα hB hpos hPhi
#print axioms source_weights
end LeeYangWeights
