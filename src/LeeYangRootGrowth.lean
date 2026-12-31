import LeeYangSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Compact
open BigOperators Finset Filter Set
namespace LeeYangRootGrowth
open LeeYangEdge LeeYangGaussianWeight
noncomputable section
def eNorm {m:ℕ}(y:Fin m→ℝ):ℝ:=Real.sqrt (normSq y)
theorem source_dot_bound {m:ℕ}(g y:Fin m→ℝ)(hg:normSq g≤1):
    |dot g y|≤eNorm y:=by
  have hy:0≤normSq y:=by unfold normSq dot;exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
  have hcs:(dot g y)^2≤normSq g*normSq y:=by
    simp only [normSq,dot,pow_two]
    simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq univ g y
  have he:(eNorm y)^2=normSq y:=Real.sq_sqrt hy
  have h2:(dot g y)^2≤normSq y:=hcs.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hg) hy])
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa only [sq_abs,Real.sq_sqrt hy] using h2)
theorem source_lip {m:ℕ}(ρ:(Fin m→ℝ)→ℝ)(g:(Fin m→ℝ)→Fin m→ℝ)
    (hNorm:∀y,normSq (g y)≤1)
    (hD:∀y t,HasDerivAt (fun r=>ρ (fun i=>r*y i)) (dot (g (fun i=>t*y i)) y) t)
    (y:Fin m→ℝ):
    |ρ y-ρ (fun _=>0)|≤eNorm y:=by
  let f:ℝ→ℝ:=fun r=>ρ (fun i=>r*y i)
  have hF:Differentiable ℝ f:=fun r=>(hD y r).differentiableAt
  have hU(t:ℝ):deriv f t≤eNorm y:=by
    rw [(hD y t).deriv]
    exact (le_abs_self _).trans (source_dot_bound _ _ (hNorm _))
  have hL(t:ℝ):deriv (-f) t≤eNorm y:=by
    have h:HasDerivAt (-f) (-dot (g (fun i=>t*y i)) y) t:=(hD y t).neg
    rw [h.deriv]
    exact (neg_le_abs _).trans (source_dot_bound _ _ (hNorm _))
  have hu:=image_sub_le_mul_sub_of_deriv_le hF hU (by norm_num: (0:ℝ)≤1)
  have hl:=image_sub_le_mul_sub_of_deriv_le hF.neg hL (by norm_num: (0:ℝ)≤1)
  apply abs_le.mpr
  constructor
  · simpa [f] using (show -(eNorm y)≤f 1-f 0 by simp at hl;linarith)
  · simpa [f] using hu
theorem source_uniform {m:ℕ}(ρ:ℝ→(Fin m→ℝ)→ℝ)(s:ℝ)(hs:0≤s)
    (hCont:ContinuousOn (fun r=>ρ r (fun _=>0)) (Icc 0 s))
    (hLip:∀r∈Icc 0 s,∀y,|ρ r y-ρ r (fun _=>0)|≤eNorm y):
    ∃C:ℝ,0≤C∧∀r∈Icc 0 s,∀y,|ρ r y|≤C+eNorm y:=by
  obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image hCont.abs
  refine ⟨max 0 C,le_max_left _ _,fun r hr y=>?_⟩
  have he:|ρ r (fun _=>0)|≤C:=hC ⟨r,hr,rfl⟩
  calc
    |ρ r y|=|(ρ r (fun _=>0))+(ρ r y-ρ r (fun _=>0))|:=by congr 1;ring
    _≤|ρ r (fun _=>0)|+|ρ r y-ρ r (fun _=>0)|:=abs_add_le _ _
    _≤max 0 C+eNorm y:=add_le_add (he.trans (le_max_right _ _)) (hLip r hr y)
#print axioms source_dot_bound
#print axioms source_lip
#print axioms source_uniform
end
end LeeYangRootGrowth
