import LeeYangGradient
import LeeYangRootGrowth
import LeeYangHeatInterpolation
open BigOperators Set Filter
open scoped Topology
namespace LeeYangRhoRegular
open LeeYangGradient LeeYangRootGrowth LeeYangHeatInterpolation LeeYangGaussianWeight
noncomputable section
variable {m:ℕ}
theorem source_path (ρ:ℝ→(Fin m→ℝ)→ℝ)(hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain m))(S r:ℝ)(hr:0<r)(hrs:r<S)(y G:Fin m→ℝ):
    ∃a:ℝ,HasDerivAt (fun t=>ρ t (shift S t y G)) a r:=by
  let z:=fun t:ℝ=>(t,shift S t y G)
  let dz:ℝ×(Fin m→ℝ):=(1,fun i=>-(sigma S r)⁻¹*G i)
  have hY:HasDerivAt (fun t=>shift S t y G) dz.2 r:=by
    apply hasDerivAt_pi.mpr
    intro i
    exact ((source_sigma_deriv S r hrs).mul_const (G i)).const_add (y i)
  have hz:HasDerivAt z dz r:=(hasDerivAt_id r).prodMk hY
  have hD:=source_diff ρ hρ r hr (shift S r y G)
  have hD':HasFDerivAt (ρfun ρ) (fderiv ℝ (ρfun ρ) (z r)) (z r):=hD
  have hh:=hD'.comp_hasDerivAt r hz
  exact ⟨_,hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t=>rfl)⟩
theorem source_rho_lip (ρ:ℝ→(Fin m→ℝ)→ℝ)(hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain m))(r:ℝ)(hr:0<r)
    (hG:∀y,normSq (grad ρ r y)≤1)(y:Fin m→ℝ):
    |ρ r y-ρ r (fun _=>0)|≤eNorm y:=by
  apply source_lip (ρ r) (grad ρ r) hG (fun b t=>?_ ) y
  simpa using source_ray ρ hρ r hr (fun _=>0) b t
theorem source_uniform (ρ:ℝ→(Fin m→ℝ)→ℝ)(hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain m))(S:ℝ)(hs:0<S)
    (hCont:ContinuousOn (ρfun ρ) (Set.Icc 0 S×ˢSet.univ))
    (hG:∀r∈Set.Ioc 0 S,∀y,normSq (grad ρ r y)≤1):
    ∃C:ℝ,0≤C∧∀r∈Set.Icc 0 S,∀y,|ρ r y|≤C+eNorm y:=by
  have hC (y:Fin m→ℝ):ContinuousOn (fun r=>ρ r y) (Set.Icc 0 S):=
    hCont.comp (continuousOn_id.prodMk continuousOn_const) (fun r hr=>⟨hr,Set.mem_univ _⟩)
  apply LeeYangRootGrowth.source_uniform ρ S hs.le (hC (fun _=>0))
  intro r hr y
  by_cases h0:0<r
  · exact source_rho_lip ρ hρ r h0 (hG r ⟨h0,hr.2⟩) y
  · have he:r=0:=le_antisymm (not_lt.mp h0) hr.1
    subst r
    let f:ℝ→ℝ:=fun r=>|ρ r y-ρ r (fun _=>0)|
    have hF:ContinuousWithinAt f (Set.Icc 0 S) 0:=((hC y).sub (hC (fun _=>0))).abs 0 ⟨le_rfl,hs.le⟩
    have hSub:Set.Ioc 0 S⊆Set.Icc 0 S:=fun r hr=>⟨hr.1.le,hr.2⟩
    have hT:Filter.Tendsto f (𝓝[Set.Ioc 0 S] 0) (𝓝 (f 0)):=hF.mono_left (nhdsWithin_mono _ hSub)
    letI:NeBot (𝓝[Set.Ioc 0 S] (0:ℝ)):=mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc hs.ne];exact ⟨le_rfl,hs.le⟩)
    apply le_of_tendsto hT
    exact mem_of_superset self_mem_nhdsWithin (fun r hr=>source_rho_lip ρ hρ r hr.1 (hG r hr) y)
#print axioms source_path
#print axioms source_rho_lip
#print axioms source_uniform
end
end LeeYangRhoRegular
