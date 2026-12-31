import LeeYangEvenPositive
import LeeYangPAxis
import LeeYangShellActualY
import LeeYangSphereSharedProduct
open MeasureTheory
namespace LeeYangSourceRealAxis
noncomputable section
theorem source_weight {n:ℕ}(μ:Measure (Fin n→ℝ))(hμ:μ≠0)
    (hEven:MeasurePreserving (fun x:Fin n→ℝ=>-x) μ μ)(δ c:ℝ)(hδ:0<δ)(hc:0≤c)
    (hMom:Integrable (fun x=>Real.exp (δ*LeeYangWeightGrowth.sqNorm x)) μ)(a0:Fin n):
    ∀u:ℝ,0<u→(LeeYangEvenSeries.F μ a0 c (u:ℂ)).im=0:=by
  intro u hu
  exact (LeeYangEvenPositive.source_pos μ hμ hEven δ c hδ hc hMom a0 u hu.le).2
theorem source_shell (m:ℕ)(hm:1000000≤m):
    ∀u:ℝ,0<u→(LeeYangBoundedPSeries.P (LeeYangShellActualY.Y m) (-(u:ℂ))).im=0:=by
  letI:=LeeYangShellActualY.source_Y_prob m hm
  intro u hu
  exact (LeeYangPAxis.source_axis_pos (LeeYangShellActualY.Y m) _ (Real.sqrt_nonneg _) (LeeYangShellActualY.source_Y_bounded m hm) u hu.le).2
theorem source_sphere (m:ℕ)(hm:1000000≤m):
    ∀u:ℝ,0<u→(LeeYangShellFreeFunction.G m (-(u:ℂ))).im=0:=by
  let μ:=LeeYangSphereProjectionLaw.unitProjection (LeeYangShellActualSphere.k m)
  letI:IsProbabilityMeasure μ:=LeeYangSphereProjectionLaw.source_unit_prob _
  have hB:∀ᵐ x∂μ,|x|≤1:=(LeeYangSphereProjectionLaw.source_unit_support _).mono (fun x hx=>abs_le.mpr hx)
  intro u hu
  rw [LeeYangShellActualAnalytic.source_G_P]
  exact (LeeYangPAxis.source_axis_pos μ 1 (by norm_num) hB u hu.le).2
#print axioms source_weight
#print axioms source_shell
#print axioms source_sphere
end
end LeeYangSourceRealAxis
