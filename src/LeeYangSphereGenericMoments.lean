import LeeYangSphereSource
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Cast
open MeasureTheory Finset Set Polynomial
namespace LeeYangSphereGenericMoments
open LeeYangSphereSource LeeYangRadialDirection LeeYangWeightGrowth
noncomputable section
variable {n:ℕ}
def mom (μ:Measure (Fin n→ℝ))(a:Fin n)(d:ℕ):ℝ:=∫x,(x a)^d∂μ
theorem source_coord_bound (a:Fin n)(R:ℝ)(hR:0≤R)(x:Fin n→ℝ)(hx:sqNorm x=R^2):|x a|≤R:=by
  have H:(x a)^2≤sqNorm x:=single_le_sum (fun i _=>sq_nonneg _) (mem_univ a)
  rw [hx] at H
  exact (sq_le_sq₀ (abs_nonneg _) hR).mp (by simpa [sq_abs] using H)
theorem source_integrable (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](R:ℝ)(hR:0≤R)(hs:∀ᵐ x∂μ,sqNorm x=R^2)(f:(Fin n→ℝ)→ℝ)(hf:Continuous f):Integrable f μ:=by
  let K:Set (Fin n→ℝ):=Metric.closedBall 0 R
  have hK:IsCompact K:=isCompact_closedBall _ _
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hf.continuousOn
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [hs] with x hx
  apply hC
  change x∈Metric.closedBall 0 R
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg hR).mpr (fun a=>by rw [Real.norm_eq_abs];exact source_coord_bound a R hR x hx)
theorem source_moment_radial (μ:Measure (Fin n→ℝ))(hRad:radial μ)(a0:Fin n)(w:Fin n→ℝ)(d:ℕ):
    (∫x,(∑a,w a*x a)^d∂μ)=(size w)^d*mom μ a0 d:=by
  let v : E n := EuclideanSpace.single a0 (size w)
  let z : E n := WithLp.toLp 2 w
  have hnorm : ‖v‖=‖z‖ := by simp [v,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),size,z]
  let L : E n ≃ₗᵢ[ℝ] E n := (ℝ ∙ (v-z))ᗮ.reflection
  have hL : L v=z := Submodule.reflection_sub hnorm
  have hMP := hRad L
  conv_lhs=>rw [←hMP.map_eq,integral_map hMP.measurable.aemeasurable (show Continuous (fun x:Fin n→ℝ=>(∑a,w a*x a)^d) by fun_prop).aestronglyMeasurable]
  unfold mom
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    have hInner := L.inner_map_map v (WithLp.toLp 2 x : E n)
    rw [hL,EuclideanSpace.inner_single_left] at hInner
    have hEq:(∑a,w a*(WithLp.ofLp (L (WithLp.toLp 2 x)) a))=size w*x a0:=by
      simpa [z,v,PiLp.inner_apply,Real.inner_apply,mul_comm] using hInner
    dsimp only
    rw [hEq,mul_pow])
theorem source_mix_actual (μ:Measure (Fin n→ℝ))(hRad:radial μ)(a b:Fin n)(hab:a≠b)(t:ℝ)(j:ℕ):
    (∫x,(x a+t*x b)^(2*j)∂μ)=(1+t^2)^j*mom μ a (2*j):=by
  let w:Fin n→ℝ:=Pi.single a 1+Pi.single b t
  have hEq (x:Fin n→ℝ):(∑i,w i*x i)=x a+t*x b:=by
    unfold w
    simp_rw [Pi.add_apply,add_mul,sum_add_distrib,Pi.single_apply]
    simp [hab]
  have hW:sqNorm w=1+t^2:=by
    unfold sqNorm w
    simp_rw [Pi.add_apply,Pi.single_apply]
    have he (i:Fin n):((if i=a then 1 else 0)+(if i=b then t else 0))^2=(if i=a then (1:ℝ) else 0)+(if i=b then t^2 else 0):=by
      by_cases ha:i=a <;> by_cases hb:i=b <;> simp_all
    simp_rw [he,sum_add_distrib]
    simp
  have hSq:(size w)^2=1+t^2:=by rw [size,←source_sqNorm,hW]
  have H:=source_moment_radial μ hRad a w (2*j)
  rw [pow_mul,hSq] at H
  simpa only [hEq] using H
#print axioms source_integrable
#print axioms source_moment_radial
#print axioms source_mix_actual
end
end LeeYangSphereGenericMoments
