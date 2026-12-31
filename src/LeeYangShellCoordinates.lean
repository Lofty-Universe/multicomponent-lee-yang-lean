import LeeYangShellRadial
import LeeYangRadialDirection
open MeasureTheory Finset
namespace LeeYangShellCoordinates
open LeeYangSphereBallSlice LeeYangShellActualSphere LeeYangShellAmbientTilt LeeYangShellAmbientProbability LeeYangShellRadial
noncomputable section
def coordEquiv (k:ℕ) : Space k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2*k+3)) where
  toLinearEquiv := {
    toFun := fun x=>WithLp.toLp 2 (Fin.cons x.fst x.snd.ofLp)
    invFun := fun x=>WithLp.toLp 2 (x.ofLp 0,WithLp.toLp 2 (fun i=>x.ofLp i.succ))
    left_inv := by intro x;apply WithLp.ofLp_injective 2;apply Prod.ext <;> simp
    right_inv := by intro x;apply WithLp.ofLp_injective 2;funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp
    map_add' := by intro x y;apply WithLp.ofLp_injective 2;funext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl
    map_smul' := by intro a x;apply WithLp.ofLp_injective 2;funext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl }
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    simp [Real.norm_eq_abs]
def coords (k:ℕ)(x:Space k) : Fin (2*k+3)→ℝ := (coordEquiv k x).ofLp
theorem source_coord (k:ℕ)(x:Space k):coords k x 0=coord x:=rfl
theorem source_norm (k:ℕ)(x:Space k):LeeYangWeightGrowth.sqNorm (coords k x)=‖x‖^2:=by
  rw [LeeYangRadialDirection.source_sqNorm]
  change ‖coordEquiv k x‖^2=_
  rw [LinearIsometryEquiv.norm_map]
theorem source_meas (k:ℕ):Measurable (coords k):=by
  unfold coords
  exact measurable_pi_lambda _ (fun i=>(continuous_apply i).measurable.comp (show Measurable (fun x:Space k=>(coordEquiv k x).ofLp) by fun_prop))
#print axioms source_coord
#print axioms source_norm
#print axioms source_meas
end
end LeeYangShellCoordinates
