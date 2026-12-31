import LeeYangRadialEnergy
import LeeYangConvolutionLaw
import LeeYangBridge
open Finset MeasureTheory
namespace LeeYangRadialPartition
open LeeYangRadialEnergy LeeYangConvolutionAlgebra LeeYangConvolutionSigns LeeYangConvolutionMoment LeeYangConvolutionLaw LeeYangGaussianWeight LeeYangBridge
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
def gNorm (m : V → ℕ) (g : Clone m→Fin n→ℂ) : ℝ := Real.sqrt (∑ v:Clone m,∑ a:Fin n,(g v a).re^2)
theorem source_linear (m : V→ℕ) (g : Clone m→Fin n→ℂ) (y : Clone m→Fin n→ℝ) :
    (hdot g y).re ≤ gNorm m g * Real.sqrt (maxSq m y) := by
  unfold hdot
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Clone m×Fin n)) (fun j=>(g j.1 j.2).re) (fun j=>y j.1 j.2)
  simp only [Fintype.sum_prod_type] at h
  unfold gNorm
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (source_max m y).1) (Real.sqrt_nonneg _)
theorem source_young (κ β r t : ℝ) (hβ : κ<β) :
    κ*t^2+r*t ≤ β*t^2+r^2/(4*(β-κ)) := by
  have hp : 0<β-κ := sub_pos.mpr hβ
  have hsq : 0≤(2*(β-κ)*t-r)^2 := sq_nonneg _
  apply (le_of_sub_nonneg ?_)
  field_simp [ne_of_gt hp]
  nlinarith
theorem source_exponent (m : V→ℕ) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (g : Clone m→Fin n→ℂ) (β : ℝ) (hβ : opnorm A/2<β) (y : Clone m→Fin n→ℝ) :
    U (liftJ m J) y+(hdot g y).re ≤ β*maxSq m y+(gNorm m g)^2/(4*(β-opnorm A/2)) := by
  have hq := source_U A J hA hJ (collapse m y)
  rw [←source_energy] at hq
  have hm : sqSize (collapse m y) ≤ maxSq m y := (source_max m y).2
  have hu := hq.trans (mul_le_mul_of_nonneg_left hm (by unfold opnorm; positivity))
  have hlin := source_linear m g y
  have ht : 0≤maxSq m y := (sum_nonneg (fun v _=>sum_nonneg (fun a _=>sq_nonneg _))).trans (source_max m y).1
  have hy := source_young (opnorm A/2) β (gNorm m g) (Real.sqrt (maxSq m y)) hβ
  rw [Real.sq_sqrt ht] at hy
  linarith
theorem source_partition_integrable (m : V→ℕ) (A : V→V→ℝ) (J : V→V→Fin n→ℝ) (hA : ∀ i j,0≤A i j) (hJ : ∀ i j a,|J i j a|≤A i j)
    (g : Clone m→Fin n→ℂ) (β : ℝ) (hβ : opnorm A/2<β) (μ : Clone m→Measure (Fin n→ℝ)) [∀ v,IsProbabilityMeasure (μ v)]
    (hSym : ∀ v,MeasurePreserving (fun x : Fin n→ℝ=>-x) (μ v) (μ v))
    (hMom : ∀ i,Integrable (fun x : Fin n→ℝ=>Real.exp (β*∑ a,x a^2)) (nu m μ i)) :
    Integrable (fun y : Clone m→Fin n→ℝ=>Real.exp (U (liftJ m J) y+(hdot g y).re)) (Measure.pi μ) := by
  have hp : 0≤β := by have ht : 0≤opnorm A := norm_nonneg _; linarith
  have hm := (source_moment m (Measure.pi μ) β hp (source_sign_preserving m μ hSym) (source_mom m μ β hMom)).1
  let c := (gNorm m g)^2/(4*(β-opnorm A/2))
  have hmajor := hm.const_mul (Real.exp c)
  refine hmajor.mono' ?_ (ae_of_all _ (fun y=>?_))
  · exact (show Continuous (fun y : Clone m→Fin n→ℝ=>Real.exp (U (liftJ m J) y+(hdot g y).re)) by unfold U hdot; fun_prop).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_add]
    exact Real.exp_le_exp.mpr ((source_exponent m A J hA hJ g β hβ y).trans_eq (add_comm _ _))
#print axioms source_linear
#print axioms source_young
#print axioms source_exponent
#print axioms source_partition_integrable
end
end LeeYangRadialPartition
