import LeeYangRadialPartition
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Finset
namespace LeeYangMainMoment
open LeeYangRadialEnergy LeeYangGaussianWeight LeeYangBridge LeeYangRadialPartition
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V] {n:ℕ}

def fieldNorm (h:V→Fin n→ℂ):ℝ := Real.sqrt (∑i:V,∑a:Fin n,(h i a).re^2)

theorem source_linear (h:V→Fin n→ℂ) (x:V→Fin n→ℝ) :
    (hdot h x).re ≤ fieldNorm h * Real.sqrt (sqSize x) := by
  unfold hdot
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have H := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (V×Fin n))
      (fun j=>(h j.1 j.2).re) (fun j=>x j.1 j.2)
  simp only [Fintype.sum_prod_type] at H
  exact H

theorem source_exponent (A:V→V→ℝ)(J:V→V→Fin n→ℝ)
    (hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (β:ℝ)(hβ:opnorm A/2<β)(h:V→Fin n→ℂ)(x:V→Fin n→ℝ):
    U J x+(hdot h x).re ≤ β*sqSize x+(fieldNorm h)^2/(4*(β-opnorm A/2)) := by
  have hu := source_U A J hA hJ x
  have hl := source_linear h x
  have hSq : 0≤sqSize x := sum_nonneg (fun i _ => sum_nonneg (fun a _=>sq_nonneg _))
  have hy := LeeYangRadialPartition.source_young (opnorm A/2) β (fieldNorm h) (Real.sqrt (sqSize x)) hβ
  rw [Real.sq_sqrt hSq] at hy
  linarith

theorem source_product_moment (ν:V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (β:ℝ)(hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*∑a,x a^2)) (ν i)) :
    Integrable (fun x:V→Fin n→ℝ=>Real.exp (β*sqSize x)) (Measure.pi ν) := by
  have hp := Integrable.fintype_prod hMom
  convert hp using 1
  funext x
  unfold sqSize
  rw [Finset.mul_sum, Real.exp_sum]

theorem source_partition_integrable (A:V→V→ℝ)(J:V→V→Fin n→ℝ)
    (hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (ν:V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (β:ℝ)(hβ:opnorm A/2<β)
    (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*∑a,x a^2)) (ν i))
    (h:V→Fin n→ℂ):
    Integrable (fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) (Measure.pi ν) := by
  let c := (fieldNorm h)^2/(4*(β-opnorm A/2))
  have hmajor := (source_product_moment ν β hMom).const_mul (Real.exp c)
  refine hmajor.mono' ?_ (ae_of_all _ (fun x=>?_))
  · exact (show Continuous (fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) by unfold U hdot; fun_prop).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr ((source_exponent A J hA hJ β hβ h x).trans_eq (add_comm _ _))

theorem source_moment_conditions (A:V→V→ℝ)(J:V→V→Fin n→ℝ)
    (hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (ν:V→Measure (Fin n→ℝ)) [∀i,SigmaFinite (ν i)]
    (β:ℝ)(hβ:opnorm A/2<β)
    (hMom:∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (β*∑a,x a^2)) (ν i)):
    (∃δ:ℝ,0<δ ∧ ∀i,Integrable (fun x:Fin n→ℝ=>Real.exp (δ*∑a,x a^2)) (ν i)) ∧
    ∀ h:V→Fin n→ℂ,Integrable (fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) (Measure.pi ν) := by
  have hpos : 0<β := by
    have H : 0≤opnorm A := norm_nonneg _
    linarith
  exact ⟨⟨β,hpos,hMom⟩, source_partition_integrable A J hA hJ ν β hβ hMom⟩

#print axioms source_linear
#print axioms source_product_moment
#print axioms source_partition_integrable
#print axioms source_moment_conditions
end
end LeeYangMainMoment
