import LeeYangAxisSeries
import LeeYangWeightClosed
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
open MeasureTheory Finset
namespace LeeYangHadamardInput
open LeeYangWeightGrowth LeeYangEvenSeries LeeYangAxisSeries LeeYangWeightClosed
noncomputable section
variable {n : ℕ}
theorem source_zero_negative (μ : Measure (Fin n→ℝ)) (hμ : μ ≠ 0) (hEven : MeasurePreserving (fun x : Fin n→ℝ=>-x) μ μ)
    (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n)
    (hNZ : ∀ t:ℂ,t.re≠0→transform μ a0 c t≠0) (u:ℂ) (hu:F μ a0 c u=0) :
    u.im=0 ∧ u.re<0 := by
  let t := u^((2:ℂ)⁻¹)
  have ht : t^2=u := Complex.cpow_nat_inv_pow u (n:=2) (by decide)
  have hf := source_axis_series μ hEven δ c hδ hc hMom a0 t
  rw [ht,hu] at hf
  have htRe : t.re=0 := by by_contra hh;exact hNZ t hh hf.symm
  have htNe : t≠0 := by
    intro h
    exact source_positive_zero μ hμ δ c hc hδ hMom a0 (h ▸ hf.symm)
  have hIm : t.im≠0 := by
    intro h
    apply htNe
    exact Complex.ext htRe h
  rw [←ht,pow_two]
  simp [Complex.mul_re,Complex.mul_im,htRe]
  exact hIm
theorem source_type_growth (μ : Measure (Fin n→ℝ)) (hEven : MeasurePreserving (fun x : Fin n→ℝ=>-x) μ μ)
    (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c) (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (u:ℂ) :
    ‖F μ a0 c u‖≤Real.exp (‖u‖/(4*δ))*(∫x,Real.exp (δ*sqNorm x) ∂μ) := by
  let t := u^((2:ℂ)⁻¹)
  have ht : t^2=u := Complex.cpow_nat_inv_pow u (n:=2) (by decide)
  rw [←ht,source_axis_series μ hEven δ c hδ hc hMom a0 t,norm_pow]
  exact source_growth μ δ c hc hδ hMom a0 t
#print axioms source_zero_negative
#print axioms source_type_growth
end
end LeeYangHadamardInput
