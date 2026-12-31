import LeeYangAxisSeries
import LeeYangRadialDirection
import LeeYangWeightLine
import LeeYangIdentityReal
import LeeYangSignMajorant
open MeasureTheory Finset
namespace LeeYangRadialTransform
open LeeYangWeightGrowth LeeYangWeightTransform LeeYangRadialDirection LeeYangEvenSeries LeeYangAxisSeries LeeYangWeightLine
noncomputable section
variable {n : ℕ}
theorem source_real (μ : Measure (Fin n→ℝ)) (hRad : radial μ) (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c)
    (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (w : Fin n→ℝ) :
    phi μ c (fun a=>(w a:ℂ)) = F μ a0 c (LeeYangSignMajorant.q (fun a=>(w a:ℂ))) := by
  rw [source_real_axis μ hRad a0 c w,←source_axis_series μ (LeeYangRadialDirection.source_even μ hRad) δ c hδ hc hMom a0 (size w:ℂ)]
  congr 1
  unfold LeeYangSignMajorant.q size
  rw [←Complex.ofReal_pow]
  simp_rw [←Complex.ofReal_pow]
  rw [←Complex.ofReal_sum,←source_sqNorm]
  rfl
theorem source_phi (μ : Measure (Fin n→ℝ)) (hRad : radial μ) (δ c : ℝ) (hδ : 0<δ) (hc : 0≤c)
    (hMom : Integrable (fun x=>Real.exp (δ*sqNorm x)) μ) (a0 : Fin n) (h : Fin n→ℂ) :
    phi μ c h = F μ a0 c (LeeYangSignMajorant.q h) := by
  let u : Fin n→ℂ := fun a=>(h a).re
  let v : Fin n→ℂ := fun a=>(h a).im
  let l := fun t : ℂ=>fun a=>u a+t*v a
  have h1 : Differentiable ℂ (fun t=>phi μ c (l t)) := source_line_entire μ δ c hδ hc hMom u v
  have h2 : Differentiable ℂ (fun t=>F μ a0 c (LeeYangSignMajorant.q (l t))) := (LeeYangEvenSeries.source_entire μ δ c hδ hc hMom a0).comp (by unfold LeeYangSignMajorant.q l;fun_prop)
  have he (r:ℝ) : phi μ c (l r) = F μ a0 c (LeeYangSignMajorant.q (l r)) := by
    have hl : l (r:ℂ) = (fun a=>(((h a).re+r*(h a).im:ℝ):ℂ)) := by funext a;unfold l u v;push_cast;ring
    rw [hl]
    exact source_real μ hRad δ c hδ hc hMom a0 _
  have heq := LeeYangIdentityReal.source_identity _ _ h1 h2 he
  have hl : l Complex.I = h := by
    funext a
    unfold l u v
    apply Complex.ext <;> simp
  have hI := congrFun heq Complex.I
  simpa [hl] using hI
#print axioms source_real
#print axioms source_phi
end
end LeeYangRadialTransform
