import LeeYangGaussianMGF
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory ProbabilityTheory
namespace LeeYangGaussianIBP
noncomputable section
def density(x:ℝ):ℝ:=gaussianPDFReal 0 1 x
theorem source_density_deriv(x:ℝ):HasDerivAt density (-x*density x) x:=by
  have h2:HasDerivAt (fun t:ℝ=>t^2) (2*x) x:=by simpa using hasDerivAt_pow 2 x
  have h:=h2.neg.div_const 2
  rw [show -(2*x)/2=-x by ring] at h
  have he:=h.exp.const_mul (Real.sqrt (2*Real.pi))⁻¹
  unfold density
  simpa [gaussianPDFReal, mul_comm,mul_left_comm,mul_assoc] using he
theorem source_integrable_density (f:ℝ→ℝ)(hf:Integrable f (gaussianReal 0 1)):Integrable (fun x=>density x*f x):=by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
  have hh:∀ᵐ x:ℝ,gaussianPDF 0 1 x<⊤:=ae_of_all _ (fun _=>gaussianPDF_lt_top)
  have hI:Integrable (fun x:ℝ=>(gaussianPDF 0 1 x).toReal • f x):=
    (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1) hh).mp hf
  simpa [density,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using hI
theorem source_ibp (f f':ℝ→ℝ)(hd:∀x,HasDerivAt f (f' x) x)
    (hf:Integrable f (gaussianReal 0 1))(hdf:Integrable f' (gaussianReal 0 1))
    (hxf:Integrable (fun x=>x*f x) (gaussianReal 0 1)):
    (∫x:ℝ,x*f x ∂gaussianReal 0 1)=∫x:ℝ,f' x ∂gaussianReal 0 1:=by
  have h0:Integrable (density*f):=source_integrable_density f hf
  have h1:Integrable (density*f'):=source_integrable_density f' hdf
  have h2:Integrable ((fun x=>-x*density x)*f):=by
    convert (source_integrable_density _ hxf).neg using 1
    ext x
    simp [Pi.mul_apply]
    ring
  have hI:=integral_mul_deriv_eq_deriv_mul_of_integrable (u:=density) (v:=f) (u':=fun x=>-x*density x) (v':=f') (fun x _=>source_density_deriv x) (fun x _=>hd x) h1 h2 h0
  rw [integral_gaussianReal_eq_integral_smul (by norm_num: (1:NNReal)≠0),integral_gaussianReal_eq_integral_smul (by norm_num: (1:NNReal)≠0)]
  simp only [smul_eq_mul]
  change (∫x:ℝ,density x*(x*f x))=∫x:ℝ,density x*f' x
  rw [hI]
  have he:(fun x:ℝ=>-x*density x*f x)=fun x=>-(density x*(x*f x)):=by funext x;ring
  rw [he,integral_neg,neg_neg]
#print axioms source_density_deriv
#print axioms source_integrable_density
#print axioms source_ibp
end
end LeeYangGaussianIBP
