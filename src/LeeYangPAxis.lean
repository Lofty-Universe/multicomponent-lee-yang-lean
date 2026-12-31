import LeeYangBoundedPSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
open MeasureTheory Set Filter
open scoped Topology Nat
namespace LeeYangPAxis
open LeeYangBoundedPSeries
noncomputable section
def aa(μ:Measure ℝ)(n:ℕ):ℝ:=(∫x:ℝ,x^(2*n)∂μ)/(↑(2*n)!:ℝ)
theorem source_nonneg(μ:Measure ℝ)(n:ℕ):0≤aa μ n:=by
 unfold aa
 apply div_nonneg _ (by positivity)
 apply integral_nonneg
 intro x
 change 0≤x^(2*n)
 rw [pow_mul]
 positivity
theorem source_aa0(μ:Measure ℝ)[IsProbabilityMeasure μ]:aa μ 0=1:=by simp [aa]
theorem source_coeff(μ:Measure ℝ)(n:ℕ)(u:ℝ):
 coeff μ n*(-(u:ℂ))^n=((aa μ n*u^n:ℝ):ℂ):=by
 unfold coeff aa
 simp_rw [←Complex.ofReal_pow,integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_div]
 push_cast
 rw [neg_pow]
 calc
   _ = ((-1:ℂ)^n*(-1)^n)*(↑(∫x:ℝ,x^(2*n)∂μ)*↑u^n/↑(2*n)!):=by ring
   _ = _:=by rw [←mul_pow];norm_num;ring
theorem source_axis(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R)(u:ℝ):
 (P μ (-(u:ℂ)))=((∑' n:ℕ,aa μ n*u^n:ℝ):ℂ) ∧ Summable (fun n=>aa μ n*u^n):=by
 have H:=source_hasSum μ R hR hB (-(u:ℂ))
 simp_rw [source_coeff μ _ u] at H
 refine ⟨?_,Complex.summable_ofReal.mp H.summable⟩
 rw [Complex.ofReal_tsum,H.tsum_eq]
theorem source_axis_pos(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R)(u:ℝ)(hu:0≤u):
 1≤(P μ (-(u:ℂ))).re∧(P μ (-(u:ℂ))).im=0:=by
 obtain ⟨H,hs⟩:=source_axis μ R hR hB u
 rw [H,Complex.ofReal_re,Complex.ofReal_im]
 refine ⟨?_,rfl⟩
 have H:=hs.le_tsum 0 (fun n _=>mul_nonneg (source_nonneg μ n) (pow_nonneg hu _))
 simpa [source_aa0] using H
theorem source_axis_mono(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R):
 MonotoneOn (fun u:ℝ=>(P μ (-(u:ℂ))).re) (Ici 0):=by
 intro u hu v hv huv
 obtain ⟨h1,hs1⟩:=source_axis μ R hR hB u
 obtain ⟨h2,hs2⟩:=source_axis μ R hR hB v
 dsimp only
 rw [h1,h2,Complex.ofReal_re,Complex.ofReal_re]
 exact hs1.tsum_mono hs2 (fun n=>mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _) (source_nonneg μ n))
theorem source_axis_deriv(μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R)(u:ℝ)(hu:0<u):
 0≤(deriv (fun z:ℂ=>P μ (-z)) (u:ℂ)).re:=by
 let f:=fun z:ℂ=>P μ (-z)
 have hD0:Differentiable ℂ (P μ):=fun z=>(source_entire μ R hR hB z (mem_univ _)).differentiableAt
 have hD:Differentiable ℂ f:=hD0.comp differentiable_neg
 have H:=((hD (u:ℂ)).hasDerivAt.comp_ofReal)
 have Hre:HasDerivAt (fun v:ℝ=>(f (v:ℂ)).re) ((deriv f (u:ℂ)).re) u:=
   Complex.reCLM.hasFDerivAt.comp_hasDerivAt u H
 have Hmono:=source_axis_mono μ R hR hB
 have hmono:MonotoneOn (fun v:ℝ=>(f (v:ℂ)).re) (Ici 0):=Hmono
 have hx:UniqueDiffWithinAt ℝ (Ici 0) u:=uniqueDiffOn_Ici _ _ hu.le
 have hv:=hmono.derivWithin_nonneg (x:=u)
 rwa [Hre.hasDerivWithinAt.derivWithin hx] at hv
#print axioms source_axis_deriv
end
end LeeYangPAxis
