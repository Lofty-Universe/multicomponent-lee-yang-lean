import LeeYangShellRescale
open MeasureTheory Set
open scoped ENNReal
namespace LeeYangShellRescaleIntegral
open LeeYangShellRescale LeeYangWeightGrowth
noncomputable section
variable {n:ℕ}
theorem source_integral (μ:Measure (Fin n→ℝ))(R B:ℝ)(f:(Fin n→ℝ)→ℂ)(hf:Continuous f):
    (∫x,f x ∂law μ R B)=((raw μ R B univ).toReal⁻¹:ℂ)*(∫x,Complex.exp (B*sqNorm (R•x):ℝ)*f (R•x)∂μ):=by
  unfold law
  rw [integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul,Complex.ofReal_inv]
  congr 1
  unfold raw scaled
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold sqNorm;fun_prop) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  rw [integral_map (by fun_prop) (show AEStronglyMeasurable (fun x=> (ENNReal.ofReal (Real.exp (B*sqNorm x))).toReal • f x) _ by
    simp_rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact (show Continuous (fun x=>Real.exp (B*sqNorm x) • f x) by unfold sqNorm;fun_prop).aestronglyMeasurable)]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,Complex.ofReal_exp])
theorem source_transform (μ:Measure (Fin n→ℝ))(R B s:ℝ)(a0:Fin n)(t:ℂ):
    transform (law μ R B) a0 s t=((raw μ R B univ).toReal⁻¹:ℂ)*transform μ a0 (R^2*(s-B)) ((R:ℂ)*t):=by
  unfold transform
  rw [source_integral _ _ _ _ (by unfold axis sqNorm;fun_prop)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    simp only [axis,source_sq,Pi.smul_apply,smul_eq_mul,←Complex.exp_add]
    congr 1
    push_cast
    ring)
def part (μ:Measure (Fin n→ℝ))(a0:Fin n)(k:ℝ)(t:ℂ):ℂ:=∫x,Complex.exp ((k*(x a0)^2-(k-1)/2*sqNorm x:ℝ)+t*x a0)∂μ
theorem source_part (μ:Measure (Fin n→ℝ))(R B k:ℝ)(hR:R^2*(1+2*B)=1)(a0:Fin n)(t:ℂ):
    part (law μ R B) a0 ((1+2*B)*k) t=((raw μ R B univ).toReal⁻¹:ℂ)*part μ a0 k ((R:ℂ)*t):=by
  unfold part
  rw [source_integral _ _ _ _ (by unfold sqNorm;fun_prop)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    simp only [source_sq,Pi.smul_apply,smul_eq_mul,←Complex.exp_add]
    congr 1
    push_cast
    have hRc : (R:ℂ)^2*(1+2*(B:ℂ))=1:=by exact_mod_cast hR
    linear_combination (norm:=ring) ( (k:ℂ)*(x a0:ℂ)^2-((k:ℂ)-1)/2*(sqNorm x:ℂ))*hRc)
#print axioms source_integral
#print axioms source_transform
#print axioms source_part
end
end LeeYangShellRescaleIntegral
