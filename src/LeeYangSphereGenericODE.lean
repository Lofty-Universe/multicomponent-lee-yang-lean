import LeeYangSphereMomentRecurrence
import LeeYangEntirePowerDerivative
import LeeYangBoundedPMGF
open MeasureTheory Set Filter
namespace LeeYangSphereGenericODE
open LeeYangSphereSource LeeYangSphereGenericMoments LeeYangSphereMomentRecurrence LeeYangRadialDirection
open LeeYangBoundedPSeries LeeYangBoundedPGrowth LeeYangBoundedPMGF LeeYangEntirePowerDerivative
noncomputable section
variable {n:ℕ}
def proj (μ:Measure (Fin n→ℝ))(a:Fin n):Measure ℝ:=μ.map (fun x=>x a)
theorem source_proj_prob (μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](a:Fin n):IsProbabilityMeasure (proj μ a):=Measure.isProbabilityMeasure_map (measurable_pi_apply a).aemeasurable
theorem source_proj_bound (μ:Measure (Fin n→ℝ))(a:Fin n)(R:ℝ)(hR:0≤R)(hS:sphere μ R):∀ᵐ x∂proj μ a,|x|≤R:=by
  unfold proj
  have hm:Measurable (fun x:Fin n→ℝ=>x a):=measurable_pi_apply a
  rw [ae_map_iff hm.aemeasurable (show MeasurableSet {x:ℝ| |x|≤R} from measurableSet_le (by fun_prop) measurable_const)]
  exact hS.2.mono (fun x hx=>source_coord_bound a R hR x hx)
theorem source_proj_even (μ:Measure (Fin n→ℝ))(a:Fin n)(hRad:radial μ):(proj μ a).map (fun x=>-x)=proj μ a:=by
  unfold proj
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change μ.map ((fun x:Fin n→ℝ=>x a) ∘ (fun x=>-x))=_
  rw [←Measure.map_map (by fun_prop) (by fun_prop),(source_even μ hRad).map_eq]
theorem source_coeff (μ:Measure (Fin n→ℝ))(a:Fin n)(j:ℕ):
    coeff (proj μ a) j=(-1:ℂ)^j*(mom μ a (2*j):ℂ)/(Nat.factorial (2*j):ℂ):=by
  unfold coeff proj mom
  rw [integral_map (measurable_pi_apply a).aemeasurable (by fun_prop)]
  simp_rw [←Complex.ofReal_pow,integral_complex_ofReal]
theorem source_recur (μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](a:Fin n)(R:ℝ)(hR:0≤R)(hS:sphere μ R)(j:ℕ):
    (2*(j+1:ℂ)*(2*j+n))*coeff (proj μ a) (j+1)+(R:ℂ)^2*coeff (proj μ a) j=0:=by
  rw [source_coeff,source_coeff]
  have hF:2*(j+1)=2*j+2:=by omega
  rw [hF,pow_succ,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have H:=source_recurrence μ R hR hS a j
  have Hc:=congrArg (fun x:ℝ=>(x:ℂ)) H
  push_cast at Hc
  have hJ:((j:ℂ)+1)≠0:=by norm_cast
  have hK:((2:ℂ)*j+1)≠0:=by norm_cast
  have hK':((2:ℂ)*j+1+1)≠0:=by norm_cast
  have hFac:((Nat.factorial (2*j):ℕ):ℂ)≠0:=by exact_mod_cast (Nat.factorial_ne_zero (2*j))
  field_simp [hJ,hK,hK',hFac]
  linear_combination -2*((j:ℂ)+1)*(-1:ℂ)^j*Hc
theorem source_good (μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R):Good (coeff μ):=by
  intro s hs
  apply (source_bound_sum (R^2*s) (by positivity)).of_nonneg_of_le (fun j=>by positivity)
  intro j
  calc
    _ ≤ R^(2*j)/(Nat.factorial (2*j):ℝ)*s^j:=mul_le_mul_of_nonneg_right (source_coeff_bound μ R hR hB j) (pow_nonneg hs _)
    _ = _:=by rw [mul_pow,←pow_mul];ring
theorem source_series (μ:Measure ℝ)[IsProbabilityMeasure μ](R:ℝ)(hR:0≤R)(hB:∀ᵐ x∂μ,|x|≤R):series (coeff μ)=P μ:=funext (fun z=>(source_hasSum μ R hR hB z).tsum_eq)
theorem source_shift (c:ℕ→ℂ)(hGood:Good c)(z:ℂ):
    z*series (DA c) z=series (fun j=>(j:ℂ)*c j) z:=by
  have hD:=source_Dgood c hGood
  unfold series
  rw [←tsum_mul_left]
  have hSum:Summable (fun j:ℕ=>(j:ℂ)*c j*z^j):=by
    apply (hGood (2*‖z‖) (by positivity)).of_norm_bounded
    intro j
    simp only [norm_mul,Complex.norm_natCast,norm_pow,mul_pow]
    have H:=source_nat_le j
    calc
      _ ≤ (2:ℝ)^j*‖c j‖*‖z‖^j:=by gcongr
      _ = _:=by ring
  rw [hSum.tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  apply tsum_congr
  intro j
  simp only [DA,pow_succ]
  ring
theorem source_ode (c:ℕ→ℂ)(hGood:Good c)(n:ℕ)(R:ℝ)(hRec:∀j:ℕ,2*(j+1:ℂ)*(2*j+n)*c (j+1)+(R:ℂ)^2*c j=0)(z:ℂ):
    4*z*series (DA (DA c)) z+(2*n:ℂ)*series (DA c) z+(R:ℂ)^2*series c z=0:=by
  rw [mul_assoc,source_shift (DA c) (source_Dgood c hGood)]
  unfold series
  rw [←tsum_mul_left,←tsum_mul_left,←tsum_mul_left]
  have hD:=source_Dgood c hGood
  have hSum:Summable (fun j:ℕ=>(j:ℂ)*DA c j*z^j):=by
    apply (hD (2*‖z‖) (by positivity)).of_norm_bounded
    intro j
    simp only [norm_mul,Complex.norm_natCast,norm_pow,mul_pow]
    have H:=source_nat_le j
    calc
      _ ≤ (2:ℝ)^j*‖DA c j‖*‖z‖^j:=by gcongr
      _ = _:=by ring
  rw [←(hSum.mul_left 4).tsum_add ((source_summable (DA c) hD z).mul_left (2*n:ℂ))]
  rw [←((hSum.mul_left 4).add ((source_summable (DA c) hD z).mul_left (2*n:ℂ))).tsum_add ((source_summable c hGood z).mul_left ((R:ℂ)^2))]
  have he:(fun j:ℕ=>4*((j:ℂ)*DA c j*z^j)+(2*n:ℂ)*(DA c j*z^j)+(R:ℂ)^2*(c j*z^j))=0:=by
    funext j
    unfold DA
    push_cast
    change _=0
    linear_combination z^j*hRec j
  rw [he]
  exact tsum_zero
#print axioms source_proj_bound
#print axioms source_proj_even
#print axioms source_recur
#print axioms source_good
#print axioms source_ode
end
end LeeYangSphereGenericODE
