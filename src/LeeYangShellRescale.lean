import LeeYangShellBase
import LeeYangShellAlgebra
open MeasureTheory Set Finset
open scoped ENNReal
namespace LeeYangShellRescale
open LeeYangRadialDirection LeeYangWeightGrowth LeeYangShellAmbientTilt
noncomputable section
variable {n:ℕ}
def scaled (μ:Measure (Fin n→ℝ))(R:ℝ) := μ.map (fun x=>R • x)
def raw (μ:Measure (Fin n→ℝ))(R B:ℝ) : Measure (Fin n→ℝ):=(scaled μ R).withDensity (fun x=>ENNReal.ofReal (Real.exp (B*sqNorm x)))
def law (μ:Measure (Fin n→ℝ))(R B:ℝ) := (raw μ R B univ)⁻¹ • raw μ R B
theorem source_sq (R:ℝ)(x:Fin n→ℝ):sqNorm (R•x)=R^2*sqNorm x:=by
  unfold sqNorm
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
theorem source_sq_nonneg (x:Fin n→ℝ):0≤sqNorm x:=sum_nonneg (fun _ _=>sq_nonneg _)
theorem source_scaled_prob (μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](R:ℝ):IsProbabilityMeasure (scaled μ R):=Measure.isProbabilityMeasure_map (by fun_prop)
theorem source_scaled_support (μ:Measure (Fin n→ℝ))(R:ℝ)(hR:0≤R)(hR':R≤1)(hS:∀ᵐ x∂μ,sqNorm x≤1):
    ∀ᵐ x∂scaled μ R,sqNorm x≤1:=by
  unfold scaled
  rw [ae_map_iff (by fun_prop) (measurableSet_le (by unfold sqNorm;fun_prop) measurable_const)]
  filter_upwards [hS] with x hx
  rw [source_sq]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans (by nlinarith)
theorem source_raw_mass (μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](R B:ℝ)(hR:0≤R)(hR':R≤1)(hB:0≤B)(hS:∀ᵐ x∂μ,sqNorm x≤1):
    raw μ R B univ≠0 ∧ raw μ R B univ≠∞:=by
  letI:=source_scaled_prob μ R
  have hs:=source_scaled_support μ R hR hR' hS
  unfold raw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hLo : (∫⁻ x, (1:ℝ≥0∞) ∂scaled μ R)≤∫⁻ x,ENNReal.ofReal (Real.exp (B*sqNorm x))∂scaled μ R := by
    apply lintegral_mono
    intro x
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hB (source_sq_nonneg x)))
  have hHi : (∫⁻ x,ENNReal.ofReal (Real.exp (B*sqNorm x))∂scaled μ R)≤∫⁻ x,ENNReal.ofReal (Real.exp B)∂scaled μ R := by
    apply lintegral_mono_ae
    filter_upwards [hs] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  simp only [lintegral_const,measure_univ, mul_one] at hLo hHi
  exact ⟨ne_of_gt (zero_lt_one.trans_le hLo),ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHi⟩
theorem source_prob (μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](R B:ℝ)(hR:0≤R)(hR':R≤1)(hB:0≤B)(hS:∀ᵐ x∂μ,sqNorm x≤1):
    IsProbabilityMeasure (law μ R B):=by
  constructor
  unfold law
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (source_raw_mass μ R B hR hR' hB hS).1 (source_raw_mass μ R B hR hR' hB hS).2
theorem source_support (μ:Measure (Fin n→ℝ))(R B:ℝ)(hR:0≤R)(hR':R≤1)(hS:∀ᵐ x∂μ,sqNorm x≤1):
    ∀ᵐ x∂law μ R B,sqNorm x≤1:=by
  exact (source_scaled_support μ R hR hR' hS).filter_mono (Measure.ae_mono' (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)))
theorem source_mom (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](hS:∀ᵐ x∂μ,sqNorm x≤1)(δ:ℝ)(hδ:0≤δ):
    Integrable (fun x=>Real.exp (δ*sqNorm x)) μ:=by
  apply Integrable.of_bound (show Continuous (fun x:Fin n→ℝ=>Real.exp (δ*sqNorm x)) by unfold sqNorm;fun_prop).aestronglyMeasurable (Real.exp δ)
  filter_upwards [hS] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (by nlinarith)
theorem source_radial (μ:Measure (Fin n→ℝ))(hRad:radial μ)(R B:ℝ):radial (law μ R B):=by
  intro e
  let f : (Fin n→ℝ)→(Fin n→ℝ):= fun x=>WithLp.ofLp (e (WithLp.toLp 2 x))
  have hf : Measurable f:=(hRad e).measurable
  have hCom : f ∘ (fun x : Fin n→ℝ=>R•x) = (fun x : Fin n→ℝ=>R•x) ∘ f:=by
    funext x
    change WithLp.ofLp (e (R • (WithLp.toLp 2 x)))=_
    rw [map_smul]
    rfl
  have hS : (scaled μ R).map f=scaled μ R:=by
    unfold scaled
    rw [Measure.map_map hf (by fun_prop),hCom,←Measure.map_map (by fun_prop) hf,(hRad e).map_eq]
  let w : (Fin n→ℝ)→ℝ≥0∞:=fun x=>ENNReal.ofReal (Real.exp (B*sqNorm x))
  have hw : Measurable w := by unfold w sqNorm;fun_prop
  have hW : w∘f=w:=by
    funext x
    have he:sqNorm (f x)=sqNorm x:=by rw [LeeYangRadialDirection.source_sqNorm,LeeYangRadialDirection.source_sqNorm]; change ‖e (WithLp.toLp 2 x)‖^2=‖WithLp.toLp 2 x‖^2;rw [LinearIsometryEquiv.norm_map]
    simp [w,Function.comp_def,he]
  refine ⟨hf,?_⟩
  unfold law raw
  rw [Measure.map_smul]
  change _ • ((scaled μ R).withDensity w).map f=_
  rw [←hW,source_density_map _ _ hf w hw,hS]
#print axioms source_sq
#print axioms source_prob
#print axioms source_support
#print axioms source_mom
#print axioms source_radial
end
end LeeYangShellRescale
