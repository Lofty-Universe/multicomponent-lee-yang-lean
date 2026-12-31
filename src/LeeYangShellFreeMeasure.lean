import LeeYangShellWeightedIntegral
import LeeYangShellComplexF
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellFreeMeasure
open LeeYangSphereBallSlice LeeYangSpherePolarMoments LeeYangSphereProjectionLaw LeeYangSphereAmbient
open LeeYangShellActualSphere LeeYangShellAmbientMixture LeeYangShellAmbientTilt LeeYangShellAmbientProbability
open LeeYangShellWeightedKernel LeeYangShellWeightedIntegral
open LeeYangShellMomentFinal (L source_L)
noncomputable section
def A (m:ℕ):ℝ:=cstar m-L m
def freeRaw (m:ℕ):Measure (Space (k m)):=(ν m).withDensity (fun x=>ENNReal.ofReal (Real.exp (-(L m:ℝ)*‖x‖^2)))
def free (m:ℕ):Measure (Space (k m)):=(freeRaw m univ)⁻¹ • freeRaw m
theorem source_free_proportional (m:ℕ):
 freeRaw m=((νraw m univ)⁻¹*ENNReal.ofReal (Real.exp (A m))) • radialTilt m (A m):=by
 unfold freeRaw ν νraw
 rw [withDensity_smul_measure,←withDensity_mul _ (by fun_prop) (by fun_prop),←smul_smul]
 congr 1
 unfold radialTilt
 rw [←withDensity_smul _ (by unfold radialW;fun_prop)]
 congr 1
 funext x
 simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
 unfold radialW
 rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add,←Real.exp_add]
 congr 2
 unfold A
 ring
theorem source_pw_exact (m:ℕ)(hm:1000000≤m)(u:ℝ)(hu:u∈Icc (0:ℝ) m):
 pw m (A m) u=LeeYangShellRatio.p (L m) u:=by
 have hL:0<L m:=by have H:=source_L m hm;omega
 have hr:=LeeYangShellDensity.source_r (L m) hL u hu.1 (hu.2.trans (source_L m hm).2)
 unfold pw radialW A cstar LeeYangShellRatio.p
 rw [max_eq_right (by linarith [hr.1])]
 unfold LeeYangShellWeightsExact.r LeeYangShellDensity.r k
 push_cast
 rfl
theorem source_mass (m:ℕ):
 radialTilt m (A m) univ=ENNReal.ofReal (1+∫u in Icc (0:ℝ) m,pw m (A m) u):=by
 letI:=source_ang_prob (k m)
 have hI:IntegrableOn (pw m (A m)) (Icc (0:ℝ) m):=(source_pw_cont m _).continuousOn.integrableOn_compact isCompact_Icc
 rw [source_radial_weight,Measure.add_apply,(source_raw_prob (k m) 1).measure_univ,Measure.map_apply (by unfold kernel LeeYangShellDensity.r;fun_prop) MeasurableSet.univ,preimage_univ,←univ_prod_univ,Measure.prod_prod,(source_ang_prob (k m)).measure_univ,mul_one,
    source_density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (source_pw_nonneg m _)),←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num) (integral_nonneg (show (0:ℝ→ℝ)≤pw m (A m) from source_pw_nonneg m _))]
theorem source_normalize (m:ℕ)(hm:1000000≤m):
 free m=(radialTilt m (A m) univ)⁻¹ • radialTilt m (A m):=by
 let c:ℝ≥0∞:=(νraw m univ)⁻¹*ENNReal.ofReal (Real.exp (A m))
 have hc0:c≠0:=by unfold c;exact mul_ne_zero (by simp [source_νraw_finite m hm]) (by positivity)
 have hcF:c≠∞:=by unfold c;exact ENNReal.mul_ne_top (by simp [source_νraw_pos m hm]) ENNReal.ofReal_ne_top
 have hPos:0<1+∫u in Icc (0:ℝ) m,pw m (A m) u:=by linarith [integral_nonneg (μ:=volume.restrict (Icc (0:ℝ) m)) (show (0:ℝ→ℝ)≤pw m (A m) from source_pw_nonneg m (A m))]
 have hD:radialTilt m (A m) univ≠0:=by rw [source_mass];positivity
 unfold free
 rw [source_free_proportional m,Measure.smul_apply,smul_eq_mul,smul_smul]
 change (((c*radialTilt m (A m) univ)⁻¹)*c) • radialTilt m (A m) =_
 rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hcF)]
 congr 1
 rw [mul_comm c⁻¹, mul_assoc,ENNReal.inv_mul_cancel hc0 hcF,mul_one]
#print axioms source_free_proportional
#print axioms source_pw_exact
#print axioms source_normalize
end
end LeeYangShellFreeMeasure
