import LeeYangShellFreeMeasure
import Mathlib.Analysis.Complex.Polynomial.Basic
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellFreeFunction
open LeeYangSphereBallSlice LeeYangSpherePolarMoments LeeYangSphereProjectionLaw
open LeeYangShellActualSphere LeeYangShellFreeMeasure LeeYangShellWeightedKernel LeeYangShellWeightedIntegral
open LeeYangShellMomentFinal (L)
noncomputable section
def root (z:ℂ):ℂ:=(IsAlgClosed.exists_pow_nat_eq z (show 0<2 by decide)).choose
theorem source_root (z:ℂ):root z^2=z:=(IsAlgClosed.exists_pow_nat_eq z (show 0<2 by decide)).choose_spec
def H (z:ℂ)(x:ℝ):ℂ:=Complex.cos (root z*(x:ℂ))
theorem source_H_cont (z:ℂ):Continuous (H z):=by unfold H;fun_prop
theorem source_H_scale (z:ℂ)(r x:ℝ):H z (r*x)=H ((r:ℂ)^2*z) x:=by
 have he:root ((r:ℂ)^2*z)^2=((r:ℂ)*root z)^2:=by rw [source_root,mul_pow,source_root]
 rcases (sq_eq_sq_iff_eq_or_eq_neg.mp he) with hh|hh
 · unfold H
   rw [hh,Complex.ofReal_mul]
   ring_nf
 · unfold H
   rw [hh,neg_mul,Complex.cos_neg,Complex.ofReal_mul]
   ring_nf
def G (m:ℕ)(z:ℂ):ℂ:=∫s:Ang (k m),H z (coord s.1)∂angularProb (k m)
def F (m:ℕ)(z:ℂ):ℂ:=∫x:Space (k m),H z (coord x)∂free m
theorem source_G (m:ℕ)(z:ℂ):G m z=∫x:ℝ,H z x∂unitProjection (k m):=by
 unfold G unitProjection
 have hc:Measurable (fun s:Ang (k m)=>coord s.1):=by unfold coord;fun_prop
 rw [integral_map hc.aemeasurable (source_H_cont z).aestronglyMeasurable]
theorem source_F (m:ℕ)(hm:1000000≤m)(z:ℂ):
 F m z=LeeYangShellComplexF.Fc (L m) m (G m) z:=by
 unfold F LeeYangShellComplexF.Fc
 rw [source_normalize m hm,integral_smul_measure,source_mass,ENNReal.toReal_inv]
 have hPos:0<1+∫u in Icc (0:ℝ) m,pw m (A m) u:=by linarith [integral_nonneg (μ:=volume.restrict (Icc (0:ℝ) m)) (show (0:ℝ→ℝ)≤pw m (A m) from source_pw_nonneg m _)]
 rw [ENNReal.toReal_ofReal hPos.le,source_integral m (A m) (H z) (source_H_cont z)]
 simp only [Complex.real_smul]
 have h1:(∫u in Icc (0:ℝ) m,pw m (A m) u) = ∫u in (0:ℝ)..m,LeeYangShellRatio.p (L m) u:=by
   rw [intervalIntegral.integral_of_le (by positivity),←integral_Icc_eq_integral_Ioc]
   apply setIntegral_congr_fun measurableSet_Icc
   exact source_pw_exact m hm
 have h2:(∫u in Icc (0:ℝ) m,(pw m (A m) u:ℂ)*(∫s:Ang (k m),H z (LeeYangShellDensity.r (L m) u*coord s.1)∂angularProb (k m)))=
      ∫u in (0:ℝ)..m,(LeeYangShellRatio.p (L m) u:ℂ)*G m ((LeeYangShellWeightsExact.r (L m) u:ℂ)^2*z):=by
   rw [intervalIntegral.integral_of_le (by positivity),←integral_Icc_eq_integral_Ioc]
   apply setIntegral_congr_fun measurableSet_Icc
   intro u hu
   dsimp only
   rw [source_pw_exact m hm u hu]
   congr 1
   unfold G
   apply integral_congr_ae
   exact ae_of_all _ (fun s=>source_H_scale z _ _)
 rw [h1,h2]
 simp only [Complex.real_smul,Complex.ofReal_inv]
 unfold G
 ring
#print axioms source_G
#print axioms source_F
end
end LeeYangShellFreeFunction
