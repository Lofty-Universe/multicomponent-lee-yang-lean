import LeeYangShellMomentFinal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set
open scoped ENNReal
namespace LeeYangShellMomentLaw
open LeeYangShellMomentsBase LeeYangShellMomentFinal
noncomputable section
def law (m:ℕ):Measure ℝ:=volume.withDensity (fun y=>ENNReal.ofReal (density (L m) m y/moment (L m) m 0))
theorem source_law (m:ℕ)(hm:1000000≤m):IsProbabilityMeasure (law m):=by
 obtain ⟨hL,hmL⟩:=source_L m hm
 have hL0:0<L m:=by omega
 have hm0:0≤(m:ℝ):=by positivity
 have hM:0<moment (L m) m 0:=by linarith [(source_moments m hm).1]
 have hInt:Integrable (density (L m) m):=by simpa using source_int (L m) hL0 m hm0 hmL 0
 have hI:=hInt.div_const (moment (L m) m 0)
 have hn:∀y,0≤density (L m) m y/moment (L m) m 0:=fun y=>div_nonneg (source_density_bounds (L m) hL0 m hm0 hmL y).1 hM.le
 constructor
 unfold law
 rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn),integral_div]
 have H:(∫ a:ℝ,density (L m) m a)=moment (L m) m 0:=by simp [moment]
 rw [H]
 rw [div_self hM.ne',ENNReal.ofReal_one]
theorem source_moment (m:ℕ)(hm:1000000≤m)(j:ℕ):
  (∫y:ℝ,y^j∂law m)=moment (L m) m j/moment (L m) m 0:=by
 obtain ⟨hL,hmL⟩:=source_L m hm
 have hL0:0<L m:=by omega
 have hm0:0≤(m:ℝ):=by positivity
 have hM:0<moment (L m) m 0:=by linarith [(source_moments m hm).1]
 have hn:∀y,0≤density (L m) m y/moment (L m) m 0:=fun y=>div_nonneg (source_density_bounds (L m) hL0 m hm0 hmL y).1 hM.le
 have hf:Measurable (fun y=>ENNReal.ofReal (density (L m) m y/moment (L m) m 0)):=( (source_meas (L m) m).div_const _).ennreal_ofReal
 unfold law
 rw [integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) (fun y:ℝ=>y^j)]
 simp_rw [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
 have he:∀y:ℝ,density (L m) m y/moment (L m) m 0*y^j=(y^j*density (L m) m y)/moment (L m) m 0:=by intro y;ring
 simp_rw [he]
 rw [integral_div]
 rfl
theorem source_fourth (m:ℕ)(hm:1000000≤m):
 0<(∫y:ℝ,y^4∂law m)-3*(∫y:ℝ,y^2∂law m)^2:=by
 rw [source_moment m hm 4,source_moment m hm 2]
 exact source_positive_kurtosis m hm
#print axioms source_law
#print axioms source_fourth
end
end LeeYangShellMomentLaw
