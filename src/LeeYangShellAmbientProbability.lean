import LeeYangShellAmbientTilt
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellAmbientProbability
open LeeYangSphereBallSlice LeeYangSphereAmbient LeeYangShellActualSphere
open LeeYangShellAmbientMixture LeeYangShellAmbientTilt
open LeeYangShellMomentFinal (L)
noncomputable section

theorem source_ambient_pos (m:ℕ):ambient m univ≠0:=by
 unfold ambient
 rw [Measure.add_apply,(source_raw_prob (k m) 1).measure_univ]
 positivity

-- Any nonnegative quadratic exponential tilt of the compactly supported
-- actual ambient measure has strictly positive finite mass.
theorem source_tilt_mass (m:ℕ)(hm:1000000≤m)(C:ℝ)(hC:0≤C)(f:Space (k m)→ℝ)
    (h0:∀x,0≤f x)(h1:∀x∈closedBall (0:Space (k m)) 1,f x≤C):
 ((ambient m).withDensity (fun x=>ENNReal.ofReal (Real.exp (f x)))) univ≠0 ∧
 ((ambient m).withDensity (fun x=>ENNReal.ofReal (Real.exp (f x)))) univ≠∞:=by
 letI:=source_finite m
 rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
 have hLower:(ambient m) univ≤∫⁻x,ENNReal.ofReal (Real.exp (f x))∂ambient m:=by
   calc
     _=∫⁻x,1∂ambient m:=by simp
     _≤_:=lintegral_mono (fun x=>by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (h0 x)))
 have hUpper:(∫⁻x,ENNReal.ofReal (Real.exp (f x))∂ambient m)≤ENNReal.ofReal (Real.exp C)*(ambient m) univ:=by
   calc
    _≤∫⁻x,ENNReal.ofReal (Real.exp C)∂ambient m:=by
      apply lintegral_mono_ae
      filter_upwards [source_support m hm] with x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h1 x hx))
    _=_:=by simp [lintegral_const]
 refine ⟨?_,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hUpper⟩
 intro h
 rw [h] at hLower
 exact source_ambient_pos m (le_zero_iff.mp hLower)

theorem source_νraw_mass (m:ℕ)(hm:1000000≤m):νraw m univ≠0∧νraw m univ≠∞:=by
 have hL:4≤L m:=(LeeYangShellMomentFinal.source_L m hm).1
 have hk:1≤k m:=by unfold k; nlinarith
 have hkr:(1:ℝ)≤(k m:ℝ):=by exact_mod_cast hk
 have hc:0≤cstar m:=by unfold cstar; linarith
 unfold νraw
 apply source_tilt_mass m hm (cstar m) hc (fun x=>cstar m*‖x‖^2)
 · intro x; positivity
 · intro x hx
   have hN:‖x‖≤1:=mem_closedBall_zero_iff.mp hx
   have hsq:‖x‖^2≤1:=by nlinarith [norm_nonneg x]
   nlinarith [mul_le_mul_of_nonneg_left hsq hc]

theorem source_νraw_pos (m:ℕ)(hm:1000000≤m):νraw m univ≠0:=(source_νraw_mass m hm).1
theorem source_νraw_finite (m:ℕ)(hm:1000000≤m):νraw m univ≠∞:=(source_νraw_mass m hm).2

theorem source_ν_prob (m:ℕ)(hm:1000000≤m):IsProbabilityMeasure (ν m):=by
 constructor
 unfold ν
 rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (source_νraw_pos m hm) (source_νraw_finite m hm)]

theorem source_direct_mass (m:ℕ)(hm:1000000≤m):directTilt m univ≠0∧directTilt m univ≠∞:=by
 unfold directTilt
 apply source_tilt_mass m hm (k m) (by positivity) (fun x=>(k m:ℝ)*coord x^2)
 · intro x; positivity
 · intro x hx
   have hN:‖x‖≤1:=mem_closedBall_zero_iff.mp hx
   have hc:|coord x|≤‖x‖:=by simpa [coord,Real.norm_eq_abs] using WithLp.norm_fst_le ℝ x
   have hsq:coord x^2≤1:=by
     rw [←sq_abs (coord x),←one_pow 2]
     exact pow_le_pow_left₀ (abs_nonneg _) (hc.trans hN) _
   exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (by simp)

theorem source_interacting (m:ℕ):interacting m=(νraw m univ)⁻¹ • directTilt m:=by
 unfold interacting ν
 rw [withDensity_smul_measure,source_cancel]

theorem source_normalized (m:ℕ)(hm:1000000≤m):
 (interacting m univ)⁻¹ • interacting m = (directTilt m univ)⁻¹ • directTilt m:=by
 let c:ℝ≥0∞:=(νraw m univ)⁻¹
 have hc0:c≠0:=by simp [c,source_νraw_finite m hm]
 have hcF:c≠∞:=by simp [c,source_νraw_pos m hm]
 rw [source_interacting,Measure.smul_apply,smul_eq_mul,smul_smul]
 change (((c*directTilt m univ)⁻¹)*c) • directTilt m=_
 rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hcF)]
 congr 1
 rw [mul_comm c⁻¹,mul_assoc,ENNReal.inv_mul_cancel hc0 hcF,mul_one]

theorem source_actual_fourth (m:ℕ)(hm:1000000≤m):
 let μ:=((interacting m univ)⁻¹ • interacting m).map (fun x=>Real.sqrt (L m)*coord x)
 0<(∫y:ℝ,y^4∂μ)-3*(∫y:ℝ,y^2∂μ)^2:=by
 dsimp only
 rw [source_normalized m hm,source_direct_scaled]
 exact source_fourth m hm

#print axioms source_νraw_pos
#print axioms source_νraw_finite
#print axioms source_ν_prob
#print axioms source_direct_mass
#print axioms source_interacting
#print axioms source_normalized
#print axioms source_actual_fourth
end
end LeeYangShellAmbientProbability
