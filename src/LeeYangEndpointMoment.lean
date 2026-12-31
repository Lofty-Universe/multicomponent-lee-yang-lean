import LeeYangEndpointClassBound
import LeeYangEndpointGaussian
import LeeYangRadialUnconditional
import LeeYangEntireApproxJoin
import LeeYangRadialEnergy
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace LeeYangEndpointMoment
open LeeYangEndpointClassBound LeeYangEndpointGaussian LeeYangWeightGrowth LeeYangWeightTransform LeeYangEntireApprox LeeYangRadialDirection LeeYangGaussianMGF
noncomputable section
variable {n:ℕ}
theorem source_real_transform (μ:Measure (Fin n→ℝ))(β:ℝ)(hβ:0<β)
    (hMom:Integrable (fun x=>Real.exp (β*sqNorm x)) μ)
    (C α:ℝ)(b:ℕ→ℝ)(hb:Summable b)(hp:∀j,0≤b j)
    (hF:∀h,phi μ 0 h=complexF C α b (LeeYangSignMajorant.q h))(w:Fin n→ℝ):
    (∫⁻x:Fin n→ℝ,ENNReal.ofReal (Real.exp (∑i,w i*x i)) ∂μ) =
      ENNReal.ofReal (realF C α b (sqNorm w)) := by
  let h:Fin n→ℂ:=fun i=>(w i:ℂ)
  have hI := source_full_integrable μ 0 β (by norm_num) hβ hMom h
  have he (x:Fin n→ℝ): (full 0 h x).re=Real.exp (∑i,w i*x i) := by
    unfold full h
    simp only [zero_mul,Complex.ofReal_zero,sub_zero,←Complex.ofReal_mul,←Complex.ofReal_sum,←Complex.ofReal_exp,Complex.ofReal_re]
  have hq:LeeYangSignMajorant.q h=(sqNorm w:ℂ):=by unfold h LeeYangSignMajorant.q sqNorm;push_cast; rfl
  have hi:Integrable (fun x:Fin n→ℝ=>Real.exp (∑i,w i*x i)) μ:=by
    have hh := hI.re
    change Integrable (fun x=>(full 0 h x).re) μ at hh
    simp_rw [he] at hh
    exact hh
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _=>by positivity))]
  congr 1
  simp_rw [←he]
  change (∫x, RCLike.re (full 0 h x) ∂μ)=_
  rw [integral_re hI]
  change (phi μ 0 h).re=_
  rw [hF,hq,LeeYangEntireApproxJoin.source_real C α b hb hp]
  simp

theorem source_axis_transform (μ:Measure (Fin n→ℝ))(β:ℝ)(hβ:0<β)
    (hMom:Integrable (fun x=>Real.exp (β*sqNorm x)) μ)
    (C α:ℝ)(b:ℕ→ℝ)(hb:Summable b)(hp:∀j,0≤b j)
    (hF:∀h,phi μ 0 h=complexF C α b (LeeYangSignMajorant.q h))(a:Fin n)(r:ℝ):
    (∫⁻x:Fin n→ℝ,ENNReal.ofReal (Real.exp (r*x a)) ∂μ) =
      ENNReal.ofReal (realF C α b (r^2)) := by
  have H := source_real_transform μ β hβ hMom C α b hb hp hF (fun i=>if i=a then r else 0)
  have he (x:Fin n→ℝ): (∑i:Fin n,(if i=a then r else 0)*x i)=r*x a:=by
    rw [sum_eq_single a]
    · simp
    · intro j hj hja; simp [hja]
    · simp
  have hq:sqNorm (fun i:Fin n=>if i=a then r else 0)=r^2:=by
    unfold sqNorm
    rw [sum_eq_single a]
    · simp
    · intro j hj hja; simp [hja]
    · simp
  simpa only [he,hq] using H

theorem source_alpha_strict (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ]
    (β:ℝ)(hβ:0<β)(hMom:Integrable (fun x=>Real.exp (β*sqNorm x)) μ)
    (C α:ℝ)(hC:0<C)(b:ℕ→ℝ)(hb:Summable b)(hp:∀j,0≤b j)
    (hF:∀h,phi μ 0 h=complexF C α b (LeeYangSignMajorant.q h))(a:Fin n):
    2*β*α < 1/2 := by
  have hAxisMom : Integrable (fun x:Fin n→ℝ=>Real.exp (β*(x a)^2)) μ:=by
    apply hMom.mono' ((show Continuous (fun x:Fin n→ℝ=>Real.exp (β*(x a)^2)) by fun_prop).aestronglyMeasurable)
    exact ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (single_le_sum (f:=fun i:Fin n=>(x i)^2) (fun i _=>sq_nonneg _) (mem_univ a)) hβ.le)
  have hi: (∫⁻x:Fin n→ℝ,ENNReal.ofReal (Real.exp (β*(x a)^2)) ∂μ)<∞ :=
    (source_pos_integrable_iff μ _ (by fun_prop) (fun _=>by positivity)).mp hAxisMom
  have hh := source_axis_swap μ a β hβ.le
  rw [←hh] at hi
  simp_rw [source_axis_transform μ β hβ hMom C α b hb hp hF] at hi
  have hle: (∫⁻g:ℝ,ENNReal.ofReal (C*Real.exp ((2*β*α)*g^2)) ∂gaussianReal 0 1) ≤
      ∫⁻g:ℝ,ENNReal.ofReal (realF C α b ((Real.sqrt (2*β)*g)^2)) ∂gaussianReal 0 1 := by
    apply lintegral_mono
    intro g
    apply ENNReal.ofReal_le_ofReal
    have H := source_lower C α hC b hb hp ((Real.sqrt (2*β)*g)^2) (sq_nonneg _)
    have he:α*(Real.sqrt (2*β)*g)^2=(2*β*α)*g^2:=by rw [mul_pow,Real.sq_sqrt (by positivity)];ring
    simpa only [he] using H
  have hInt : Integrable (fun g:ℝ=>C*Real.exp ((2*β*α)*g^2)) (gaussianReal 0 1) :=
    (source_pos_integrable_iff _ _ (by fun_prop) (fun _=>by positivity)).mpr (hle.trans_lt hi)
  have hExp : Integrable (fun g:ℝ=>Real.exp ((2*β*α)*g^2)) (gaussianReal 0 1) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') _).mp hInt
  exact (source_gauss_sq_iff _).mp hExp

theorem source_moment_from_bound (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ]
    (β:ℝ)(hβ:0<β)(hMom:Integrable (fun x=>Real.exp (β*sqNorm x)) μ)
    (C α:ℝ)(b:ℕ→ℝ)(hb:Summable b)(hp:∀j,0≤b j)
    (hF:∀h,phi μ 0 h=complexF C α b (LeeYangSignMajorant.q h))
    (K s B:ℝ)(hK:0<K)(hB:0<B)(hSmall:2*B*s<1/2)
    (hUpper:∀u:ℝ,0≤u → realF C α b u≤K*Real.exp (s*u)):
    Integrable (fun x=>Real.exp (B*sqNorm x)) μ:=by
  have hi:Integrable (fun g:Fin n→ℝ=>K*Real.exp ((2*B*s)*sqNorm g)) standard :=
    (source_gauss_pi_sq _ hSmall).const_mul K
  have hbound:(∫⁻g:Fin n→ℝ,ENNReal.ofReal (K*Real.exp ((2*B*s)*sqNorm g)) ∂standard)<∞ :=
    (source_pos_integrable_iff _ _ (by unfold sqNorm;fun_prop) (fun _=>by positivity)).mp hi
  have hh := source_pi_swap μ B hB.le
  apply (source_pos_integrable_iff _ _ (by unfold sqNorm;fun_prop) (fun _=>by positivity)).mpr
  rw [←hh]
  simp_rw [source_real_transform μ β hβ hMom C α b hb hp hF]
  refine lt_of_le_of_lt (lintegral_mono (fun g=>?_)) hbound
  apply ENNReal.ofReal_le_ofReal
  have he:sqNorm (fun i:Fin n=>Real.sqrt (2*B)*g i)=(2*B)*sqNorm g:=by
    unfold sqNorm
    simp_rw [mul_pow,Real.sq_sqrt (show 0≤2*B by positivity),←mul_sum]
  have H := hUpper (sqNorm (fun i:Fin n=>Real.sqrt (2*B)*g i)) (sum_nonneg (fun _ _=>sq_nonneg _))
  rw [he] at H
  convert H using 2 <;> ring

theorem source_improve (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](hμ:μ≠0)(hRad:radial μ)
    (β:ℝ)(hβ:0<β)(hMom:Integrable (fun x=>Real.exp (β*sqNorm x)) μ)
    (a0:Fin n)(hLY:∀t:ℂ,t.re≠0→transform μ a0 0 t≠0):
    ∃ β':ℝ,β<β'∧Integrable (fun x=>Real.exp (β'*sqNorm x)) μ := by
  obtain ⟨C,α,b,hC,hα,hb,hp,hF⟩:=LeeYangRadialUnconditional.source_class μ hμ hRad β 0 hβ (by norm_num) hMom a0 hLY
  have ha := source_alpha_strict μ β hβ hMom C α hC b hb hp hF a0
  have hgap: α<1/(4*β):=(lt_div_iff₀ (by positivity : 0<4*β)).mpr (by nlinarith)
  obtain ⟨s,hs,hs'⟩:=exists_between hgap
  have hs0:0<s:=hα.trans_lt hs
  have hβ':β<1/(4*s):=(lt_div_iff₀ (by positivity : 0<4*s)).mpr (by
    have H: s*(4*β)<1 := (lt_div_iff₀ (by positivity : 0<4*β)).mp hs'
    nlinarith)
  obtain ⟨B,hB,hB'⟩:=exists_between hβ'
  obtain ⟨K,hK,hUpper⟩:=source_upper C α hC b hb hp (s-α) (sub_pos.mpr hs)
  have hsm:2*B*s<1/2:=by
    have H := (lt_div_iff₀ (by positivity : 0<4*s)).mp hB'
    nlinarith
  exact ⟨B,hB,source_moment_from_bound μ β hβ hMom C α b hb hp hF K s B hK (hβ.trans hB) hsm (by simpa using hUpper)⟩

/-- The actual real zero-field integral is finite directly at the moment threshold. -/
theorem source_Z0_finite {V:Type}[Fintype V][DecidableEq V]
    (A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (μ:V→Measure (Fin n→ℝ))[∀i,IsFiniteMeasure (μ i)]
    (hMom:∀i,Integrable (fun x=>Real.exp ((LeeYangRadialEnergy.opnorm A/2)*sqNorm x)) (μ i)):
    Integrable (fun x:V→Fin n→ℝ=>Real.exp (LeeYangGaussianWeight.U J x)) (Measure.pi μ) := by
  have H:=Integrable.fintype_prod hMom
  apply H.mono' (by unfold LeeYangGaussianWeight.U;fun_prop)
  exact ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,←Real.exp_sum,←mul_sum]
    exact Real.exp_le_exp.mpr (LeeYangRadialEnergy.source_U A J hA hJ x)

#print axioms source_alpha_strict
#print axioms source_moment_from_bound
#print axioms source_improve
#print axioms source_Z0_finite
end
end LeeYangEndpointMoment
