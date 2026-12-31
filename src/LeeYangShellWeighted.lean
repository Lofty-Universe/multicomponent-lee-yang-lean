import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
open Set MeasureTheory Filter
open scoped Interval
namespace LeeYangShellWeighted
noncomputable section
theorem integral_abs_bound (a b M:ℝ)(g q:ℝ→ℝ)(hab:a≤b)
    (hg:ContinuousOn g (Icc a b))(hq:ContinuousOn q (Icc a b))
    (hgB:∀x∈Icc a b,|g x|≤M)(hq0:∀x∈Ioo a b,0≤q x):
    |∫x in a..b,q x*g x|≤M*(∫x in a..b,q x):=by
  have hqg:ContinuousOn (fun x=>q x*g x) (Icc a b):=hq.mul hg
  have hqM:ContinuousOn (fun x=>M*q x) (Icc a b):=continuousOn_const.mul hq
  rw [←intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  apply intervalIntegral.integral_mono_on_of_le_Ioo hab
  · exact hqg.abs.intervalIntegrable_of_Icc hab
  · exact hqM.intervalIntegrable_of_Icc hab
  intro x hx
  rw [abs_mul, abs_of_nonneg (hq0 x hx),mul_comm M]
  exact mul_le_mul_of_nonneg_left (hgB x (Ioo_subset_Icc_self hx)) (hq0 x hx)
theorem source_monotone (a b M:ℝ)(g q q':ℝ→ℝ)(hab:a≤b)(hM:0≤M)
    (hg:Continuous g)(hq:ContinuousOn q (Icc a b))(hqc:ContinuousOn q' (Icc a b))
    (hqd:∀x∈Ioo a b,HasDerivAt q (q' x) x)(hq'0:∀x∈Ioo a b,0≤q' x)
    (hgB:∀s∈Icc a b,∀t∈Icc a b,s≤t→|∫x in s..t,g x|≤M)
    (hsign:0≤q a ∨ q b≤0):
    |∫x in a..b,q x*g x|≤max |q a| |q b| * M:=by
  let H:ℝ→ℝ:=fun x=>∫v in a..x,g v
  have hH(x:ℝ):HasDerivAt H (g x) x:=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hHc:Continuous H:=continuous_iff_continuousAt.mpr (fun x=>(hH x).continuousAt)
  have hHa:H a=0:=by simp [H]
  have hHb:|H b|≤M:=hgB a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab
  have hu:∀x∈Icc a b,|H x|≤M:=fun x hx=>hgB a ⟨le_rfl,hab⟩ x hx hx.1
  have heq:∫x in a..b,q' x=q b-q a:=by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hq hqd (hqc.intervalIntegrable_of_Icc hab)
  have hqb:IntervalIntegrable (fun x=>q x*g x) volume a b:=(hq.mul hg.continuousOn).intervalIntegrable_of_Icc hab
  rcases hsign with hqa|hqb0
  · let V:ℝ→ℝ:=fun x=>H b-H x
    have hV(x:ℝ):HasDerivAt V (-g x) x:=by
      convert (hasDerivAt_const x (H b)).sub (hH x) using 1 <;> first | rfl | simp [V,Pi.sub_apply]
    have hVc:Continuous V:=continuous_const.sub hHc
    have hVa:V a=H b:=by simp [V,hHa]
    have hVb:V b=0:=by simp [V]
    have hv:∀x∈Icc a b,|V x|≤M:=by
      intro x hx
      have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hg.intervalIntegrable a x) (hg.intervalIntegrable x b)
      have he:V x=∫u in x..b,g u:=by dsimp [V,H]; linarith
      rw [he]; exact hgB x hx b ⟨hab,le_rfl⟩ hx.2
    have hi' : (∫x in a..b,q' x*V x + q x*(-g x)) = q b*V b-q a*V a:=by
      apply intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      · simpa [uIcc_of_le hab] using hq
      · exact hVc.continuousOn
      · simpa [min_eq_left hab,max_eq_right hab] using hqd
      · exact fun x _=>hV x
      · exact hqc.intervalIntegrable_of_Icc hab
      · exact hg.neg.intervalIntegrable _ _
    have hqV:IntervalIntegrable (fun x=>q' x*V x) volume a b:=(hqc.mul hVc.continuousOn).intervalIntegrable_of_Icc hab
    have hqgneg:IntervalIntegrable (fun x=>q x*(-g x)) volume a b:=(hq.mul hg.neg.continuousOn).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add hqV hqgneg] at hi' 
    simp only [mul_neg,intervalIntegral.integral_neg,hVa,hVb,mul_zero,zero_sub] at hi'
    have hx: (∫x in a..b,q x*g x)=q a*H b+(∫x in a..b,q' x*V x):=by linarith
    rw [hx]
    calc
      _ ≤ |q a*H b|+|∫x in a..b,q' x*V x|:=abs_add_le _ _
      _ ≤ q a*M+M*(∫x in a..b,q' x):=by
        rw [abs_mul,abs_of_nonneg hqa]
        exact add_le_add (mul_le_mul_of_nonneg_left hHb hqa)
          (integral_abs_bound a b M V q' hab hVc.continuousOn hqc hv hq'0)
      _ ≤ max |q a| |q b| * M:=by
        rw [heq]
        have h:=le_max_right |q a| |q b|
        have ht:q b≤max |q a| |q b|:=(le_abs_self _).trans h
        nlinarith [mul_le_mul_of_nonneg_right ht hM]
  · have hi : (∫x in a..b,q' x*H x + q x*g x)=q b*H b-q a*H a:=by
      apply intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      · simpa [uIcc_of_le hab] using hq
      · exact hHc.continuousOn
      · simpa [min_eq_left hab,max_eq_right hab] using hqd
      · exact fun x _=>hH x
      · exact hqc.intervalIntegrable_of_Icc hab
      · exact hg.intervalIntegrable _ _
    have hqH:IntervalIntegrable (fun x=>q' x*H x) volume a b:=(hqc.mul hHc.continuousOn).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add hqH hqb] at hi
    rw [hHa,mul_zero,sub_zero] at hi
    have hx:(∫x in a..b,q x*g x)=q b*H b-(∫x in a..b,q' x*H x):=by linarith
    rw [hx]
    calc
      _ ≤ |q b*H b|+|∫x in a..b,q' x*H x|:=by simpa [sub_eq_add_neg] using abs_add_le (q b*H b) (-(∫x in a..b,q' x*H x))
      _ ≤ (-q b)*M+M*(∫x in a..b,q' x):=by
        rw [abs_mul,abs_of_nonpos hqb0]
        exact add_le_add (mul_le_mul_of_nonneg_left hHb (neg_nonneg.mpr hqb0))
          (integral_abs_bound a b M H q' hab hHc.continuousOn hqc hu hq'0)
      _ ≤ max |q a| |q b| * M:=by
        rw [heq]
        have ht:-q a≤max |q a| |q b|:=(neg_le_abs _).trans (le_max_left _ _)
        nlinarith [mul_le_mul_of_nonneg_right ht hM]
#print axioms source_monotone
end
end LeeYangShellWeighted
