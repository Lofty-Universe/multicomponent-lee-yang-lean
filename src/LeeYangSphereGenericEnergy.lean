import LeeYangSphereEnergy
open MeasureTheory Set Filter Metric
namespace LeeYangSphereGenericEnergy
noncomputable section
variable {f f1 f2:ℝ→ℂ}
def flux(k:ℕ)(f f1:ℝ→ℂ)(t:ℝ):ℂ:=(t:ℂ)^(k+1)*star (f t)*f1 t
def ds(k:ℕ)(Q:ℂ)(f f1:ℝ→ℂ)(t:ℝ):ℂ:=(t:ℂ)^(k+1)*(Complex.normSq (f1 t):ℂ)-Q*(t:ℂ)^(k+1)*(Complex.normSq (f t):ℂ)
theorem source_flux(k:ℕ)(Q:ℂ)(h1:∀t,HasDerivAt f (f1 t) t)(h2:∀t,HasDerivAt f1 (f2 t) t)
    (hODE:∀t:ℝ,(t:ℂ)*(f2 t+Q*f t)+((k+1:ℕ):ℂ)*f1 t=0)(t:ℝ):
    HasDerivAt (flux k f f1) (ds k Q f f1 t) t:=by
  have hA:HasDerivAt (fun x:ℝ=>(x:ℂ)^(k+1)) ((k+1:ℕ)*(t:ℂ)^k) t:=by
    have H:=((hasDerivAt_id (t:ℂ)).pow (k+1)).comp_ofReal
    simpa [id_eq] using H
  have hB:HasDerivAt (fun x=>star (f x)) (star (f1 t)) t:=(Complex.conjCLE : ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt t (h1 t)
  have H:HasDerivAt (flux k f f1)
    (((k+1:ℕ):ℂ)*(t:ℂ)^k*star (f t)*f1 t +(t:ℂ)^(k+1)*star (f1 t)*f1 t +(t:ℂ)^(k+1)*star (f t)*f2 t) t:=by
    convert! ((hA.mul hB).mul (h2 t)) using 1
    all_goals first | rfl | (simp only [Pi.mul_apply];ring)
  have hD:ds k Q f f1 t=
    ((k+1:ℕ):ℂ)*(t:ℂ)^k*star (f t)*f1 t +(t:ℂ)^(k+1)*star (f1 t)*f1 t +(t:ℂ)^(k+1)*star (f t)*f2 t:=by
    unfold ds
    rw [←Complex.mul_conj,←Complex.mul_conj]
    rw [pow_succ]
    have h:=congrArg (fun x:ℂ=>x*(t:ℂ)^k*star (f t)) (hODE t)
    simp only [zero_mul] at h
    linear_combination -h
  rw [hD]
  exact H
theorem source_energy(k:ℕ)(Q:ℂ)(h1:∀t,HasDerivAt f (f1 t) t)(h2:∀t,HasDerivAt f1 (f2 t) t)
    (hODE:∀t:ℝ,(t:ℂ)*(f2 t+Q*f t)+((k+1:ℕ):ℂ)*f1 t=0)
    (h0:f 0≠0)(hEnd:f 1=0):
    let A:=∫t in (0:ℝ)..1,t^(k+1)*Complex.normSq (f t)
    let B:=∫t in (0:ℝ)..1,t^(k+1)*Complex.normSq (f1 t)
    (B:ℂ)=Q*(A:ℂ)∧0<A∧0≤B:=by
  let A:=∫t in (0:ℝ)..1,t^(k+1)*Complex.normSq (f t)
  let B:=∫t in (0:ℝ)..1,t^(k+1)*Complex.normSq (f1 t)
  have hc:Continuous f:=continuous_iff_continuousAt.mpr (fun t=>(h1 t).continuousAt)
  have hd:Continuous f1:=continuous_iff_continuousAt.mpr (fun t=>(h2 t).continuousAt)
  have hInt:IntervalIntegrable (ds k Q f f1) volume 0 1:=Continuous.intervalIntegrable (by unfold ds;fun_prop) _ _
  have H:∫t in (0:ℝ)..1,ds k Q f f1 t=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>source_flux k Q h1 h2 hODE t) hInt]
    simp [flux,hEnd,zero_pow (show k+1≠0 by omega)]
  have hEq:(fun t:ℝ=>ds k Q f f1 t)=(fun t:ℝ=>(t^(k+1)*Complex.normSq (f1 t):ℝ)-Q*(t^(k+1)*Complex.normSq (f t):ℝ)):=by funext t; unfold ds;push_cast;ring
  rw [hEq,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal] at H
  have hB:0≤B:=intervalIntegral.integral_nonneg (by norm_num) (fun t ht=>mul_nonneg (pow_nonneg ht.1 _) (Complex.normSq_nonneg _))
  have hA:0<A:=by
    apply intervalIntegral.integral_pos (by norm_num) (by fun_prop)
    · intro t ht;exact mul_nonneg (pow_nonneg ht.1.le _) (Complex.normSq_nonneg _)
    · have ho:IsOpen {t:ℝ|f t≠0}:=isOpen_compl_singleton.preimage hc
      obtain ⟨ε,hε,hs⟩:=Metric.isOpen_iff.mp ho 0 h0
      let t:=min (ε/2) (1/2)
      have ht:0<t:=lt_min (by linarith) (by norm_num)
      have ht':t≤1/2:=min_le_right _ _
      have htε:t<ε:=(min_le_left _ _).trans_lt (by linarith)
      have hn:f t≠0:=hs (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos ht];exact htε)
      exact ⟨t,⟨ht.le,by linarith⟩,mul_pos (pow_pos ht _) (Complex.normSq_pos.mpr hn)⟩
  exact ⟨sub_eq_zero.mp H,hA,hB⟩
#print axioms source_flux
#print axioms source_energy
end
end LeeYangSphereGenericEnergy
