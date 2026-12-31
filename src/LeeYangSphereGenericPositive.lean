import LeeYangSphereGenericODE
import LeeYangSphereGenericEnergy
open MeasureTheory Filter Set
namespace LeeYangSphereGenericPositive
open LeeYangEntirePowerDerivative LeeYangSphereGenericODE LeeYangSphereGenericEnergy
open LeeYangSphereSource LeeYangBoundedPSeries LeeYangBoundedPGrowth
noncomputable section
def f (c:ℕ→ℂ)(z:ℂ)(t:ℝ):ℂ:=series c (z*(t:ℂ)^2)
def f1(c:ℕ→ℂ)(z:ℂ)(t:ℝ):ℂ:=2*z*(t:ℂ)*series (DA c) (z*(t:ℂ)^2)
def f2(c:ℕ→ℂ)(z:ℂ)(t:ℝ):ℂ:=2*z*series (DA c) (z*(t:ℂ)^2)+4*z^2*(t:ℂ)^2*series (DA (DA c)) (z*(t:ℂ)^2)
theorem source_f1(c:ℕ→ℂ)(h:Good c)(z:ℂ)(t:ℝ):HasDerivAt (f c z) (f1 c z t) t:=by
  have H:=((source_deriv c h (z*(t:ℂ)^2)).comp (t:ℂ) (((hasDerivAt_id (t:ℂ)).pow 2).const_mul z)).comp_ofReal
  convert! H using 1
  all_goals first | rfl | (funext x;rfl) | (unfold f1;norm_num [id_eq] <;> ring)
theorem source_f2(c:ℕ→ℂ)(h:Good c)(z:ℂ)(t:ℝ):HasDerivAt (f1 c z) (f2 c z t) t:=by
  have hD:=source_f1 (DA c) (source_Dgood c h) z t
  have hT:HasDerivAt (fun x:ℝ=>2*z*(x:ℂ)) (2*z) t:=by
    simpa using (((hasDerivAt_id (t:ℂ)).const_mul (2*z)).comp_ofReal)
  have H:=hT.mul hD
  convert! H using 1
  all_goals first | rfl | (funext x;rfl) | (unfold f2 f1 f;norm_num [id_eq] <;> ring)
theorem source_ode (c:ℕ→ℂ)(h:Good c)(n:ℕ)(hn:2≤n)(R:ℝ)(hRec:∀j:ℕ,2*(j+1:ℂ)*(2*j+n)*c (j+1)+(R:ℂ)^2*c j=0)(z:ℂ)(t:ℝ):
    (t:ℂ)*(f2 c z t+(z*(R:ℂ)^2)*f c z t)+((n-1:ℕ):ℂ)*f1 c z t=0:=by
  have H:=LeeYangSphereGenericODE.source_ode c h n R hRec (z*(t:ℂ)^2)
  unfold f f1 f2
  rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  linear_combination z*(t:ℂ)*H
theorem source_positive {n:ℕ}(hn:2≤n)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](a:Fin n)(R:ℝ)(hR:0<R)(hS:sphere μ R)(z:ℂ)(hz:P (proj μ a) z=0):
    0<z.re∧z.im=0:=by
  let ν:=proj μ a
  letI:=source_proj_prob μ a
  have hB:=source_proj_bound μ a R hR.le hS
  let c:=coeff ν
  have hG:Good c:=source_good ν R hR.le hB
  have hS':series c=P ν:=source_series ν R hR.le hB
  have hf0:f c z 0≠0:=by unfold f;norm_num [hS',source_P_zero]
  have hf1:f c z 1=0:=by unfold f;simp [hS',hz,ν]
  have hN:(n-2)+1=n-1:=by omega
  obtain ⟨E,hA,hB'⟩:=source_energy (n-2) (z*(R:ℂ)^2) (source_f1 c hG z) (source_f2 c hG z)
      (fun t=>by rw [hN];exact source_ode c hG n hn R (source_recur μ a R hR.le hS) z t) hf0 hf1
  have hIm:=congrArg Complex.im E
  have hRe:=congrArg Complex.re E
  simp only [Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,zero_mul,mul_zero,zero_add,add_zero,sub_zero] at hIm hRe
  have hRS:0<R^2:=sq_pos_of_pos hR
  have hZim:z.im=0:=by
    have hProd:0=z.im*(R^2)*(∫t in (0:ℝ)..1,t^(n-2+1)*Complex.normSq (f c z t)):=by
      simpa [pow_two,Complex.mul_re,Complex.mul_im] using hIm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hProd.symm).resolve_right hA.ne')).resolve_right hRS.ne'
  have hZre:0≤z.re:=by
    have H:0≤z.re*(R^2)*(∫t in (0:ℝ)..1,t^(n-2+1)*Complex.normSq (f c z t)):=by
      have he:(∫t in (0:ℝ)..1,t^(n-2+1)*Complex.normSq (f1 c z t))=z.re*(R^2)*(∫t in (0:ℝ)..1,t^(n-2+1)*Complex.normSq (f c z t)):=by simpa [pow_two,Complex.mul_re,Complex.mul_im] using hRe
      rw [←he];exact hB'
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left H hA) hRS
  have hNZ:z≠0:=by intro he;rw [he,source_P_zero] at hz;norm_num at hz
  exact ⟨lt_of_le_of_ne hZre (fun he=>hNZ (Complex.ext he.symm hZim)),hZim⟩
#print axioms source_f1
#print axioms source_f2
#print axioms source_ode
#print axioms source_positive
end
end LeeYangSphereGenericPositive
