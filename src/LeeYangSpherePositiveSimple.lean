import LeeYangSphereEnergy
import LeeYangSphereRealEnergy
open MeasureTheory Set
namespace LeeYangSpherePositiveSimple
open LeeYangShellActualSphere LeeYangShellFreeFunction LeeYangSphereSliceMoments
open LeeYangSphereComplexActual LeeYangSphereCosActual LeeYangShellActualAnalytic LeeYangBoundedPSeries LeeYangBoundedPGrowth
noncomputable section
theorem source_G0(m:ℕ):G m 0=1:=by
 letI:=LeeYangSphereProjectionLaw.source_unit_prob (k m)
 rw [source_G_P,source_P_zero]
theorem source_positive (m:ℕ)(hm:1000000≤m)(z:ℂ)(hz:G m z=0):
 0<z.re∧z.im=0:=by
 let w:=root z
 have hw:w^2=z:=source_root z
 have he:=source_G_complex m hm w
 rw [hw,hz] at he
 have hJ:LeeYangSphereComplexODE.J (k m) w=0:=by
   have hI:((I (k m) 0:ℝ):ℂ)≠0:=by exact_mod_cast (source_pos (k m)).ne'
   exact (div_eq_zero_iff.mp he.symm).resolve_right hI
 have hF:LeeYangSphereEnergy.f (k m) w 1=0:=by simpa [LeeYangSphereEnergy.f] using hJ
 obtain ⟨H,hA,hB⟩:=LeeYangSphereEnergy.source_energy (k m) w hF
 rw [hw] at H
 have hIm:=congrArg Complex.im H
 have hRe:=congrArg Complex.re H
 simp only [Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,zero_mul,zero_add,mul_zero,add_zero,sub_zero] at hIm hRe
 have hZim:z.im=0:=by nlinarith [hIm,hA]
 have hZre:0≤z.re:=by nlinarith [hRe,hA,hB]
 have hNZ:z≠0:=by intro h;rw [h,source_G0] at hz;norm_num at hz
 refine ⟨lt_of_le_of_ne hZre (fun h=>hNZ (Complex.ext h.symm hZim)),hZim⟩
theorem source_real_diff (m:ℕ):Differentiable ℝ (fun x:ℝ=>(G m (x:ℂ)).re):=by
 have hG:Differentiable ℂ (G m):=fun z=>(source_G_entire m z (mem_univ _)).differentiableAt
 exact (Complex.reCLM.differentiable.comp ((hG.restrictScalars ℝ).comp Complex.ofRealCLM.differentiable))
theorem source_simple(m:ℕ)(hm:1000000≤m)(z:ℝ)(hz:0<z)(hroot:(G m (z:ℂ)).re=0):
 deriv (fun x:ℝ=>(G m (x:ℂ)).re) z≠0:=by
 let w:=Real.sqrt z
 have hw:0<w:=Real.sqrt_pos.2 hz
 have hws:w^2=z:=Real.sq_sqrt hz.le
 have hEq:(G m ((w:ℂ)^2)).re=LeeYangSphereCosODE.J (k m) w/I (k m) 0:=source_G_cos m hm w
 rw [←Complex.ofReal_pow,hws,hroot] at hEq
 have hJ:LeeYangSphereCosODE.J (k m) w=0:=(div_eq_zero_iff.mp hEq.symm).resolve_right (source_pos _).ne'
 have hf:LeeYangSphereRealEnergy.f (k m) w 1=0:=by simpa [LeeYangSphereRealEnergy.f] using hJ
 have hS:=LeeYangSphereRealEnergy.source_simple (k m) w hw hf
 have h1:LeeYangSphereCosODE.J1 (k m) w≠0:=by
   intro h
   simp [LeeYangSphereRealEnergy.f1,h] at hS
 let g:=fun x:ℝ=>(G m (x:ℂ)).re
 have hg:∀t:ℝ,g (t^2)=LeeYangSphereCosODE.J (k m) t/I (k m) 0:=by intro t;unfold g;rw [Complex.ofReal_pow];exact source_G_cos m hm t
 have hD:HasDerivAt (fun t:ℝ=>g (t^2)) (deriv g z*(2*w)) w:=by
   have hp:HasDerivAt (fun t:ℝ=>t^2) (2*w) w:=by
     convert! (hasDerivAt_id w).pow 2 using 1 <;> norm_num [id_eq]
   have hgz:HasDerivAt g (deriv g z) (w^2):=by rw [hws];exact (source_real_diff m z).hasDerivAt
   exact hgz.comp (h:=fun t:ℝ=>t^2) w hp
 have hD2:HasDerivAt (fun t:ℝ=>g (t^2)) (LeeYangSphereCosODE.J1 (k m) w/I (k m) 0) w:=by
   rw [funext hg]
   exact (LeeYangSphereCosODE.source_deriv (k m) w).div_const _
 intro h
 have H:=hD.unique hD2
 rw [show deriv g z=0 from h,zero_mul] at H
 exact h1 ((div_eq_zero_iff.mp H.symm).resolve_right (source_pos _).ne')
#print axioms source_positive
#print axioms source_simple
end
end LeeYangSpherePositiveSimple
