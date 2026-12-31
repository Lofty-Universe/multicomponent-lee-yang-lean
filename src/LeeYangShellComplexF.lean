import LeeYangShellProduct
open Set MeasureTheory
namespace LeeYangShellComplexF
noncomputable section
open LeeYangShellProduct LeeYangShellRatio LeeYangShellWeightsExact LeeYangShellMass

def Fc (L m:ℝ)(G:ℂ→ℂ)(z:ℂ):ℂ :=
 (G z+(∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*z)))/((1+∫u in 0..m,p L u):ℝ)

theorem source_real_eq (ξ:ℕ→ℝ)(G:ℂ→ℂ)(hξ:∀i,0<ξ i)(hG:Product ξ G)(z:ℝ):
 G (z:ℂ)=((G (z:ℂ)).re:ℂ):=by
 apply Complex.ext
 · simp
 · simpa using source_real ξ G hξ hG z

theorem source_real_transfer (L m:ℝ)(ξ:ℕ→ℝ)(G:ℂ→ℂ)(hξ:∀i,0<ξ i)(hG:Product ξ G)(z:ℝ):
 Fc L m G (z:ℂ)=(F L m (fun z=>(G (z:ℂ)).re) z:ℂ):=by
 have he: (fun u=> (p L u:ℂ)*G ((r L u)^2*(z:ℂ)))=
   (fun u=>((p L u*(G ((r L u)^2*z:ℝ)).re:ℝ):ℂ)):=by
   funext u
   push_cast
   congr 1
   rw [←Complex.ofReal_pow,←Complex.ofReal_mul]
   exact source_real_eq ξ G hξ hG ((r L u)^2*z)
 unfold Fc F
 rw [he,intervalIntegral.integral_ofReal]
 push_cast
 rw [source_real_eq ξ G hξ hG z]
 simp only [Complex.ofReal_re]

theorem source_p_nonneg (L m:ℝ)(hL:0<L)(hmL:m<L)(u:ℝ)(hu:u∈Icc 0 m):
 0≤p L u:=by
 unfold p
 have hr:0<r L u:=by unfold r;exact sub_pos.mpr ((div_lt_one hL).mpr (hu.2.trans_lt hmL))
 positivity

theorem source_r01 (L m:ℝ)(hL:0<L)(hmL:m<L)(u:ℝ)(hu:u∈Icc 0 m):
 0≤r L u∧r L u≤1:=by
 unfold r
 exact ⟨sub_nonneg.mpr ((div_le_one hL).mpr (hu.2.trans hmL.le)),sub_le_self _ (div_nonneg hu.1 hL.le)⟩

theorem source_nonzero (L m:ℝ)(ξ:ℕ→ℝ)(G:ℂ→ℂ)(hL:10≤L)(hm:0≤m)(hmL:m<L)
 (hξ:∀i,0<ξ i)(hG:Product ξ G)(hc:Continuous G)(z:ℂ)(hz:z.re≤0):
 Fc L m G z≠0:=by
 have hL0:0<L:=by linarith
 obtain ⟨hI0,hI1,hI2⟩:=source_mass L m hL hm hmL
 have hr:Continuous (r L):=continuous_iff_continuousAt.mpr fun u=>(rDeriv L u).continuousAt
 have hpc:Continuous (p L):=by unfold p; fun_prop
 have hf:Continuous (fun u:ℝ=>(p L u:ℂ)*G ((r L u)^2*z)):=by
   fun_prop
 have hb:‖∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*z)‖≤(∫u in 0..m,p L u)*‖G z‖:=by
   calc
     _≤∫u in 0..m,‖(p L u:ℂ)*G ((r L u)^2*z)‖:=intervalIntegral.norm_integral_le_integral_norm hm
     _≤∫u in 0..m,p L u*‖G z‖:=by
       apply intervalIntegral.integral_mono_on hm (hf.norm.intervalIntegrable _ _) ((hpc.mul continuous_const).intervalIntegrable _ _)
       intro u hu
       have huR:=source_r01 L m hL0 hmL u hu
       rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (source_p_nonneg L m hL0 hmL u hu)]
       exact mul_le_mul_of_nonneg_left (by simpa only [Complex.ofReal_pow] using source_left_norm ξ G hξ hG z hz _ huR.1 huR.2) (source_p_nonneg L m hL0 hmL u hu)
     _=_:=intervalIntegral.integral_mul_const _ _
 have hG0:0<‖G z‖:=by linarith [source_left_nonzero ξ G hξ hG z hz]
 have hi:‖∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*z)‖<‖G z‖:=hb.trans_lt (mul_lt_of_lt_one_left hG0 (hI1.trans_lt hI2))
 have hden:((1+∫u in 0..m,p L u:ℝ):ℂ)≠0:=by exact_mod_cast (show 1+∫u in 0..m,p L u≠0 by positivity)
 unfold Fc
 apply div_ne_zero _ hden
 intro he
 have h:=add_eq_zero_iff_eq_neg.mp he
 have hnorm:‖G z‖=‖∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*z)‖:=by rw [h,norm_neg]
 linarith

theorem source_negative (L m:ℝ)(ξ:ℕ→ℝ)(G:ℂ→ℂ)(hL:10≤L)(hm:0≤m)(hmL:m<L)
 (hξ:∀i,0<ξ i)(hG:Product ξ G)(hc:Continuous G)(t:ℝ)(ht:0≤t):
 0<(Fc L m G (-(t:ℂ))).re∧(Fc L m G (-(t:ℂ))).re≤(G (-(t:ℂ))).re:=by
 have hL0:0<L:=by linarith
 let g:ℝ→ℝ:=fun x=>(G (x:ℂ)).re
 have hgc:Continuous g:=Complex.continuous_re.comp (hc.comp Complex.continuous_ofReal)
 have hr:Continuous (r L):=continuous_iff_continuousAt.mpr fun u=>(rDeriv L u).continuousAt
 have hpc:Continuous (p L):=by unfold p; fun_prop
 have htG:1≤g (-t):=by simpa [g] using source_real_neg ξ G hξ hG t ht
 have hBounds(u:ℝ)(hu:u∈Icc 0 m):1≤g ((r L u)^2*(-t))∧g ((r L u)^2*(-t))≤g (-t):=by
   have hneg:0≤(r L u)^2*t:=by positivity
   have hA:1≤g ((r L u)^2*(-t)):=by simpa [g, mul_neg] using source_real_neg ξ G hξ hG _ hneg
   have huR:=source_r01 L m hL0 hmL u hu
   have hN:=source_left_norm ξ G hξ hG (-(t:ℂ)) (by simp;linarith) _ huR.1 huR.2
   have heG (x:ℝ)(hx:0≤g x):‖G (x:ℂ)‖=g x:=by
     rw [source_real_eq ξ G hξ hG x,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
   have he1:‖G ((r L u)^2*(-(t:ℂ)))‖=g ((r L u)^2*(-t)):=by
     rw [←Complex.ofReal_neg,←Complex.ofReal_pow,←Complex.ofReal_mul]
     exact heG _ (by linarith)
   have he2:‖G (-(t:ℂ))‖=g (-t):=by rw [←Complex.ofReal_neg];exact heG _ (by linarith)
   simp only [Complex.ofReal_pow] at hN
   rw [he1,he2] at hN
   exact ⟨hA,hN⟩
 have hi:Continuous (fun u:ℝ=>p L u*g ((r L u)^2*(-t))):=by fun_prop
 have hk0:0≤∫u in 0..m,p L u:= (source_mass L m hL hm hmL).1
 have hI0:0≤∫u in 0..m,p L u*g ((r L u)^2*(-t)):=by
   apply intervalIntegral.integral_nonneg hm
   intro u hu
   exact mul_nonneg (source_p_nonneg L m hL0 hmL u hu) (by linarith [(hBounds u hu).1])
 have hI1:(∫u in 0..m,p L u*g ((r L u)^2*(-t)))≤(∫u in 0..m,p L u)*g (-t):=by
   rw [←intervalIntegral.integral_mul_const]
   apply intervalIntegral.integral_mono_on hm (hi.intervalIntegrable _ _) ((hpc.mul continuous_const).intervalIntegrable _ _)
   intro u hu
   exact mul_le_mul_of_nonneg_left (hBounds u hu).2 (source_p_nonneg L m hL0 hmL u hu)
 rw [←Complex.ofReal_neg,source_real_transfer L m ξ G hξ hG (-t),Complex.ofReal_re]
 change 0<F L m g (-t)∧F L m g (-t)≤g (-t)
 unfold F
 have hden:0<1+∫u in 0..m,p L u:=by positivity
 refine ⟨div_pos (by linarith) hden, (div_le_iff₀ hden).mpr ?_⟩
 linarith [hI1]
#print axioms source_real_transfer
#print axioms source_nonzero
#print axioms source_negative
end
end LeeYangShellComplexF
