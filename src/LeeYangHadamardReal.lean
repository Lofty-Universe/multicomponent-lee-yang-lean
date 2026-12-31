import LeeYangHadamardProduct
import LeeYangHadamardRoots
import LeeYangHadamardGap
import Mathlib.Analysis.Complex.Trigonometric
open Set Filter Finset
open scoped Topology BigOperators
namespace LeeYangHadamardReal
open LeeYangHadamardCount LeeYangHadamardRoots LeeYangHadamardProduct LeeYangHadamardFinite
noncomputable section
theorem source_real_factors (b:ℕ→ℝ)(hb:∀n,0≤b n)(hS:Summable (fun n=>b n^2))(u:ℝ)(hu:0<u):
    let a:ℕ→ℂ:=fun n=>-(b n:ℂ)
    (P true a (u:ℂ)).im=0∧P true a (u:ℂ)≠0:=by
  let a:ℕ→ℂ:=fun n=>-(b n:ℂ)
  have hSa:Summable (fun n=>‖a n‖^(degree true)):=by simpa [a,degree,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _)] using hS
  have H:HasProdLocallyUniformlyOn (fun n z=>factor true (a n*z)) (P true a) Set.univ:=source_local true a hSa
  have HT:=H.tendstoLocallyUniformlyOn_finsetRange.tendsto_at (Set.mem_univ (u:ℂ))
  have hIm:Tendsto (fun n=>(∏i∈Finset.range n,factor true (a i*(u:ℂ))).im) atTop (𝓝 (P true a (u:ℂ)).im):=Complex.continuous_im.continuousAt.tendsto.comp HT
  have hp:∀n,(∏i∈Finset.range n,factor true (a i*(u:ℂ))).im=0:=by
    intro n
    have he:(∏i∈Finset.range n,factor true (a i*(u:ℂ)))= ((∏i∈Finset.range n,(1+b i*u)*Real.exp (-b i*u):ℝ):ℂ):=by
      rw [Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro i hi
      have haeq:a i*(u:ℂ)=((-(b i)*u:ℝ):ℂ):=by unfold a;push_cast;rfl
      rw [haeq]
      unfold factor
      simp only [if_true,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_mul]
      congr 1
      ring
    rw [he,Complex.ofReal_im]
  have hConst:(fun n=>(∏i∈Finset.range n,factor true (a i*(u:ℂ))).im)=(fun _:ℕ=>0):=funext hp
  rw [hConst] at hIm
  refine ⟨(tendsto_nhds_unique hIm tendsto_const_nhds),?_⟩
  change (∏'i:ℕ,factor true (a i*(u:ℂ)))≠0
  have hNo:∀n,factor true (a n*(u:ℂ))≠0:=by
    intro n h
    have he: a n*(u:ℂ)=1:=(source_factor_zero true _).mp h
    have he':-(b n)*u=1:=by
      change (-(b n:ℂ))*(u:ℂ)=1 at he
      exact_mod_cast he
    nlinarith [mul_nonneg (hb n) hu.le]
  have hD:=source_diff_summable true a hSa (u:ℂ)
  have h:=tprod_one_add_ne_zero_of_summable (f:=fun n=>factor true (a n*(u:ℂ))-1) (fun n=>by simpa using hNo n) hD
  simpa using h
theorem source_slope_real (f:ℂ→ℂ)(h0:0<(f 0).re)(h0i:(f 0).im=0)
    (hReal:∀u:ℝ,0<u→(f u).im=0)(d:ℂ)(b:ℕ→ℝ)(hb:∀n,0≤b n)(hS:Summable (fun n=>b n^2))
    (hEq:∀z,f z=f 0*Complex.exp (d*z)*P true (fun n=>-(b n:ℂ)) z):d.im=0:=by
  have hExp:∀u:ℝ,0<u→(Complex.exp (d*(u:ℂ))).im=0:=by
    intro u hu
    obtain ⟨hPI,hPN⟩:=source_real_factors b hb hS u hu
    have hPR:(P true (fun n=>-(b n:ℂ)) (u:ℂ)).re≠0:=by
      intro h
      exact hPN (Complex.ext h hPI)
    have H:=hReal u hu
    rw [hEq] at H
    simp only [Complex.mul_im,Complex.mul_re,h0i,hPI,zero_mul,mul_zero,zero_add,add_zero,sub_zero] at H
    exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hPR)).resolve_left h0.ne'
  by_contra hdi
  by_cases hd:0<d.im
  · let u:=Real.pi/(2*d.im)
    have hu:0<u:=by unfold u;positivity
    have H:=hExp u hu
    rw [Complex.exp_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,show d.im*u=Real.pi/2 by unfold u;field_simp,Real.sin_pi_div_two,mul_one] at H
    exact (Real.exp_ne_zero _) H
  · have hd':d.im<0:=lt_of_le_of_ne (not_lt.mp hd) hdi
    let u:=-Real.pi/(2*d.im)
    have hu:0<u:=div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) (by linarith)
    have H:=hExp u hu
    rw [Complex.exp_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,show d.im*u=-(Real.pi/2) by unfold u;field_simp,Real.sin_neg,Real.sin_pi_div_two,mul_neg,mul_one] at H
    exact (Real.exp_ne_zero _) (neg_eq_zero.mp H)
#print axioms source_real_factors
#print axioms source_slope_real
end
end LeeYangHadamardReal