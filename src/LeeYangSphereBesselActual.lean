import LeeYangSphereGenericPositive
import LeeYangHadamardFinal
import LeeYangSphereSource
open MeasureTheory Set Filter
namespace LeeYangSphereBesselActual
open LeeYangSphereSource LeeYangSphereGenericODE LeeYangSphereGenericPositive LeeYangSphereGenericMoments LeeYangBoundedPSeries LeeYangBoundedPGrowth LeeYangBoundedPMGF LeeYangWeightGrowth LeeYangEntireApprox
open LeeYangHadamardRoots LeeYangHadamardSequence LeeYangHadamardCount LeeYangHadamardSummable
noncomputable section
theorem source_product {n:ℕ}(hn:2≤n)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](a0:Fin n)(R:ℝ)(hR:0<R)(hS:sphere μ R):
    ∃b:ℕ→ℝ,(∀j,0≤b j)∧Summable b∧∀z:ℂ,P (proj μ a0) z=∏'j, (1-(b j:ℂ)*z):=by
  let ν:=proj μ a0
  letI:=source_proj_prob μ a0
  have hB:=source_proj_bound μ a0 R hR.le hS
  let f:=P ν
  have hf:Differentiable ℂ f:=fun z=>(LeeYangBoundedPSeries.source_entire ν R hR.le hB z (mem_univ _)).differentiableAt
  have h0:f 0=1:=source_P_zero ν
  have h0nz:f 0≠0:=by rw [h0];norm_num
  have hGrowth:∀z,‖f z‖≤(1:ℝ)*Real.exp (R*‖z‖^(1/2:ℝ)):=by
    intro z
    rw [one_mul,←Real.sqrt_eq_rpow]
    exact source_growth ν R hR.le hB z
  have hG:=LeeYangHadamardFinal.source_general f hf h0nz false (1/2) (3/4) (7/8) 1 R (by norm_num) (by norm_num) (by norm_num) (by norm_num [LeeYangHadamardProduct.degree]) (by decide) (by norm_num) hR hGrowth
  obtain ⟨d,hd,hEq⟩:=hG
  have hEq':∀z,f z=LeeYangHadamardProduct.P false (a (f:=f)) z:=by intro z;rw [hEq,hd rfl,h0,zero_mul,Complex.exp_zero,one_mul,one_mul]
  obtain ⟨C,hC,hCount⟩:=source_growth_count f hf h0nz (1/2) 1 R (by norm_num) (by norm_num) hR hGrowth
  have hs:=source_weighted f hf h0nz (1/2) 1 C (by norm_num) (by norm_num) hC hCount
  letI:Countable (Z f):=source_countable f hf h0nz 1 hs
  have ha:=source_summable f hf h0nz 1 hs
  have ha':Summable (fun i:I f=>‖a i‖^(LeeYangHadamardProduct.degree false)):=by simpa [LeeYangHadamardProduct.degree] using ha
  obtain ⟨t,ht,hst,hprod⟩:=source_encode false (a (f:=f)) ha'
  let b:ℕ→ℝ:=fun i=>(t i).re
  have htR:∀i,(t i).im=0∧0≤(t i).re:=by
    intro i
    rcases ht i with h|⟨j,h⟩
    · simp [h]
    · have H:=source_positive hn μ a0 R hR hS j.1.val j.1.property
      have he:j.1.val=((j.1.val.re:ℝ):ℂ):=Complex.ext rfl (by simpa using H.2)
      rw [h,a,he,←Complex.ofReal_inv]
      simp [inv_nonneg.mpr H.1.le]
  have hb:∀i,0≤b i:=fun i=>(htR i).2
  have he:∀i,t i=(b i:ℂ):=fun i=>Complex.ext rfl (by simpa using (htR i).1)
  have hsb:Summable b:=by
    have hN:(fun i=>‖t i‖^(LeeYangHadamardProduct.degree false))=b:=by
      funext i
      rw [he i]
      change ‖(b i:ℂ)‖^1=b i
      rw [pow_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb i)]
    rw [hN] at hst
    exact hst
  refine ⟨b,hb,hsb,?_⟩
  intro z
  have H:=hEq' z
  rw [←hprod z] at H
  unfold LeeYangHadamardProduct.P LeeYangHadamardProduct.factor at H
  simpa [he] using H
theorem source_Bessel : BesselSphereProduct:=by
  intro n hn a0 μ inst R hR hS
  obtain ⟨b,hb,hs,hProd⟩:=source_product hn μ a0 R hR hS
  refine ⟨b,hb,hs,?_⟩
  intro t ht
  let ν:=proj μ a0
  letI:=source_proj_prob μ a0
  have he:transform μ a0 0 (t:ℂ)=mgf ν (t:ℂ):=by
    unfold transform axis mgf ν proj
    rw [integral_map (show Measurable (fun x:Fin n→ℝ=>x a0) from measurable_pi_apply a0).aemeasurable (by fun_prop)]
    simp
  rw [he,source_mgf ν R hR.le (source_proj_bound μ a0 R hR.le hS) (source_proj_even μ a0 hS.1),hProd]
  unfold complexF
  simp only [Complex.ofReal_one,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  apply tprod_congr
  intro j
  ring
#print axioms source_product
#print axioms source_Bessel
end
end LeeYangSphereBesselActual
