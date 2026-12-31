import LeeYangHadamardCorrect
import LeeYangHadamardReal
import LeeYangShellGeneralHadamard
import LeeYangHadamardSequence
import LeeYangHadamardSummable
open Set Filter Finset
open scoped Topology BigOperators
namespace LeeYangHadamardClose
open LeeYangHadamardCorrect LeeYangHadamardProduct LeeYangHadamardRoots LeeYangHadamardSequence LeeYangHadamardFinite LeeYangHadamardReal
theorem source_order_one_of_general (hGeneral:∀ (f:ℂ→ℂ),Differentiable ℂ f→f 0≠0→∀(g:Bool)(α q Q K B:ℝ),0<α→α<q→q<Q→Q<(degree g:ℝ)→(g=true→1≤q)→0<K→0<B→(∀z,‖f z‖≤K*Real.exp (B*‖z‖^α))→∃d:ℂ,(g=false→d=0)∧∀z,f z=f 0*Complex.exp (d*z)*P g (a (f:=f)) z) : CorrectOrderOneFactorization:=by
  intro f hf hf0 hf0I hZeros hReal hType
  obtain ⟨K,B,hK,hB,hGrowth⟩:=hType
  have h0:f 0≠0:=by intro h;rw [h,Complex.zero_re] at hf0;linarith
  have hType':∀z,‖f z‖≤K*Real.exp (B*‖z‖^(1:ℝ)):=fun z=>by simpa [Real.rpow_one] using hGrowth z
  have hG:=hGeneral f hf h0 true 1 (5/4) (3/2) K B (by norm_num) (by norm_num) (by norm_num) (by norm_num [degree]) (by intro;norm_num) hK hB hType'
  obtain ⟨d,_,hEq⟩:=hG
  obtain ⟨C,hC,hCount⟩:=LeeYangHadamardCount.source_growth_count f hf h0 1 K B (by norm_num) hK hB hType'
  have hS:=LeeYangHadamardSummable.source_weighted f hf h0 1 2 C (by norm_num) (by norm_num) hC hCount
  letI:Countable (Z f):=source_countable f hf h0 2 hS
  have hSroot:Summable (fun i:I f=>‖a i‖^(degree true)):=by simpa [degree,Real.rpow_two] using source_summable f hf h0 2 hS
  obtain ⟨t,ht,htS,htEq⟩:=source_encode true (a (f:=f)) hSroot
  let b:ℕ→ℝ:=fun n=>-(t n).re
  have htReal:∀n,(t n).im=0∧(t n).re≤0:=by
    intro n
    rcases ht n with h|⟨i,h⟩
    · simp [h]
    · rw [h]
      have hZ:=hZeros _ i.1.property
      have he:i.1.val=(i.1.val.re:ℂ):=Complex.ext (by simp) (by simpa using hZ.1)
      unfold a
      rw [he,←Complex.ofReal_inv]
      exact ⟨by simp,by simpa using (inv_nonpos.mpr hZ.2.le)⟩
  have hb:∀n,0≤b n:=fun n=>neg_nonneg.mpr (htReal n).2
  have htEq':t=(fun n=>-(b n:ℂ)):=by
    funext n
    apply Complex.ext
    · simp [b]
    · simp [b,(htReal n).1]
  have hbS:Summable (fun n=>b n^2):=by
    rw [htEq'] at htS
    have hNorm:∀n,‖(-(b n:ℂ))‖=b n:=fun n=>by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb n)]
    simpa only [degree,if_true,hNorm] using htS
  have hEq':∀z,f z=f 0*Complex.exp (d*z)*P true (fun n=>-(b n:ℂ)) z:=by
    intro z
    rw [←htEq',htEq,hEq]
  have hd:d.im=0:=source_slope_real f hf0 hf0I hReal d b hb hbS hEq'
  let d':ℝ:=d.re
  have hd':d=(d':ℂ):=Complex.ext (by simp [d']) (by simpa using hd)
  have hf0':f 0=((f 0).re:ℂ):=Complex.ext (by simp) (by simpa using hf0I)
  let a':ℕ→ℂ:=fun n=>-(b n:ℂ)
  have hSa':Summable (fun i=>‖a' i‖^(degree true)):=by
    have hNorm:∀i,‖a' i‖=b i:=fun i=>by unfold a';rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb i)]
    simpa only [degree,if_true,hNorm] using hbS
  have hProd: TendstoLocallyUniformlyOn (fun n z=>∏i∈range n,factor true (a' i*z)) (P true a') atTop Set.univ:=(source_local true a' hSa').tendstoLocallyUniformlyOn_finsetRange
  let c:ℂ→ℂ:=fun z=>(f 0)*Complex.exp ((d':ℂ)*z)
  have hc:Continuous c:=by unfold c;fun_prop
  have hConst:TendstoLocallyUniformlyOn (fun _ :ℕ=>c) c atTop Set.univ:=by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun n x hx=>by simpa using hε)
  have H:=hConst.mul₀ hProd hc.continuousOn (source_entire true a' hSa').continuous.continuousOn
  have he:(fun n z=>c z*∏i∈range n,factor true (a' i*z))=canon (f 0).re d' b:=by
    funext n z
    unfold c a' canon gen factor
    rw [show f 0=((f 0).re:ℂ) from hf0']
    simp
  have hLim:(fun z=>c z*P true a' z)=f:=by
    funext z
    unfold c
    rw [←hd',←hEq']
  refine ⟨d',b,hb,?_⟩
  apply tendstoLocallyUniformlyOn_univ.mp
  convert H using 1
  · exact he.symm
  · exact hLim.symm
theorem source_order_half_of_general (hGeneral:∀ (f:ℂ→ℂ),Differentiable ℂ f→f 0≠0→∀(g:Bool)(α q Q K B:ℝ),0<α→α<q→q<Q→Q<(degree g:ℝ)→(g=true→1≤q)→0<K→0<B→(∀z,‖f z‖≤K*Real.exp (B*‖z‖^α))→∃d:ℂ,(g=false→d=0)∧∀z,f z=f 0*Complex.exp (d*z)*P g (a (f:=f)) z) : LeeYangShellGeneralHadamard.OrderHalfInfiniteFactorization:=by
  intro f hf h0 hG hInf
  have h0':f 0≠0:=by rw [h0];norm_num
  have hG':∀z,‖f z‖≤(1:ℝ)*Real.exp (1*‖z‖^((1:ℝ)/2)):=fun z=>by simpa [Real.sqrt_eq_rpow] using hG z
  obtain ⟨d,hd,hEq⟩:=hGeneral f hf h0' false (1/2) (5/8) (3/4) 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [degree]) (by simp) (by norm_num) (by norm_num) hG'
  have hd':d=0:=hd rfl
  obtain ⟨C,hC,hCount⟩:=LeeYangHadamardCount.source_growth_count f hf h0' (1/2) 1 1 (by norm_num) (by norm_num) (by norm_num) hG'
  have hS:=LeeYangHadamardSummable.source_weighted f hf h0' (1/2) 1 C (by norm_num) (by norm_num) hC hCount
  have hCountable:=source_countable f hf h0' 1 hS
  have hSroot:Summable (fun i:I f=>‖a i‖^(degree false)):=by simpa [degree,Real.rpow_one] using source_summable f hf h0' 1 hS
  obtain ⟨q,hq,hq',hLim⟩:=source_infinite_seq f hf h0' hInf hCountable hSroot
  refine ⟨q,?_,hq,hq'⟩
  intro z
  have H:=hEq z
  rw [hd',zero_mul,Complex.exp_zero,h0,one_mul,one_mul] at H
  rw [H]
  exact hLim z
#print axioms source_order_one_of_general
#print axioms source_order_half_of_general
end LeeYangHadamardClose