import LeeYangSphereUniform
import LeeYangSphereFirstZero
open MeasureTheory Set Finset
namespace LeeYangSharpField
open LeeYangSphereUniform LeeYangSphereFirstZero LeeYangSphereGenericODE LeeYangSphereSource
open LeeYangWeightGrowth LeeYangWeightTransform LeeYangEvenSeries LeeYangIdentityPositive LeeYangRadialTransform LeeYangRadialDirection LeeYangBoundedPSeries LeeYangBoundedPMGF
noncomputable section
def first {n:ℕ}(hn:2≤n):Fin n:=⟨0,by omega⟩
def second {n:ℕ}(hn:2≤n):Fin n:=⟨1,hn⟩
theorem source_distinct {n:ℕ}(hn:2≤n):first hn≠second hn:=by intro h;have H:=congrArg Fin.val h;norm_num [first,second] at H
theorem source_b (θ:ℝ)(hθ:0≤θ)(hθ':θ<1):∃b:ℝ,1<b∧θ*b<1:=by
  refine ⟨1+(1-θ)/2,by linarith,?_⟩
  nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθ'.le),sq_nonneg (1-θ)]
theorem source_phiP {n:ℕ}(hn:2≤n)(μ:Measure (Fin n→ℝ))[IsProbabilityMeasure μ](a0:Fin n)(R:ℝ)(hR:0<R)(hS:LeeYangSphereSource.sphere μ R)(h:Fin n→ℂ):
    phi μ 0 h=P (proj μ a0) (-(LeeYangSignMajorant.q h)):=by
  have hMom:=LeeYangSphereSource.source_moment μ R 1 hS
  let ν:=proj μ a0
  letI:=source_proj_prob μ a0
  have hB:=source_proj_bound μ a0 R hR.le hS
  have hEven:=source_even μ hS.1
  have h1:Differentiable ℂ (F μ a0 0):=LeeYangEvenSeries.source_entire μ 1 0 zero_lt_one le_rfl hMom a0
  have hP:Differentiable ℂ (P ν):=fun z=>(LeeYangBoundedPSeries.source_entire ν R hR.le hB z (mem_univ _)).differentiableAt
  have h2:Differentiable ℂ (fun z=>P ν (-z)):=hP.comp differentiable_neg
  have hReal (u:ℝ)(hu:0<u):F μ a0 0 (u:ℂ)=P ν (-(u:ℂ)):=by
    have ht:((Real.sqrt u):ℂ)^2=(u:ℂ):=by rw [←Complex.ofReal_pow,Real.sq_sqrt hu.le]
    have hE:=LeeYangAxisSeries.source_axis_series μ hEven 1 0 zero_lt_one le_rfl hMom a0 (Real.sqrt u:ℂ)
    rw [ht] at hE
    have he:transform μ a0 0 (Real.sqrt u:ℂ)=mgf ν (Real.sqrt u:ℂ):=by
      unfold transform axis mgf ν proj
      rw [integral_map (show Measurable (fun x:Fin n→ℝ=>x a0) from measurable_pi_apply a0).aemeasurable (by fun_prop)]
      simp
    rw [he,source_mgf ν R hR.le hB (source_proj_even μ a0 hS.1),ht] at hE
    exact hE
  rw [source_phi μ hS.1 1 0 zero_lt_one le_rfl hMom a0 h,source_identity _ _ h1 h2 hReal]
theorem source_field_sharp (n:ℕ)(hn:2≤n)(θ:ℝ)(hθ:0≤θ)(hθ':θ<1):
    ∃h:Fin n→ℂ, θ*Real.sqrt (∑i∈univ.erase (first hn), (h i).im^2)<(h (first hn)).re ∧ phi (σ n) 0 h=0:=by
  letI:NeZero n:=⟨by omega⟩
  letI:=source_prob n
  let a:=first hn
  let d:=second hn
  have had:a≠d:=source_distinct hn
  obtain ⟨b,hb,hθb⟩:=source_b θ hθ hθ'
  obtain ⟨z,hz,hRoot⟩:=source_exists hn (σ n) a 1 (by norm_num) (source_sphere n)
  let s:=Real.sqrt (z/(b^2-1))
  have hD:0<b^2-1:=by nlinarith
  have hs:0<s:=Real.sqrt_pos.mpr (div_pos hz hD)
  have hs2:s^2*(b^2-1)=z:=by unfold s;rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hD.ne']
  let h:Fin n→ℂ:=Pi.single a (s:ℂ)+Pi.single d (Complex.I*(b*s:ℝ))
  have ha:h a=(s:ℂ):=by simp [h,had]
  have hd:h d=Complex.I*(b*s:ℝ):=by simp [h,had,Ne.symm had]
  have hRest:∀i,i≠a→i≠d→h i=0:=fun i hi hi'=>by simp [h,Pi.single_apply,hi,hi']
  have hNorm:(∑i∈univ.erase a, (h i).im^2)=(b*s)^2:=by
    rw [sum_eq_single d]
    · rw [hd];simp [Complex.mul_im]
    · intro i hi hne
      rw [hRest i (mem_erase.mp hi).1 hne];simp
    · intro hn'
      exact (hn' (mem_erase.mpr ⟨Ne.symm had,mem_univ _⟩)).elim
  have hq:LeeYangSignMajorant.q h=-(z:ℂ):=by
    unfold LeeYangSignMajorant.q
    rw [←sum_erase_add _ _ (mem_univ a)]
    have hSum:(∑i∈univ.erase a,h i^2)=h d^2:=by
      rw [sum_eq_single d]
      · intro i hi hne;rw [hRest i (mem_erase.mp hi).1 hne];norm_num
      · intro hn';exact (hn' (mem_erase.mpr ⟨Ne.symm had,mem_univ _⟩)).elim
    rw [hSum,ha,hd,mul_pow,Complex.I_sq]
    push_cast
    have H:=congrArg (fun x:ℝ=>(x:ℂ)) hs2
    push_cast at H
    linear_combination -H
  refine ⟨h,?_,?_⟩
  · change θ*Real.sqrt (∑i∈univ.erase a,(h i).im^2)<(h a).re
    rw [hNorm,Real.sqrt_sq (by positivity),ha,Complex.ofReal_re]
    nlinarith
  · rw [source_phiP hn (σ n) a 1 (by norm_num) (source_sphere n),hq,neg_neg]
    exact hRoot
#print axioms source_phiP
#print axioms source_field_sharp
end
end LeeYangSharpField
