import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable
open Set Filter Finset
open scoped Topology BigOperators
namespace LeeYangHadamardProduct
noncomputable section
def degree (g:Bool):ℕ:=if g then 2 else 1
def factor (g:Bool)(w:ℂ):ℂ:=if g then (1-w)*Complex.exp w else 1-w
theorem source_factor_cont (g:Bool):Differentiable ℂ (factor g):=by cases g <;> unfold factor <;> simp <;> fun_prop
theorem source_factor_error (g:Bool)(w:ℂ)(hw:‖w‖≤1):
    ‖factor g w-1‖≤3*‖w‖^(degree g):=by
  cases g
  · simp [factor,degree]; linarith [norm_nonneg w]
  · simp only [factor,degree,if_true]
    have he:(1-w)*Complex.exp w-1=(Complex.exp w-1-w)-w*(Complex.exp w-1):=by ring
    rw [he]
    calc
      _≤‖Complex.exp w-1-w‖+‖w*(Complex.exp w-1)‖:=norm_sub_le _ _
      _≤‖w‖^2+‖w‖*(2*‖w‖):=by rw [norm_mul];exact add_le_add (Complex.norm_exp_sub_one_sub_id_le hw) (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hw) (norm_nonneg _))
      _=_:=by ring
theorem source_factor_zero (g:Bool)(w:ℂ):factor g w=0 ↔ w=1:=by
  cases g <;> simp only [factor,Bool.false_eq_true,if_false,if_true,mul_eq_zero,Complex.exp_ne_zero,or_false,sub_eq_zero] <;> exact eq_comm
theorem source_factor_one (g:Bool):factor g 0=1:=by cases g<;> simp [factor]
theorem source_small (g:Bool)(a:ℂ)(R:ℝ)(hR:0<R)(h:‖a‖^(degree g)≤(R⁻¹)^(degree g)):‖a‖*R≤1:=by
  apply (le_div_iff₀ hR).mp
  rw [one_div]
  cases g
  · simpa [degree] using h
  · simp only [degree,if_true] at h
    exact (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hR.le)).mp h
variable {ι:Type*}
def P (g:Bool)(a:ι→ℂ)(z:ℂ):ℂ:=∏' i,factor g (a i*z)
theorem source_local (g:Bool)(a:ι→ℂ)(ha:Summable (fun i=>‖a i‖^(degree g))):
    HasProdLocallyUniformlyOn (fun i z=>factor g (a i*z)) (P g a) Set.univ:=by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R,hR⟩:=hK.isBounded.exists_norm_le
  let R':=max R 1
  have hR':0<R':=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let f:ι→ℂ→ℂ:=fun i z=>factor g (a i*z)-1
  let u:ι→ℝ:=fun i=>3*(R'^(degree g))*‖a i‖^(degree g)
  have hu:Summable u:=ha.mul_left _
  have hsmall:∀ᶠ i in cofinite,‖a i‖^(degree g)≤(R'⁻¹)^(degree g):=
    ha.tendsto_cofinite_zero.eventually_le_const (by positivity)
  have hBound:∀ᶠ i in cofinite,∀z∈K,‖f i z‖≤u i:=by
    filter_upwards [hsmall] with i hi
    intro z hz
    have hz':‖z‖≤R':=(hR z hz).trans (le_max_left _ _)
    have h1:‖a i*z‖≤1:=by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans (source_small g (a i) R' hR' hi)
    have H:=source_factor_error g (a i*z) h1
    change ‖f i z‖≤_
    apply H.trans
    unfold u
    rw [norm_mul,mul_pow]
    calc
      _≤3*(‖a i‖^(degree g)*R'^(degree g)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity)) (by norm_num)
      _=_:=by ring
  have hcts:∀i,ContinuousOn (f i) K:=fun i=>(((source_factor_cont g).comp (by fun_prop : Differentiable ℂ (fun z:ℂ=>a i*z))).sub (differentiable_const _)).continuous.continuousOn
  have H:=hu.hasProdUniformlyOn_one_add hK hBound hcts
  have he:(fun i z=>1+f i z)=(fun i z=>factor g (a i*z)):=by funext i z;unfold f;ring
  rw [he] at H
  -- rewrite the limit too, using the same pointwise factor equality
  convert H using 1
  funext z
  unfold P f
  congr 1
  funext i
  ring
theorem source_entire (g:Bool)(a:ι→ℂ)(ha:Summable (fun i=>‖a i‖^(degree g))):Differentiable ℂ (P g a):=by
  have H:=source_local g a ha
  change TendstoLocallyUniformlyOn (fun s:Finset ι=>fun z=>∏i∈s,factor g (a i*z)) (P g a) atTop Set.univ at H
  apply differentiableOn_univ.mp
  apply H.differentiableOn _ isOpen_univ
  exact Eventually.of_forall (fun s=>by apply Differentiable.differentiableOn;exact Differentiable.fun_finset_prod (fun i _=>(source_factor_cont g).comp (by fun_prop)))
theorem source_diff_summable (g:Bool)(a:ι→ℂ)(ha:Summable (fun i=>‖a i‖^(degree g)))(z:ℂ):
    Summable (fun i=>‖factor g (a i*z)-1‖):=by
  let R:=max 1 ‖z‖
  have hR:0<R:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply (ha.mul_left (3*R^(degree g))).of_norm_bounded_eventually
  filter_upwards [ha.tendsto_cofinite_zero.eventually_le_const (show 0<(R⁻¹)^(degree g) by positivity)] with i hi
  have h1:‖a i*z‖≤1:=by rw [norm_mul];exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)).trans (source_small g (a i) R hR hi)
  have H:=source_factor_error g (a i*z) h1
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  apply H.trans
  rw [norm_mul,mul_pow]
  calc
    _≤3*(‖a i‖^(degree g)*R^(degree g)):=by gcongr;exact le_max_right _ _
    _=_:=by ring
#print axioms source_factor_error
#print axioms source_local
#print axioms source_entire
#print axioms source_diff_summable
end
end LeeYangHadamardProduct