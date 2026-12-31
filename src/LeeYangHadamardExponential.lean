import LeeYangHadamardLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set Filter Metric
open scoped Topology
namespace LeeYangHadamardExponential
noncomputable section
theorem source_deriv_zero (g:ℂ→ℂ)(hg:Differentiable ℂ g)(h0:g 0=0)(q C:ℝ)(hq:0≤q)(hC:0<C)
    (hGrowth:∀z,(g z).re≤C*(1+‖z‖)^q)(n:ℕ)(hn:q<(n:ℝ))(c:ℂ):
    iteratedDeriv n g c=0:=by
  let K:ℝ:=(n.factorial:ℝ)*2*C*(2:ℝ)^q*4^n
  have hK:0≤K:=by unfold K;positivity
  have hT:Tendsto (fun R:ℝ=>K*R^(q-(n:ℝ))) atTop (𝓝 0):=by
    have he:q-(n:ℝ)=-((n:ℝ)-q):=by ring
    rw [he]
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hn))
  have hBound:∀ᶠR:ℝ in atTop,‖iteratedDeriv n g c‖≤K*R^(q-(n:ℝ)):=by
    filter_upwards [eventually_ge_atTop (max 1 (4*‖c‖))] with R hR
    have hR1:1≤R:=(le_max_left _ _).trans hR
    have hR0:0<R:=by linarith
    have hRc:4*‖c‖≤R:=(le_max_right _ _).trans hR
    let M:=C*(1+R)^q
    have hM:0<M:=by unfold M;positivity
    have hBall:∀z∈ball (0:ℂ) R,(g z).re≤M:=by
      intro z hz
      have hnorm:‖z‖<R:=by simpa [mem_ball,dist_zero_right] using hz
      apply (hGrowth z).trans
      unfold M
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hq) hC.le
    have hSphere:∀z∈sphere c (R/4),‖g z‖≤2*M:=by
      intro z hz
      have hz':‖z-c‖=R/4:=by simpa [mem_sphere,dist_eq_norm] using hz
      have hNz:‖z‖≤R/2:=by
        have H:=norm_add_le (z-c) c
        rw [sub_add_cancel,hz'] at H
        linarith
      have hBallz:z∈ball (0:ℂ) R:=by rw [mem_ball,dist_zero_right];linarith
      have H:=Complex.borelCaratheodory_zero hM hg.differentiableOn hBall hR0 hBallz h0
      apply H.trans
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hNz hM.le]
    have HC:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (show 0<R/4 by positivity) hg.diffContOnCl hSphere
    apply HC.trans
    have hP:(1+R)^q≤(2*R)^q:=Real.rpow_le_rpow (by positivity) (by linarith) hq
    unfold M at HC
    calc
      _≤(n.factorial:ℝ)*(2*(C*(2*R)^q))/(R/4)^n:=by
        gcongr
        unfold M
        gcongr
      _=K*R^(q-(n:ℝ)):=by
        unfold K
        rw [Real.mul_rpow (by norm_num) hR0.le,Real.rpow_sub hR0,Real.rpow_natCast,div_pow]
        field_simp <;> ring
  have H:=le_of_tendsto_of_tendsto tendsto_const_nhds hT hBound
  exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
theorem source_affine (g:ℂ→ℂ)(hg:Differentiable ℂ g)(h0:g 0=0)(q C:ℝ)(hq:0≤q)(hq2:q<2)(hC:0<C)
    (hGrowth:∀z,(g z).re≤C*(1+‖z‖)^q):
    ∃a:ℂ,∀z,g z=a*z:=by
  let a:=deriv g 0
  have hD:∀z,deriv (deriv g) z=0:=by
    intro z
    have H:=source_deriv_zero g hg h0 q C hq hC hGrowth 2 (by norm_num;exact hq2) z
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using H
  have hconst:∀z,deriv g z=a:=fun z=>isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ hg.deriv.differentiableOn (fun x _=>hD x) (Set.mem_univ z) (Set.mem_univ 0)
  refine ⟨a,?_⟩
  have hd:Differentiable ℂ (fun z:ℂ=>a*z):=by fun_prop
  have hD':∀z,deriv (fun w:ℂ=>a*w) z=a:=by intro z; simp [deriv_const_mul]
  exact fun z=>isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ hg.differentiableOn hd.differentiableOn (fun x _=>(hconst x).trans (hD' x).symm) (Set.mem_univ (0:ℂ)) (by simpa using h0) (Set.mem_univ z)
theorem source_constant (g:ℂ→ℂ)(hg:Differentiable ℂ g)(h0:g 0=0)(q C:ℝ)(hq:0≤q)(hq1:q<1)(hC:0<C)
    (hGrowth:∀z,(g z).re≤C*(1+‖z‖)^q):∀z,g z=0:=by
  have hD:∀z,deriv g z=0:=by
    intro z
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using source_deriv_zero g hg h0 q C hq hC hGrowth 1 (by norm_num;exact hq1) z
  exact fun z=>(isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ hg.differentiableOn (fun x _=>hD x) (Set.mem_univ z) (Set.mem_univ (0:ℂ))).trans h0
#print axioms source_deriv_zero
#print axioms source_affine
#print axioms source_constant
end
end LeeYangHadamardExponential