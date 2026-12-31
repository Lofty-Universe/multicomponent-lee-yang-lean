import LeeYangHadamardCircle
import Mathlib.Analysis.Complex.AbsMax
open Set Metric Filter
open scoped Topology
namespace LeeYangHadamardGrowth
open LeeYangHadamardProduct LeeYangHadamardCircle
noncomputable section
variable {ι:Type*}
theorem source_grow (g:Bool)(a:ι→ℂ)(q Q α K B:ℝ)(hα:0<α)(hq:α<q)(hQ:q<Q)
    (hqD:q≤(degree g:ℝ))(hg:g=true→1≤q)(hK:0<K)(hB:0<B)
    (ha:Summable (fun i=>‖a i‖^q))(haD:Summable (fun i=>‖a i‖^(degree g)))
    (F G:ℂ→ℂ)(hG:Differentiable ℂ G)(hEq:∀z,F z=G z*P g a z)
    (hF:∀z:ℂ,‖F z‖≤K*Real.exp (B*‖z‖^α)):
    ∃C:ℝ,0<C∧∀z,‖G z‖≤Real.exp (C*(1+‖z‖)^Q):=by
  let A:=∑'i,‖a i‖^q
  have hA:0≤A:=tsum_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)
  have hq0:0<q:=hα.trans hq
  have hQ0:0<Q:=hq0.trans hQ
  let ε:ℝ:=(Q-q)/q
  have hε:0<ε:=div_pos (sub_pos.mpr hQ) hq0
  let D0:ℝ:=12*(1+A*(4:ℝ)^q)
  have hD0:0<D0:=by unfold D0;positivity
  let D1:ℝ:=D0^ε/ε
  have hD1:0<D1:=by unfold D1;positivity
  let D2:ℝ:=2+(2:ℝ)^q*(D1+1)
  have hD2:0<D2:=by unfold D2;positivity
  let C:ℝ:=|Real.log K|+B*(2:ℝ)^α+D2*(2:ℝ)^q*A+1
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro x
  let T:=1+‖x‖
  have hT:1≤T:=by unfold T;linarith [norm_nonneg x]
  have hT0:0<T:=by linarith
  have hTq:1≤T^q:=Real.one_le_rpow hT hq0.le
  have hTQ:1≤T^Q:=Real.one_le_rpow hT hQ0.le
  have hTε:1≤T^(Q-q):=Real.one_le_rpow hT (sub_nonneg.mpr hQ.le)
  have hL:Real.log (12*(1+A*(4*T)^q))≤D1*T^(Q-q):=by
    have hBnd:12*(1+A*(4*T)^q)≤D0*T^q:=by
      unfold D0
      rw [Real.mul_rpow (by norm_num) hT0.le]
      nlinarith
    calc
      _≤Real.log (D0*T^q):=Real.log_le_log (by positivity) hBnd
      _≤(D0*T^q)^ε/ε:=Real.log_le_rpow_div (by positivity) hε
      _=D1*T^(Q-q):=by
        unfold D1
        rw [Real.mul_rpow hD0.le (Real.rpow_nonneg hT0.le _),←Real.rpow_mul hT0.le,show q*ε=Q-q by unfold ε;field_simp]
        ring
  have hD:2+(2:ℝ)^q*(Real.log (12*(1+A*(4*T)^q))+1)≤D2*T^(Q-q):=by
    unfold D2
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0≤(2:ℝ)^q by positivity),mul_le_mul_of_nonneg_left hTε (show 0≤(2:ℝ)^q by positivity)]
  obtain ⟨R,hR,hR',hLower⟩:=source_circle g a q hq0 hqD hg ha haD T hT
  have hR0:0<R:=hT0.trans_le hR
  have hRq:R^q≤(2:ℝ)^q*T^q:=(Real.rpow_le_rpow hR0.le hR' hq0.le).trans_eq (Real.mul_rpow (by norm_num) hT0.le)
  have hRα:R^α≤(2:ℝ)^α*T^Q:=(Real.rpow_le_rpow hR0.le hR' hα.le).trans (by rw [Real.mul_rpow (by norm_num) hT0.le];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (hq.le.trans hQ.le)) (by positivity))
  have hbound:∀z∈sphere (0:ℂ) R,‖G z‖≤Real.exp (C*T^Q):=by
    intro z hz
    have hz':‖z‖=R:=by simpa [mem_sphere,dist_zero_right] using hz
    have hLower':Real.exp (-(2+(2:ℝ)^q*(Real.log (12*(1+A*(4*T)^q))+1))*R^q*A)≤‖P g a z‖:=hLower z hz'
    let U:= (2+(2:ℝ)^q*(Real.log (12*(1+A*(4*T)^q))+1))*R^q*A
    have hLog0:0≤Real.log (12*(1+A*(4*T)^q)):=Real.log_nonneg (by nlinarith [mul_nonneg hA (Real.rpow_nonneg (show 0≤4*T by positivity) q)])
    have hU:U≤D2*(2:ℝ)^q*A*T^Q:=by
      unfold U
      calc
        _≤D2*T^(Q-q)*((2:ℝ)^q*T^q)*A:=by gcongr
        _=_:=by rw [show D2*T^(Q-q)*((2:ℝ)^q*T^q)*A=D2*(2:ℝ)^q*A*(T^(Q-q)*T^q) by ring,←Real.rpow_add hT0,sub_add_cancel]
    have hprod:=hF z
    rw [hEq,norm_mul,hz'] at hprod
    have hLower'' :Real.exp (-U)≤‖P g a z‖:=by unfold U;convert hLower' using 2 <;> ring
    have hh:‖G z‖*Real.exp (-U)≤K*Real.exp (B*R^α):=(mul_le_mul_of_nonneg_left hLower'' (norm_nonneg _)).trans hprod
    have hdiv:‖G z‖≤K*Real.exp (B*R^α)/Real.exp (-U):=(le_div_iff₀ (Real.exp_pos _)).mpr hh
    apply hdiv.trans
    rw [←Real.exp_log hK,←Real.exp_add,←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    unfold C
    nlinarith [mul_le_mul_of_nonneg_left hRα hB.le,mul_le_mul_of_nonneg_left hTQ (abs_nonneg (Real.log K)),le_abs_self (Real.log K)]
  have hx:x∈ball (0:ℂ) R:=by rw [mem_ball,dist_zero_right];unfold T at hR;linarith
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hG.diffContOnCl _ (subset_closure hx)
  exact fun z hz=>hbound z (frontier_ball_subset_sphere hz)
#print axioms source_grow
end
end LeeYangHadamardGrowth