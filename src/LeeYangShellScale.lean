import LeeYangShellNumeric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace LeeYangShellScale
noncomputable section
theorem source_scale (L a m:ℝ)(hL:1≤L)(ha:0<a)(hm:1≤m):
    let δ:=Real.sqrt a*L^(-(1/3:ℝ))
    let B:=Real.sqrt (L*a)
    0<δ ∧ 2*B/(L*δ)=2*L^(-(1/6:ℝ)) ∧
      (a≤9*m→Real.sqrt (δ*a/2)≤(9*m)^(3/4:ℝ)*L^(-(1/6:ℝ))) :=by
  dsimp
  have hLp:0<L:=by linarith
  have hrp:0<L^(-(1/3:ℝ)):=Real.rpow_pos_of_pos hLp _
  have hs:0<Real.sqrt a:=Real.sqrt_pos.mpr ha
  refine ⟨mul_pos hs hrp,?_,?_⟩
  · rw [Real.sqrt_mul hLp.le]
    have hLsqrt:Real.sqrt L=L^(1/2:ℝ):=Real.sqrt_eq_rpow _
    rw [hLsqrt]
    have hl: L*L^(-(1/3:ℝ))=L^(2/3:ℝ):=by
      calc
        _ = L^(1:ℝ)*L^(-(1/3:ℝ)):=by rw [Real.rpow_one]
        _ = _:=by rw [←Real.rpow_add hLp]; norm_num
    have he : L^(1/2:ℝ)/L^(2/3:ℝ)=L^(-(1/6:ℝ)):=by
      rw [←Real.rpow_sub hLp]; norm_num
    calc
      _ = 2*(L^(1/2:ℝ)/(L*L^(-(1/3:ℝ)))):=by field_simp [hs.ne',hLp.ne',hrp.ne']
      _ = _:=by rw [hl,he]
  · intro ha9
    have hmain:Real.sqrt (Real.sqrt a*L^(-(1/3:ℝ))*a/2)≤
        Real.sqrt (Real.sqrt a*L^(-(1/3:ℝ))*a):=by
      apply Real.sqrt_le_sqrt
      have h0:0≤Real.sqrt a*L^(-(1/3:ℝ))*a:=by positivity
      linarith
    apply hmain.trans
    have heq:Real.sqrt (Real.sqrt a*L^(-(1/3:ℝ))*a)=a^(3/4:ℝ)*L^(-(1/6:ℝ)):=by
      rw [Real.sqrt_eq_rpow,Real.mul_rpow (by positivity) ha.le,
          Real.mul_rpow (Real.sqrt_nonneg a) hrp.le,Real.sqrt_eq_rpow,
          ←Real.rpow_mul ha.le,←Real.rpow_mul hLp.le]
      rw [mul_right_comm,←Real.rpow_add ha]
      norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le ha9 (by norm_num)) (Real.rpow_nonneg hLp.le _)
#print axioms source_scale
end
end LeeYangShellScale
