import LeeYangGaussianWeight
import Mathlib.Tactic
open BigOperators Finset
namespace LeeYangSlope
open LeeYangEdge LeeYangGaussianWeight
noncomputable section
theorem source_slope {m:ℕ}(g:Fin m→ℝ)(a:ℝ)
    (h:∀b:Fin m→ℝ,normSq b≤1→a*(1-dot b g)≠0):normSq g<1:=by
  by_contra! hn
  have hp:0<normSq g:=by linarith
  let b:Fin m→ℝ:=fun i=>g i/normSq g
  have hdot:dot b g=1:=by
    unfold b dot normSq at *
    calc
      (∑i,g i/(∑j,g j*g j)*g i)=(∑i,g i*g i)/(∑j,g j*g j):=by
        rw [div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _=1:=div_self (ne_of_gt hp)
  have hnorm:normSq b≤1:=by
    have he:normSq b=1/normSq g:=by
      unfold b normSq dot at *
      calc
        (∑i,g i/(∑j,g j*g j)*(g i/(∑j,g j*g j)))=(∑i,g i*g i)/(∑j,g j*g j)^2:=by
          rw [div_eq_mul_inv,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _=1/(∑j,g j*g j):=by field_simp
    rw [he,div_le_iff₀ hp]
    simpa using hn
  exact h b hnorm (by rw [hdot,sub_self,mul_zero])
theorem source_critical_sign {a g2 s lap ft:ℝ}
    (hSign:ft=s*|ft|)(hs:s*s=1)(hg:g2<1)(hft:ft≠0)
    (hHeat:a=lap-ft):
    0<s*(lap-ft*g2-a):=by
  have hh:s*ft=|ft|:=calc
    s*ft=s*(s*|ft|):=congrArg (s*·) hSign
    _=(s*s)*|ft|:=by ring
    _=|ft|:=by rw [hs,one_mul]
  have hEq:s*(lap-ft*g2-a)=(1-g2)*|ft|:=by
    rw [hHeat]
    calc
      s*(lap-ft*g2-(lap-ft))=s*ft*(1-g2):=by ring
      _=(1-g2)*|ft|:=by rw [hh];ring
  rw [hEq]
  exact mul_pos (sub_pos.mpr hg) (abs_pos.mpr hft)
#print axioms source_slope
#print axioms source_critical_sign
end
end LeeYangSlope
