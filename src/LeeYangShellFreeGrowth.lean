import LeeYangShellActualAnalytic
namespace LeeYangShellFreeGrowth
open LeeYangShellFreeFunction LeeYangShellActualAnalytic LeeYangBoundedPGrowth
noncomputable section
theorem source_growth(m:ℕ)(hm:1000000≤m)(z:ℂ):
 ‖F m z‖≤Real.exp (Real.sqrt ‖z‖):=by
 letI:=source_freeProjection_prob m hm
 rw [source_F_P]
 simpa using LeeYangBoundedPGrowth.source_growth (freeProjection m) 1 (by norm_num) (source_freeProjection_bound m hm) z
theorem source_zero(m:ℕ)(hm:1000000≤m):F m 0=1:=by
 letI:=source_freeProjection_prob m hm
 rw [source_F_P,source_P_zero]
theorem source_entire(m:ℕ)(hm:1000000≤m):Differentiable ℂ (F m):=fun z=>(source_F_entire m hm z (Set.mem_univ _)).differentiableAt
#print axioms source_growth
#print axioms source_zero
#print axioms source_entire
end
end LeeYangShellFreeGrowth
