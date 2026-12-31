import LeeYangTopLine
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
open LeeYangLineDeriv LeeYangTopLine Polynomial Finset
open scoped Classical BigOperators Topology
namespace LeeYangScaleZero
noncomputable section
set_option maxHeartbeats 130000
variable {ι:Type}[Fintype ι][DecidableEq ι]
def scaled (p:Poly (ι:=ι))(x w v:ι→ℝ)(ε:ℝ):Polynomial ℝ:=
 ∑j∈Finset.range (p.totalDegree+1),C (ε^(p.totalDegree-j))*line (fun i=>w i+ε*x i) v (MvPolynomial.homogeneousComponent j p)
theorem source_scaled_zero (p:Poly (ι:=ι))(x w v:ι→ℝ):scaled p x w v 0=line w v (top p):=by
 unfold scaled top
 rw [Finset.sum_eq_single p.totalDegree]
 · simp only [Nat.sub_self,pow_zero,map_one,one_mul,zero_mul,add_zero]
 · intro j hj hne
   have hj':0<p.totalDegree-j:=by have hh:=Finset.mem_range.mp hj;omega
   rw [zero_pow (Nat.ne_of_gt hj'),map_zero,zero_mul]
 · exact fun h=>False.elim (h (Finset.mem_range.mpr (by omega)))
#print axioms source_scaled_zero
end
end LeeYangScaleZero


