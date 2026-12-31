import LeeYangLineDeriv
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
open LeeYangLineDeriv Polynomial Finset
open scoped Classical BigOperators Topology
namespace LeeYangLineContinuity
noncomputable section
set_option maxHeartbeats 200000
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_coeff_cont (p:Poly (ι:=ι)):∀k:ℕ,Continuous (fun z:(ι→ℝ)×(ι→ℝ)=>(line z.1 z.2 p).coeff k):=by
 induction p using MvPolynomial.induction_on with
 | C a=>intro k; simp only [source_line_C];exact continuous_const
 | add p q hp hq=>
   intro k
   simp only [map_add,coeff_add]
   exact (hp k).add (hq k)
 | mul_X p i hp=>
   intro k
   simp only [map_mul,source_line_X,coeff_mul]
   apply continuous_finset_sum
   intro j hj
   apply (hp j.1).mul
   rw [show (fun z:(ι→ℝ)×(ι→ℝ)=>(C (z.1 i)+C (z.2 i)*X:Polynomial ℝ).coeff j.2)=fun z=> (if j.2=0 then z.1 i else 0)+(if j.2=1 then z.2 i else 0) by funext z; by_cases h:j.2=1 <;> simp [coeff_add,coeff_C,coeff_X,h,eq_comm]]
   by_cases h0:j.2=0 <;> by_cases h1:j.2=1 <;> simp only [h0,h1,if_true,if_false] <;> exact Continuous.add (by first | exact continuous_const | exact (continuous_apply i).comp continuous_fst) (by first | exact continuous_const | exact (continuous_apply i).comp continuous_snd)
#print axioms source_coeff_cont
end
end LeeYangLineContinuity


