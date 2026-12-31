import LeeYangEdgeDirection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open BigOperators Finset
namespace LeeYangSpinCone
open LeeYangEdgeDirection
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]{n:ℕ}
def K(a0:Fin n):Set (Pos V n→ℝ):=
  {x|∀i:V,Real.sqrt (∑a∈Finset.univ.erase a0,(x (i,a))^2)<x (i,a0)}
end
end LeeYangSpinCone
