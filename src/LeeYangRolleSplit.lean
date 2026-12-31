import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Algebra.Polynomial.Splits
open Polynomial
namespace LeeYangRolleSplit
theorem source_split_derivative (p:Polynomial ℝ)(hp:p.Splits):(p.derivative).Splits:=by
 apply splits_iff_card_roots.mpr
 rw [natDegree_derivative]
 have H:=card_roots_le_derivative p
 rw [←hp.natDegree_eq_card_roots] at H
 have h2:=card_roots' p.derivative
 rw [natDegree_derivative] at h2
 omega
#print axioms source_split_derivative
end LeeYangRolleSplit


