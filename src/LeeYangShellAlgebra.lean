import LeeYangGaussianWeight
import Mathlib.Tactic
namespace LeeYangShellAlgebra
open LeeYangEdge LeeYangGaussianWeight
noncomputable section
def J {n:ℕ}(k:ℝ):Fin (n+1)→ℝ:=fun i=>if i=0 then k+1 else 1-k
theorem source_original_gap {n:ℕ}(k:ℝ)(hk:1≤k)(i:Fin (n+1))(hi:i≠0):
    J (n:=n) k 0-|J k i|=2:=by
  simp [J,hi,abs_of_nonpos (show 1-k≤0 by linarith)]
  ring
theorem source_rescale {n:ℕ}(B k:ℝ)(hB:0≤B)(hk:1≤k)(i:Fin (n+1)):
    (1+2*B)*J k i-2*B=J ((1+2*B)*k) i:=by
  by_cases hi:i=0 <;> simp [J,hi] <;> ring
theorem source_rescale_gap {n:ℕ}(B k:ℝ)(hB:0≤B)(hk:1≤k)(i:Fin (n+1))(hi:i≠0):
    ((1+2*B)*J (n:=n) k 0-2*B)-|((1+2*B)*J k i-2*B)|=2:=by
  rw [source_rescale B k hB hk (0:Fin (n+1)),source_rescale B k hB hk i]
  apply source_original_gap _ _ i hi
  nlinarith
theorem source_radius (B:ℝ)(hB:0≤B):0<Real.sqrt (1/(1+2*B)) ∧ Real.sqrt (1/(1+2*B))≤1 ∧
    (Real.sqrt (1/(1+2*B)))^2*(1+2*B)=1:=by
  have hp:0<1+2*B:=by linarith
  have hnp:0≤1/(1+2*B):=by positivity
  refine ⟨Real.sqrt_pos.2 (by positivity),?_,?_⟩
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · rw [div_le_iff₀ hp];linarith
  · rw [Real.sq_sqrt hnp];field_simp
theorem source_gap_quartic (M0 M2 M4:ℝ)(h0:300<M0)(h2:0≤M2)(h2':M2<3)(h4:1/10<M4):
    0<M4/M0-3*(M2/M0)^2:=by
  have hp:0<M0:=by linarith
  have h1:30<M0*M4:=by nlinarith
  have h3:3*M2^2<27:=by nlinarith
  have hE:M4/M0-3*(M2/M0)^2=(M0*M4-3*M2^2)/(M0^2):=by field_simp <;> ring
  rw [hE];apply div_pos <;> nlinarith
#print axioms source_rescale_gap
#print axioms source_radius
#print axioms source_gap_quartic
end
end LeeYangShellAlgebra
