import LeeYangShellActualFreeInfinite
import LeeYangShellActualFreeZeros
open Set
namespace LeeYangShellGeneralHadamard
open LeeYangShellFreeFunction LeeYangShellFreeGrowth LeeYangShellActualFreeInfinite LeeYangShellActualFreeZeros
noncomputable section
/-- General genus-zero Hadamard theorem for bounded-support cosine transforms.
Actual proof: LeeYangHadamardFinal.source_order_half. Nonreal roots are allowed. -/
def OrderHalfInfiniteFactorization : Prop :=
 ∀F:ℂ→ℂ, Differentiable ℂ F → F 0=1 →
 (∀z,‖F z‖≤Real.exp (Real.sqrt ‖z‖)) → {z|F z=0}.Infinite →
 ∃q:ℕ→ℂ,LeeYangShellGenus.Genus q F∧(∀i,F (q i)=0)∧∀z,F z=0→∃i,q i=z
theorem source_actual_free (m:ℕ)(hm:1000000≤m)(hHad:LeeYangHadamardGap.OrderOneFactorization)(hGeneral:OrderHalfInfiniteFactorization):
 ∀z:ℂ,F m z=0→0<z.re∧z.im=0:=by
 have hGenus:=hGeneral (F m) (source_entire m hm) (source_zero m hm) (source_growth m hm) (source_infinite m hm hHad)
 exact source_free_zeros m hm hHad hGenus
#print axioms source_actual_free
end
end LeeYangShellGeneralHadamard
