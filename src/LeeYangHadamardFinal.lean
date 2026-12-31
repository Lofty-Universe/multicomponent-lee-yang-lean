import LeeYangHadamardRootProductCore
import LeeYangHadamardGeneralCore
import LeeYangHadamardCloseCore
import LeeYangHadamardProductOrder
namespace LeeYangHadamardFinal
open LeeYangHadamardProduct LeeYangHadamardRoots LeeYangHadamardRootProduct LeeYangHadamardGeneral LeeYangHadamardClose LeeYangHadamardCorrect LeeYangHadamardProductOrder
theorem source_general (f:ℂ→ℂ)(hf:Differentiable ℂ f)(h0:f 0≠0)
    (g:Bool)(α q Q K B:ℝ)(hα:0<α)(hq:α<q)(hQ:q<Q)(hQD:Q<(degree g:ℝ))(hg:g=true→1≤q)
    (hK:0<K)(hB:0<B)(hGrowth:∀z,‖f z‖≤K*Real.exp (B*‖z‖^α)):
    ∃d:ℂ,(g=false→d=0)∧∀z,f z=f 0*Complex.exp (d*z)*P g (a (f:=f)) z:=by
  refine source_general_of_order f hf h0 g α q Q K B hα hq hQ hQD hg hK hB hGrowth ?_
  intro ha z
  exact source_root_order_of_order f hf h0 g ha (fun z s hs=>source_order g _ ha z s hs) z
theorem source_order_one : CorrectOrderOneFactorization:=source_order_one_of_general source_general
theorem source_order_half : LeeYangShellGeneralHadamard.OrderHalfInfiniteFactorization:=source_order_half_of_general source_general
#print axioms source_general
#print axioms source_order_one
#print axioms source_order_half
end LeeYangHadamardFinal