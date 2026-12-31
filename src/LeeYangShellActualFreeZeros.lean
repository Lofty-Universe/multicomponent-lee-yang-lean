import LeeYangSphereSortedBessel
import LeeYangSphereWActualODE
import LeeYangShellFreeFinal
import LeeYangShellFreeGrowth
open MeasureTheory Set
namespace LeeYangShellActualFreeZeros
open LeeYangShellActualSphere LeeYangShellFreeFunction LeeYangSphereSortedBessel LeeYangSphereWODE LeeYangSphereWActualODE LeeYangSpherePositiveSimple LeeYangShellActualAnalytic
open LeeYangShellMomentFinal (L)
noncomputable section
theorem source_free_zeros (m:ℕ)(hm:1000000≤m)(hHad:LeeYangHadamardGap.OrderOneFactorization)
 (hGenus:∃q:ℕ→ℂ,LeeYangShellGenus.Genus q (F m)∧(∀i,F m (q i)=0)∧∀z,F m z=0→∃i,q i=z):
 ∀z:ℂ,F m z=0→0<z.re∧z.im=0:=by
 obtain ⟨ξ,hξ,hmono,hG,hzeros,honly⟩:=source_sorted m hm hHad
 obtain ⟨hW,hWd,hWpd,hWpp,hODE⟩:=source_original m hm
 have hLeq:(L m:ℝ)=10^(12*(m:ℝ)^2):=by
   unfold L
   rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast (10:ℝ) (12*m^2)]
   push_cast
   rfl
 have hk:(k m:ℝ)=(L m:ℝ)^2:=by unfold k;push_cast;rfl
 have hk1:1≤k m:=by
   have h:0<L m:=by have H:=LeeYangShellMomentFinal.source_L m hm;omega
   unfold k;exact Nat.succ_le_of_lt (pow_pos h _)
 have hc:Continuous (G m):=(show Differentiable ℂ (G m) from fun z=>(source_G_entire m z (mem_univ _)).differentiableAt).continuous
 have hGd:=source_real_diff m
 have hSimple:=source_simple m hm
 have hW':∀z:ℝ,W (k m) z=z^(k m+1)*(G m ((z^2:ℝ):ℂ)).re:=by
   intro z
   simpa [Complex.ofReal_pow] using hW z
 have hGenus':∃q:ℕ→ℂ,LeeYangShellGenus.Genus q (LeeYangShellComplexF.Fc (L m) m (G m))∧
   (∀i,LeeYangShellComplexF.Fc (L m) m (G m) (q i)=0)∧∀z,LeeYangShellComplexF.Fc (L m) m (G m) z=0→∃i,q i=z:=by
   have hEq:F m=LeeYangShellComplexF.Fc (L m) m (G m):=funext (source_F m hm)
   rwa [←hEq]
 have H:=LeeYangShellFreeFinal.source_free m (L m) (k m) ξ (G m) (W (k m)) (Wp (k m)) (Wpp (k m))
   (by exact_mod_cast hm) hLeq hk hk1 hξ hmono hG hc hzeros honly hGd hSimple hW' hWd hWpd hWpp hODE hGenus'
 intro z hz
 rw [source_F m hm] at hz
 exact H z hz
#print axioms source_free_zeros
end
end LeeYangShellActualFreeZeros
