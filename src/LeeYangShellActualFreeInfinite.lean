import LeeYangSphereSortedBessel
import LeeYangSphereWActualODE
import LeeYangShellFreeFinal
import LeeYangShellFreeGrowth
open MeasureTheory Set Filter
namespace LeeYangShellActualFreeInfinite
open LeeYangShellActualSphere LeeYangShellFreeFunction LeeYangSphereSortedBessel LeeYangSphereWODE LeeYangSphereWActualODE LeeYangSpherePositiveSimple LeeYangShellActualAnalytic
open LeeYangShellMomentFinal (L)
noncomputable section
theorem source_L_cast(m:ℕ):(L m:ℝ)=10^(12*(m:ℝ)^2):=by
 unfold L
 rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast (10:ℝ) (12*m^2)]
 push_cast
 rfl
theorem source_infinite (m:ℕ)(hm:1000000≤m)(hHad:LeeYangHadamardGap.OrderOneFactorization):
 {z:ℂ|F m z=0}.Infinite:=by
 obtain ⟨ξ,hξ,hmono,hG,hzeros,honly⟩:=source_sorted m hm hHad
 obtain ⟨hW,hWd,hWpd,hWpp,hODE⟩:=source_original m hm
 have hLeq:=source_L_cast m
 have hk:(k m:ℝ)=(L m:ℝ)^2:=by unfold k;push_cast;rfl
 have hk1:1≤k m:=by
   have h:0<L m:=by have H:=LeeYangShellMomentFinal.source_L m hm;omega
   unfold k;exact Nat.succ_le_of_lt (pow_pos h _)
 have hGd:=source_real_diff m
 have hSimple:=source_simple m hm
 have hW':∀z:ℝ,W (k m) z=z^(k m+1)*(G m ((z^2:ℝ):ℂ)).re:=by
   intro z
   simpa [Complex.ofReal_pow] using hW z
 let Fr:=LeeYangShellRatio.F (L m) m (fun z=>(G m (z:ℂ)).re)
 have hFrEq(t:ℝ):F m (t:ℂ)=(Fr t:ℂ):=by
   rw [source_F m hm,LeeYangShellComplexF.source_real_transfer _ _ ξ _ hξ hG]
 have hFr:Continuous Fr:=by
   have hEq:Fr=fun z:ℝ=>(F m (z:ℂ)).re:=by funext z;rw [hFrEq,Complex.ofReal_re]
   rw [hEq]
   exact Complex.continuous_re.comp ((LeeYangShellFreeGrowth.source_entire m hm).continuous.comp Complex.continuous_ofReal)
 have hSign(x:ℝ)(hx:0<x)(hstat:Wp (k m) x=0):0<Fr (x^2)/(G m ((x^2:ℝ):ℂ)).re:=
   LeeYangShellSimple.source_sign m (L m) x (k m) (W (k m)) (Wp (k m)) (Wpp (k m)) (fun z=>(G m (z:ℂ)).re)
      (by exact_mod_cast hm) hLeq hk hk1 hx hW' hGd hWd hWpd hWpp hSimple hstat hODE
 obtain ⟨x,hx,hxs⟩:=LeeYangShellInterlace.source_alternate ξ (G m) Fr (W (k m)) (Wp (k m)) (k m) hξ hmono hzeros hG honly hW' hWd hSign
 obtain ⟨b,hb,hbr⟩:=LeeYangShellInterlace.source_roots ξ Fr x hFr hx hxs
 apply infinite_of_injective_forall_mem (f:=fun j:ℕ=>(b j:ℂ)) (Complex.ofReal_injective.comp hb.injective)
 intro j
 change F m (b j:ℂ)=0
 rw [hFrEq,(hbr j).2.2,Complex.ofReal_zero]
#print axioms source_infinite
end
end LeeYangShellActualFreeInfinite
