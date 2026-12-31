import LeeYangCriticalFamily
import LeeYangRolleLimit
import LeeYangInterlaceSign
open LeeYangLineDeriv LeeYangSpatialEval LeeYangHeatSmooth LeeYangCriticalPoly LeeYangRootFactor LeeYangHeatTruncation LeeYangHeatAlgebra LeeYangTopLine Polynomial LeeYangDirectionLimit
open scoped Classical
namespace LeeYangCriticalInitial
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_initial {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(d:ℕ)(hd:p.totalDegree=d+1)
 (hNorm:MvPolynomial.eval v (top p)=1)(hSeed:∀z,(line z v p).Splits)
 (ρ:Param m→Fin d→ℝ)
 (hρ:∀a:Param m,0≤a.1→Monotone (ρ a)∧poly (ρ a)=LeeYangCriticalPoly.norm q x v u p a):
 ∀y:Fin m→ℝ,∀i:Fin d,0 ≤ (-1:ℝ)^(d-i.val)*F q x v u p 0 y (ρ (0,y) i):=by
 intro y i
 let z:=point x v u y 0
 have hdeg:(line z v p).natDegree=d+1:=(source_degree_exact z v p (by rw [hNorm];norm_num)).trans hd
 obtain ⟨r,hr,hEq⟩:=LeeYangRootFactor.source_factor _ (source_monic p z v hNorm) (hSeed z) (d+1) hdeg
 obtain ⟨s,hs,hDeriv,hI⟩:=LeeYangRolleLimit.source_interlace r hr
 have hQ:LeeYangRolleStrict.dpoly r=LeeYangCriticalPoly.norm q x v u p (0,y):=by
   unfold LeeYangCriticalPoly.norm LeeYangCriticalPoly.raw LeeYangRolleStrict.dpoly
   change C (((d+1:ℕ):ℝ)⁻¹)*(poly r).derivative=C ((p.totalDegree:ℝ)⁻¹)*line z v (D v (E 0 q v u p))
   have hcast:((d+1:ℕ):ℝ)=(p.totalDegree:ℝ):=by exact_mod_cast hd.symm
   rw [hcast,hEq,source_derivative,source_E_at_zero]
 have hroot:s=ρ (0,y):=source_inj _ _ hs (hρ (0,y) (by norm_num)).1 (hDeriv.trans (hQ.trans (hρ (0,y) (by norm_num)).2.symm))
 have hSign:=LeeYangInterlaceSign.source_interlace_sign r hr s hI i
 rw [hroot,hEq,source_line_eval] at hSign
 unfold F
 rw [source_E_at_zero]
 change 0 ≤ (-1:ℝ)^(d-i.val)*MvPolynomial.eval (fun j=>x j+(∑ k,u k j*y k)+ρ (0,y) i*v j) p
 simpa only [z,point,zero_mul,add_zero] using hSign
#print axioms source_initial
end
end LeeYangCriticalInitial


