import LeeYangCriticalFamily
import LeeYangCriticalCross
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangHeatSmooth LeeYangSpatialEval LeeYangTopLine LeeYangCriticalPoly LeeYangRootFactor Polynomial
open scoped Classical
namespace LeeYangCriticalFinish
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_strict {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(d:ℕ)(hd:p.totalDegree=d+1)
 (a:Param m)(ρ:Fin d→ℝ)(hMono:Monotone ρ)(hEq:poly ρ=LeeYangCriticalPoly.norm q x v u p a)
 (hSimple:(LeeYangCriticalPoly.raw q x v u p a).roots.Nodup):
 StrictMono ρ:=by
 rw [LeeYangCriticalFamily.source_raw_factor q x v u p d hd a _ hEq,roots_C_mul _ (by positivity),LeeYangRootFactor.source_roots] at hSimple
 exact hMono.strictMono_of_injective (List.nodup_ofFn.mp (Multiset.coe_nodup.mp hSimple))
theorem source_orig_eval {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(a:Param m)(t:ℝ):
 (line (point x v u a.2 0) v (E a.1 q v u p)).eval t=F q x v u p a.1 a.2 t:=by
 unfold F
 rw [source_line_eval]
 simp only [point,zero_mul,add_zero]
 rfl
theorem source_finish {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(d:ℕ)(hd:p.totalDegree=d+1)
 (hNorm:MvPolynomial.eval v (top p)=1)(a:Param m)(ρ:Fin d→ℝ)
 (hMono:Monotone ρ)(hEq:poly ρ=LeeYangCriticalPoly.norm q x v u p a)
 (hSimple:(LeeYangCriticalPoly.raw q x v u p a).roots.Nodup)
 (hPos:∀i,0<(-1:ℝ)^(d-i.val)*F q x v u p a.1 a.2 (ρ i)):
 (line (point x v u a.2 0) v (E a.1 q v u p)).Splits∧(line (point x v u a.2 0) v (E a.1 q v u p)).roots.Nodup:=by
 obtain ⟨hm,hdeg⟩:=source_orig_monic q x v u p a (by omega) hNorm
 apply LeeYangCriticalCross.source_simple _ hm (hdeg.trans hd) ρ (source_strict q x v u p d hd a ρ hMono hEq hSimple)
 intro i
 rw [source_orig_eval]
 exact hPos i
#print axioms source_finish
end
end LeeYangCriticalFinish

