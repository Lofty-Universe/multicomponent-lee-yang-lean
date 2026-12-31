import LeeYangCriticalPoly
import LeeYangRootFamily
import LeeYangCriticalScaleSign
import LeeYangRolleLimit
import LeeYangInterlaceSign
open LeeYangLineDeriv LeeYangSpatialEval LeeYangHeatSmooth LeeYangCriticalPoly LeeYangRootFamily LeeYangRootFactor LeeYangHeatTruncation LeeYangHeatAlgebra LeeYangTopLine Polynomial Filter Set
open scoped Classical BigOperators Topology ContDiff
namespace LeeYangCriticalFamily
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_factor {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(d:ℕ)(hd:p.totalDegree=d+1)
 (hNorm:MvPolynomial.eval v (top p)=1)
 (hSplit:∀a:Param m,0≤a.1→(LeeYangCriticalPoly.raw q x v u p a).Splits):
 ∃ρ:Param m→Fin d→ℝ,∀a:Param m,0≤a.1→Monotone (ρ a)∧poly (ρ a)=LeeYangCriticalPoly.norm q x v u p a:=by
 have hp:0<p.totalDegree:=by omega
 have h:∀a:Param m,∃r:Fin d→ℝ,0≤a.1→Monotone r∧poly r=LeeYangCriticalPoly.norm q x v u p a:=by
   intro a
   by_cases ha:0≤a.1
   · obtain ⟨hm,hdeg⟩:=source_norm_monic q x v u p a hp hNorm
     have hdeg':(LeeYangCriticalPoly.norm q x v u p a).natDegree=d:=by omega
     have hs:(LeeYangCriticalPoly.norm q x v u p a).Splits:=(hSplit a ha).C_mul _
     obtain ⟨r,hr,hEq⟩:=LeeYangRootFactor.source_factor _ hm hs d hdeg'
     exact ⟨r,fun _=>⟨hr,hEq⟩⟩
   · exact ⟨fun _=>0,fun h=>False.elim (ha h)⟩
 choose ρ hρ using h
 exact ⟨ρ,hρ⟩
theorem source_raw_factor {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(d:ℕ)(hd:p.totalDegree=d+1)
 (a:Param m)(ρ:Fin d→ℝ)(hρ:poly ρ=LeeYangCriticalPoly.norm q x v u p a):
 LeeYangCriticalPoly.raw q x v u p a=C ((d+1:ℕ):ℝ)*poly ρ:=by
 rw [hρ,LeeYangCriticalPoly.norm,←mul_assoc,←map_mul,←hd,mul_inv_cancel₀ (by exact_mod_cast (show p.totalDegree≠0 by omega)),map_one,one_mul]
theorem source_actual {m:ℕ}(q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(d:ℕ)(hd:p.totalDegree=d+1)
 (hNorm:MvPolynomial.eval v (top p)=1)
 (hSplit:∀a:Param m,0≤a.1→(LeeYangCriticalPoly.raw q x v u p a).Splits)
 (hSimple:∀a:Param m,0<a.1→(LeeYangCriticalPoly.raw q x v u p a).roots.Nodup):
 ∃ρ:Param m→Fin d→ℝ,
   (∀a:Param m,0≤a.1→Monotone (ρ a)∧poly (ρ a)=LeeYangCriticalPoly.norm q x v u p a)∧
   ContinuousOn ρ {a|0≤a.1}∧
   (∀i,ContDiffOn ℝ ⊤ (fun a=>ρ a i) {a|0<a.1})∧
   (∀a:Param m,0≤a.1→∀i,Ft q x v u p a.1 a.2 (ρ a i)=0)∧
   (∀a:Param m,0<a.1→∀i,(-1:ℝ)^(d-i.val)*(-Ftt q x v u p a.1 a.2 (ρ a i))=|Ftt q x v u p a.1 a.2 (ρ a i)| ∧ 0 < |Ftt q x v u p a.1 a.2 (ρ a i)|) := by
 obtain ⟨ρ,hρ⟩:=source_factor q x v u p d hd hNorm hSplit
 have hC:ContinuousOn ρ {a:Param m|0≤a.1}:=LeeYangRootFamily.source_continuousOn _ _ ρ hρ (fun k _=>(source_norm_cont q x v u p k).continuousOn)
 have hRoot:∀a:Param m,0≤a.1→∀i,Ft q x v u p a.1 a.2 (ρ a i)=0:=by
   intro a ha i
   rw [←source_raw_eval,source_raw_factor q x v u p d hd a _ (hρ a ha).2,eval_mul,eval_C,source_eval]
   rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _),mul_zero]
 have hStrict:∀a:Param m,0<a.1→StrictMono (ρ a):=by
   intro a ha
   have hN:=hSimple a ha
   rw [source_raw_factor q x v u p d hd a _ (hρ a ha.le).2,roots_C_mul _ (by positivity),LeeYangRootFactor.source_roots] at hN
   exact (hρ a ha.le).1.strictMono_of_injective (List.nodup_ofFn.mp (Multiset.coe_nodup.mp hN))
 have hSign:∀a:Param m,0<a.1→∀i,(-1:ℝ)^(d-i.val)*(-Ftt q x v u p a.1 a.2 (ρ a i))=|Ftt q x v u p a.1 a.2 (ρ a i)| ∧ 0 < |Ftt q x v u p a.1 a.2 (ρ a i)|:=by
   intro a ha i
   rw [←source_raw_deriv,source_raw_factor q x v u p d hd a _ (hρ a ha.le).2]
   exact LeeYangCriticalScaleSign.source_signed_deriv _ (hStrict a ha) i _ (by positivity)
 have hSmooth:∀i,ContDiffOn ℝ ⊤ (fun a=>ρ a i) {a:Param m|0<a.1}:=by
   apply LeeYangRootFamily.source_smoothOn {a:Param m|0≤a.1} {a:Param m|0<a.1} (isOpen_lt continuous_const continuous_fst) (fun a ha=>show 0≤a.1 from le_of_lt (show 0<a.1 from ha)) (equation q x v u p) ρ ⊤ (by simp) hC (source_equation_smooth ⊤ _ _ _ _ _)
   · exact hRoot
   · intro a ha i
     rw [source_equation_partial]
     exact abs_pos.mp (hSign a ha i).2
 exact ⟨ρ,hρ,hC,hSmooth,hRoot,hSign⟩
#print axioms source_actual
end
end LeeYangCriticalFamily


