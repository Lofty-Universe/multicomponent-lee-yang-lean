import LeeYangRootFactor
import LeeYangSpatialEval
import Mathlib.Data.Fin.Rev
open Polynomial Finset LeeYangLineDeriv LeeYangSpatialEval LeeYangRootFactor
open scoped Classical BigOperators
namespace LeeYangRootRescale
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι]
def rescale {d:ℕ}(a:ℝ)(r:Fin d→ℝ):Fin d→ℝ:=fun i=>if 0≤a then r i/a else r (Fin.rev i)/a
theorem source_monotone {d:ℕ}(a:ℝ)(r:Fin d→ℝ)(hr:Monotone r):Monotone (rescale a r):=by
 intro i j hij
 unfold rescale
 by_cases ha:0≤a
 · rw [if_pos ha,if_pos ha]
   exact div_le_div_of_nonneg_right (hr hij) ha
 · rw [if_neg ha,if_neg ha]
   rw [div_eq_mul_inv,div_eq_mul_inv]
   exact mul_le_mul_of_nonpos_right (hr (Fin.rev_le_rev.mpr hij)) (inv_nonpos.mpr (le_of_not_ge ha))
theorem source_eval_rescale {d:ℕ}(a:ℝ)(ha:a≠0)(r:Fin d→ℝ)(t:ℝ):
 (poly (rescale a r)).eval t=(a^d)⁻¹*(poly r).eval (a*t):=by
 rw [source_eval,source_eval]
 have H:(∏i:Fin d,(t-r i/a))=(a^d)⁻¹*(∏i:Fin d,(a*t-r i)):=by
   calc
     _=∏i:Fin d,(a*t-r i)/a:=by apply Finset.prod_congr rfl;intro i _;field_simp
     _=_:=by rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_eq_mul_inv,mul_comm]
 unfold rescale
 by_cases ha':0≤a
 · simpa only [if_pos ha'] using H
 · simp only [if_neg ha']
   have hRev:(∏i:Fin d,(t-r (Fin.rev i)/a))=∏i:Fin d,(t-r i/a):=Fintype.prod_equiv Fin.revPerm (fun i=>t-r (Fin.rev i)/a) (fun i=>t-r i/a) (fun _=>rfl)
   rw [hRev,H]
theorem source_rescale_line {d:ℕ}(p:Poly (ι:=ι))(x w v:ι→ℝ)(a:ℝ)(ha:a≠0)(r:Fin d→ℝ)
 (hr:poly r=line (fun i=>x i+a*w i) v p):
 poly (rescale a r)=C ((a^d)⁻¹)*line (fun i=>x i+a*w i) (fun i=>a*v i) p:=by
 apply eq_of_infinite_eval_eq
 have he:∀t:ℝ,(poly (rescale a r)).eval t=(C ((a^d)⁻¹)*line (fun i=>x i+a*w i) (fun i=>a*v i) p).eval t:=by
   intro t
   rw [source_eval_rescale a ha r t,hr,eval_mul,eval_C,source_line_eval,source_line_eval]
   congr 2
   apply congrArg (MvPolynomial.eval (R:=ℝ) (σ:=ι))
   funext i
   ring
 rw [show {t:ℝ|(poly (rescale a r)).eval t=(C ((a^d)⁻¹)*line (fun i=>x i+a*w i) (fun i=>a*v i) p).eval t}=Set.univ from Set.eq_univ_of_forall he]
 exact Set.infinite_univ
#print axioms source_rescale_line
#print axioms source_monotone
end
end LeeYangRootRescale


