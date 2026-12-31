import LeeYangDirectionNormalized
import LeeYangHeatAlgebra
open Polynomial Set LeeYangLineDeriv LeeYangTopLine LeeYangHeatAlgebra LeeYangDirectionNormalized
open scoped Classical
namespace LeeYangChangeDirection
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
def Cone (K:Set (ι→ℝ)):Prop:=Convex ℝ K∧∀a:ℝ,0<a→∀w∈K,(fun i=>a*w i)∈K
theorem source_ray (K:Set (ι→ℝ))(hK:Cone K)(w v:ι→ℝ)(hw:w∈K)(hv:v∈K)(t:ℝ)(ht:0≤t):
 (fun i=>w i+t*v i)∈K:=by
 by_cases h:t=0
 · subst t;simpa using hw
 · have ht':0<t:=lt_of_le_of_ne ht (Ne.symm h)
   have htv:=hK.2 t ht' v hv
   have hConv:Convex ℝ K:=hK.1
   have hmid:=hConv hw htv (a:=(1/2:ℝ)) (b:=(1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
   have H:=hK.2 2 (by norm_num) _ hmid
   convert H using 1
   funext i
   simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
   ring
def normalize (p:Poly (ι:=ι))(v:ι→ℝ):Poly (ι:=ι):=MvPolynomial.C (MvPolynomial.eval v (top p))⁻¹*p
theorem source_normalize_degree(p:Poly (ι:=ι))(v:ι→ℝ)(hv:MvPolynomial.eval v (top p)≠0):
 (normalize p v).totalDegree=p.totalDegree:=by
 unfold normalize MvPolynomial.totalDegree
 rw [←MvPolynomial.smul_eq_C_mul,MvPolynomial.support_smul_eq (inv_ne_zero hv)]
theorem source_normalize_top(p:Poly (ι:=ι))(v:ι→ℝ)(hv:MvPolynomial.eval v (top p)≠0):
 top (normalize p v)=MvPolynomial.C (MvPolynomial.eval v (top p))⁻¹*top p:=by
 unfold top
 rw [source_normalize_degree p v hv]
 unfold normalize
 rw [MvPolynomial.homogeneousComponent_C_mul]
 rfl
theorem source_normalize_line(p:Poly (ι:=ι))(x v w:ι→ℝ):
 line x w (normalize p v)=C (MvPolynomial.eval v (top p))⁻¹*line x w p:=by
 unfold normalize
 rw [map_mul,source_line_C]
theorem source_change (K:Set (ι→ℝ))(hK:Cone K)(p:Poly (ι:=ι))(v:ι→ℝ)(hv:v∈K)
 (hTop:∀w∈K,MvPolynomial.eval w (top p)≠0)
 (hSplit:∀x,(line x v p).Splits):
 (0<p.totalDegree→∀w∈K,MvPolynomial.eval w (D v (top p))≠0)∧
 ((∀x,(line x v p).roots.Nodup)→∀x w,w∈K→(line x w p).Splits∧(line x w p).roots.Nodup∧(line x w p).natDegree=p.totalDegree):=by
 let q:=normalize p v
 let c:=MvPolynomial.eval v (top p)
 have hc:c≠0:=hTop v hv
 have hqD:q.totalDegree=p.totalDegree:=source_normalize_degree p v hc
 have hqT:top q=MvPolynomial.C c⁻¹*top p:=source_normalize_top p v hc
 have hqN:MvPolynomial.eval v (top q)=1:=by rw [hqT,map_mul,MvPolynomial.eval_C];exact inv_mul_cancel₀ hc
 have hqNZ:∀w∈K,MvPolynomial.eval w (top q)≠0:=by
   intro w hw
   rw [hqT,map_mul,MvPolynomial.eval_C]
   exact mul_ne_zero (inv_ne_zero hc) (hTop w hw)
 have hqS:∀x,(line x v q).Splits:=by intro x;rw [source_normalize_line];exact (hSplit x).C_mul _
 have ray:∀w∈K,∀t:ℝ,0≤t→MvPolynomial.eval (fun i=>w i+t*v i) (top q)≠0:=fun w hw t ht=>hqNZ _ (source_ray K hK w v hw hv t ht)
 constructor
 · intro hd w hw
   have hdq:0<q.totalDegree:=by rwa [hqD]
   have H:=source_top_deriv q w v hqN hdq hqS (ray w hw)
   rw [hqT,source_D_smul,map_mul,MvPolynomial.eval_C] at H
   intro h
   rw [h,mul_zero] at H
   exact (lt_irrefl _ H)
 · intro hSimple x w hw
   have hqSimple:∀x,(line x v q).roots.Nodup:=by
     intro x
     rw [source_normalize_line,roots_C_mul _ (inv_ne_zero hc)]
     exact hSimple x
   have hcard:=source_simple_transfer q x w v hqN hqS hqSimple (ray w hw) (hqNZ w hw)
   rw [source_normalize_line,roots_C_mul _ (inv_ne_zero hc),hqD] at hcard
   have hd:=source_degree_exact x w p (hTop w hw)
   have hroots:(line x w p).roots.card=p.totalDegree:=le_antisymm (by simpa only [hd] using Polynomial.card_roots' (line x w p)) (hcard ▸ Multiset.toFinset_card_le _)
   exact ⟨Polynomial.splits_iff_card_roots.mpr (hroots.trans hd.symm),Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard.trans hroots.symm),hd⟩
#print axioms source_change
end
end LeeYangChangeDirection


