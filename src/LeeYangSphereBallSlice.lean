import LeeYangSphereSliceMoments
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Metric
namespace LeeYangSphereBallSlice
open LeeYangSphereSliceMoments
noncomputable section
set_option maxHeartbeats 1000000
abbrev Tail (k:ℕ):=EuclideanSpace ℝ (Fin (2*k+2))
abbrev Space (k:ℕ):=WithLp 2 (ℝ×Tail k)
def coord {k:ℕ}(x:Space k):ℝ:=x.fst
def ballMom (k j:ℕ):ℝ:=∫x in ball (0:Space k) 1,(coord x)^j
def tailVol (k:ℕ):ℝ:=volume.real (ball (0:Tail k) 1)
theorem source_tail_pos(k:ℕ):0<tailVol k:=by
 unfold tailVol
 exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
theorem source_mem {k:ℕ}(x:ℝ)(z:Tail k):
 WithLp.toLp 2 (x,z)∈ball (0:Space k) 1↔x^2+‖z‖^2<1:=by
 rw [mem_ball_zero_iff,←sq_lt_sq₀ (norm_nonneg _) (by norm_num),WithLp.prod_norm_sq_eq_of_L2]
 simp [Real.norm_eq_abs,sq_abs]
theorem source_section(k:ℕ)(x:ℝ)(hx:|x|<1):
 {z:Tail k|WithLp.toLp 2 (x,z)∈ball (0:Space k) 1}=ball 0 (Real.sqrt (1-x^2)):=by
 have hX:x^2<1:=by
   have H:=pow_lt_pow_left₀ hx (abs_nonneg _) (by decide:2≠0)
   simpa [sq_abs] using H
 ext z
 rw [mem_setOf_eq,source_mem,mem_ball_zero_iff]
 rw [←sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt (by linarith)]
 constructor <;> intro h <;> linarith
theorem source_section_empty(k:ℕ)(x:ℝ)(hx:1≤|x|):
 {z:Tail k|WithLp.toLp 2 (x,z)∈ball (0:Space k) 1}=∅:=by
 have hX:1≤x^2:=by have H:=pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hx 2;simpa [sq_abs] using H
 ext z
 rw [mem_setOf_eq,source_mem,mem_empty_iff_false]
 constructor
 · intro h;nlinarith [sq_nonneg ‖z‖]
 · simp
theorem source_inner(k j:ℕ)(x:ℝ):
 (∫z:Tail k,(ball (0:Space k) 1).indicator (fun w=>coord w^j) (WithLp.toLp 2 (x,z)))=
 (Ioo (-1:ℝ) 1).indicator (fun x=>tailVol k*(x^j*(1-x^2)^(k+1))) x:=by
 let S:={z:Tail k|WithLp.toLp 2 (x,z)∈ball (0:Space k) 1}
 have he:(fun z:Tail k=>(ball (0:Space k) 1).indicator (fun w=>coord w^j) (WithLp.toLp 2 (x,z)))=S.indicator (fun _=>x^j):=by
   funext z
   rfl
 rw [he]
 by_cases hx:|x|<1
 · have hx':x∈Ioo (-1:ℝ) 1:=(abs_lt.mp hx)
   have hS:S=ball 0 (Real.sqrt (1-x^2)):=source_section k x hx
   rw [hS,integral_indicator_const _ measurableSet_ball,indicator_of_mem hx']
   have hX:0≤1-x^2:=by have H:=pow_le_pow_left₀ (abs_nonneg _) hx.le 2;rw [sq_abs] at H;linarith
   have hVol:volume.real (ball (0:Tail k) (Real.sqrt (1-x^2)))=(1-x^2)^(k+1)*tailVol k:=by
     unfold tailVol
     rw [measureReal_def,Measure.addHaar_ball volume 0 (Real.sqrt_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg _) _),finrank_euclideanSpace,Fintype.card_fin]
     have he:(Real.sqrt (1-x^2))^(2*k+2)=(1-x^2)^(k+1):=by rw [show 2*k+2=2*(k+1) by omega,pow_mul,Real.sq_sqrt hX]
     rw [he]
     rfl
   rw [hVol,smul_eq_mul]
   ring
 · have hx':x∉Ioo (-1:ℝ) 1:=fun h=>hx (abs_lt.mpr h)
   have hS:S=∅:=source_section_empty k x (le_of_not_gt hx)
   rw [hS,indicator_empty,integral_zero,indicator_of_notMem hx']
theorem source_ball (k j:ℕ):ballMom k j=tailVol k*I (k+1) j:=by
 let f:= (ball (0:Space k) 1).indicator (fun w=>coord w^j)
 have hCont:Continuous (fun w:Space k=>coord w^j):=by unfold coord;fun_prop
 have hI:Integrable f:=by
   apply (integrable_indicator_iff measurableSet_ball).mpr
   exact (hCont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
 have hPres:=WithLp.volume_preserving_toLp (U:=ℝ) (V:=Tail k)
 have hE:MeasurableEmbedding (@WithLp.toLp 2 (ℝ×Tail k)):=(MeasurableEquiv.toLp 2 (ℝ×Tail k)).measurableEmbedding
 have hF:Integrable (fun p:ℝ×Tail k=>f (WithLp.toLp 2 p)) volume:=(hPres.integrable_comp_emb hE).mpr hI
 unfold ballMom
 rw [←integral_indicator measurableSet_ball]
 change (∫x,f x)=_
 rw [←hPres.integral_comp hE]
 change (∫p:ℝ×Tail k,f (WithLp.toLp 2 p)∂((volume:Measure ℝ).prod (volume:Measure (Tail k))))=_
 rw [integral_prod _ hF]
 unfold f
 simp_rw [source_inner k j]
 rw [integral_indicator measurableSet_Ioo,integral_const_mul]
 unfold I
 rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
#print axioms source_ball
end
end LeeYangSphereBallSlice
