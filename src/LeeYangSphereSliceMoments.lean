import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
open MeasureTheory Set
namespace LeeYangSphereSliceMoments
noncomputable section
set_option maxHeartbeats 1000000
def I (k j:ℕ):ℝ:=∫x in (-1:ℝ)..1,x^j*(1-x^2)^k
theorem source_recur (k j:ℕ):
 (2*((k:ℝ)+1))*I k j=((j:ℝ)+2*k+3)*I (k+1) j:=by
 let F:=fun x:ℝ=>x^(j+1)*(1-x^2)^(k+1)
 let h:=fun x:ℝ=>((j:ℝ)+1)*x^j*(1-x^2)^(k+1)-2*((k:ℝ)+1)*x^(j+2)*(1-x^2)^k
 have hD:∀x:ℝ,HasDerivAt F (h x) x:=by
   intro x
   have H1:HasDerivAt (fun x:ℝ=>x^(j+1)) (((j:ℝ)+1)*x^j) x:=by
     convert! (hasDerivAt_id x).pow (j+1) using 1 <;> simp [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
   have H2:HasDerivAt (fun x:ℝ=>1-x^2) (-2*x) x:=by
     convert! (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2) using 1 <;> try rfl
     simp <;> ring
   have H3:=H2.pow (k+1)
   have HH:=H1.mul H3
   convert! HH using 1 <;> try rfl
   simp only [h,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,Pi.mul_apply,Pi.pow_apply]
   ring
 have hCont:Continuous h:=by unfold h;fun_prop
 have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=-1) (b:=1) (fun x _=>hD x) (hCont.intervalIntegrable _ _)
 have h0:F 1-F (-1)=0:=by simp [F]
 rw [h0] at H
 unfold h at H
 have hA:Continuous (fun x:ℝ=>((j:ℝ)+1)*x^j*(1-x^2)^(k+1)):=by fun_prop
 have hB:Continuous (fun x:ℝ=>2*((k:ℝ)+1)*x^(j+2)*(1-x^2)^k):=by fun_prop
 rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at H
 simp_rw [mul_assoc,intervalIntegral.integral_const_mul] at H
 change ((j:ℝ)+1)*I (k+1) j-2*(((k:ℝ)+1)*I k (j+2))=0 at H
 have hSplit:I k j=I (k+1) j+I k (j+2):=by
   unfold I
   have hC:Continuous (fun x:ℝ=>x^j*(1-x^2)^(k+1)):=by fun_prop
   have hD':Continuous (fun x:ℝ=>x^(j+2)*(1-x^2)^k):=by fun_prop
   rw [←intervalIntegral.integral_add (hC.intervalIntegrable _ _) (hD'.intervalIntegrable _ _)]
   apply intervalIntegral.integral_congr
   intro x hx
   change x^j*(1-x^2)^k=x^j*(1-x^2)^(k+1)+x^(j+2)*(1-x^2)^k
   rw [pow_succ,pow_add]
   ring
 rw [hSplit]
 linarith
theorem source_pos (k:ℕ):0<I k 0:=by
 unfold I
 simp only [pow_zero,one_mul]
 rw [intervalIntegral.integral_of_le (by norm_num)]
 have hC:Continuous (fun x:ℝ=>(1-x^2)^k):=by fun_prop
 have hI:IntegrableOn (fun x:ℝ=>(1-x^2)^k) (Ioc (-1) 1):=(hC.intervalIntegrable _ _).1
 have hN:∀x∈Ioc (-1:ℝ) 1,0≤(1-x^2)^k:=by
   intro x hx
   have hx' : |x|≤1:=abs_le.mpr ⟨hx.1.le,hx.2⟩
   exact pow_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).2 hx')) _
 have hL:(∫x in Icc (-1/2:ℝ) (1/2),(3/4:ℝ)^k)≤∫x in Icc (-1/2:ℝ) (1/2),(1-x^2)^k:=by
   apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) (hC.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
   intro x hx
   have hX:|x|≤1/2:=abs_le.mpr ⟨by simpa [neg_div] using hx.1,hx.2⟩
   have hX2:x^2≤1/4:=by nlinarith [(abs_le.mp hX).1,(abs_le.mp hX).2,sq_abs x]
   exact pow_le_pow_left₀ (by norm_num) (by linarith) _
 have hSub:Icc (-1/2:ℝ) (1/2)⊆Ioc (-1) 1:=by intro x hx;exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
 have hAE:0≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] (fun x=> (1-x^2)^k):=by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx;exact hN x hx
 have hI2:=setIntegral_mono_set (s:=Icc (-1/2:ℝ) (1/2)) (t:=Ioc (-1:ℝ) 1) (μ:=volume) hI hAE (Filter.Eventually.of_forall (fun _ hx=>hSub hx))
 rw [setIntegral_const,Real.volume_real_Icc] at hL
 norm_num at hL
 exact (pow_pos (by norm_num:0<(3/4:ℝ)) k).trans_le (hL.trans (by simpa [neg_div] using hI2))
theorem source_ratio (k j:ℕ):
 I k j/I k 0=((j:ℝ)+2*k+3)/(2*k+3)*(I (k+1) j/I (k+1) 0):=by
 have H:=source_recur k j
 have H0:=source_recur k 0
 norm_num at H0
 have hK:0<(2:ℝ)*((k:ℝ)+1):=by positivity
 have hN:0<(2:ℝ)*k+3:=by positivity
 have h0:=source_pos k
 have h1:=source_pos (k+1)
 field_simp [hK.ne',hN.ne',h0.ne',h1.ne']
 nlinarith [congrArg (fun x:ℝ=>x*I k 0) H,congrArg (fun x:ℝ=>x*I k j) H0]
#print axioms source_recur
#print axioms source_pos
#print axioms source_ratio
end
end LeeYangSphereSliceMoments
