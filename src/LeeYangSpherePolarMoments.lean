import LeeYangSphereBallSlice
import Mathlib.MeasureTheory.Constructions.HaarToSphere
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangSpherePolarMoments
open LeeYangSphereBallSlice LeeYangSphereSliceMoments
noncomputable section
set_option maxHeartbeats 1000000
abbrev Ang (k:ℕ):=sphere (0:Space k) 1
def angular (k:ℕ):Measure (Ang k):=(volume:Measure (Space k)).toSphere
instance angularFinite (k:ℕ):IsFiniteMeasure (angular k):=by unfold angular;infer_instance
def angMom (k j:ℕ):ℝ:=∫s:Ang k,coord s.1^j ∂angular k
def radial (n j:ℕ):ℝ:=∫t:Ioi (0:ℝ),if (t:ℝ)<1 then (t:ℝ)^j else 0 ∂Measure.volumeIoiPow n
theorem source_dim(k:ℕ):Module.finrank ℝ (Space k)=2*k+3:=by
 have H:Module.finrank ℝ (Space k)=Module.finrank ℝ (ℝ×Tail k):=(WithLp.linearEquiv 2 ℝ (ℝ×Tail k)).finrank_eq
 rw [H,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace,Fintype.card_fin]
 omega
theorem source_radial (n j:ℕ):radial n j=1/((n:ℝ)+j+1):=by
 unfold radial Measure.volumeIoiPow
 have hf:Measurable (fun t:Ioi (0:ℝ)=>ENNReal.ofReal ((t:ℝ)^n)):=by fun_prop
 rw [integral_withDensity_eq_integral_toReal_smul hf (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
 simp_rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt (Subtype.property _)) _),smul_eq_mul]
 change (∫t:Ioi (0:ℝ), (fun x:ℝ=>x^n*(if x<1 then x^j else 0)) t.1 ∂Measure.comap Subtype.val volume)=_
 rw [integral_subtype_comap (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun x:ℝ=>x^n*(if x<1 then x^j else 0))]
 have he:(fun x:ℝ=>x^n*(if x<1 then x^j else 0))=(Iio (1:ℝ)).indicator (fun x=>x^(n+j)):=by
   funext x
   by_cases hx:x<1 <;> simp [hx,pow_add]
 rw [he,integral_indicator]
 · rw [Measure.restrict_restrict measurableSet_Iio,show Iio (1:ℝ)∩Ioi 0=Ioo 0 1 by ext;simp [and_comm],Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by norm_num),integral_pow]
   simp
 · exact measurableSet_Iio
theorem source_polar (k j:ℕ):
 ballMom k j=angMom k j/(((2*k+3:ℕ):ℝ)+(j:ℝ)):=by
 let f:Space k→ℝ:=(ball 0 1).indicator (fun x=>coord x^j)
 let T:={x:Space k|x≠0}
 let e:=homeomorphUnitSphereProd (Space k)
 let μ:Measure (Space k):=volume
 let h:=fun p:Ang k×Ioi (0:ℝ)=> f (e.symm p).1
 have hEq:∀p:Ang k×Ioi (0:ℝ),h p=(coord p.1.1)^j*(if (p.2:ℝ)<1 then (p.2:ℝ)^j else 0):=by
   intro p
   have hN:‖p.1.1‖=1:=by simpa [mem_sphere_zero_iff_norm] using p.1.property
   have hr:0<(p.2:ℝ):=p.2.property
   have he:(e.symm p).1=(p.2:ℝ) • p.1.1:=by simp [e]
   have hnorm:‖(e.symm p).1‖=(p.2:ℝ):=by rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hN,mul_one]
   by_cases hp:(p.2:ℝ)<1
   · have hM:(e.symm p).1∈ball (0:Space k) 1:=by rw [mem_ball_zero_iff,hnorm];exact hp
     change f (e.symm p).1=_
     rw [show f (e.symm p).1=coord (e.symm p).1^j by exact indicator_of_mem hM _]
     simp [he,coord,smul_eq_mul,mul_pow,hp,mul_comm]
   · have hM:(e.symm p).1∉ball (0:Space k) 1:=by rw [mem_ball_zero_iff,hnorm];exact hp
     simp [h,f,hM,hp]
 have hpMeas:=μ.measurePreserving_homeomorphUnitSphereProd
 have hDet:(∫x:({0}ᶜ:Set (Space k)), f x.1∂μ.comap Subtype.val)=
    ∫p,h p∂(angular k).prod (Measure.volumeIoiPow (Module.finrank ℝ (Space k)-1)):=by
   have H:=hpMeas.integral_comp (Homeomorph.measurableEmbedding e) h
   change (∫x:({0}ᶜ:Set (Space k)),h (e x)∂μ.comap Subtype.val)=_ at H
   simpa only [h,e.symm_apply_apply,angular,μ] using H
 unfold ballMom
 rw [←integral_indicator measurableSet_ball]
 change (∫x,f x∂μ)=_
 rw [←restrict_compl_singleton (μ:=μ) 0,←integral_subtype_comap (measurableSet_singleton _).compl f,hDet]
 simp_rw [hEq]
 rw [integral_prod_mul (fun s:Ang k=>coord s.1^j) (fun t:Ioi (0:ℝ)=>if (t:ℝ)<1 then (t:ℝ)^j else 0),source_dim]
 change angMom k j*radial (2*k+3-1) j=_
 rw [source_radial]
 push_cast
 ring
theorem source_ang_ratio(k j:ℕ):
 angMom k j/angMom k 0=I k j/I k 0:=by
 have H:=source_polar k j
 have H0:=source_polar k 0
 rw [source_ball] at H H0
 have hT:=source_tail_pos k
 have hI:=source_pos (k+1)
 have hN:0<((2*k+3:ℕ):ℝ):=by positivity
 have he:angMom k j/angMom k 0=(((j:ℝ)+2*k+3)/(2*k+3))*(I (k+1) j/I (k+1) 0):=by
   have hN2:0<((2*k+3:ℕ):ℝ)+j:=by positivity
   have A:angMom k j=tailVol k*I (k+1) j*(((2*k+3:ℕ):ℝ)+j):=(eq_div_iff hN2.ne').mp H |>.symm
   have B:angMom k 0=tailVol k*I (k+1) 0*((2*k+3:ℕ):ℝ):=(eq_div_iff hN.ne').mp (by simpa using H0) |>.symm
   rw [A,B]
   push_cast
   field_simp [hT.ne',hI.ne'] <;> ring
 rw [he,source_ratio k j]
#print axioms source_ang_ratio
end
end LeeYangSpherePolarMoments
