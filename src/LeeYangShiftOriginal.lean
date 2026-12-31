import LeeYangRadialUnconditional
import LeeYangPartitionClass
open MeasureTheory Set Finset
open scoped ENNReal
namespace LeeYangShiftOriginal
open LeeYangWeightGrowth LeeYangWeightTransform LeeYangRadialDirection LeeYangGaussianWeight LeeYangBridge LeeYangPartitionClass
noncomputable section
set_option maxHeartbeats 800000
variable {n:ℕ}
theorem source_compact_integrable (μ:Measure (Fin n→ℝ))[IsFiniteMeasure μ](R:ℝ)(hR:0≤R)(hS:∀ᵐ x∂μ,sqNorm x≤R^2)(f:(Fin n→ℝ)→ℝ)(hf:Continuous f):Integrable f μ:=by
  let K:Set (Fin n→ℝ):=Metric.closedBall 0 R
  obtain ⟨C,hC⟩:= (isCompact_closedBall (0:Fin n→ℝ) R).exists_bound_of_continuousOn hf.continuousOn
  apply Integrable.of_bound hf.aestronglyMeasurable C
  filter_upwards [hS] with x hx
  apply hC
  rw [mem_closedBall_zero_iff]
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  rw [Real.norm_eq_abs]
  have H:(x i)^2≤sqNorm x:=single_le_sum (fun _ _=>sq_nonneg _) (mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) hR).mp (by simpa [sq_abs] using H.trans hx)
def tilt (ν:Measure (Fin n→ℝ))(a c:ℝ):Measure (Fin n→ℝ):=ν.withDensity (fun x=>ENNReal.ofReal (Real.exp ((a/2-c)*sqNorm x)))
def A (a:ℝ):Unit→Unit→ℝ:=fun _ _=>a
def J (a0:Fin n)(a:ℝ):Unit→Unit→Fin n→ℝ:=fun _ _ i=>if i=a0 then a else -a
def shift (ν:Measure (Fin n→ℝ))(a0:Fin n)(a c:ℝ)(h:Fin n→ℂ):ℂ:=
  ∫x,Complex.exp ((a*(x a0)^2-c*sqNorm x:ℝ)+∑i,h i*(x i:ℂ))∂ν
theorem source_finite (ν:Measure (Fin n→ℝ))[IsFiniteMeasure ν](R a c:ℝ)(hR:0≤R)(hA:0≤a/2-c)(hS:∀ᵐ x∂ν,sqNorm x≤R^2):IsFiniteMeasure (tilt ν a c):=by
  constructor
  unfold tilt
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_le_of_lt (lintegral_mono_ae (g:=fun _=>ENNReal.ofReal (Real.exp ((a/2-c)*R^2))) ?_)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · filter_upwards [hS] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hA))
theorem source_tilt_support (ν:Measure (Fin n→ℝ))(R a c:ℝ)(hS:∀ᵐ x∂ν,sqNorm x≤R^2):∀ᵐ x∂tilt ν a c,sqNorm x≤R^2:=
  hS.filter_mono (Measure.ae_mono' (withDensity_absolutelyContinuous _ _))
theorem source_U (a0:Fin n)(a:ℝ)(x:Unit→Fin n→ℝ):
    U (J a0 a) x=a*(x () a0)^2-a/2*sqNorm (x ()):=by
  unfold U J sqNorm
  simp only [Fintype.sum_unique]
  rw [←sum_erase_add _ _ (mem_univ a0)]
  rw [←sum_erase_add _ _ (mem_univ a0)]
  simp only [if_pos rfl]
  have he: (∑ i∈univ.erase a0,(if i=a0 then a else -a)*x () i*x () i)= -a*(∑ i∈univ.erase a0,(x () i)^2):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [if_neg (mem_erase.mp hi).1]
    ring
  rw [he]
  simp
  ring
theorem source_Phi (ν:Measure (Fin n→ℝ))(a c:ℝ)(z:Fin n→ℂ):
    Phi (fun _ : Unit=>tilt ν a c) (A a) () z=phi ν c z:=by
  unfold Phi phi full tilt A weight
  simp only [Fintype.sum_unique]
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold sqNorm;fun_prop) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    unfold LeeYangGaussianWeight.normSq LeeYangEdge.dot sqNorm
    push_cast
    ring_nf)
theorem source_part (ν:Measure (Fin n→ℝ))[IsFiniteMeasure ν](R a c:ℝ)(hR:0≤R)(ha:0≤a/2-c)(hS:∀ᵐ x∂ν,sqNorm x≤R^2)(a0:Fin n)(h:Fin n→ℂ):
    partition (fun _ : Unit=>tilt ν a c) (J a0 a) (fun _=>h)=shift ν a0 a c h:=by
  letI:=source_finite ν R a c hR ha hS
  let μ:=tilt ν a c
  unfold partition
  simp_rw [source_U]
  unfold hdot
  simp only [Fintype.sum_unique]
  let g: (Fin n→ℝ)→ℂ:=fun x=>Complex.exp ((a*(x a0)^2-a/2*sqNorm x:ℝ)+∑i,h i*(x i:ℂ))
  change (∫x,g (x ())∂Measure.pi (fun _ : Unit=>μ))=_
  rw [show (∫x,g (x ())∂Measure.pi (fun _ : Unit=>μ))=∫x,g x∂μ from (measurePreserving_funUnique μ Unit).integral_comp' g]
  unfold g μ tilt shift
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold sqNorm;fun_prop) (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring)
theorem source_integrability (ν:Measure (Fin n→ℝ))[IsFiniteMeasure ν](R a c:ℝ)(hR:0≤R)(ha':0≤a/2-c)(hS:∀ᵐ x∂ν,sqNorm x≤R^2)(a0:Fin n)(h:Unit→Fin n→ℂ):
    Integrable (fun x:Unit→Fin n→ℝ=>Real.exp (U (J a0 a) x+(hdot h x).re)) (Measure.pi (fun _ : Unit=>tilt ν a c)):=by
  let μ:=tilt ν a c
  letI:IsFiniteMeasure μ:=source_finite ν R a c hR ha' hS
  let g: (Fin n→ℝ)→ℝ:=fun x=>Real.exp (a*(x a0)^2-a/2*sqNorm x+(∑i,h () i*(x i:ℂ)).re)
  have hg:Integrable g μ:=source_compact_integrable μ R hR (source_tilt_support ν R a c hS) g (by unfold g sqNorm;fun_prop)
  have he:(fun x:Unit→Fin n→ℝ=>Real.exp (U (J a0 a) x+(hdot h x).re))=fun x=>g (x ()):=by
    funext x
    rw [source_U]
    unfold g hdot
    simp only [Fintype.sum_unique]
  rw [he]
  exact (measurePreserving_funUnique μ Unit).integrable_comp_of_integrable hg
theorem source_shift (ν:Measure (Fin n→ℝ))[IsFiniteMeasure ν](hν:ν≠0)(hRad:radial ν)(R a c:ℝ)(hR:0≤R)(hc:0≤c)(ha:2*c≤a)(hS:∀ᵐ x∂ν,sqNorm x≤R^2)(a0:Fin n)
    (hLY:∀t:ℂ,t.re≠0→transform ν a0 c t≠0):
    ∀h:Fin n→ℂ,Real.sqrt (∑i∈univ.erase a0,(h i).im^2)<(h a0).re→shift ν a0 a c h≠0:=by
  have hA:0≤a:=by linarith
  have ha':0≤a/2-c:=by linarith
  let μ:=tilt ν a c
  letI:IsFiniteMeasure μ:=source_finite ν R a c hR ha' hS
  have hMom:=source_compact_integrable ν R hR hS (fun x=>Real.exp (1*sqNorm x)) (by unfold sqNorm;fun_prop)
  obtain ⟨C,α,b,hC,hα,hb,hpos,hF⟩:=LeeYangRadialUnconditional.source_class ν hν hRad 1 c (by norm_num) hc hMom a0 hLY
  let ν' : Unit→Measure (Fin n→ℝ):=fun _=>μ
  haveI(i:Unit):IsFiniteMeasure (ν' i):=inferInstanceAs (IsFiniteMeasure μ)
  have hInt (h:Unit→Fin n→ℂ):Integrable (fun x:Unit→Fin n→ℝ=>Real.exp (U (J a0 a) x+(hdot h x).re)) (Measure.pi ν'):=source_integrability ν R a c hR ha' hS a0 h
  have hPart:=source_partition a0 (A a) (J a0 a) (fun _ _=>rfl) (fun _ _=>hA)
    (fun _ _ i=>by unfold J A;split <;> simp [abs_of_nonneg hA,abs_neg]) (fun _ _=>by simp [J,A]) ν' hInt
    (fun _=>C) (fun _=>α) (fun _=>b) (fun _=>hC) (fun _=>hα) (fun _=>hb) (fun _ _=>hpos _)
    (fun i z=>by cases i;change Phi (fun _ : Unit=>tilt ν a c) (A a) () z=_;rw [source_Phi,hF])
  intro h hh
  rw [←source_part ν R a c hR ha' hS a0 h]
  apply hPart.2
  intro i
  exact hh
#print axioms source_U
#print axioms source_Phi
#print axioms source_part
#print axioms source_shift
end
end LeeYangShiftOriginal
