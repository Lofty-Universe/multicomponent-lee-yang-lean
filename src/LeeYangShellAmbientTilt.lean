import LeeYangShellAmbientMixture
open MeasureTheory Set Metric
open scoped ENNReal
namespace LeeYangShellAmbientTilt
open LeeYangSphereBallSlice LeeYangShellActualSphere LeeYangShellAmbientMixture
open LeeYangShellMomentFinal (L source_L)
noncomputable section
def cstar (m:ℕ):ℝ:=((k m:ℝ)-1)/2
def νraw (m:ℕ):Measure (Space (k m)):=(ambient m).withDensity (fun x=>ENNReal.ofReal (Real.exp (cstar m*‖x‖^2)))
def ν (m:ℕ):Measure (Space (k m)):=(νraw m univ)⁻¹ • νraw m
def U (m:ℕ)(x:Space (k m)):ℝ:=(k m:ℝ)*coord x^2-cstar m*‖x‖^2
def interacting (m:ℕ):Measure (Space (k m)):=(ν m).withDensity (fun x=>ENNReal.ofReal (Real.exp (U m x)))
def directTilt (m:ℕ):Measure (Space (k m)):=(ambient m).withDensity (fun x=>ENNReal.ofReal (Real.exp ((k m:ℝ)*coord x^2)))
theorem source_density_map {A B:Type*}[MeasurableSpace A][MeasurableSpace B](μ:Measure A)(f:A→B)(hf:Measurable f)(w:B→ℝ≥0∞)(hw:Measurable w):
 (μ.withDensity (w∘f)).map f=(μ.map f).withDensity w:=by
 ext s hs
 rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs]
 rw [←lintegral_indicator (hf hs),←lintegral_indicator hs,lintegral_map (hw.indicator hs) hf]
 congr 1
theorem source_cancel (m:ℕ):
 (νraw m).withDensity (fun x=>ENNReal.ofReal (Real.exp (U m x)))=directTilt m:=by
 have hU:Measurable (U m):=by unfold U coord;fun_prop
 unfold νraw directTilt
 rw [←withDensity_mul _ (by fun_prop) (hU.exp.ennreal_ofReal)]
 congr 1
 funext x
 simp only [Pi.mul_apply]
 rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
 congr 2
 unfold U
 ring
theorem source_direct_project (m:ℕ):
 (directTilt m).map coord=LeeYangShellInteractingProjection.tilt (L m) m (σ m):=by
 have hc:Measurable (coord:Space (k m)→ℝ):=by unfold coord;fun_prop
 unfold directTilt LeeYangShellInteractingProjection.tilt
 rw [show (fun x:Space (k m)=>ENNReal.ofReal (Real.exp ((k m:ℝ)*coord x^2)))=(fun y:ℝ=>ENNReal.ofReal (Real.exp ((k m:ℝ)*y^2)))∘coord by rfl,
     source_density_map _ _ hc _ (by fun_prop),source_projection]
 congr 1
 funext x
 simp [k]
theorem source_direct_scaled (m:ℕ):
 ((directTilt m univ)⁻¹ • directTilt m).map (fun x=>Real.sqrt (L m)*coord x)=LeeYangShellInteractingProjection.scaled (L m) m (σ m):=by
 have hc:Measurable (coord:Space (k m)→ℝ):=by unfold coord;fun_prop
 have he:(directTilt m).map coord univ=directTilt m univ:=by rw [Measure.map_apply hc MeasurableSet.univ,preimage_univ]
 unfold LeeYangShellInteractingProjection.scaled
 rw [←source_direct_project,he,←Measure.map_smul,Measure.map_map (by fun_prop) hc]
 rfl
#print axioms source_cancel
#print axioms source_direct_project
#print axioms source_direct_scaled
end
end LeeYangShellAmbientTilt
