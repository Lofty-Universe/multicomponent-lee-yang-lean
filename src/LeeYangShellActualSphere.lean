import LeeYangSphereScaleLaw
import LeeYangShellInteractingProjection
open MeasureTheory Set
namespace LeeYangShellActualSphere
open LeeYangSphereScaleLaw LeeYangSphereSliceMoments LeeYangSphereProjectionLaw
open LeeYangShellDensity LeeYangShellTiltBridge LeeYangShellProjectionMeasure LeeYangShellMomentFinal
noncomputable section
def k (m:ℕ):ℕ:=(L m)^2
def C (m:ℕ):ℝ:=1/I (k m) 0
def σ (m:ℕ)(u:ℝ):Measure ℝ:=sphereProjection (k m) (r (L m) u)
theorem source_slice (m:ℕ)(hm:1000000≤m)(u:ℝ)(hu:u∈Icc (0:ℝ) m):
 σ m u=projectedSphere (C m) (L m) u:=by
 obtain ⟨hL,hmL⟩:=source_L m hm
 have hL0:0<L m:=by omega
 have hr:0<r (L m) u:=by linarith [(source_r (L m) hL0 u hu.1 (hu.2.trans hmL)).1]
 have hk:0<k m:=by unfold k;positivity
 unfold σ
 rw [source_radius (k m) hk _ hr]
 unfold radiusLaw projectedSphere
 congr 1
 funext x
 congr 1
 unfold radiusDensity coordinateSlice sphereSlice C slice k
 rw [div_pow]
theorem source_prob (m:ℕ)(hm:1000000≤m):
 IsProbabilityMeasure (LeeYangShellInteractingProjection.scaled (L m) m (σ m)):=by
 apply LeeYangShellInteractingProjection.source_prob (C m) (by unfold C;positivity [source_pos (k m)]) m hm
 exact source_slice m hm
theorem source_fourth (m:ℕ)(hm:1000000≤m):
 0<(∫y:ℝ,y^4∂LeeYangShellInteractingProjection.scaled (L m) m (σ m))-3*(∫y:ℝ,y^2∂LeeYangShellInteractingProjection.scaled (L m) m (σ m))^2:=by
 apply LeeYangShellInteractingProjection.source_fourth (C m) (by unfold C;positivity [source_pos (k m)]) m hm
 exact source_slice m hm
#print axioms source_slice
#print axioms source_prob
#print axioms source_fourth
end
end LeeYangShellActualSphere
