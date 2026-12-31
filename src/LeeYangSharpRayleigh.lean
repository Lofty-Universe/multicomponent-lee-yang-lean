import LeeYangRadialEnergy
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Rayleigh
open Finset Matrix
namespace LeeYangSharpRayleigh
open LeeYangRadialEnergy
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
def quad (A:V→V→ℝ) (v:V→ℝ) := ∑ i,∑ j,A i j*v i*v j
def sq (v:V→ℝ) := ∑ i,v i^2
theorem source_rayleigh (A:V→V→ℝ) (v:V→ℝ) :
    ((Matrix.toEuclideanLin (A : Matrix V V ℝ)).toContinuousLinearMap).rayleighQuotient (WithLp.toLp 2 v) = quad A v / sq v := by
  unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf quad sq
  congr 1
  · simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, RCLike.conj_to_real, RCLike.re_to_real]
    apply sum_congr rfl
    intro i _
    change v i * (∑ j,A i j*v j) = _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  · simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
theorem source_abs_quad (A:V→V→ℝ) (hA:∀ i j,0≤A i j) (v:V→ℝ) :
    |quad A v| ≤ quad A (fun i=>|v i|) := by
  unfold quad
  calc
    _ ≤ ∑ i, |∑ j,A i j*v i*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,∑ j,|A i j*v i*v j| := sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp_rw [abs_mul,abs_of_nonneg (hA _ _)]
theorem source_positive_direction (A:V→V→ℝ) (hSym:∀i j,A i j=A j i)
    (hA:∀i j,0≤A i j) (b:ℝ) (hb:0<b) (hbn:2*b<opnorm A) :
    ∃ v:V→ℝ, 2*b*sq v < quad A v := by
  let L := (Matrix.toEuclideanLin (A : Matrix V V ℝ)).toContinuousLinearMap
  have hL : L.IsSymmetric := by
    change (Matrix.toEuclideanLin (A : Matrix V V ℝ)).IsSymmetric
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ext i j
    simpa [Matrix.conjTranspose_apply] using hSym j i
  have hn : 2*b < ⨆ x, |L.rayleighQuotient x| := by
    rw [← L.norm_eq_iSup_rayleighQuotient hL]
    exact hbn
  obtain ⟨x,hx⟩ := exists_lt_of_lt_ciSup hn
  let v := WithLp.ofLp x
  have hr := source_rayleigh A v
  change L.rayleighQuotient (WithLp.toLp 2 v) = _ at hr
  have he : WithLp.toLp 2 v = x := rfl
  rw [he] at hr
  rw [hr,abs_div,abs_of_nonneg (show 0≤sq v by unfold sq; positivity)] at hx
  have hp : 0<sq v := by
    by_contra! h
    have hh : sq v = 0 := le_antisymm h (by unfold sq; positivity)
    rw [hh,div_zero] at hx
    linarith
  refine ⟨fun i=>|v i|,?_⟩
  have hz := (lt_div_iff₀ hp).mp hx
  have hq:=source_abs_quad A hA v
  have hs : sq (fun i=>|v i|)=sq v := by simp [sq,sq_abs]
  rw [hs]
  exact hz.trans_le hq
#print axioms source_positive_direction
end
end LeeYangSharpRayleigh
