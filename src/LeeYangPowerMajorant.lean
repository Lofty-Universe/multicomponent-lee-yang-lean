import LeeYangGaussianGrowth
import Mathlib.Tactic
open BigOperators Finset MeasureTheory
namespace LeeYangPowerMajorant
open LeeYangGaussianMGF LeeYangGaussianGrowth
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]
def radius(x:I→ℝ):ℝ:=1+∑i,|x i|
theorem source_radius_pos (x:I→ℝ):1≤radius x:=by unfold radius;exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>abs_nonneg _)
theorem source_coord_le(x:I→ℝ)(i:I):|x i|≤radius x:=by
  have h:=Finset.single_le_sum (f:=fun i=>|x i|) (fun i _=>abs_nonneg _) (Finset.mem_univ i)
  unfold radius;linarith
theorem source_power_bound (x:I→ℝ)(n:ℕ):
    (radius x)^n≤((Fintype.card I:ℝ)+1)^n*majorant n x:=by
  let S:Finset ℝ:=insert 1 (Finset.univ.image fun i:I=>|x i|)
  have hS:S.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  let M:=S.max' hS
  have hM:1≤M:=Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hcoord(i:I):|x i|≤M:=by
    have hm:|x i|∈S:=Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact Finset.le_max' S _ hm
  have hR:radius x≤((Fintype.card I:ℝ)+1)*M:=by
    have hSum:(∑i:I,|x i|)≤∑_:I,M:=Finset.sum_le_sum fun i _=>hcoord i
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hSum
    unfold radius
    nlinarith
  have hMpow:M^n≤majorant n x:=by
    have hm:M∈S:=Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with hm|hm
    · rw [hm,one_pow]
      unfold majorant;exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>by positivity)
    · obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hm
      rw [←he]
      have hh:=Finset.single_le_sum (f:=fun i:I=>|x i|^n) (fun i _=>by positivity) (Finset.mem_univ i)
      unfold majorant;linarith
  calc
    (radius x)^n≤(((Fintype.card I:ℝ)+1)*M)^n:=pow_le_pow_left₀ (by linarith [source_radius_pos x]) hR _
    _=((Fintype.card I:ℝ)+1)^n*M^n:=mul_pow _ _ _
    _≤((Fintype.card I:ℝ)+1)^n*majorant n x:=mul_le_mul_of_nonneg_left hMpow (by positivity)
theorem source_radius_integrable(n:ℕ):Integrable (fun x:I→ℝ=>(radius x)^n) standard:=by
  apply source_growth (C:=((Fintype.card I:ℝ)+1)^n) (n:=n)
  · apply Continuous.aestronglyMeasurable
    unfold radius
    apply Continuous.pow
    apply continuous_const.add
    apply continuous_finset_sum
    intro i _
    exact (continuous_apply i).abs
  · intro x
    rw [Real.norm_of_nonneg (by have h:=source_radius_pos x;positivity)]
    exact source_power_bound x n
theorem source_growth_radius {E:Type*}[NormedAddCommGroup E](f:(I→ℝ)→E)
    (hf:AEStronglyMeasurable f standard)(C:ℝ)(hC:0≤C)(n:ℕ)(h:∀x,‖f x‖≤C*(radius x)^n):Integrable f standard:=by
  apply ((source_radius_integrable n).const_mul C).mono' hf
  exact ae_of_all _ h
#print axioms source_power_bound
#print axioms source_radius_integrable
#print axioms source_growth_radius
end
end LeeYangPowerMajorant
