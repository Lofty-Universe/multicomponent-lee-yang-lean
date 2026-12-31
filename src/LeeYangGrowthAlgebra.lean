import LeeYangPowerMajorant
import Mathlib.Tactic
open BigOperators Finset Set MeasureTheory
namespace LeeYangGrowthAlgebra
open LeeYangPowerMajorant LeeYangGaussianMGF
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]
def Growth(D:Set ℝ)(F:ℝ→(I→ℝ)→ℝ):Prop:=
  ∃C:ℝ,0≤C∧∃N:ℕ,∀r∈D,∀x,|F r x|≤C*(radius x)^N
theorem source_bound {D:Set ℝ}(F:ℝ→(I→ℝ)→ℝ)(C:ℝ)(hC:0≤C)(h:∀r∈D,∀x,|F r x|≤C):Growth D F:=by
  exact ⟨C,hC,0,fun r hr x=>by simpa using h r hr x⟩
theorem source_const (D:Set ℝ)(c:ℝ):Growth D (fun _ (_:I→ℝ)=>c):=source_bound _ |c| (abs_nonneg _) (fun _ _ _=>le_rfl)
theorem source_coord (D:Set ℝ)(i:I):Growth D (fun _ x=>x i):=⟨1,by norm_num,1,fun r hr x=>by simpa using source_coord_le x i⟩
theorem source_restrict {D E:Set ℝ}{F:ℝ→(I→ℝ)→ℝ}(h:Growth D F)(hED:E⊆D):Growth E F:=by
  obtain ⟨C,hC,N,hN⟩:=h
  exact ⟨C,hC,N,fun r hr x=>hN r (hED hr) x⟩
theorem source_add {D:Set ℝ}{F G:ℝ→(I→ℝ)→ℝ}(hF:Growth D F)(hG:Growth D G):Growth D (fun r x=>F r x+G r x):=by
  obtain ⟨C,hC,N,hN⟩:=hF
  obtain ⟨B,hB,M,hM⟩:=hG
  refine ⟨C+B,add_nonneg hC hB,max N M,fun r hr x=>?_⟩
  calc
    |F r x+G r x|≤|F r x|+|G r x|:=abs_add_le _ _
    _≤C*(radius x)^N+B*(radius x)^M:=add_le_add (hN r hr x) (hM r hr x)
    _≤C*(radius x)^(max N M)+B*(radius x)^(max N M):=add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (source_radius_pos x) (le_max_left _ _)) hC)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (source_radius_pos x) (le_max_right _ _)) hB)
    _=(C+B)*(radius x)^(max N M):=by ring
theorem source_neg {D:Set ℝ}{F:ℝ→(I→ℝ)→ℝ}(hF:Growth D F):Growth D (fun r x=>-F r x):=by
  obtain ⟨C,hC,N,hN⟩:=hF
  exact ⟨C,hC,N,fun r hr x=>by simpa using hN r hr x⟩
theorem source_sub {D:Set ℝ}{F G:ℝ→(I→ℝ)→ℝ}(hF:Growth D F)(hG:Growth D G):Growth D (fun r x=>F r x-G r x):=by
  simpa only [sub_eq_add_neg] using source_add hF (source_neg hG)
theorem source_mul {D:Set ℝ}{F G:ℝ→(I→ℝ)→ℝ}(hF:Growth D F)(hG:Growth D G):Growth D (fun r x=>F r x*G r x):=by
  obtain ⟨C,hC,N,hN⟩:=hF
  obtain ⟨B,hB,M,hM⟩:=hG
  refine ⟨C*B,mul_nonneg hC hB,N+M,fun r hr x=>?_⟩
  rw [abs_mul,pow_add]
  have hR:0≤radius x:=by linarith [source_radius_pos x]
  calc
    |F r x| *|G r x|≤(C*(radius x)^N)*(B*(radius x)^M):=mul_le_mul (hN r hr x) (hM r hr x) (abs_nonneg _) (by positivity)
    _=C*B*((radius x)^N*(radius x)^M):=by ring
theorem source_sum {α:Type}(S:Finset α){D:Set ℝ}(F:α→ℝ→(I→ℝ)→ℝ)(h:∀j∈S,Growth D (F j)):
    Growth D (fun r x=>∑j∈S,F j r x):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using source_const (I:=I) D 0
  | @insert j S hj ih=>
    simp only [Finset.sum_insert hj]
    exact source_add (h j (Finset.mem_insert_self _ _)) (ih fun k hk=>h k (Finset.mem_insert_of_mem hk))
theorem source_integrable {D:Set ℝ}{F:ℝ→(I→ℝ)→ℝ}(hF:Growth D F)(r:ℝ)(hr:r∈D)
    (hM:AEStronglyMeasurable (F r) standard):Integrable (F r) standard:=by
  obtain ⟨C,hC,N,hN⟩:=hF
  apply source_growth_radius (F r) hM C hC N
  intro x
  simpa only [Real.norm_eq_abs] using hN r hr x
theorem source_dominator {D:Set ℝ}{F:ℝ→(I→ℝ)→ℝ}(hF:Growth D F):
    ∃B:(I→ℝ)→ℝ,Integrable B standard∧∀r∈D,∀x,‖F r x‖≤B x:=by
  obtain ⟨C,hC,N,hN⟩:=hF
  exact ⟨fun x=>C*(radius x)^N,(source_radius_integrable N).const_mul C,fun r hr x=>by simpa only [Real.norm_eq_abs] using hN r hr x⟩
#print axioms source_add
#print axioms source_mul
#print axioms source_dominator
end
end LeeYangGrowthAlgebra
