import LeeYangSharpField
open MeasureTheory Set Finset
namespace LeeYangSharpFieldOriginal
open LeeYangSharpField LeeYangSphereUniform LeeYangBridge LeeYangGaussianWeight LeeYangWeightTransform
noncomputable section
theorem source_free_partition {n:ℕ}(μ:Measure (Fin n→ℝ))(h:Fin n→ℂ):
    partition (fun _ : Unit=>μ) (fun _ _ _=>0) (fun _=>h)=phi μ 0 h:=by
  unfold partition
  have he:(U (fun _ _ _=>0) : (Unit→Fin n→ℝ)→ℝ)=0:=by funext x; simp [U]
  rw [he]
  unfold hdot
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_add,Fintype.sum_unique]
  unfold phi full
  simp only [zero_mul,Complex.ofReal_zero,sub_zero]
  exact (measurePreserving_funUnique μ Unit).integral_comp' (fun x=>Complex.exp (∑a,h a*(x a:ℂ)))
theorem source_field_sharp_partition (n:ℕ)(hn:2≤n)(θ:ℝ)(hθ:0≤θ)(hθ':θ<1):
    ∃h:Unit→Fin n→ℂ,(∀i, θ*Real.sqrt (∑j∈univ.erase (first hn),(h i j).im^2)<(h i (first hn)).re)∧partition (fun _ : Unit=>σ n) (fun _ _ _=>0) h=0:=by
  obtain ⟨h,hD,hZ⟩:=source_field_sharp n hn θ hθ hθ'
  exact ⟨fun _=>h,fun _=>hD,(source_free_partition (σ n) h).trans hZ⟩
#print axioms source_free_partition
#print axioms source_field_sharp_partition
end
end LeeYangSharpFieldOriginal
