import LeeYangHurwitz
open Filter Set
open scoped Topology
namespace LeeYangAverageLimit
theorem source_nonvanishing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℕ → E→ℂ) (f : E→ℂ) (hP : ∀ m,Differentiable ℂ (p m))
    (hlim : TendstoLocallyUniformly p f atTop) (U : Set E) (hU : IsOpen U)
    (hNZ : ∀ m h,h∈U→p m h≠0) (h0 : f 0 ≠ 0) :
    ∀ h∈U,f h≠0 := by
  intro h hh
  let g : ℂ → E := fun t => t • h
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have he := LeeYangHurwitz.source_hurwitz (fun m => p m ∘ g) (f ∘ g)
    (fun m => (hP m).comp hg) (hlim.comp g hg.continuous) (g ⁻¹' U) (hU.preimage hg.continuous)
    (fun m z hz => hNZ m (g z) hz) 0 (by simpa [g,Function.comp_apply] using h0) 1
    (by simpa [g] using hh)
  simpa [g,Function.comp_apply] using he
#print axioms source_nonvanishing
end LeeYangAverageLimit
