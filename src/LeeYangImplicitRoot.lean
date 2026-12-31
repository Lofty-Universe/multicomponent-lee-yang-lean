import Mathlib.Analysis.Calculus.ImplicitContDiff
open Filter
open scoped Topology Classical ContDiff
namespace LeeYangImplicitRoot
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
theorem source_real_invertible (L:ℝ→L[ℝ]ℝ)(h:L 1≠0):L.IsInvertible:=by
 have hL:∀x:ℝ,L x=x*L 1:=by
   intro x
   calc
     _=L (x•(1:ℝ)):=by simp
     _=_:=by rw [L.map_smul,smul_eq_mul]
 let M:ℝ→L[ℝ]ℝ:=(L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
 apply ContinuousLinearMap.IsInvertible.of_inverse (g:=M)
 · ext x
   simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,M,ContinuousLinearMap.smul_apply,smul_eq_mul]
   rw [hL]
   field_simp
 · ext x
   simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,M,ContinuousLinearMap.smul_apply,smul_eq_mul]
   rw [hL]
   field_simp
theorem source_root_smooth {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
 (f:E×ℝ→ℝ)(r:E→ℝ)(a:E)(n:ℕ∞ω)(hn:n≠0)
 (hf:ContDiffAt ℝ n f (a,r a))(hR:ContinuousAt r a)(hbase:f (a,r a)=0)
 (hRoot:∀ᶠ x in 𝓝 a,f (x,r x)=0)
 (hDeriv:fderiv ℝ f (a,r a) (0,1)≠0):
 ContDiffAt ℝ n r a:=by
 have hI:(fderiv ℝ f (a,r a) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible:=source_real_invertible _ (by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] using hDeriv)
 let g:=hf.implicitFunction hn hI
 have hG:ContDiffAt ℝ n g a:=hf.contDiffAt_implicitFunction hn hI
 have hEq:=hf.eventually_apply_eq_iff_implicitFunction hn hI
 have hz:Tendsto (fun x=>(x,r x)) (𝓝 a) (𝓝 (a,r a)):=tendsto_id.prodMk_nhds hR
 apply hG.congr_of_eventuallyEq
 filter_upwards [hz.eventually hEq,hRoot] with x hx h0
 exact (hx.mp (h0.trans hbase.symm)).symm
#print axioms source_root_smooth
end
end LeeYangImplicitRoot


