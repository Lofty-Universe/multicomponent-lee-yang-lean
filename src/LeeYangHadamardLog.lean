import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
open Set Filter Metric
open scoped Topology
namespace LeeYangHadamardLog
noncomputable section
theorem source_log (G:ℂ→ℂ)(hG:Differentiable ℂ G)(hnz:∀z,G z≠0)(hG0:G 0=1):
    ∃g:ℂ→ℂ,Differentiable ℂ g∧g 0=0∧∀z,Complex.exp (g z)=G z:=by
  have hNZ:(0:ℂ)∉G '' Set.univ:=by rintro ⟨z,_,hz⟩;exact hnz z hz
  letI:ContractibleSpace (Set.univ:Set ℂ):=convex_univ.contractibleSpace Set.univ_nonempty
  have hU:IsSimplyConnected (Set.univ:Set ℂ):=by unfold IsSimplyConnected;infer_instance
  obtain ⟨g,hgc,hExp⟩:=Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ hG.continuous.continuousOn hNZ
  have he:∀z,Complex.exp (g z)=G z:=fun z=>hExp (Set.mem_univ z)
  have hcont:Continuous g:=continuousOn_univ.mp hgc
  let g':ℂ→ℂ:=fun z=>g z-g 0
  have he':∀z,Complex.exp (g' z)=G z:=by intro z;unfold g';rw [Complex.exp_sub,he,he,hG0,div_one]
  have hc':Continuous g':=hcont.sub continuous_const
  refine ⟨g',?_ ,sub_self _,he'⟩
  intro z
  let q:ℂ→ℂ:=fun w=>G w/G z
  have hq:Differentiable ℂ q:=hG.div_const _
  have hqz:q z=1:=div_self (hnz z)
  have hSlit:q z∈Complex.slitPlane:=by rw [hqz]; simp
  have hd: DifferentiableAt ℂ (fun w=>Complex.log (q w)+g' z) z:=
    ((Complex.differentiableAt_log hSlit).comp z (hq z)).add (differentiableAt_const _)
  have him: Tendsto (fun w=>(g' w-g' z).im) (𝓝 z) (𝓝 0):=by
    have hc:Continuous (fun w:ℂ=>(g' w-g' z).im):=Complex.continuous_im.comp (hc'.sub (continuous_const : Continuous (fun _ : ℂ => g' z)))
    have H:=hc.continuousAt (x:=z)
    change Tendsto (fun w:ℂ=>(g' w-g' z).im) (𝓝 z) (𝓝 ((g' z-g' z).im)) at H
    simpa only [sub_self,Complex.zero_im] using H
  have hloc:∀ᶠw in 𝓝 z,-Real.pi<(g' w-g' z).im ∧ (g' w-g' z).im<Real.pi:=
    him.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hloc] with w hw
  have hqexp:q w=Complex.exp (g' w-g' z):=by unfold q;rw [Complex.exp_sub,he',he']
  rw [hqexp,Complex.log_exp hw.1 hw.2.le]
  ring
theorem source_log_re (G g:ℂ→ℂ)(he:∀z,Complex.exp (g z)=G z)(z:ℂ):
    (g z).re=Real.log ‖G z‖:=by
  rw [←he,Complex.norm_exp,Real.log_exp]
#print axioms source_log
#print axioms source_log_re
end
end LeeYangHadamardLog