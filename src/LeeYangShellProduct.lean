import LeeYangShellRoots
import LeeYangShellMass
import Mathlib.Analysis.Normed.Ring.Lemmas
open Filter Set MeasureTheory Finset
open scoped BigOperators Topology
namespace LeeYangShellProduct
noncomputable section
def besselPartial (ξ:ℕ→ℝ)(z:ℂ)(n:ℕ):ℂ:=∏j∈range n,(1-z/(ξ j:ℂ))
def Product (ξ:ℕ→ℝ)(G:ℂ→ℂ):Prop:=∀z,Tendsto (besselPartial ξ z) atTop (𝓝 (G z))
theorem source_left_norm (ξ:ℕ→ℝ)(G:ℂ→ℂ)(hξ:∀i,0<ξ i)(hG:Product ξ G)
    (z:ℂ)(hz:z.re≤0)(r:ℝ)(hr:0≤r)(hr1:r≤1):
    ‖G ((r^2:ℝ)*z)‖≤‖G z‖:=by
  apply le_of_tendsto_of_tendsto' (hG ((r^2:ℝ)*z)).norm (hG z).norm
  intro n
  unfold besselPartial
  rw [norm_prod,norm_prod]
  apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
  intro i _
  exact LeeYangShellRoots.source_left_factor z hz r (ξ i) hr hr1 (hξ i)
theorem source_left_nonzero (ξ:ℕ→ℝ)(G:ℂ→ℂ)(hξ:∀i,0<ξ i)(hG:Product ξ G)
    (z:ℂ)(hz:z.re≤0):1≤‖G z‖:=by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hG z).norm
  intro n
  unfold besselPartial
  rw [norm_prod]
  apply Finset.one_le_prod
  intro i hi
  have h:=LeeYangShellRoots.source_left_factor z hz 0 (ξ i) (by norm_num) (by norm_num) (hξ i)
  simpa using h
theorem source_real (ξ:ℕ→ℝ)(G:ℂ→ℂ)(hξ:∀i,0<ξ i)(hG:Product ξ G)(t:ℝ):
    (G (t:ℂ)).im=0:=by
  have h:=Complex.continuous_im.continuousAt.tendsto.comp (hG (t:ℂ))
  have hzero: (fun n=>(besselPartial ξ (t:ℂ) n).im)=(fun n:ℕ=>(0:ℝ)):=by
    funext n
    have he:besselPartial ξ (t:ℂ) n=↑(∏j∈range n,(1-t/ξ j):ℝ):=by
      unfold besselPartial
      norm_cast
    rw [he]
    exact Complex.ofReal_im _
  change Tendsto (fun n=>(besselPartial ξ (t:ℂ) n).im) atTop (𝓝 (G (t:ℂ)).im) at h
  rw [hzero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
theorem source_real_neg (ξ:ℕ→ℝ)(G:ℂ→ℂ)(hξ:∀i,0<ξ i)(hG:Product ξ G)
    (t:ℝ)(ht:0≤t):1≤(G (-(t:ℂ))).re:=by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (Complex.continuous_re.continuousAt.tendsto.comp (hG (-(t:ℂ))))
  intro n
  have he:besselPartial ξ (-(t:ℂ)) n=↑(∏j∈range n,(1+t/ξ j):ℝ):=by
    unfold besselPartial
    push_cast
    apply Finset.prod_congr rfl
    intro i hi
    ring
  change 1≤(besselPartial ξ (-(t:ℂ)) n).re
  rw [he,Complex.ofReal_re]
  apply Finset.one_le_prod
  intro i hi
  have hh:=div_nonneg ht (hξ i).le
  linarith
#print axioms source_left_norm
#print axioms source_left_nonzero
#print axioms source_real
#print axioms source_real_neg
end
end LeeYangShellProduct
