import LeeYangShellComplexF
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace LeeYangShellConjugate
noncomputable section
open LeeYangShellProduct LeeYangShellComplexF LeeYangShellRatio LeeYangShellWeightsExact
theorem source_Gconj (ξ:ℕ→ℝ)(G:ℂ→ℂ)(hG:Product ξ G)(z:ℂ):
    G (star z)=star (G z):=by
  have h1:=hG (star z)
  have h2:=Complex.continuous_conj.continuousAt.tendsto.comp (hG z)
  have he:(fun n=>star (besselPartial ξ z n))=besselPartial ξ (star z):=by
    funext n
    unfold besselPartial
    change (starRingEnd ℂ) (∏j∈Finset.range n,(1-z/(ξ j:ℂ)))=∏j∈Finset.range n,(1-star z/(ξ j:ℂ))
    simp
  change Tendsto (fun n=>star (besselPartial ξ z n)) atTop (𝓝 (star (G z))) at h2
  rw [he] at h2
  exact tendsto_nhds_unique h1 h2
theorem source_Fconj (ξ:ℕ→ℝ)(G:ℂ→ℂ)(hG:Product ξ G)(L m:ℝ)(z:ℂ):
    Fc L m G (star z)=star (Fc L m G z):=by
  unfold Fc
  rw [source_Gconj ξ G hG z]
  have hi:(∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*star z))=
      star (∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*z)):=by
    change (∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*star z))=
      (starRingEnd ℂ) (∫u in 0..m,(p L u:ℂ)*G ((r L u)^2*z))
    rw [←intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro u hu
    change (p L u:ℂ)*G ((r L u)^2*star z)=star ((p L u:ℂ)*G ((r L u)^2*z))
    have hco:star ((p L u:ℂ))=(p L u:ℂ):=Complex.conj_ofReal _
    rw [star_mul,hco,←source_Gconj ξ G hG]
    rw [mul_comm (G (star ((r L u)^2*z)))]
    change (p L u:ℂ)*G ((r L u)^2*star z)=(p L u:ℂ)*G (star ((r L u)^2*z))
    simp
  rw [hi]
  simp
#print axioms source_Gconj
#print axioms source_Fconj
end
end LeeYangShellConjugate
