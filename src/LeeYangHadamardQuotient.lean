import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.CauchyIntegral
open Set Filter
open scoped Topology
namespace LeeYangHadamardQuotient
noncomputable section
theorem source_quotient (f P:ℂ→ℂ)(hf:Differentiable ℂ f)(hP:Differentiable ℂ P)(hP0:P 0=1)(hf0:f 0≠0)
    (hOrder:∀z,analyticOrderAt f z=analyticOrderAt P z):
    ∃G:ℂ→ℂ,Differentiable ℂ G∧(∀z,G z≠0)∧G 0=f 0∧∀z,f z=G z*P z:=by
  have hfA:AnalyticOnNhd ℂ f Set.univ:=fun z _=>hf.analyticAt z
  have hPA:AnalyticOnNhd ℂ P Set.univ:=fun z _=>hP.analyticAt z
  let Q:ℂ→ℂ:=fun z=>f z/P z
  have hQ:MeromorphicOn Q Set.univ:=hfA.meromorphicOn.div hPA.meromorphicOn
  let G:=toMeromorphicNFOn Q Set.univ
  have hNF:MeromorphicNFOn G Set.univ:=meromorphicNFOn_toMeromorphicNFOn Q Set.univ
  have hPfinite:∀z,analyticOrderAt P z≠⊤:=fun z=>hPA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ (0:ℂ)) (Set.mem_univ z) (by rw [(hPA 0 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr (by simpa [hP0])];simp)
  have hord:∀z,meromorphicOrderAt G z=0:=by
    intro z
    unfold G
    rw [meromorphicOrderAt_toMeromorphicNFOn hQ (Set.mem_univ z)]
    unfold Q
    change meromorphicOrderAt (f/P) z=0
    rw [meromorphicOrderAt_div (hf.analyticAt z).meromorphicAt (hP.analyticAt z).meromorphicAt,
        (hf.analyticAt z).meromorphicOrderAt_eq,(hP.analyticAt z).meromorphicOrderAt_eq,hOrder z,←Nat.cast_analyticOrderNatAt (hPfinite z)]
    simp
  have hGA:AnalyticOnNhd ℂ G Set.univ:=fun z hz=>
    (hNF hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hord])
  have hG:Differentiable ℂ G:=fun z=>(hGA z (Set.mem_univ _)).differentiableAt
  have hGnz:∀z,G z≠0:=by
    intro z
    have hA:=hGA z (Set.mem_univ _)
    have H:=hord z
    rw [hA.meromorphicOrderAt_eq] at H
    exact hA.analyticOrderAt_eq_zero.mp (ENat.map_natCast_eq_zero.mp H)
  have hEq:∀z,P z≠0→G z=Q z:=by
    intro z hz
    have hQz:AnalyticAt ℂ Q z:=(hf.analyticAt z).div (hP.analyticAt z) hz
    unfold G
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hQ (Set.mem_univ z),(toMeromorphicNFAt_eq_self.mpr hQz.meromorphicNFAt)]
  refine ⟨G,hG,hGnz,?_,?_⟩
  · rw [hEq 0 (by simp [hP0])]
    unfold Q
    rw [hP0,div_one]
  · intro z
    by_cases hz:P z=0
    · rw [hz,mul_zero]
      exact (hf.analyticAt z).analyticOrderAt_ne_zero.mp (by rw [hOrder];exact (hP.analyticAt z).analyticOrderAt_ne_zero.mpr hz)
    · rw [hEq z hz]
      unfold Q
      field_simp
#print axioms source_quotient
end
end LeeYangHadamardQuotient