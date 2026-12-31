import LeeYangEndpointRefutation
open MeasureTheory ENNReal
namespace LeeYangSharpCRefuted
open LeeYangWeightGrowth LeeYangRadialDirection LeeYangRadialEnergy LeeYangBridge LeeYangGaussianWeight LeeYangMainNew LeeYangEndpointRefutation
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V][Nonempty V]{n:ℕ}

/-- An explicit negation of the asserted endpoint counterexample, under
the paper's actual finite moment and all-weight LY hypotheses. The proof
actually establishes the endpoint theorem for every allowed J, using
only its required row weight, in source_endpoint_main. -/
theorem source_no_endpoint_counterexample (a0:Fin n)(hn:2≤n)(A:V→V→ℝ)
    (hSym:∀i j,A i j=A j i)(hA:∀i j,0≤A i j)(hK:0<opnorm A):
    ¬ ∃ ν:V→Measure (Fin n→ℝ),
      (∀ i,IsFiniteMeasure (ν i))∧(∀i,ν i≠0)∧(∀i,radial (ν i))∧
      (∀i,(∫⁻x,ENNReal.ofReal (Real.exp ((opnorm A/2)*sqNorm x)) ∂ν i)<∞)∧
      (∀i c,0≤c→∀t:ℂ,t.re≠0→transform (ν i) a0 c t≠0)∧
      ((∃h:V→Fin n→ℝ,realZ ν (fun i j _=>A i j) h=∞)∨
        ¬Differentiable ℂ (partition ν (fun i j _=>A i j))∨
        ∃h∈LeeYangAverageOriginal.D (V:=V) a0,partition ν (fun i j _=>A i j) h=0) := by
  rintro ⟨ν,hFin,hν,hRad,hMom,hLY,hBad⟩
  letI : ∀ i,IsFiniteMeasure (ν i) := hFin
  let J:V→V→Fin n→ℝ:=fun i j _=>A i j
  have hc (i:V):0≤weight A i := by unfold weight;exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _=>hA i j))
  have hMax : ∀ i j a,a≠a0→|J i j a|≤J i j a0 := by intro i j a _;exact (abs_of_nonneg (hA i j)).le
  have H:=source_endpoint_main a0 hn J (fun i j _=>hSym i j) hMax hK ν hν hRad hMom
    (fun i t ht=>hLY i (weight A i) (hc i) t ht)
  rcases hBad with ⟨h,hh⟩|h|⟨h,hd,hz⟩
  · exact (ne_of_lt (H.1 h)) hh
  · exact h H.2.2.1
  · exact H.2.2.2 h hd hz

#print axioms source_no_endpoint_counterexample
end
end LeeYangSharpCRefuted
