import LeeYangGaussianSource
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory ProbabilityTheory BigOperators Finset
namespace LeeYangBridge
open LeeYangEdge LeeYangGaussianWeight LeeYangGaussianMGF LeeYangGaussianSource
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V] {n:ℕ}
def hdot(h:V→Fin n→ℂ)(x:V→Fin n→ℝ):ℂ:=∑i:V,∑a:Fin n,h i a*(x i a:ℂ)
def wnorm(A:V→V→ℝ)(x:V→Fin n→ℝ):ℝ:=∑i:V,weight A i*normSq (x i)
def linear(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(G:Idx V n→ℝ)(x:V→Fin n→ℝ):ℝ:=∑i:V,dot (field A J G i) (x i)
def integrand(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(h:V→Fin n→ℂ)(G:Idx V n→ℝ)(x:V→Fin n→ℝ):ℂ:=
  Complex.exp (hdot h x-(wnorm A x:ℂ)+(linear A J G x:ℂ))
theorem source_inner(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hSym:∀i j,A i j=A j i)(hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
  (h:V→Fin n→ℂ)(x:V→Fin n→ℝ):
    ∫G:Idx V n→ℝ,integrand A J h G x ∂standard=Complex.exp ((U J x:ℂ)+hdot h x):=by
  simp_rw [integrand,Complex.exp_add,←Complex.ofReal_exp]
  rw [integral_const_mul,integral_complex_ofReal]
  have hG:∫G:Idx V n→ℝ,Real.exp (linear A J G x) ∂standard=Real.exp (wnorm A x+U J x):=by
    have H:=source_gauss A J hSym hA hJ x
    unfold mgf linear wnorm at *
    simpa using H
  rw [hG,Complex.ofReal_exp,←Complex.exp_add,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem source_field_cont(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(k:V)(a:Fin n):
    Continuous (fun G:Idx V n→ℝ=>field A J G k a):=by
  unfold field
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  apply continuous_const.mul
  apply Continuous.add
  · by_cases h1:k=i
    · simpa only [if_pos h1] using (continuous_apply ((i,j),a,false) : Continuous (fun G:Idx V n→ℝ=>G ((i,j),a,false)))
    · simp only [if_neg h1]; exact continuous_const
  · by_cases h2:k=j
    · simp only [if_pos h2];fun_prop
    · simp only [if_neg h2];exact continuous_const
theorem source_norm(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hSym:∀i j,A i j=A j i)(hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (h:V→Fin n→ℂ)(x:V→Fin n→ℝ):
    Integrable (fun G:Idx V n→ℝ=>integrand A J h G x) standard ∧
    (∫G:Idx V n→ℝ,‖integrand A J h G x‖ ∂standard)=Real.exp (U J x+(hdot h x).re):=by
  letI:IsProbabilityMeasure (standard (I:=Idx V n)):=source_prob
  have hG:=source_gauss A J hSym hA hJ x
  have hp:0<mgf (fun G:Idx V n→ℝ=>linear A J G x) standard 1:=by
    change 0<mgf (fun G:Idx V n→ℝ=>∑i:V,dot (field A J G i) (x i)) standard 1
    rw [hG];positivity
  have hI:Integrable (fun G:Idx V n→ℝ=>Real.exp (linear A J G x)) standard:=by
    simpa using (mgf_pos_iff.mp hp)
  have hN(G:Idx V n→ℝ):‖integrand A J h G x‖=Real.exp ((hdot h x).re-wnorm A x)*Real.exp (linear A J G x):=by
    unfold integrand
    rw [Complex.norm_exp]
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Real.exp_add]
  have hCont:Continuous (fun G:Idx V n→ℝ=>integrand A J h G x):=by
    unfold integrand linear dot
    apply Complex.continuous_exp.comp
    apply continuous_const.add
    apply Complex.continuous_ofReal.comp
    apply continuous_finset_sum
    intro i hi
    apply continuous_finset_sum
    intro a ha
    exact (source_field_cont A J i a).mul continuous_const
  constructor
  · apply (integrable_norm_iff hCont.aestronglyMeasurable).mp
    simp_rw [hN]
    exact hI.const_mul _
  · simp_rw [hN]
    rw [integral_const_mul]
    have hInt:∫G:Idx V n→ℝ,Real.exp (linear A J G x) ∂standard=Real.exp (wnorm A x+U J x):=by
      change ∫G:Idx V n→ℝ,Real.exp (∑i:V,dot (field A J G i) (x i)) ∂standard=_
      simpa [mgf,one_mul,wnorm] using hG
    rw [hInt,←Real.exp_add]
    congr 1
    ring
def Phi (ν:V→Measure (Fin n→ℝ))(A:V→V→ℝ)(i:V)(z:Fin n→ℂ):ℂ:=
  ∫x,Complex.exp ((∑a:Fin n,z a*(x a:ℂ))-(weight A i*normSq x:ℝ)) ∂ν i
def partition (ν:V→Measure (Fin n→ℝ))(J:V→V→Fin n→ℝ)(h:V→Fin n→ℂ):ℂ:=
  ∫x,Complex.exp ((U J x:ℂ)+hdot h x) ∂Measure.pi ν
theorem source_product(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(h:V→Fin n→ℂ)(G:Idx V n→ℝ)
    (ν:V→Measure (Fin n→ℝ))[∀i,SigmaFinite (ν i)]:
    ∫x,integrand A J h G x ∂Measure.pi ν=∏i:V,Phi ν A i (fun a=>h i a+(field A J G i a:ℂ)):=by
  unfold Phi
  rw [←integral_fintype_prod_eq_prod]
  apply integral_congr_ae
  filter_upwards with x
  unfold integrand hdot wnorm linear dot
  push_cast
  rw [←Complex.exp_sum]
  congr 1
  simp_rw [add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring
theorem source_bridge(A:V→V→ℝ)(J:V→V→Fin n→ℝ)(hSym:∀i j,A i j=A j i)(hA:∀i j,0≤A i j)(hJ:∀i j a,|J i j a|≤A i j)
    (h:V→Fin n→ℂ)(ν:V→Measure (Fin n→ℝ))[∀i,SigmaFinite (ν i)]
    (hInt:Integrable (fun x:V→Fin n→ℝ=>Real.exp (U J x+(hdot h x).re)) (Measure.pi ν)):
    partition ν J h=∫G:Idx V n→ℝ,∏i:V,Phi ν A i (fun a=>h i a+(field A J G i a:ℂ)) ∂standard:=by
  letI:IsProbabilityMeasure (standard (I:=Idx V n)):=source_prob
  have hMeas:Continuous (fun w:(V→Fin n→ℝ)×(Idx V n→ℝ)=>integrand A J h w.2 w.1):=by
    unfold integrand hdot wnorm linear dot normSq weight
    apply Complex.continuous_exp.comp
    have hA0:Continuous (fun w:(V→Fin n→ℝ)×(Idx V n→ℝ)=>∑ i:V,∑a:Fin n,h i a*(w.1 i a:ℂ)):=by fun_prop
    have hN0:Continuous (fun w:(V→Fin n→ℝ)×(Idx V n→ℝ)=>∑ i:V,(1/2*∑j:V,A i j)*dot (w.1 i) (w.1 i)):=by unfold dot;fun_prop
    apply (hA0.sub (Complex.continuous_ofReal.comp hN0)).add
    apply Complex.continuous_ofReal.comp
    apply continuous_finset_sum
    intro i hi
    apply continuous_finset_sum
    intro a ha
    exact ((source_field_cont A J i a).comp continuous_snd).mul (by fun_prop)
  have hIntegrable:Integrable (Function.uncurry (fun x G=>integrand A J h G x)) ((Measure.pi ν).prod standard):=by
    refine (integrable_prod_iff hMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun x=>(source_norm A J hSym hA hJ h x).1),?_⟩
    simp_rw [(source_norm A J hSym hA hJ h _).2]
    exact hInt
  unfold partition
  simp_rw [←source_inner A J hSym hA hJ h]
  rw [integral_integral_swap hIntegrable]
  simp_rw [source_product A J h _ ν]
#print axioms source_inner
#print axioms source_norm
#print axioms source_product
#print axioms source_bridge
end
end LeeYangBridge
