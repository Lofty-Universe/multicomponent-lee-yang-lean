import LeeYangComplexLine
import LeeYangGaussianMGF
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory ProbabilityTheory BigOperators Finset
namespace LeeYangGaussianMulti
open LeeYangGaussianPolynomial LeeYangGaussianMGF LeeYangComplexLine LeeYangLineDeriv
noncomputable section
variable {I ι:Type}[Fintype I][DecidableEq I][Fintype ι][DecidableEq ι]
def gEval (G:I→ℝ)(p:MvPolynomial I ℂ):ℂ:=MvPolynomial.eval (fun i=>(G i:ℂ)) p
theorem source_integrable (p:MvPolynomial I ℂ):Integrable (fun G:I→ℝ=>gEval G p) standard:=by
  classical
  have he: (fun G:I→ℝ=>gEval G p)=fun G=>∑a∈p.support,p.coeff a*∏i:I,(G i:ℂ)^a i:=by
    funext G
    unfold gEval
    conv_lhs=>rw [p.as_sum,map_sum]
    simp only [MvPolynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finsupp.prod_fintype _ _ (fun _=>by simp)]
  rw [he]
  apply integrable_finsetSum
  intro a ha
  have h:=Integrable.fintype_prod (ι:=I) (μ:=fun _=>gaussianReal 0 1) (f:=fun i (g:ℝ)=>(g:ℂ)^a i) (fun i=>by simpa using source_integrable_pow 1 1 (a i))
  exact h.const_mul _
def shiftedPoly (z:ι→ℂ)(c:I→ℂ)(v:I→ι→ℝ)(p:Poly (ι:=ι)):MvPolynomial I ℂ:=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Complex.ofRealHom) (fun i=>MvPolynomial.C (z i)+∑j:I,MvPolynomial.C (c j*(v j i:ℂ))*MvPolynomial.X j) p
theorem source_eval_shift (z:ι→ℂ)(c:I→ℂ)(v:I→ι→ℝ)(p:Poly (ι:=ι))(G:I→ℝ):
    gEval G (shiftedPoly z c v p)=evalC (fun i=>z i+∑j:I,c j*(G j:ℂ)*(v j i:ℂ)) p:=by
  have he:(MvPolynomial.eval (fun i:I=>(G i:ℂ))).comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp Complex.ofRealHom) (fun i:ι=>MvPolynomial.C (z i)+∑j:I,MvPolynomial.C (c j*(v j i:ℂ))*MvPolynomial.X j)) =
      evalC (fun i=>z i+∑j:I,c j*(G j:ℂ)*(v j i:ℂ)):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [source_eval_C]
    · intro i
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,source_eval_X]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
  exact DFunLike.congr_fun he p
theorem source_shift_integrable (z:ι→ℂ)(c:I→ℂ)(v:I→ι→ℝ)(p:Poly (ι:=ι)):
    Integrable (fun G:I→ℝ=>evalC (fun i=>z i+∑j:I,c j*(G j:ℂ)*(v j i:ℂ)) p) standard:=by
  simp_rw [←source_eval_shift]
  exact source_integrable _
#print axioms source_integrable
#print axioms source_eval_shift
#print axioms source_shift_integrable
end
end LeeYangGaussianMulti

