import LeeYangGaussianMulti
import LeeYangGaussianExpSingle
open MeasureTheory ProbabilityTheory BigOperators Finset
namespace LeeYangGaussianExpSeq
open LeeYangLineDeriv LeeYangComplexLine LeeYangOperator LeeYangExpAlgebra LeeYangGaussianMGF LeeYangGaussianMulti LeeYangGaussianExpSingle
noncomputable section
set_option maxHeartbeats 700000
variable {ι:Type}[Fintype ι][DecidableEq ι]
def seq(q:ℕ):∀n,(Fin n→ℝ)→(Fin n→ι→ℝ)→Poly (ι:=ι)→Poly (ι:=ι)
  | 0, _, _, p => p
  | n+1, s, v, p =>seq q n (fun j=>s j.succ) (fun j=>v j.succ) (expFin q (s 0) ((Dlin (v 0))^2) p)
theorem source_integral {n:ℕ}(q:ℕ)(z:ι→ℂ)(c:Fin n→ℂ)(s:Fin n→ℝ)(v:Fin n→ι→ℝ)
    (hc:∀j,c j^2/2=(s j:ℂ))(p:Poly (ι:=ι))(hp:p.totalDegree<2*(q+1)):
    (∫G:Fin n→ℝ,evalC (fun i=>z i+∑j:Fin n,c j*(G j:ℂ)*(v j i:ℂ)) p ∂standard)=evalC z (seq q n s v p):=by
  induction n generalizing p z with
  | zero=>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,seq]
    letI:=source_prob (I:=Fin 0)
    simp
  | succ n ih=>
    let μ:=gaussianReal 0 1
    let ν:=standard (I:=Fin n)
    letI:IsProbabilityMeasure ν:=source_prob
    let f:=fun G:Fin (n+1)→ℝ=>evalC (fun i=>z i+∑j:Fin (n+1),c j*(G j:ℂ)*(v j i:ℂ)) p
    let g:=fun x:ℝ×(Fin n→ℝ)=>evalC (fun i=>z i+(∑j:Fin n,c j.succ*(x.2 j:ℂ)*(v j.succ i:ℂ))+c 0*(x.1:ℂ)*(v 0 i:ℂ)) p
    have hM:= (measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) 0).symm
    have he: f ∘ (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm=g:=by
      funext x
      simp only [f,g,Function.comp_apply]
      apply congrArg (fun y:ι→ℂ=>evalC y p)
      funext i
      rw [Fin.sum_univ_succ]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero]
      ring
    have hf:Integrable f standard:=source_shift_integrable z c v p
    have hg:Integrable g (μ.prod ν):=by
      rw [←he]
      exact (hM.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
    change ∫G,f G ∂(Measure.pi (fun _:Fin (n+1)=>μ))=_
    rw [←hM.integral_comp']
    change ∫x,(f ∘ (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm) x ∂(μ.prod ν)=_
    rw [he,integral_prod_symm g hg]
    calc
      _=∫G:Fin n→ℝ,evalC (fun i=>z i+∑j:Fin n,c j.succ*(G j:ℂ)*(v j.succ i:ℂ)) (expFin q (s 0) ((Dlin (v 0))^2) p) ∂ν:=by
        apply integral_congr_ae
        filter_upwards [] with G
        let Z:ι→ℂ:=fun i=>z i+∑j:Fin n,c j.succ*(G j:ℂ)*(v j.succ i:ℂ)
        change (∫t:ℝ,evalC (fun i=>Z i+c 0*(t:ℂ)*(v 0 i:ℂ)) p ∂gaussianReal 0 1)=evalC Z (expFin q (s 0) ((Dlin (v 0))^2) p)
        exact LeeYangGaussianExpSingle.source_single Z (v 0) p (c 0) (s 0) (hc 0) q hp
      _=_:=ih z (fun j=>c j.succ) (fun j=>s j.succ) (fun j=>v j.succ) (fun j=>hc j.succ) (expFin q (s 0) ((Dlin (v 0))^2) p)
        ((exp_degree q _ (drop_Dsq _) p).trans_lt hp)
#print axioms source_integral
end
end LeeYangGaussianExpSeq

