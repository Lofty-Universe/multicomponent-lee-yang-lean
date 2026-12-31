import LeeYangGaussianIBP
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory ProbabilityTheory
namespace LeeYangGaussianPiIBP
open LeeYangGaussianMGF LeeYangGaussianIBP
noncomputable section
theorem source_pi_ibp {n:ℕ}(i:Fin (n+1))(f df:(Fin (n+1)→ℝ)→ℝ)
    (hD:∀z:Fin n→ℝ,∀t,HasDerivAt (fun x=>f (i.insertNth x z)) (df (i.insertNth t z)) t)
    (hf:Integrable f standard)(hdf:Integrable df standard)
    (hm:Integrable (fun x:Fin (n+1)→ℝ=>x i*f x) standard):
    (∫x:Fin (n+1)→ℝ,x i*f x ∂standard)=∫x:Fin (n+1)→ℝ,df x ∂standard:=by
  letI:IsProbabilityMeasure (standard (I:=Fin n)):=source_prob
  letI:IsProbabilityMeasure (standard (I:=Fin (n+1))):=source_prob
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  have hE:MeasurePreserving e.symm ((gaussianReal 0 1).prod (standard (I:=Fin n))) (standard (I:=Fin (n+1))):=
    (measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>gaussianReal 0 1) i).symm e
  have hcomp (g:(Fin (n+1)→ℝ)→ℝ)(hg:Integrable g standard):
      Integrable (fun a:ℝ×(Fin n→ℝ)=>g (i.insertNth a.1 a.2)) ((gaussianReal 0 1).prod standard):=by
    have h:= (hE.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
    simpa [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Function.comp_def] using h
  have hF:=hcomp f hf
  have hdf':=hcomp df hdf
  have hm':Integrable (fun a:ℝ×(Fin n→ℝ)=>a.1*f (i.insertNth a.1 a.2)) ((gaussianReal 0 1).prod standard):=by
    simpa [Fin.insertNth_apply_same] using hcomp (fun x=>x i*f x) hm
  rw [←hE.integral_comp' (fun x:Fin (n+1)→ℝ=>x i*f x),←hE.integral_comp' df]
  change (∫a:ℝ×(Fin n→ℝ),(i.insertNth (α:=fun _=>ℝ) a.1 a.2) i*f (i.insertNth a.1 a.2) ∂((gaussianReal 0 1).prod standard))=∫a:ℝ×(Fin n→ℝ),df (i.insertNth a.1 a.2) ∂((gaussianReal 0 1).prod standard)
  simp only [Fin.insertNth_apply_same]
  rw [integral_prod_symm _ hm',integral_prod_symm _ hdf']
  apply integral_congr_ae
  filter_upwards [hF.prod_left_ae,hdf'.prod_left_ae,hm'.prod_left_ae] with z hz hdz hmz
  exact source_ibp (fun t=>f (i.insertNth t z)) (fun t=>df (i.insertNth t z)) (hD z) hz hdz hmz
#print axioms source_pi_ibp
end
end LeeYangGaussianPiIBP
