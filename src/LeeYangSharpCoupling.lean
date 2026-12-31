import LeeYangSharpPole
import LeeYangSharpConcentration
import LeeYangSharpField
import LeeYangPositiveIntegral
open MeasureTheory Set Filter
namespace LeeYangSharpCoupling
open LeeYangSharpPole LeeYangSphereUniform LeeYangSharpField
noncomputable section
variable {n:ℕ}
def law (n:ℕ):Measure (Ang n×Ang n):=(angularProb n).prod (angularProb n)
theorem source_law_prob(n:ℕ)[NeZero n]:IsProbabilityMeasure (law n):=by
  letI:=source_ang_prob n
  unfold law;infer_instance
theorem source_law_open(n:ℕ)[NeZero n]:(law n).IsOpenPosMeasure:=by
  letI:=source_ang_prob n
  letI:=source_ang_open n
  unfold law;infer_instance
def g (a d:Fin n)(b s t:ℝ)(x:Ang n×Ang n):ℂ:=Complex.exp ((s*V a d b x+H a x:ℝ)+Complex.I*(t*c x.1 d:ℝ))
def Z (a d:Fin n)(b s t:ℝ):ℂ:=∫x,g a d b s t x∂law n
theorem source_Vcont(a d:Fin n)(b:ℝ):Continuous (V a d b):=by unfold V c;fun_prop
theorem source_Hcont(a:Fin n):Continuous (H a):=by unfold H c;fun_prop
theorem source_cont_int {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F][NeZero n](f:Ang n×Ang n→F)(hf:Continuous f):Integrable f (law n):=by
  letI:=source_law_prob n
  obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ (fun x=>hC x (mem_univ _)))
theorem source_gcont(a d:Fin n)(b s t:ℝ):Continuous (g a d b s t):=by unfold g V H c;fun_prop
theorem source_re (a d:Fin n)[NeZero n](b s t:ℝ):(Z a d b s t).re=∫x,Real.exp (s*V a d b x+H a x)*Real.cos (t*c x.1 d)∂law n:=by
  unfold Z
  have hRe:(∫x,(g a d b s t x).re∂law n)=(∫x,g a d b s t x∂law n).re:=integral_re (source_cont_int _ (source_gcont a d b s t))
  rw [←hRe]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    change (g a d b s t x).re=_
    unfold g
    rw [Complex.exp_re]
    simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im])
theorem source_im (a d:Fin n)[NeZero n](had:a≠d)(b s t:ℝ):(Z a d b s t).im=0:=by
  unfold Z
  have hIm:(∫x,(g a d b s t x).im∂law n)=(∫x,g a d b s t x∂law n).im:=integral_im (source_cont_int _ (source_gcont a d b s t))
  rw [←hIm]
  have he:(fun x=> (g a d b s t x).im)=(fun x=>Real.exp (s*V a d b x+H a x)*Real.sin (t*c x.1 d)):=by
    funext x
    unfold g
    rw [Complex.exp_im]
    simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  change (∫x,(g a d b s t x).im∂law n)=0
  rw [he]
  let F:Ang n×Ang n→ℝ:=fun x=>Real.exp (s*V a d b x+H a x)*Real.sin (t*c x.1 d)
  have hFc:Continuous F:=by unfold F V H c;fun_prop
  have hMP:MeasurePreserving (mirror d) (law n) (law n):=source_mirror n d
  have H0:∫x,F (mirror d x)∂law n=∫x,F x∂law n:=by
    rw [←integral_map hMP.measurable.aemeasurable hFc.aestronglyMeasurable,hMP.map_eq]
  have Hneg:(fun x=>F (mirror d x))=fun x=>-F x:=by
    funext x
    unfold F
    rw [source_Vmirror a d had b,source_Hmirror a d had]
    have hc:c (mirror d x).1 d= -c x.1 d:=by change c (angMap (flip d) x.1) d=_;rw [source_flip];simp
    rw [hc,mul_neg,Real.sin_neg,mul_neg]
  rw [Hneg,integral_neg] at H0
  change ∫x,F x∂law n=0
  linarith
theorem source_cont (a d:Fin n)[NeZero n](b s:ℝ):Continuous (Z a d b s):=by
  unfold Z
  apply continuous_of_dominated (bound:=fun x=>Real.exp (s*V a d b x+H a x))
  · intro t;exact (source_gcont a d b s t).aestronglyMeasurable
  · intro t
    exact ae_of_all _ (fun x=>by
      unfold g
      rw [Complex.norm_exp]
      simp [Complex.add_re,Complex.mul_re])
  · apply source_cont_int
    unfold V H c;fun_prop
  · exact ae_of_all _ (fun x=>by unfold g;fun_prop)
theorem source_zero (a d:Fin n)[NeZero n](had:a≠d)(b:ℝ)(hb:1<b):∃s t:ℝ,0<s∧0<t∧t<Real.pi∧Z a d b s t=0:=by
  letI:=source_law_prob n
  letI:=source_law_open n
  obtain ⟨s,hs,hNeg⟩:=LeeYangSharpConcentration.source_negative (law n) (V a d b) (H a) (fun x=>Real.cos (Real.pi*c x.1 d))
    (source_Vcont a d b) (source_Hcont a) (by unfold c;fun_prop) b 8
    (source_upper a d had b hb) (source_Hbound a) (fun x=>Real.cos_le_one _) (fun x hx=>source_max_cos a d had b hb x hx)
    ⟨(pole d,pole d),source_attain a d had b⟩
  have hπ:(Z a d b s Real.pi).re<0:=by rw [source_re];exact hNeg
  have h0:(0:ℝ)<(Z a d b s 0).re:=by
    rw [source_re]
    simp only [zero_mul,Real.cos_zero,mul_one]
    apply LeeYangPositiveIntegral.source_positive _ _
    · exact source_cont_int _ (by unfold V H c;fun_prop)
    · intro x;positivity
  let F:=fun t=>(Z a d b s t).re
  have hc:Continuous F:=Complex.continuous_re.comp (source_cont a d b s)
  obtain ⟨t,ht,hz⟩:=intermediate_value_Icc' Real.pi_pos.le hc.continuousOn (show (0:ℝ)∈Icc (F Real.pi) (F 0) from ⟨hπ.le,h0.le⟩)
  have h1:0<t:=lt_of_le_of_ne ht.1 (fun hh=>by have H:=hz;rw [←hh] at H;exact h0.ne' H)
  have h2:t<Real.pi:=lt_of_le_of_ne ht.2 (fun hh=>by have H:=hz;rw [hh] at H;exact hπ.ne H)
  exact ⟨s,t,hs,h1,h2,Complex.ext hz (source_im a d had b s t)⟩
#print axioms source_re
#print axioms source_im
#print axioms source_cont
#print axioms source_zero
end
end LeeYangSharpCoupling
