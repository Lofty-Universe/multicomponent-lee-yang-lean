import LeeYangSharpCoupling
import Mathlib.Analysis.Real.Pi.Bounds
open MeasureTheory Set Finset
namespace LeeYangSharpCouplingOriginal
open LeeYangSharpCoupling LeeYangSharpPole LeeYangSharpField LeeYangSphereUniform LeeYangGaussianWeight LeeYangBridge
noncomputable section
variable {n:ℕ}
def J (a d:Fin n)(b s:ℝ)(i j:Fin 2)(k:Fin n):ℝ:=if i=j then 0 else if k=a then s else if k=d then s*b else 0
def field (a d:Fin n)(t:ℝ)(i:Fin 2)(k:Fin n):ℂ:=if k=a then 4 else if i=0 ∧ k=d then Complex.I*(t:ℂ) else 0
theorem source_Jsum (a d:Fin n)(had:a≠d)(b s:ℝ)(u v:Fin n→ℝ):
    (∑k,(if k=a then s else if k=d then s*b else 0)*u k*v k)=s*(u a*v a+b*u d*v d):=by
  have he(k:Fin n):(if k=a then s else if k=d then s*b else 0)*u k*v k=(if k=a then s*u a*v a else 0)+(if k=d then s*b*u d*v d else 0):=by
    by_cases ha:k=a <;> by_cases hd:k=d <;> simp_all
  simp_rw [he,sum_add_distrib]
  simp
  ring
theorem source_U (a d:Fin n)(had:a≠d)(b s:ℝ)(x:Fin 2→Fin n→ℝ):
    U (J a d b s) x=s*(x 0 a*x 1 a+b*x 0 d*x 1 d):=by
  unfold U
  simp only [Fin.sum_univ_two,J,eq_self,ite_true,Fin.zero_ne_one,show (1:Fin 2)≠0 by decide,if_false,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
  rw [source_Jsum a d had,source_Jsum a d had]
  ring
theorem source_dot (a d:Fin n)(had:a≠d)(t:ℝ)(x:Fin 2→Fin n→ℝ):
    hdot (field a d t) x = (4*(x 0 a+x 1 a):ℝ)+Complex.I*(t*x 0 d:ℝ):=by
  unfold hdot field
  simp only [Fin.sum_univ_two,eq_self,true_and,show (1:Fin 2)≠0 by decide,false_and,if_false]
  have he(k:Fin n):(if k=a then (4:ℂ) else if k=d then Complex.I*(t:ℂ) else 0)*(x 0 k:ℂ)
      =(if k=a then 4*(x 0 a:ℂ) else 0)+(if k=d then Complex.I*(t:ℂ)*(x 0 d:ℂ) else 0):=by
    by_cases ha:k=a <;> by_cases hd:k=d <;> simp_all
  have he'(k:Fin n):(if k=a then (4:ℂ) else 0)*(x 1 k:ℂ)=(if k=a then 4*(x 1 a:ℂ) else 0):=by by_cases hk:k=a <;> simp_all
  simp_rw [he,he',sum_add_distrib]
  simp
  push_cast
  ring
theorem source_part_eq (a d:Fin n)[NeZero n](had:a≠d)(b s t:ℝ):
    partition (fun _ : Fin 2=>σ n) (J a d b s) (field a d t)=Z a d b s t:=by
  letI:=source_prob n
  letI:=source_ang_prob n
  unfold partition Z
  simp_rw [source_U a d had,source_dot a d had]
  let F:(Fin n→ℝ)×(Fin n→ℝ)→ℂ:=fun x=>Complex.exp ((s*(x.1 a*x.2 a+b*x.1 d*x.2 d):ℝ)+((4*(x.1 a+x.2 a):ℝ)+Complex.I*(t*x.1 d:ℝ)))
  have hF:Continuous F:=by unfold F;fun_prop
  have hMP:=measurePreserving_finTwoArrow (σ n)
  have he: (∫x,F (MeasurableEquiv.finTwoArrow x)∂Measure.pi (fun _ : Fin 2=>σ n))=∫x,F x∂(σ n).prod (σ n):=by
    rw [←integral_map hMP.measurable.aemeasurable hF.aestronglyMeasurable,hMP.map_eq]
  change (∫x,F (MeasurableEquiv.finTwoArrow x)∂Measure.pi (fun _ : Fin 2=>σ n))=_
  rw [he]
  unfold σ law
  rw [Measure.map_prod_map _ _ (source_meas n) (source_meas n)]
  rw [integral_map (by fun_prop) hF.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    dsimp only
    unfold F g V H c
    simp only [Prod.map_fst,Prod.map_snd]
    congr 1
    push_cast
    ring)
theorem source_relax (a d:Fin n)(had:a≠d)(b s θ:ℝ)(hb:1<b)(hs:0<s)(hθ:0≤θ)(hθb:θ*b<1):
    (∀i j:Fin 2,J a d b s i j a=J a d b s j i a)∧
    (∀i j:Fin 2,0≤J a d b s i j a)∧
    (∀i j:Fin 2,∀k:Fin n,k≠a→θ*|J a d b s i j k|≤J a d b s i j a):=by
  constructor
  · intro i j;by_cases h:i=j
    · subst j;rfl
    · simp only [J,if_neg h,if_neg (Ne.symm h)]
  constructor
  · intro i j;unfold J;split <;> simp [hs.le]
  · intro i j k hk
    unfold J
    by_cases hij:i=j
    · simp [hij]
    simp only [if_neg hij,eq_self,ite_true,if_neg hk]
    by_cases hd:k=d
    · rw [if_pos hd,abs_of_nonneg (mul_nonneg hs.le (by linarith))]
      nlinarith [mul_lt_mul_of_pos_right hθb hs]
    · simp [hd,hs.le]
theorem source_domain (a d:Fin n)(had:a≠d)(t:ℝ)(ht:0<t)(ht':t<4):
    field a d t∈LeeYangAverageOriginal.D (V:=Fin 2) a:=by
  intro i
  have ha:field a d t i a=4:=by simp [field]
  have hh:∑k∈univ.erase a,((field a d t i k).im)^2=if i=0 then t^2 else 0:=by
    by_cases hi:i=0
    · rw [if_pos hi,sum_eq_single d]
      · simp [field,hi,Ne.symm had,Complex.mul_im]
      · intro k hk hne;simp [field,(mem_erase.mp hk).1,hne]
      · intro hn;exact (hn (mem_erase.mpr ⟨Ne.symm had,mem_univ _⟩)).elim
    · rw [if_neg hi]
      apply sum_eq_zero;intro k hk;simp [field,(mem_erase.mp hk).1,hi]
  rw [ha,hh]
  by_cases hi:i=0 <;> simp [hi,Real.sqrt_sq ht.le,ht']
theorem source_coupling_sharp(n:ℕ)(hn:2≤n)(θ:ℝ)(hθ:0≤θ)(hθ':θ<1):
    ∃(M:Fin 2→Fin 2→Fin n→ℝ)(h:Fin 2→Fin n→ℂ),
      (∀i j k,M i j k=M j i k)∧
      (∀i j,0≤M i j (first hn))∧
      (∀i j k,k≠first hn→θ*|M i j k|≤M i j (first hn))∧
      h∈LeeYangAverageOriginal.D (V:=Fin 2) (first hn)∧
      partition (fun _ : Fin 2=>σ n) M h=0:=by
  letI:NeZero n:=⟨by omega⟩
  let a:=first hn
  let d:=second hn
  have had:a≠d:=source_distinct hn
  obtain ⟨b,hb,hθb⟩:=source_b θ hθ hθ'
  obtain ⟨s,t,hs,ht,ht',hz⟩:=source_zero a d had b hb
  obtain ⟨hSym,hA,hJ⟩:=source_relax a d had b s θ hb hs hθ hθb
  refine ⟨J a d b s,field a d t,?_,hA,hJ,source_domain a d had t ht (ht'.trans Real.pi_lt_four),?_⟩
  · intro i j k
    unfold J
    by_cases h:i=j
    · subst j;rfl
    · simp only [if_neg h,if_neg (Ne.symm h)]
  · rw [source_part_eq a d had]
    exact hz
#print axioms source_part_eq
#print axioms source_coupling_sharp
end
end LeeYangSharpCouplingOriginal
