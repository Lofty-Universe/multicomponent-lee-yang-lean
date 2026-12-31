import LeeYangCriticalModel
import LeeYangCriticalCoordinate
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
open BigOperators Finset Set
namespace LeeYangGradient
open LeeYangGaussianWeight LeeYangEdge
noncomputable section
variable {m:ℕ}
def ρfun (ρ:ℝ→(Fin m→ℝ)→ℝ)(z:ℝ×(Fin m→ℝ)):ℝ:=ρ z.1 z.2
def grad(ρ:ℝ→(Fin m→ℝ)→ℝ)(r:ℝ)(y:Fin m→ℝ)(i:Fin m):ℝ:=
  fderiv ℝ (ρfun ρ) (r,y) (0,Pi.single i 1)
def domain(m:ℕ):Set (ℝ×(Fin m→ℝ)):=Set.Ioi (0:ℝ) ×ˢ (Set.univ:Set (Fin m→ℝ))
theorem source_domain_open:IsOpen (domain m):=isOpen_Ioi.prod isOpen_univ
theorem source_diff (ρ:ℝ→(Fin m→ℝ)→ℝ)(hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain m))(r:ℝ)(hr:0<r)(y:Fin m→ℝ):
    HasFDerivAt (ρfun ρ) (fderiv ℝ (ρfun ρ) (r,y)) (r,y):=by
  have hm:(r,y)∈domain m:=⟨hr,mem_univ _⟩
  have hh:=hρ.contDiffAt (source_domain_open.mem_nhds hm)
  exact (hh.differentiableAt (by simp)).hasFDerivAt
theorem source_grad_cont (ρ:ℝ→(Fin m→ℝ)→ℝ)(hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain m))(i:Fin m):
    ContinuousOn (fun z:ℝ×(Fin m→ℝ)=>grad ρ z.1 z.2 i) (domain m):=by
  have hF:=hρ.continuousOn_fderiv_of_isOpen source_domain_open (by simp)
  have hh:Continuous (fun f:(ℝ×(Fin m→ℝ))→L[ℝ]ℝ=>f (0,Pi.single i 1)):=continuous_eval_const _
  exact hh.comp_continuousOn hF
theorem source_basis_sum (b:Fin m→ℝ):
    (∑i,b i • (0,Pi.single i (1:ℝ)))=((0:ℝ),b):=by
  apply Prod.ext
  · simp [Prod.fst_sum]
  · ext j
    simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
theorem source_grad_linear (ρ:ℝ→(Fin m→ℝ)→ℝ)(r:ℝ)(y b:Fin m→ℝ):
    fderiv ℝ (ρfun ρ) (r,y) (0,b)=dot (grad ρ r y) b:=by
  rw [←source_basis_sum b,map_sum]
  unfold dot grad
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _;ring
theorem source_ray (ρ:ℝ→(Fin m→ℝ)→ℝ)(hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain m))(r:ℝ)(hr:0<r)(y b:Fin m→ℝ)(a:ℝ):
    HasDerivAt (fun t=>ρ r (fun i=>y i+t*b i)) (dot (grad ρ r (fun i=>y i+a*b i)) b) a:=by
  let z:=fun t:ℝ=>(r,fun i:Fin m=>y i+t*b i)
  have hz:HasDerivAt z ((0:ℝ),b) a:=by
    have hY:HasDerivAt (fun t:ℝ=>fun i:Fin m=>y i+t*b i) b a:=by
      apply hasDerivAt_pi.mpr
      intro i
      simpa using ((hasDerivAt_id a).mul_const (b i)).const_add (y i)
    exact (hasDerivAt_const a r).prodMk hY
  have hh:HasFDerivAt (ρfun ρ) (fderiv ℝ (ρfun ρ) (z a)) (z a):=source_diff ρ hρ r hr _
  have hD:=hh.comp_hasDerivAt a hz
  change HasDerivAt (ρfun ρ∘z) (fderiv ℝ (ρfun ρ) (r,fun i=>y i+a*b i) (0,b)) a at hD
  rw [source_grad_linear] at hD
  exact hD
theorem source_coord (ρ:ℝ→(Fin m→ℝ)→ℝ)(hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain m))(r:ℝ)(hr:0<r)(y:Fin m→ℝ)(i:Fin m)(a:ℝ):
    HasDerivAt (fun t=>ρ r (LeeYangCriticalCoordinate.move y i t)) (grad ρ r (LeeYangCriticalCoordinate.move y i a) i) a:=by
  let b:Fin m→ℝ:=Pi.single i 1
  have hh:=source_ray ρ hρ r hr y b a
  have he(t:ℝ):(fun j=>y j+t*b j)=LeeYangCriticalCoordinate.move y i t:=by
    funext j
    by_cases h:j=i <;> simp [b,LeeYangCriticalCoordinate.move,Pi.single_apply,h]
  simp_rw [he] at hh
  have hg:dot (grad ρ r (LeeYangCriticalCoordinate.move y i a)) b=grad ρ r (LeeYangCriticalCoordinate.move y i a) i:=by
    unfold dot b
    simp [Pi.single_apply,mul_ite]
  rw [hg] at hh
  exact hh
#print axioms source_grad_cont
#print axioms source_grad_linear
#print axioms source_ray
#print axioms source_coord
end
end LeeYangGradient
