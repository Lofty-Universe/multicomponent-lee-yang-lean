import LeeYangGradient
import LeeYangSlope
import Mathlib.Algebra.Polynomial.FieldDivision
open BigOperators Finset Set Polynomial
namespace LeeYangActualSlope
open LeeYangLineDeriv LeeYangHeatAlgebra LeeYangSpatialEval LeeYangCurve LeeYangCriticalModel LeeYangGradient LeeYangGaussianWeight LeeYangSlope LeeYangEdge
noncomputable section
variable {ι:Type}[Fintype ι][DecidableEq ι] {m:ℕ}
def B (u:Fin m→ι→ℝ)(b:Fin m→ℝ):ι→ℝ:=fun i=>∑j,b j*u j i
theorem source_ray_point (x v:ι→ℝ)(u:Fin m→ι→ℝ)(y b:Fin m→ℝ)(a t:ℝ):
    point x v u (fun i=>y i+a*b i) t=
      fun i=>x i+(∑j,u j i*y j)+a*B u b i+t*v i:=by
  funext i
  unfold point B
  have hsum:(∑j,u j i*(y j+a*b j))=(∑j,u j i*y j)+a*(∑j,b j*u j i):=by
    simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring
theorem source_simple_root {p:Polynomial ℝ}(hp:p≠0)(hN:p.roots.Nodup)(h0:p.IsRoot 0):
    p.derivative.eval 0≠0:=by
  intro h1
  have H:1<p.rootMultiplicity 0:=(Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨h0,h1⟩
  have H' := Multiset.nodup_iff_count_le_one.mp hN 0
  rw [Polynomial.count_roots] at H'
  omega
theorem source_slope_actual (q:ℕ)(x v:ι→ℝ)(u:Fin m→ι→ℝ)(p:Poly (ι:=ι))(ρ:ℝ→(Fin m→ℝ)→ℝ)
    (hρ:ContDiffOn ℝ ⊤ (ρfun ρ) (domain m))(r:ℝ)(hr:0<r)(y:Fin m→ℝ)
    (h0:∀z,MvPolynomial.eval (rootPoint x v u ρ r z) (D v (E r q v u p))=0)
    (hSimple:∀b:Fin m→ℝ,normSq b≤1→
      let P:=line (rootPoint x v u ρ r y) (v+B u b) (D v (E r q v u p))
      P≠0∧P.roots.Nodup):
    normSq (grad ρ r y)<1:=by
  let p0:=E r q v u p
  let z0:=rootPoint x v u ρ r y
  let ft2:=MvPolynomial.eval z0 (D v (D v p0))
  apply LeeYangSlope.source_slope (grad ρ r y) ft2
  intro b hb
  let w:=B u b
  let x':ι→ℝ:=fun i=>x i+∑j,u j i*y j
  let f:ℝ→ℝ:=fun a=>ρ r (fun i=>y i+a*b i)
  have hR:∀a,MvPolynomial.eval (fun i=>x' i+a*w i+f a*v i) (D v p0)=0:=by
    intro a
    have he:rootPoint x v u ρ r (fun i=>y i+a*b i)=fun i=>x' i+a*w i+f a*v i:=source_ray_point x v u y b a _
    rw [←he]
    exact h0 _
  have hf:HasDerivAt f (dot (grad ρ r y) b) 0:=by simpa [f] using source_ray ρ hρ r hr y b 0
  have hc:=source_critical_constraint p0 x' v w f 0 (dot (grad ρ r y) b) hf hR
  have hz:(fun i=>x' i+0*w i+f 0*v i)=z0:=by funext i;simp [x',f,z0,rootPoint,point]
  rw [hz] at hc
  obtain ⟨hne,hn⟩:=hSimple b hb
  let P:=line z0 (v+w) (D v p0)
  have hP0:P.IsRoot 0:=by
    unfold P Polynomial.IsRoot
    rw [source_line_eval]
    simpa [z0,p0] using h0 y
  have hP:=source_simple_root hne hn hP0
  change (Polynomial.derivative P).eval 0≠0 at hP
  unfold P at hP
  rw [source_derivative,source_line_eval] at hP
  have he: (fun i=>z0 i+0*(v+w) i)=z0:=by funext i;simp
  rw [he,source_D_add,map_add,hc] at hP
  have H:ft2 + - (dot (grad ρ r y) b)*ft2=ft2*(1-dot b (grad ρ r y)):=by
    have he':dot (grad ρ r y) b=dot b (grad ρ r y):=by unfold dot;apply Finset.sum_congr rfl;intro i _;ring
    rw [he'];ring
  rw [H] at hP
  exact hP
#print axioms source_ray_point
#print axioms source_simple_root
#print axioms source_slope_actual
end
end LeeYangActualSlope
