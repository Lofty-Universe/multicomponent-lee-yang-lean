import LeeYangTopLine
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
open LeeYangLineDeriv LeeYangTopLine Polynomial Finset
open scoped Classical BigOperators Topology
namespace LeeYangHomScale
noncomputable section
set_option maxHeartbeats 100000
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_monomial_scale (x v:ι→ℝ)(a:ℝ)(k:ι→₀ℕ)(b:ℝ):
 line (fun i=>a*x i) (fun i=>a*v i) (MvPolynomial.monomial k b)=C (a^k.degree)*line x v (MvPolynomial.monomial k b):=by
 rw [source_monomial_line,source_monomial_line,Finsupp.degree_apply,←Finset.prod_pow_eq_pow_sum,map_prod]
 have h:∀i,(C (a*x i)+C (a*v i)*X:Polynomial ℝ)=C a*(C (x i)+C (v i)*X):=by intro i;rw [map_mul,map_mul];ring
 simp_rw [h,mul_pow,Finset.prod_mul_distrib,map_pow]
 ring
theorem source_hom_scale (p:Poly (ι:=ι))(j:ℕ)(hp:p.IsHomogeneous j)(x v:ι→ℝ)(a:ℝ):
 line (fun i=>a*x i) (fun i=>a*v i) p=C (a^j)*line x v p:=by
 rw [p.as_sum,map_sum,map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k hk
 rw [source_monomial_scale,Finsupp.degree_apply,←hp.degree_eq_sum_deg_support hk]
#print axioms source_monomial_scale
#print axioms source_hom_scale
end
end LeeYangHomScale


