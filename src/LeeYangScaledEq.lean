import LeeYangTopLine
import LeeYangScaleZero
import LeeYangHomScale
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
open LeeYangLineDeriv LeeYangTopLine LeeYangHomScale LeeYangScaleZero Polynomial Finset
open scoped Classical BigOperators Topology
namespace LeeYangScaledEq
noncomputable section
set_option maxHeartbeats 130000
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_scaled_eq (p:Poly (ι:=ι))(x w v:ι→ℝ)(a:ℝ)(ha:a≠0):
 C ((a^p.totalDegree)⁻¹)*line (fun i=>x i+a*w i) (fun i=>a*v i) p=scaled p x w v a⁻¹:=by
 let d:=p.totalDegree
 have hp:line (fun i=>x i+a*w i) (fun i=>a*v i) p=
   ∑j∈Finset.range (d+1),line (fun i=>x i+a*w i) (fun i=>a*v i) (MvPolynomial.homogeneousComponent j p):=by
   rw [←map_sum,MvPolynomial.sum_homogeneousComponent]
 rw [hp,Finset.mul_sum]
 unfold scaled
 apply Finset.sum_congr rfl
 intro j hj
 have hj':j≤d:=by simpa [d] using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
 have hx:(fun i=>x i+a*w i)=(fun i=>a*(w i+a⁻¹*x i)):=by funext i;field_simp;ring
 have he:a^d=a^j*a^(d-j):=by rw [←pow_add,Nat.add_sub_of_le hj']
 have hpow:(a^d)⁻¹*a^j=(a⁻¹)^(d-j):=by rw [he,inv_pow];field_simp
 rw [hx,source_hom_scale _ j (MvPolynomial.homogeneousComponent_isHomogeneous _ _),←mul_assoc,←map_mul]
 change C ((a^d)⁻¹*a^j)*_ = C ((a⁻¹)^(d-j))*_
 rw [hpow]
#print axioms source_scaled_eq
end
end LeeYangScaledEq


