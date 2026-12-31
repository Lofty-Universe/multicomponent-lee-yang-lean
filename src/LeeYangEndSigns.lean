import LeeYangRolleStrict
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
open Polynomial Filter Set Finset
open scoped Classical Topology
namespace LeeYangEndSigns
noncomputable section
theorem source_normalized_limit (p:Polynomial ℝ)(hp:p.Monic)(n:ℕ)(hd:p.natDegree=n)(l:Filter ℝ)
 (hInv:Tendsto (fun t:ℝ=>t⁻¹) l (𝓝 0))(hNe:∀ᶠ t:ℝ in l,t≠0):
 Tendsto (fun t:ℝ=>(t^n)⁻¹*p.eval t) l (𝓝 1):=by
 let f:=fun (k:ℕ)(t:ℝ)=>p.coeff k*(t⁻¹)^(n-k)
 have hEq:∀ᶠ t:ℝ in l,(t^n)⁻¹*p.eval t=∑k∈Finset.range (n+1),f k t:=by
   filter_upwards [hNe] with t ht
   rw [Polynomial.eval_eq_sum_range,hd,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro k hk
   have hkn:k≤n:=by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
   dsimp [f]
   have hpow:t^n=t^(n-k)*t^k:=by rw [←pow_add,Nat.sub_add_cancel hkn]
   rw [hpow,mul_inv,inv_pow]
   field_simp
 have hT:∀k,Tendsto (f k) l (𝓝 (p.coeff k*0^(n-k))):=fun k=>tendsto_const_nhds.mul (hInv.pow _)
 have h:=tendsto_finset_sum (Finset.range (n+1)) (fun k _=>hT k)
 have hsum:(∑k∈Finset.range (n+1),p.coeff k*(0:ℝ)^(n-k))=1:=by
   rw [Finset.sum_range_succ]
   have hzero:(∑k∈Finset.range n,p.coeff k*(0:ℝ)^(n-k))=0:=by
     apply Finset.sum_eq_zero
     intro k hk
     have hk':k<n:=Finset.mem_range.mp hk
     rw [zero_pow (by omega : n-k≠0),mul_zero]
   rw [hzero,Nat.sub_self,pow_zero,mul_one,zero_add,←hd,Polynomial.coeff_natDegree,hp.leadingCoeff]
 rw [hsum] at h
 apply h.congr'
 filter_upwards [hEq] with t ht
 exact ht.symm
theorem source_right (p:Polynomial ℝ)(hp:p.Monic)(n:ℕ)(hd:p.natDegree=n):
 ∀ᶠ t:ℝ in atTop,0<p.eval t:=by
 have he:∀ᶠ t:ℝ in atTop,0<t:=eventually_gt_atTop 0
 have h:=source_normalized_limit p hp n hd atTop tendsto_inv_atTop_zero (he.mono fun t ht=>ht.ne')
 have hp':∀ᶠ t:ℝ in atTop,0<(t^n)⁻¹*p.eval t:=h.eventually (Ioi_mem_nhds zero_lt_one)
 filter_upwards [he,hp'] with t ht hpt
 exact (mul_pos_iff_of_pos_left (inv_pos.mpr (pow_pos ht _))).mp hpt
theorem source_left (p:Polynomial ℝ)(hp:p.Monic)(n:ℕ)(hd:p.natDegree=n):
 ∀ᶠ t:ℝ in atBot,0<(-1:ℝ)^n*p.eval t:=by
 have he:∀ᶠ t:ℝ in atBot,t<0:=eventually_lt_atBot 0
 have h:=source_normalized_limit p hp n hd atBot tendsto_inv_atBot_zero (he.mono fun t ht=>ht.ne)
 have hp':∀ᶠ t:ℝ in atBot,0<(t^n)⁻¹*p.eval t:=h.eventually (Ioi_mem_nhds zero_lt_one)
 filter_upwards [he,hp'] with t ht hpt
 have hpos:0<(-t)^n:=pow_pos (neg_pos.mpr ht) _
 have hmul:=mul_pos hpos hpt
 have heq:(-t)^n*((t^n)⁻¹*p.eval t)=(-1:ℝ)^n*p.eval t:=by
   rw [show -t=(-1:ℝ)*t by ring,mul_pow]
   rw [mul_assoc,←mul_assoc (t^n),mul_inv_cancel₀ (pow_ne_zero _ ht.ne),one_mul]
 rwa [heq] at hmul
#print axioms source_right
#print axioms source_left
end
end LeeYangEndSigns

