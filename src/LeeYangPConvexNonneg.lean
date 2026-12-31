import LeeYangPSecondOrder
open MeasureTheory Set Filter Finset
namespace LeeYangPConvexNonneg
noncomputable section
theorem source_algebra_nonneg (a b C:ℝ)(ha:0≤a)(hb:0≤b)(hC:0≤C)(F:ℝ→ℝ)
 (hrem:∀u∈Icc (0:ℝ) 1,|F u-(1+a*u+b*u^2)|≤C*u^3)
 (hM:∀u≥0,0≤F u∧F (2*u)≤(F u)^2):2*b≤a^2:=by
 by_contra! hbad
 let D:=2*C+2*a*b+2*a*C+b^2+2*b*C+C^2
 have hD:0≤D:=by unfold D;positivity
 let u:=min (1/2:ℝ) ((2*b-a^2)/(2*(D+8*C+1)))
 have hu:0<u:=lt_min (by norm_num) (div_pos (sub_pos.mpr hbad) (by positivity))
 have hu2:u≤1/2:=min_le_left _ _
 have hu1:u≤1:=by linarith
 have huD:u≤(2*b-a^2)/(2*(D+8*C+1)):=min_le_right _ _
 have hsmall: (D+8*C)*u<2*b-a^2:=by
   have H: u*(2*(D+8*C+1))≤2*b-a^2:=(le_div_iff₀ (by positivity)).mp huD
   nlinarith [mul_nonneg hD hu.le,mul_nonneg hC hu.le]
 obtain ⟨hF0,hM2⟩:=hM u hu.le
 have h1: F u≤1+a*u+b*u^2+C*u^3:=by linarith [(abs_le.mp (hrem u ⟨hu.le,hu1⟩)).2]
 have h2:1+a*(2*u)+b*(2*u)^2-C*(2*u)^3≤F (2*u):=by linarith [(abs_le.mp (hrem (2*u) ⟨by positivity,by linarith⟩)).1]
 have hs:(F u)^2≤(1+a*u+b*u^2+C*u^3)^2:=pow_le_pow_left₀ (by linarith) h1 _
 have hp4:u^4≤u^3:=by rw [show u^4=u^3*u by ring];exact mul_le_of_le_one_right (pow_nonneg hu.le _) hu1
 have hp5:u^5≤u^3:=by rw [show u^5=u^3*u^2 by ring];exact mul_le_of_le_one_right (pow_nonneg hu.le _) (pow_le_one₀ hu.le hu1)
 have hp6:u^6≤u^3:=by rw [show u^6=u^3*u^3 by ring];exact mul_le_of_le_one_right (pow_nonneg hu.le _) (pow_le_one₀ hu.le hu1)
 have hsq:(1+a*u+b*u^2+C*u^3)^2≤1+2*a*u+(a^2+2*b)*u^2+D*u^3:=by
   unfold D
   nlinarith [mul_le_mul_of_nonneg_left hp4 (show 0≤2*a*C+b^2 by positivity),mul_le_mul_of_nonneg_left hp5 (show 0≤2*b*C by positivity),mul_le_mul_of_nonneg_left hp6 (show 0≤C^2 by positivity)]
 have hbad2: (2*b-a^2)*u^2≤(D+8*C)*u^3:=by nlinarith [h2.trans (hM2.trans (hs.trans hsq))]
 have hh: (2*b-a^2)≤(D+8*C)*u:=by
   apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
   calc
     _ ≤ (D+8*C)*u^3:=hbad2
     _ = _:=by ring
 exact (not_le_of_gt hsmall) hh

#print axioms source_algebra_nonneg
end
end LeeYangPConvexNonneg
