import LeeYangShellMomentsLower
import LeeYangShellMomentUpper
import LeeYangShellAlgebra
open MeasureTheory
namespace LeeYangShellMomentFinal
open LeeYangShellMomentsBase LeeYangShellMomentsLower LeeYangShellMomentUpper
noncomputable section
def L (m:ℕ):ℕ:=10^(12*m^2)
def k (m:ℕ):ℕ:=(L m)^2
def N (m:ℕ):ℕ:=2*k m+3
theorem source_L (m:ℕ)(hm:1000000≤m):4≤L m∧(m:ℝ)≤(L m:ℝ)/10:=by
 have H:12*m^2<10^(12*m^2):=Nat.lt_pow_self (by norm_num:1<10)
 have h1:10*m≤12*m^2:=by nlinarith [show 1≤m by omega]
 have h2:10*m≤L m:=h1.trans H.le
 have h3:4≤L m:=by omega
 exact ⟨h3, (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show m*10≤L m by simpa [mul_comm] using h2))⟩
theorem source_moments (m:ℕ)(hm:1000000≤m):
 300<moment (L m) m 0∧0≤moment (L m) m 2∧moment (L m) m 2<3∧1/10<moment (L m) m 4:=by
 obtain ⟨hL,hmL⟩:=source_L m hm
 have hm':1000000≤(m:ℝ):=by exact_mod_cast hm
 have hm0:0≤(m:ℝ):=by positivity
 refine ⟨source_M0 (L m) hL m hm' hmL,?_,source_M2 (L m) (by omega) m hm0 hmL,source_M4 (L m) hL m hm0 hmL⟩
 unfold moment
 apply integral_nonneg
 intro y
 exact mul_nonneg (sq_nonneg y) (source_density_bounds (L m) (by omega) m hm0 hmL y).1
theorem source_positive_kurtosis (m:ℕ)(hm:1000000≤m):
 0<moment (L m) m 4/moment (L m) m 0-3*(moment (L m) m 2/moment (L m) m 0)^2:=by
 obtain ⟨h0,h2,h2',h4⟩:=source_moments m hm
 exact LeeYangShellAlgebra.source_gap_quartic _ _ _ h0 h2 h2' h4
#print axioms source_moments
#print axioms source_positive_kurtosis
end
end LeeYangShellMomentFinal
