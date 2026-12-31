import LeeYangShellOriginal
import LeeYangShiftOriginal
import LeeYangWeightInterval
open MeasureTheory Set Finset
namespace LeeYangShellThreshold
open LeeYangShellOriginal LeeYangShellBase LeeYangShellRescale LeeYangShellRescaleIntegral LeeYangShellActualSphere LeeYangShellAmbientTilt LeeYangWeightInterval LeeYangWeightGrowth
open LeeYangShellMomentFinal (L source_L)
noncomputable section
theorem source_bad (m:ℕ)(hm:1000000≤m):cstar m∉W (base m) (0:Fin (N m)):=by
  intro hW
  letI:=LeeYangShellBase.source_prob m hm
  have hS:=LeeYangShellBase.source_support m hm
  obtain ⟨t,ht,hz⟩:=source_base_zero m hm
  let h:Fin (N m)→ℂ:=Pi.single 0 t
  have ha:2*cstar m≤(k m:ℝ):=by unfold cstar;linarith
  have H:=LeeYangShiftOriginal.source_shift (base m) (IsProbabilityMeasure.ne_zero _) (LeeYangShellBase.source_radial m) 1 (k m) (cstar m) (by norm_num) hW.1 ha (by simpa using hS) 0 hW.2 h
  have hD:Real.sqrt (∑i∈univ.erase (0:Fin (N m)),(h i).im^2)<(h 0).re:=by
    have he:(∑i∈univ.erase (0:Fin (N m)),(h i).im^2)=0:=by
      apply sum_eq_zero;intro i hi;simp [h,(mem_erase.mp hi).1]
    simpa [he,h] using ht
  apply H hD
  unfold LeeYangShiftOriginal.shift LeeYangShellBase.part at *
  convert! hz using 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by dsimp only; congr 1; simp [h,Pi.single_apply])
theorem source_interval (m:ℕ)(hm:1000000≤m):
    W (base m) (0:Fin (N m))=Icc 0 (sSup (W (base m) 0)) ∧ (L m:ℝ)≤sSup (W (base m) 0) ∧ sSup (W (base m) 0)<cstar m:=by
  letI:=LeeYangShellBase.source_prob m hm
  have hM:=source_mom (base m) (LeeYangShellBase.source_support m hm) 1 zero_le_one
  have hν:=IsProbabilityMeasure.ne_zero (base m)
  have hRad:=LeeYangShellBase.source_radial m
  have hWL:(L m:ℝ)∈W (base m) (0:Fin (N m)):=⟨by positivity,source_base_free m hm⟩
  have hDown:=LeeYangWeightInterval.source_down (base m) hν hRad 1 one_pos hM 0
  have h0:=hDown _ hWL 0 le_rfl hWL.1
  have hk:1≤(k m:ℝ):=by
    have hL:0<L m:=by have H:=source_L m hm;omega
    unfold k
    exact_mod_cast (show 1≤L m^2 from Nat.succ_le_iff.mpr (pow_pos hL _))
  have hC:0≤cstar m:=by unfold cstar;linarith
  obtain ⟨he,hlt⟩:=LeeYangWeightInterval.source_interval (base m) hν hRad 1 one_pos hM 0 h0 _ hC (source_bad m hm)
  exact ⟨he,(he ▸ hWL).2,hlt⟩
theorem source_weight_iff (m:ℕ)(hm:1000000≤m)(B s:ℝ)(hB:0≤B)(hs:B≤s):
    let R:=Real.sqrt (1/(1+2*B))
    s∈W (law (base m) R B) (0:Fin (N m)) ↔ R^2*(s-B)∈W (base m) (0:Fin (N m)):=by
  dsimp only
  let R:=Real.sqrt (1/(1+2*B))
  have hR:=LeeYangShellAlgebra.source_radius B hB
  letI:=LeeYangShellBase.source_prob m hm
  have hD:=source_raw_mass (base m) R B hR.1.le hR.2.1 hB (LeeYangShellBase.source_support m hm)
  have hcoef:(↑((raw (base m) R B univ).toReal):ℂ)⁻¹≠0:=inv_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr hD))
  have hR0:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.1.ne'
  constructor
  · intro H
    refine ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs),?_⟩
    intro t ht hz
    have hn:((R:ℂ)⁻¹*t).re≠0:=by rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];exact mul_ne_zero (inv_ne_zero hR.1.ne') ht
    apply H.2 ((R:ℂ)⁻¹*t) hn
    rw [source_transform,←mul_assoc,mul_inv_cancel₀ hR0,one_mul,hz,mul_zero]
  · intro H
    refine ⟨hB.trans hs,?_⟩
    intro t ht
    rw [source_transform]
    apply mul_ne_zero hcoef
    apply H.2
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_ne_zero hR.1.ne' ht
theorem source_rescaled_interval (m:ℕ)(hm:1000000≤m)(B:ℝ)(hB:0≤B):
    let R:=Real.sqrt (1/(1+2*B))
    let ν:=law (base m) R B
    W ν (0:Fin (N m))=Icc 0 (B+(R^2)⁻¹*sSup (W (base m) 0)):=by
  dsimp only
  let R:=Real.sqrt (1/(1+2*B))
  let ν:=law (base m) R B
  have hR:=LeeYangShellAlgebra.source_radius B hB
  have hr:0<R^2:=sq_pos_of_pos hR.1
  have hInt:=source_interval m hm
  have hC:0≤sSup (W (base m) (0:Fin (N m))):=(Nat.cast_nonneg _).trans hInt.2.1
  letI:=LeeYangShellBase.source_prob m hm
  letI:IsProbabilityMeasure ν:=LeeYangShellRescale.source_prob _ _ _ hR.1.le hR.2.1 hB (LeeYangShellBase.source_support m hm)
  have hRad:=LeeYangShellRescale.source_radial (base m) (LeeYangShellBase.source_radial m) R B
  have hSupp:=LeeYangShellRescale.source_support (base m) R B hR.1.le hR.2.1 (LeeYangShellBase.source_support m hm)
  have hM:=source_mom ν hSupp 1 zero_le_one
  have hDown:=LeeYangWeightInterval.source_down ν (IsProbabilityMeasure.ne_zero ν) hRad 1 one_pos hM 0
  have hWB:B∈W ν (0:Fin (N m)):=by
    apply (source_weight_iff m hm B B hB le_rfl).2
    rw [sub_self,mul_zero,hInt.1]
    exact ⟨le_rfl,hC⟩
  ext s
  by_cases hs:s≤B
  · constructor
    · intro hW
      exact ⟨hW.1,hs.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hr.le) hC))⟩
    · intro h;exact hDown B hWB s h.1 hs
  · have hBs:B≤s:=(le_of_not_ge hs)
    change s∈W (law (base m) R B) (0:Fin (N m)) ↔ s∈Icc 0 (B+(R^2)⁻¹*sSup (W (base m) 0))
    have hiff:s∈W (law (base m) R B) (0:Fin (N m)) ↔ R^2*(s-B)∈W (base m) (0:Fin (N m)):=source_weight_iff m hm B s hB hBs
    rw [hiff]
    constructor
    · intro h
      have h' : R^2*(s-B)∈Icc 0 (sSup (W (base m) (0:Fin (N m)))):=hInt.1 ▸ h
      refine ⟨hB.trans hBs,?_⟩
      have hLe: s-B≤(sSup (W (base m) (0:Fin (N m))))/R^2 := (le_div_iff₀ hr).mpr (by simpa [mul_comm] using h'.2)
      rw [div_eq_mul_inv] at hLe
      linarith
    · intro h
      apply hInt.1.symm ▸ (show R^2*(s-B)∈Icc 0 (sSup (W (base m) (0:Fin (N m)))) from ?_)
      refine ⟨mul_nonneg hr.le (sub_nonneg.mpr hBs),?_⟩
      have hLe: s-B ≤(sSup (W (base m) (0:Fin (N m))))/R^2:=by rw [div_eq_mul_inv];linarith [h.2]
      exact (mul_le_mul_of_nonneg_left hLe hr.le).trans_eq (by rw [←mul_div_assoc,mul_div_cancel_left₀ _ hr.ne'])
theorem source_threshold (m:ℕ)(hm:1000000≤m)(B:ℝ)(hB:0≤B):
    let R:=Real.sqrt (1/(1+2*B))
    sSup (W (law (base m) R B) (0:Fin (N m)))=B+(R^2)⁻¹*sSup (W (base m) 0):=by
  dsimp only
  rw [source_rescaled_interval m hm B hB]
  rw [csSup_Icc]
  have hC:0≤sSup (W (base m) (0:Fin (N m))):=(Nat.cast_nonneg _).trans (source_interval m hm).2.1
  positivity
#print axioms source_bad
#print axioms source_interval
#print axioms source_weight_iff
#print axioms source_rescaled_interval
#print axioms source_threshold
end
end LeeYangShellThreshold
