import LeeYangShellRescaleIntegral
import LeeYangRadialUnconditional
import LeeYangShellFreeSymmetric
import LeeYangPOrderOneCumulant
open MeasureTheory Set Finset
open scoped ENNReal
namespace LeeYangShellOriginal
open LeeYangShellBase LeeYangShellRescale LeeYangShellRescaleIntegral LeeYangRadialDirection LeeYangWeightGrowth LeeYangShellActualSphere LeeYangShellActualAnalytic LeeYangShellAmbientTilt
open LeeYangShellMomentFinal (L source_L)
noncomputable section
theorem source_base_free (m:ℕ)(hm:1000000≤m):∀t:ℂ,t.re≠0→transform (base m) (0:Fin (N m)) (L m) t≠0:=by
  intro t ht hz
  have h:=LeeYangShellFreeSymmetric.source_endpoint m hm LeeYangHadamardFinal.source_order_one LeeYangHadamardFinal.source_order_half t ht
  apply h
  rw [source_free_eq,hz,mul_zero]
theorem source_base_zero (m:ℕ)(hm:1000000≤m):∃t:ℂ,0<t.re∧LeeYangShellBase.part m t=0:=by
  obtain ⟨t,ht,hz⟩:=LeeYangPOrderOneCumulant.source_actual_zero m hm LeeYangHadamardFinal.source_order_one
  have hL:0<L m:=by have H:=source_L m hm;omega
  have hR:0<Real.sqrt (L m):=by positivity
  refine ⟨(Real.sqrt (L m):ℂ)*t,by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; positivity,?_⟩
  rw [source_Y_eq] at hz
  have hM:=source_interacting_mass m hm
  apply (mul_eq_zero.mp hz).resolve_left
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr hM))
theorem source_part_eq (m:ℕ)(t:ℂ):LeeYangShellBase.part m t=LeeYangShellRescaleIntegral.part (base m) 0 (k m) t:=rfl
def diagPart {n:ℕ}(μ:Measure (Fin (n+1)→ℝ))(J:Fin (n+1)→ℝ)(t:ℂ):ℂ :=
    ∫x,Complex.exp (((1/2:ℝ)*∑i,J i*(x i)^2:ℝ)+t*x 0)∂μ
theorem source_diag {n:ℕ}(μ:Measure (Fin (n+1)→ℝ))(κ:ℝ)(t:ℂ):
    diagPart μ (LeeYangShellAlgebra.J κ) t=LeeYangShellRescaleIntegral.part μ 0 κ t:=by
  unfold diagPart LeeYangShellRescaleIntegral.part
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    dsimp only
    congr 2
    unfold LeeYangShellAlgebra.J sqNorm
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [if_pos rfl,Fin.succ_ne_zero,if_false,←Finset.mul_sum]
    push_cast
    ring)
theorem source_all_B (m:ℕ)(hm:1000000≤m)(B:ℝ)(hB:0≤B):
    let R:=Real.sqrt (1/(1+2*B))
    let μ:=law (base m) R B
    let J:=LeeYangShellAlgebra.J (n:=2*k m+2) ((1+2*B)*(k m:ℝ))
    IsProbabilityMeasure μ ∧ radial μ ∧ (∀ᵐ x∂μ,sqNorm x≤1) ∧
      (∀s:ℝ,0≤s→s≤B→∀t:ℂ,t.re≠0→transform μ 0 s t≠0) ∧
      (∀i:Fin (N m),i≠0→J 0-|J i|=2) ∧ ∃t:ℂ,0<t.re∧diagPart μ J t=0:=by
  dsimp only
  let R:=Real.sqrt (1/(1+2*B))
  let μ:=law (base m) R B
  have hR:=LeeYangShellAlgebra.source_radius B hB
  have hM:=LeeYangShellBase.source_support m hm
  letI:=LeeYangShellBase.source_prob m hm
  letI:IsProbabilityMeasure μ:=LeeYangShellRescale.source_prob _ _ _ hR.1.le hR.2.1 hB hM
  have hRad:radial μ:=LeeYangShellRescale.source_radial _ (LeeYangShellBase.source_radial m) _ _
  have hSupp:∀ᵐ x∂μ,sqNorm x≤1:=LeeYangShellRescale.source_support _ _ _ hR.1.le hR.2.1 hM
  have hMom := source_mom μ hSupp 1 (by norm_num)
  have hBaseMom:=source_mom (base m) hM 1 (by norm_num)
  have hL:0<(L m:ℝ):=by exact_mod_cast (show 0<L m by have H:=source_L m hm;omega)
  have hZeroFree:=LeeYangRadialUnconditional.source_weights (base m) (MeasureTheory.IsProbabilityMeasure.ne_zero _) (LeeYangShellBase.source_radial m) 1 (L m) (by norm_num) hL.le hBaseMom 0 (source_base_free m hm) 0 le_rfl hL.le
  have hD:=source_raw_mass (base m) R B hR.1.le hR.2.1 hB hM
  have hcoef:((raw (base m) R B univ).toReal⁻¹:ℂ)≠0:=by
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr hD))
  have hEndpoint:∀t:ℂ,t.re≠0→transform μ 0 B t≠0:=by
    intro t ht
    unfold μ
    rw [source_transform,sub_self,mul_zero]
    apply mul_ne_zero hcoef
    apply hZeroFree
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_ne_zero hR.1.ne' ht
  refine ⟨inferInstance,hRad,hSupp,LeeYangRadialUnconditional.source_weights μ (MeasureTheory.IsProbabilityMeasure.ne_zero _) hRad 1 B (by norm_num) hB hMom 0 hEndpoint,?_,?_⟩
  · intro i hi
    apply LeeYangShellAlgebra.source_original_gap _ _ i hi
    have hLNat:0<L m:=by have H:=source_L m hm;omega
    have hkNat : 1≤L m^2:=Nat.succ_le_iff.mpr (pow_pos hLNat _)
    have hk:1≤(k m:ℝ):=by unfold k;exact_mod_cast hkNat
    nlinarith
  · obtain ⟨t,ht,hz⟩:=source_base_zero m hm
    have hR0 : (R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.1.ne'
    refine ⟨(R:ℂ)⁻¹*t,?_,?_⟩
    · rw [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      positivity
    rw [source_diag,source_part _ _ _ _ hR.2.2,←mul_assoc,mul_inv_cancel₀ hR0,one_mul,←source_part_eq,hz,mul_zero]
theorem source_shell :
    ∃n:ℕ,0<n∧∀B:ℝ,0≤B→∃(μ:Measure (Fin (n+1)→ℝ))(J:Fin (n+1)→ℝ),
      IsProbabilityMeasure μ ∧ radial μ ∧ (∀ᵐ x∂μ,sqNorm x≤1) ∧
      (∀s:ℝ,0≤s→s≤B→∀t:ℂ,t.re≠0→transform μ 0 s t≠0) ∧
      (∀i:Fin (n+1),i≠0→J 0-|J i|=2) ∧ ∃t:ℂ,0<t.re∧diagPart μ J t=0:=by
  let m:ℕ:=1000000
  refine ⟨2*k m+2,by omega,?_⟩
  intro B hB
  exact ⟨_,_,source_all_B m (by norm_num [m]) B hB⟩
theorem source_off_nonempty {n:ℕ}(hn:0<n):((univ:Finset (Fin (n+1))).erase 0).Nonempty:=by
  refine ⟨⟨1,by omega⟩,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
  intro h
  have H:=congrArg Fin.val h
  simp at H
def maxOff {n:ℕ}(hn:0<n)(J:Fin (n+1)→ℝ):ℝ :=
  ((univ:Finset (Fin (n+1))).erase 0).sup' (source_off_nonempty hn) (fun i=>|J i|)
theorem source_exact_gap {n:ℕ}(hn:0<n)(J:Fin (n+1)→ℝ)(h:∀i,i≠0→J 0-|J i|=2):J 0-maxOff hn J=2:=by
  have hHi:maxOff hn J≤J 0-2:=by
    unfold maxOff
    apply Finset.sup'_le
    intro i hi
    linarith [h i (mem_erase.mp hi).1]
  obtain ⟨i,hi⟩:=source_off_nonempty hn
  have hLo:|J i|≤maxOff hn J:=Finset.le_sup' (fun i=>|J i|) hi
  linarith [h i (mem_erase.mp hi).1]
theorem source_shell_exact :
    ∃(n:ℕ)(hn:0<n),∀B:ℝ,0≤B→∃(μ:Measure (Fin (n+1)→ℝ))(J:Fin (n+1)→ℝ),
      IsProbabilityMeasure μ ∧ radial μ ∧ (∀ᵐ x∂μ,sqNorm x≤1) ∧
      (∀s:ℝ,0≤s→s≤B→∀t:ℂ,t.re≠0→transform μ 0 s t≠0) ∧
      J 0-maxOff hn J=2 ∧ ∃t:ℂ,0<t.re∧diagPart μ J t=0:=by
  obtain ⟨n,hn,H⟩:=source_shell
  refine ⟨n,hn,?_⟩
  intro B hB
  obtain ⟨μ,J,hP,hR,hS,hFree,hGap,hZero⟩:=H B hB
  exact ⟨μ,J,hP,hR,hS,hFree,source_exact_gap hn J hGap,hZero⟩
#print axioms source_exact_gap
#print axioms source_shell_exact
#print axioms source_base_free
#print axioms source_base_zero
#print axioms source_diag
#print axioms source_all_B
#print axioms source_shell
end
end LeeYangShellOriginal
