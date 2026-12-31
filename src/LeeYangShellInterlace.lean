import LeeYangShellAlternating
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
open Set Filter
namespace LeeYangShellInterlace
noncomputable section
def lower (ξ:ℕ→ℝ)(j:ℕ):ℝ:=if j=0 then 0 else ξ (j-1)
theorem source_stationary (ξ:ℕ→ℝ)(G:ℂ→ℂ)(W Wp:ℝ→ℝ)(k:ℕ)
    (hξ:∀i,0<ξ i)(hmono:StrictMono ξ)(hzeros:∀i,G (ξ i:ℂ)=0)
    (hW:∀z,W z=z^(k+1)*(G ((z^2:ℝ):ℂ)).re)(hWd:∀z,HasDerivAt W (Wp z) z):
    ∀j,∃x:ℝ,0<x ∧ lower ξ j<x^2 ∧ x^2<ξ j ∧ Wp x=0:=by
  intro j
  have hlow:0≤lower ξ j:=by unfold lower; split <;> first | positivity | exact (hξ _).le
  have hlt:lower ξ j<ξ j:=by
    unfold lower; split
    · exact hξ j
    · exact hmono (by omega)
  have hA:Real.sqrt (lower ξ j)<Real.sqrt (ξ j):=Real.sqrt_lt_sqrt hlow hlt
  have hB:W (Real.sqrt (lower ξ j))=W (Real.sqrt (ξ j)):=by
    have hz:W (Real.sqrt (ξ j))=0:=by rw [hW,Real.sq_sqrt (hξ j).le,hzeros]; simp
    rw [hz,hW,Real.sq_sqrt hlow]
    unfold lower; split
    · simp
    · rw [hzeros]; simp
  have hC:Continuous W:=continuous_iff_continuousAt.mpr fun z=>(hWd z).continuousAt
  obtain ⟨x,hx,hstat⟩:=exists_hasDerivAt_eq_zero hA hC.continuousOn hB (fun z _=>hWd z)
  have hxp:0<x:=(Real.sqrt_nonneg _).trans_lt hx.1
  refine ⟨x,hxp,?_,?_,hstat⟩
  · have hsq:= (sq_lt_sq₀ (Real.sqrt_nonneg _) hxp.le).mpr hx.1
    rwa [Real.sq_sqrt hlow] at hsq
  · have hsq:= (sq_lt_sq₀ hxp.le (Real.sqrt_nonneg _)).mpr hx.2
    rwa [Real.sq_sqrt (hξ j).le] at hsq
theorem source_alternate (ξ:ℕ→ℝ)(G:ℂ→ℂ)(F:ℝ→ℝ)(W Wp:ℝ→ℝ)(k:ℕ)
    (hξ:∀i,0<ξ i)(hmono:StrictMono ξ)(hzeros:∀i,G (ξ i:ℂ)=0)
    (hG:LeeYangShellProduct.Product ξ G)(honly:∀z:ℝ,G (z:ℂ)=0→∃j,z=ξ j)
    (hW:∀z,W z=z^(k+1)*(G ((z^2:ℝ):ℂ)).re)(hWd:∀z,HasDerivAt W (Wp z) z)
    (hSign:∀x>0,Wp x=0→0<F (x^2)/(G ((x^2:ℝ):ℂ)).re):
    ∃x:ℕ→ℝ, (∀j,0<x j ∧ lower ξ j<(x j)^2 ∧ (x j)^2<ξ j) ∧
      (∀j,0<(-1:ℝ)^j*F ((x j)^2)):=by
  choose x hxs using source_stationary ξ G W Wp k hξ hmono hzeros hW hWd
  refine ⟨x,fun j=>⟨(hxs j).1,(hxs j).2.1,(hxs j).2.2.1⟩,?_⟩
  intro j
  obtain ⟨hx,hlo,hhi,hstat⟩:=hxs j
  have hneg(i:ℕ)(hi:i<j):ξ i<(x j)^2:=by
    have hj:j≠0:=by omega
    have hle:ξ i≤ξ (j-1):=hmono.monotone (by omega)
    exact hle.trans_lt (by simpa [lower,hj] using hlo)
  have hpos(i:ℕ)(hi:j ≤ i):(x j)^2<ξ i:=hhi.trans_le (hmono.monotone hi)
  have hGnz:G ((x j)^2:ℝ)≠0:=by
    intro hbad
    obtain ⟨i,he⟩:=honly _ hbad
    rcases lt_or_ge i j with hi|hi
    · exact (lt_irrefl _ (he ▸ hneg i hi))
    · exact (lt_irrefl _ (he ▸ hpos i hi))
  have hsg:=LeeYangShellAlternating.source_product_sign ξ G hξ hG j ((x j)^2) hneg hpos hGnz
  have hR:=hSign (x j) hx hstat
  have hGn:(G ((x j)^2:ℝ)).re≠0:=by
    intro he; rw [he,mul_zero] at hsg; linarith
  have hm:=mul_pos hsg hR
  have he:((-1:ℝ)^j*(G ((x j)^2:ℝ)).re)*(F ((x j)^2)/(G ((x j)^2:ℝ)).re)=(-1:ℝ)^j*F ((x j)^2):=by field_simp
  rwa [he] at hm
theorem source_roots (ξ:ℕ→ℝ)(F:ℝ→ℝ)(x:ℕ→ℝ)(hF:Continuous F)
    (hx:∀j,0<x j ∧ lower ξ j<(x j)^2 ∧ (x j)^2<ξ j)
    (hSign:∀j,0<(-1:ℝ)^j*F ((x j)^2)):
    ∃b:ℕ→ℝ,StrictMono b ∧ (∀j,0<b j ∧ b j<ξ (j+1) ∧ F (b j)=0):=by
  have hsep(j:ℕ):(x j)^2<(x (j+1))^2:=by
    have hL: lower ξ (j+1)=ξ j:=by simp [lower]
    exact lt_trans (hx j).2.2 (by simpa [hL] using (hx (j+1)).2.1)
  have hbExist(j:ℕ):∃b:ℝ,b∈Ioo ((x j)^2) ((x (j+1))^2) ∧ F b=0:=by
    have he: (-1:ℝ)^(j+1)= -((-1:ℝ)^j):=by rw [pow_succ]; ring
    have h1:=hSign j
    have h2:=hSign (j+1)
    rw [he] at h2
    have hneq1:F ((x j)^2)≠0:=by intro he; rw [he,mul_zero] at h1; linarith
    have hneq2:F ((x (j+1))^2)≠0:=by intro he; rw [he,mul_zero] at h2; linarith
    have hOpp: (F ((x j)^2)<0 ∧ 0<F ((x (j+1))^2))∨(0<F ((x j)^2)∧F ((x (j+1))^2)<0):=by
      rcases lt_trichotomy ((-1:ℝ)^j) 0 with h|h|h
      · exact Or.inl ⟨neg_of_mul_pos_right h1 h.le, pos_of_mul_pos_right h2 (neg_pos.mpr h).le⟩
      · rw [h,zero_mul] at h1; linarith
      · exact Or.inr ⟨pos_of_mul_pos_right h1 h.le,neg_of_mul_pos_right h2 (neg_neg_of_pos h).le⟩
    have hf:0∈F '' Icc ((x j)^2) ((x (j+1))^2):=by
      rcases hOpp with h|h
      · exact intermediate_value_Icc (hsep j).le hF.continuousOn ⟨h.1.le,h.2.le⟩
      · exact intermediate_value_Icc' (hsep j).le hF.continuousOn ⟨h.2.le,h.1.le⟩
    obtain ⟨b,hb,hb0⟩:=hf
    refine ⟨b,⟨lt_of_le_of_ne hb.1 (by intro hEq; exact hneq1 (hEq ▸ hb0)),lt_of_le_of_ne hb.2 (by intro hEq; exact hneq2 (hEq ▸ hb0))⟩,hb0⟩
  choose b hb using hbExist
  refine ⟨b,strictMono_nat_of_lt_succ (fun j=>(hb j).1.2.trans (hb (j+1)).1.1),?_⟩
  intro j
  refine ⟨(sq_nonneg _).trans_lt (hb j).1.1,(hb j).1.2.trans (hx (j+1)).2.2,(hb j).2⟩
#print axioms source_stationary
#print axioms source_alternate
#print axioms source_roots
end
end LeeYangShellInterlace
