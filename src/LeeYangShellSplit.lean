import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
open Set
namespace LeeYangShellSplit
theorem source_split (s t a δ:ℝ)(d:ℝ→ℝ)(hst:s≤t)(hδ:0≤δ)
    (hd:ContinuousOn d (Icc s t))
    (hsl:∀u∈Icc s t,∀v∈Icc s t,u≤v→2*(v-u)≤d v-d u):
    ∃c∈Icc s t, ∃e∈Icc s t,c≤e ∧
      (s<c→∀u∈Icc s c,d u≤a-δ) ∧
      (e<t→∀u∈Icc e t,a+δ≤d u) ∧
      (c<e→ e-c≤δ ∧ a≤d c+δ) :=by
  have hs:s∈Icc s t:=⟨le_rfl,hst⟩
  have ht:t∈Icc s t:=⟨hst,le_rfl⟩
  have hmono:MonotoneOn d (Icc s t):=by
    intro u hu v hv huv
    linarith [hsl u hu v hv huv]
  have hstrict:StrictMonoOn d (Icc s t):=by
    intro u hu v hv huv
    linarith [hsl u hu v hv huv.le]
  let clamp (z:ℝ):ℝ:=max (d s) (min (d t) z)
  have hc (z:ℝ):clamp z∈Icc (d s) (d t):=⟨le_max_left _ _,max_le (hmono hs ht hst) (min_le_left _ _)⟩
  obtain ⟨c,hcset,hceq⟩:=intermediate_value_Icc hst hd (hc (a-δ))
  obtain ⟨e,heset,heeq⟩:=intermediate_value_Icc hst hd (hc (a+δ))
  have hce:c≤e:=by
    by_contra! hbad
    have hh:=hstrict heset hcset hbad
    rw [hceq,heeq] at hh
    have hmonoClamp:clamp (a-δ)≤clamp (a+δ):=max_le_max_left _ (min_le_min_left _ (by linarith))
    linarith
  refine ⟨c,hcset,e,heset,hce,?_,?_,?_⟩
  · intro hsc u hu
    have hds:d s<d c:=hstrict hs hcset hsc
    have hA:d s<a-δ:=by
      by_contra! hb
      have hh:clamp (a-δ)=d s:=max_eq_left (le_trans (min_le_right _ _) hb)
      linarith
    have hC:d c≤a-δ:=by rw [hceq]; exact max_le hA.le (min_le_right _ _)
    exact (hmono ⟨hu.1,hu.2.trans hcset.2⟩ hcset hu.2).trans hC
  · intro het u hu
    have hdt:d e<d t:=hstrict heset ht het
    have hA:a+δ<d t:=by
      by_contra! hb
      have hh:clamp (a+δ)=d t:=by unfold clamp; rw [min_eq_left hb,max_eq_right (hmono hs ht hst)]
      linarith
    have hE:a+δ≤d e:=by rw [heeq]; exact le_trans (by rw [min_eq_right hA.le]) (le_max_right _ _)
    exact hE.trans (hmono heset ⟨heset.1.trans hu.1,hu.2⟩ hu.1)
  · intro hce'
    have hdc:d c<d e:=hstrict hcset heset hce'
    have hA:a-δ<d t:=by
      by_contra! hb
      have hh:clamp (a-δ)=d t:=by unfold clamp; rw [min_eq_left hb,max_eq_right (hmono hs ht hst)]
      linarith [hmono heset ht heset.2]
    have hB:d s<a+δ:=by
      by_contra! hb
      have hh:clamp (a+δ)=d s:=max_eq_left (le_trans (min_le_right _ _) hb)
      linarith [hmono hs hcset hcset.1]
    have hcl:a-δ≤d c:=by rw [hceq]; exact (by unfold clamp; rw [min_eq_right hA.le]; exact le_max_right _ _)
    have heu:d e≤a+δ:=by rw [heeq]; exact max_le hB.le (min_le_right _ _)
    constructor
    · linarith [hsl c hcset e heset hce]
    · linarith
#print axioms source_split
end LeeYangShellSplit
