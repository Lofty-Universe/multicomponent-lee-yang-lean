import LeeYangEntireApprox
open Filter Finset Set
open scoped Topology
namespace LeeYangEndpointClassBound
open LeeYangEntireApprox
noncomputable section
theorem source_lower (C α : ℝ) (hC : 0<C) (b:ℕ→ℝ) (hb:Summable b)
    (hpos:∀j,0≤b j) (u:ℝ) (hu:0≤u) :
    C*Real.exp (α*u) ≤ realF C α b u := by
  have h := source_prod_ge b hb hpos u hu 0
  simp at h
  unfold realF
  exact le_mul_of_one_le_right (by positivity) h

theorem source_prod_split (b : ℕ→ℝ) (hb:Summable b) (u : ℝ) (m:ℕ) :
    prodR b u = (∏ j ∈ range m, (1+b j*u))*prodR (fun j=>b (j+m)) u := by
  have ht := source_realprod b hb u
  have hs : Summable (fun j=>b (j+m)) := (summable_nat_add_iff m).mpr hb
  have ht' := (source_realprod (fun j=>b (j+m)) hs u).const_mul (∏ j ∈ range m, (1+b j*u))
  have htc := ht.comp (tendsto_add_atTop_nat m)
  have he : (fun k=>∏ j ∈ range (k+m), (1+b j*u)) =
      fun k=>(∏ j ∈ range m, (1+b j*u))*(∏ j ∈ range k, (1+b (j+m)*u)) := by
    funext k
    rw [Nat.add_comm k m,Finset.prod_range_add]
    simp [Nat.add_comm]
  change Tendsto (fun k=>∏ j ∈ range (k+m), (1+b j*u)) atTop _ at htc
  rw [he] at htc
  exact tendsto_nhds_unique htc ht'

theorem source_prod_bound (b:ℕ→ℝ) (hb:Summable b) (hp:∀j,0≤b j) (u:ℝ) (hu:0≤u):
    prodR b u ≤ Real.exp ((∑' j,b j)*u) := by
  apply le_of_tendsto (source_realprod b hb u)
  exact Eventually.of_forall fun m=>calc
    _ ≤ ∏ j ∈ range m, Real.exp (b j*u) :=
      prod_le_prod (fun j _=>by have := hp j; positivity) (fun j _=>by linarith [Real.add_one_le_exp (b j*u)])
    _ = Real.exp ((∑ j ∈ range m,b j)*u) := by rw [←Real.exp_sum,Finset.sum_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hb.sum_le_tsum _ (fun j _=>hp j)) hu)

/-- Minimal exponential type of the genus-zero product. -/
theorem source_small_type (b:ℕ→ℝ) (hb:Summable b) (hp:∀j,0≤b j) (ε:ℝ) (he:0<ε):
    ∃ K:ℝ,0<K∧∀u:ℝ,0≤u→prodR b u≤K*Real.exp (ε*u) := by
  have ht := tendsto_sum_nat_add b
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))).exists
  let d := ε/(2*((m:ℝ)+1))
  have hd : 0<d := by unfold d; positivity
  let K := ∏ j ∈ range m,(1+b j/d)
  have hK : 0<K := by unfold K; exact prod_pos (fun j _=>by have := hp j; positivity)
  refine ⟨K,hK,?_⟩
  intro u hu
  have hEu : 1≤Real.exp (d*u) := Real.one_le_exp (by positivity)
  have hU : u ≤ Real.exp (d*u)/d := (le_div_iff₀ hd).mpr (by nlinarith [Real.add_one_le_exp (d*u)])
  have hhead : (∏ j ∈ range m,(1+b j*u)) ≤ K*Real.exp ((m:ℝ)*d*u) := by
    calc
      _ ≤ ∏ j ∈ range m, (1+b j/d)*Real.exp (d*u) := by
        apply prod_le_prod (fun i _=>by have := hp i; positivity)
        intro j hj
        have H := mul_le_mul_of_nonneg_left hU (hp j)
        calc
          1+b j*u ≤ Real.exp (d*u)+b j*(Real.exp (d*u)/d) := add_le_add hEu H
          _ = (1+b j/d)*Real.exp (d*u) := by ring
      _ = _ := by
        rw [prod_mul_distrib,prod_const,card_range,←Real.exp_nat_mul]
        unfold K
        congr 1
        ring
  have htail := source_prod_bound (fun j=>b (j+m)) ((summable_nat_add_iff m).mpr hb) (fun j=>hp _) u hu
  have htail' : prodR (fun j=>b (j+m)) u ≤ Real.exp (ε/2*u) :=
    htail.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm.le hu))
  rw [source_prod_split b hb u m]
  have htailnon : 0≤prodR (fun j=>b (j+m)) u := by
    have H := source_prod_ge (fun j=>b (j+m)) ((summable_nat_add_iff m).mpr hb) (fun j=>hp _) u hu 0
    simp at H
    linarith
  have hmd : (m:ℝ)*d≤ε/2 := by
    unfold d
    have HH : (0:ℝ)<2*((m:ℝ)+1) := by positivity
    rw [←mul_div_assoc,div_le_iff₀ HH]
    nlinarith
  calc
    _ ≤ (K*Real.exp ((m:ℝ)*d*u))*Real.exp (ε/2*u) :=
      mul_le_mul hhead htail' htailnon (by positivity)
    _ = K*Real.exp (((m:ℝ)*d+ε/2)*u) := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
    _ ≤ K*Real.exp (ε*u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hu)) hK.le

theorem source_upper (C α:ℝ) (hC:0<C) (b:ℕ→ℝ) (hb:Summable b) (hp:∀j,0≤b j)
    (ε:ℝ) (he:0<ε):∃ K:ℝ,0<K∧∀u:ℝ,0≤u → realF C α b u≤K*Real.exp ((α+ε)*u) := by
  obtain ⟨K,hK,h⟩:=source_small_type b hb hp ε he
  refine ⟨C*K,by positivity,?_⟩
  intro u hu
  unfold realF
  calc
    _ ≤ (C*Real.exp (α*u))*(K*Real.exp (ε*u)) := mul_le_mul_of_nonneg_left (h u hu) (by positivity)
    _ = (C*K)*Real.exp ((α+ε)*u) := by rw [add_mul,Real.exp_add]; ring
#print axioms source_lower
#print axioms source_small_type
#print axioms source_upper
end
end LeeYangEndpointClassBound
