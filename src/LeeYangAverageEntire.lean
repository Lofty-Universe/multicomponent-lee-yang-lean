import LeeYangEntireApproxJoin
import LeeYangSignMajorant
import LeeYangUniformDCT
import LeeYangPositiveIntegral
open MeasureTheory Filter Finset Set
open scoped Topology
namespace LeeYangAverageEntire
open LeeYangEntireApprox LeeYangEntireApproxJoin LeeYangSignMajorant
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
abbrev R := V → I → ℝ
abbrev Z := V → I → ℂ
def fR (C A : V → ℝ) (b : V → ℕ → ℝ) (h : R (V:=V) (I:=I)) : ℝ :=
  ∏ i, realF (C i) (A i) (b i) (∑ a, (h i a)^2)
def fC (C A : V → ℝ) (b : V → ℕ → ℝ) (h : Z (V:=V) (I:=I)) : ℂ :=
  ∏ i, complexF (C i) (A i) (b i) (q (h i))
def fM (C A : V → ℝ) (b : V → ℕ → ℝ) (m : ℕ) (h : Z (V:=V) (I:=I)) : ℂ :=
  ∏ i, approx (C i) (A i) (b i) m (q (h i))
def addX (h : Z (V:=V) (I:=I)) (X : R (V:=V) (I:=I)) : Z (V:=V) (I:=I) := fun i a => h i a + X i a
theorem source_fM_cont (C A : V → ℝ) (b : V → ℕ → ℝ) (m : ℕ) : Continuous (fM (I:=I) C A b m) := by unfold fM approx q; fun_prop
theorem source_fC_loc (C A : V → ℝ) (b : V → ℕ → ℝ) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j) :
    TendstoLocallyUniformly (fM (I:=I) C A b) (fC C A b) atTop := by
  have hi (i : V) : TendstoLocallyUniformly (fun m : ℕ => fun h : Z (V:=V) (I:=I) => approx (C i) (A i) (b i) m (q (h i)))
      (fun h => complexF (C i) (A i) (b i) (q (h i))) atTop := (source_approx (C i) (A i) (b i) (hb i) (hpos i)).comp (fun h : Z (V:=V) (I:=I) => q (h i)) (by unfold q; fun_prop)
  unfold fM fC
  suffices H : ∀ s : Finset V, TendstoLocallyUniformly (fun m : ℕ => fun h : Z (V:=V) (I:=I) => ∏ i ∈ s, approx (C i) (A i) (b i) m (q (h i))) (fun h => ∏ i ∈ s, complexF (C i) (A i) (b i) (q (h i))) atTop by exact H univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    try simp only [prod_empty]
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall (fun _ _ _ => by simpa using hε)
  | insert i s his ih =>
    simp only [prod_insert his]
    have hci := (hi i).continuous (Eventually.of_forall (fun m => by unfold approx q; fun_prop)).frequently
    have hcs := ih.continuous (Eventually.of_forall (fun m => by unfold approx q; fun_prop)).frequently
    exact (hi i).mul₀ ih hci hcs
theorem source_fC_cont (C A : V → ℝ) (b : V → ℕ → ℝ) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j) :
    Continuous (fC (I:=I) C A b) := (source_fC_loc C A b hb hpos).continuous (Eventually.of_forall (source_fM_cont C A b)).frequently
theorem source_real_value (C A : V → ℝ) (b : V → ℕ → ℝ) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j) (X : R (V:=V) (I:=I)) :
    fC C A b (fun i a => (X i a:ℂ)) = (fR C A b X : ℂ) := by
  unfold fC fR q
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro i hi
  rw [←source_real (C i) (A i) (b i) (hb i) (hpos i)]
  simp [Complex.ofReal_sum,Complex.ofReal_pow]
theorem source_real_positive (C A : V → ℝ) (b : V → ℕ → ℝ) (hC : ∀ i,0<C i) (hb : ∀ i,Summable (b i)) (hpos : ∀ i j,0≤b i j) (X : R (V:=V) (I:=I)) :
    0 < fR C A b X := by
  unfold fR
  exact prod_pos (fun i _ => source_positive _ _ (hC i) _ (hb i) (hpos i) _ (sum_nonneg (fun a _ => sq_nonneg _)))
#print axioms source_fC_loc
#print axioms source_real_value
#print axioms source_real_positive
end
end LeeYangAverageEntire

