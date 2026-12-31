import LeeYangSphereUniform
open MeasureTheory Set Finset Metric
namespace LeeYangSharpPole
open LeeYangSphereUniform LeeYangRadialDirection
noncomputable section
variable {n:ℕ}
def c (x:Ang n)(i:Fin n):ℝ:=x.val.ofLp i
theorem source_sq (x:Ang n):∑i,c x i^2=1:=by
  have h:‖x.val‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have h':‖x.val‖^2=∑i,(x.val.ofLp i)^2:=by rw [EuclideanSpace.norm_sq_eq];simp [Real.norm_eq_abs]
  simpa [c,h] using h'.symm
theorem source_two (x:Ang n)(a d:Fin n)(had:a≠d):c x a^2+c x d^2≤1:=by
  have H:(∑i∈({a,d}:Finset (Fin n)),c x i^2)≤∑i:Fin n,c x i^2:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>sq_nonneg _)
  rw [sum_pair had,source_sq] at H
  exact H
def V (a d:Fin n)(b:ℝ)(x:Ang n×Ang n):ℝ:=c x.1 a*c x.2 a+b*c x.1 d*c x.2 d
def H (a:Fin n)(x:Ang n×Ang n):ℝ:=4*(c x.1 a+c x.2 a)
theorem source_upper (a d:Fin n)(had:a≠d)(b:ℝ)(hb:1<b)(x:Ang n×Ang n):V a d b x≤b:=by
  have h1:=source_two x.1 a d had
  have h2:=source_two x.2 a d had
  have h3: c x.1 d^2≤1:=by nlinarith [sq_nonneg (c x.1 a)]
  have h4: c x.2 d^2≤1:=by nlinarith [sq_nonneg (c x.2 a)]
  unfold V
  nlinarith [sq_nonneg (c x.1 a-c x.2 a),mul_nonneg (show 0≤b by linarith) (sq_nonneg (c x.1 d-c x.2 d)),mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h3),mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h4)]
theorem source_max_cos (a d:Fin n)(had:a≠d)(b:ℝ)(hb:1<b)(x:Ang n×Ang n)(hx:V a d b x=b):
    Real.cos (Real.pi*c x.1 d)=-1:=by
  have h1:=source_two x.1 a d had
  have h2:=source_two x.2 a d had
  have h3: c x.1 d^2≤1:=by nlinarith [sq_nonneg (c x.1 a)]
  have h4: c x.2 d^2≤1:=by nlinarith [sq_nonneg (c x.2 a)]
  have hX:c x.1 d^2=1:=by
    by_contra hne
    have hh:c x.1 d^2<1:=lt_of_le_of_ne h3 hne
    unfold V at hx
    nlinarith [sq_nonneg (c x.1 a-c x.2 a),mul_nonneg (show 0≤b by linarith) (sq_nonneg (c x.1 d-c x.2 d)),mul_pos (sub_pos.mpr hb) (sub_pos.mpr hh),mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h4)]
  have he:c x.1 d=1∨c x.1 d= -1:=sq_eq_sq_iff_eq_or_eq_neg.mp (by norm_num [hX])
  rcases he with h|h <;> simp [h,Real.cos_neg,Real.cos_pi]
def pole (d:Fin n):Ang n:=⟨EuclideanSpace.single d 1,by rw [mem_sphere_zero_iff_norm];simp⟩
theorem source_attain (a d:Fin n)(had:a≠d)(b:ℝ):V a d b (pole d,pole d)=b:=by
  have ha:c (pole d) a=0:=by change (EuclideanSpace.single d (1:ℝ):E n) a=0; simp [had]
  have hd:c (pole d) d=1:=by change (EuclideanSpace.single d (1:ℝ):E n) d=1; simp
  simp [V,ha,hd]
theorem source_Hbound (a:Fin n)(x:Ang n×Ang n):|H a x|≤8:=by
  have h1: c x.1 a^2≤1:=by rw [←source_sq x.1];exact single_le_sum (fun _ _=>sq_nonneg _) (mem_univ a)
  have h2: c x.2 a^2≤1:=by rw [←source_sq x.2];exact single_le_sum (fun _ _=>sq_nonneg _) (mem_univ a)
  have h1':|c x.1 a|≤1:= (sq_le_one_iff_abs_le_one _).mp h1
  have h2':|c x.2 a|≤1:= (sq_le_one_iff_abs_le_one _).mp h2
  unfold H
  rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤4)]
  nlinarith [abs_add_le (c x.1 a) (c x.2 a)]
def flip (d:Fin n):E n≃ₗᵢ[ℝ] E n:=LinearIsometryEquiv.piLpCongrRight 2 (fun i=>if i=d then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
theorem source_flip (d i:Fin n)(x:Ang n):c (angMap (flip d) x) i=if i=d then -(c x i) else c x i:=by
  change ((flip d) x.val).ofLp i=if i=d then -(x.val.ofLp i) else x.val.ofLp i
  unfold flip
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases hi:i=d <;> simp [hi]
def mirror (d:Fin n)(x:Ang n×Ang n):Ang n×Ang n:=(angMap (flip d) x.1,angMap (flip d) x.2)
theorem source_mirror (n:ℕ)(d:Fin n)[NeZero n]:MeasurePreserving (mirror d) ((angularProb n).prod (angularProb n)) ((angularProb n).prod (angularProb n)):=by
  letI:=source_ang_prob n
  exact (source_ang_preserving (flip d)).prod (source_ang_preserving (flip d))
theorem source_Vmirror (a d:Fin n)(had:a≠d)(b:ℝ)(x:Ang n×Ang n):V a d b (mirror d x)=V a d b x:=by
  simp [V,mirror,source_flip,had]
theorem source_Hmirror (a d:Fin n)(had:a≠d)(x:Ang n×Ang n):H a (mirror d x)=H a x:=by
  simp [H,mirror,source_flip,had]
theorem source_c_cont (i:Fin n):Continuous (fun x:Ang n=>c x i):=by unfold c;fun_prop
#print axioms source_upper
#print axioms source_max_cos
#print axioms source_attain
#print axioms source_Hbound
#print axioms source_mirror
#print axioms source_Vmirror
#print axioms source_Hmirror
end
end LeeYangSharpPole
