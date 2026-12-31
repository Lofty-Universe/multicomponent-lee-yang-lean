import LeeYangSphereRotation
import LeeYangSphereSource
open MeasureTheory Set Metric
open scoped Pointwise ENNReal
namespace LeeYangSphereUniform
open LeeYangRadialDirection LeeYangSphereSource
noncomputable section
abbrev Ang (n:ℕ):=Metric.sphere (0:E n) 1
def angular(n:ℕ):Measure (Ang n):=(volume:Measure (E n)).toSphere
def angularProb (n:ℕ):Measure (Ang n):=(angular n univ)⁻¹ • angular n
def σ (n:ℕ):Measure (Fin n→ℝ):=(angularProb n).map (fun s=>s.val.ofLp)
theorem source_ang_mass (n:ℕ)[NeZero n]:angular n univ≠0∧angular n univ≠∞:=by
  have h:angular n≠0:=by unfold angular;exact Measure.toSphere_ne_zero _
  exact ⟨fun H=>h (Measure.measure_univ_eq_zero.mp H),(by unfold angular;exact measure_ne_top _ _)⟩
theorem source_ang_prob(n:ℕ)[NeZero n]:IsProbabilityMeasure (angularProb n):=by
  constructor
  unfold angularProb
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (source_ang_mass n).1 (source_ang_mass n).2
theorem source_ang_open(n:ℕ)[NeZero n]: (angularProb n).IsOpenPosMeasure:=by
  unfold angularProb
  letI : (angular n).IsOpenPosMeasure := by unfold angular;infer_instance
  exact Measure.isOpenPosMeasure_smul _ (by simp [source_ang_mass n])
theorem source_meas (n:ℕ):Measurable (fun s:Ang n=>s.val.ofLp):=by fun_prop
theorem source_prob(n:ℕ)[NeZero n]:IsProbabilityMeasure (σ n):=by
  letI:=source_ang_prob n
  exact Measure.isProbabilityMeasure_map (source_meas n).aemeasurable
theorem source_support(n:ℕ):∀ᵐ x∂σ n,LeeYangWeightGrowth.sqNorm x=1^2:=by
  unfold σ
  rw [ae_map_iff (source_meas n).aemeasurable (show MeasurableSet {x:Fin n→ℝ|LeeYangWeightGrowth.sqNorm x=1^2} from measurableSet_eq_fun (by unfold LeeYangWeightGrowth.sqNorm;fun_prop) measurable_const)]
  exact ae_of_all _ (fun s=>by rw [LeeYangRadialDirection.source_sqNorm];change ‖s.val‖^2=_;rw [mem_sphere_zero_iff_norm.mp s.property])
def angMap {n:ℕ}(e:E n ≃ₗᵢ[ℝ] E n)(s:Ang n):Ang n:=
 ⟨e s.1,by rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map];exact mem_sphere_zero_iff_norm.mp s.property⟩
theorem source_ang_meas {n:ℕ}(e:E n ≃ₗᵢ[ℝ] E n):Measurable (angMap e):=by
 exact (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk
theorem source_cone {n:ℕ}(e:E n ≃ₗᵢ[ℝ] E n)(s:Set (Ang n)):
 Ioo (0:ℝ) 1 • (Subtype.val '' (angMap e ⁻¹' s))=e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)):=by
 ext x
 constructor
 · intro hx
   obtain ⟨a,ha,y,hy,hxy⟩:=Set.mem_smul.mp hx
   obtain ⟨b,hb,rfl⟩:=hy
   change e x∈Ioo (0:ℝ) 1 • (Subtype.val '' s)
   refine Set.mem_smul.mpr ⟨a,ha,(e b.1),⟨angMap e b,hb,rfl⟩,?_⟩
   rw [←hxy,map_smul]
 · intro hx
   obtain ⟨a,ha,y,hy,hxy⟩:=Set.mem_smul.mp hx
   obtain ⟨b,hb,rfl⟩:=hy
   let c:=angMap e.symm b
   have hc:angMap e c=b:=by apply Subtype.ext;exact e.apply_symm_apply _
   refine Set.mem_smul.mpr ⟨a,ha,c.1,⟨c,by change angMap e c∈s;rw [hc];exact hb,rfl⟩,?_⟩
   apply e.injective
   rw [map_smul,show e c.1=b.1 from congrArg Subtype.val hc,hxy]
theorem source_angular {n:ℕ}(e:E n ≃ₗᵢ[ℝ] E n):
 (angular n).map (angMap e)=angular n:=by
 ext s hs
 rw [Measure.map_apply (source_ang_meas e) hs]
 unfold angular
 rw [Measure.toSphere_apply' _ ((source_ang_meas e) hs),Measure.toSphere_apply' _ hs,source_cone e s]
 congr 1
 have hS:MeasurableSet (Ioo (0:ℝ) 1 • (Subtype.val '' s)):=by
   let b:Ioi (0:ℝ):=⟨1,by norm_num⟩
   let E':=homeomorphUnitSphereProd (E n)
   have H:(Subtype.val : ({0}ᶜ:Set (E n))→E n) '' (E' ⁻¹' (s ×ˢ Iio b))=Ioo (0:ℝ) 1 • (Subtype.val '' s):=by
     change _=Ioo (0:ℝ) (b:ℝ) • (Subtype.val '' s)
     rw [←image2_smul,image2_image_right,←Homeomorph.image_symm,image_image,←image_subtype_val_Ioi_Iio,image2_image_left,image2_swap,←image_prod]
     rfl
   rw [←H]
   exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image' (E'.continuous.measurable (hs.prod measurableSet_Iio))
 rw [←Measure.map_apply e.continuous.measurable hS,e.measurePreserving.map_eq]
theorem source_ang_preserving {n:ℕ}(e:E n≃ₗᵢ[ℝ] E n):MeasurePreserving (angMap e) (angularProb n) (angularProb n):=by
  refine ⟨source_ang_meas e,?_⟩
  unfold angularProb
  rw [Measure.map_smul,source_angular]
theorem source_radial (n:ℕ):radial (σ n):=by
  intro e
  have hme:Measurable (fun x:Fin n→ℝ=>WithLp.ofLp (e (WithLp.toLp 2 x))):=by fun_prop
  refine ⟨hme,?_⟩
  unfold σ
  rw [Measure.map_map hme (source_meas n)]
  change (angularProb n).map ((fun s:Ang n=>s.val.ofLp) ∘ angMap e)=_
  rw [←Measure.map_map (source_meas n) (source_ang_meas e),(source_ang_preserving e).map_eq]
theorem source_sphere (n:ℕ):LeeYangSphereSource.sphere (σ n) 1:=⟨source_radial n,source_support n⟩
#print axioms source_ang_prob
#print axioms source_ang_open
#print axioms source_prob
#print axioms source_angular
#print axioms source_sphere
end
end LeeYangSphereUniform
