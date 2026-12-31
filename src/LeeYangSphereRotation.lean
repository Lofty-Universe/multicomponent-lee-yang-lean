import LeeYangSphereAmbient
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric
open scoped Pointwise
namespace LeeYangSphereRotation
open LeeYangSphereBallSlice LeeYangSpherePolarMoments LeeYangSphereProjectionLaw LeeYangSphereAmbient
noncomputable section
def angMap {k:ℕ}(e:Space k ≃ₗᵢ[ℝ] Space k)(s:Ang k):Ang k:=
 ⟨e s.1,by rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map];exact mem_sphere_zero_iff_norm.mp s.property⟩
theorem source_ang_meas {k:ℕ}(e:Space k ≃ₗᵢ[ℝ] Space k):Measurable (angMap e):=by
 exact (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk
theorem source_cone {k:ℕ}(e:Space k ≃ₗᵢ[ℝ] Space k)(s:Set (Ang k)):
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
theorem source_angular {k:ℕ}(e:Space k ≃ₗᵢ[ℝ] Space k):
 (angular k).map (angMap e)=angular k:=by
 ext s hs
 rw [Measure.map_apply (source_ang_meas e) hs]
 unfold angular
 rw [Measure.toSphere_apply' _ ((source_ang_meas e) hs),Measure.toSphere_apply' _ hs,source_cone e s]
 congr 1
 have hS:MeasurableSet (Ioo (0:ℝ) 1 • (Subtype.val '' s)):=by
   let b:Ioi (0:ℝ):=⟨1,by norm_num⟩
   let E:=homeomorphUnitSphereProd (Space k)
   have H:(Subtype.val : ({0}ᶜ:Set (Space k))→Space k) '' (E ⁻¹' (s ×ˢ Iio b))=Ioo (0:ℝ) 1 • (Subtype.val '' s):=by
     change _=Ioo (0:ℝ) (b:ℝ) • (Subtype.val '' s)
     rw [←image2_smul,image2_image_right,←Homeomorph.image_symm,image_image,←image_subtype_val_Ioi_Iio,image2_image_left,image2_swap,←image_prod]
     rfl
   rw [←H]
   exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image' (E.continuous.measurable (hs.prod measurableSet_Iio))
 rw [←Measure.map_apply e.continuous.measurable hS,e.measurePreserving.map_eq]
theorem source_raw_rotation {k:ℕ}(e:Space k ≃ₗᵢ[ℝ] Space k)(a:ℝ):
 (rawSphere k a).map e=rawSphere k a:=by
 have hM:Measurable (fun s:Ang k=>a • s.1):=by fun_prop
 unfold rawSphere
 rw [Measure.map_map e.continuous.measurable hM]
 have he:(fun x=>e (a • (x:Ang k).1))=(fun s:Ang k=>a • s.1) ∘ angMap e:=by
   funext x;simp [Function.comp_def,angMap,map_smul]
 rw [show e ∘ (fun s:Ang k=>a • s.1)=(fun s:Ang k=>a • s.1)∘angMap e from he,
     ←Measure.map_map hM (source_ang_meas e)]
 unfold angularProb
 rw [Measure.map_smul,source_angular]
#print axioms source_raw_rotation
end
end LeeYangSphereRotation
