import LeeYangDirectionLimit
import LeeYangRootsSign
import LeeYangDirectionCross
open LeeYangLineDeriv LeeYangTopLine LeeYangSpatialEval LeeYangRootFactor LeeYangRootRescale LeeYangDirectionLimit Filter Set Polynomial
open scoped Classical BigOperators Topology
namespace LeeYangDirectionNormalized
noncomputable section
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {ι:Type}[Fintype ι][DecidableEq ι]
theorem source_root_family (p:Poly (ι:=ι))(x w v:ι→ℝ)(hNorm:MvPolynomial.eval v (top p)=1)(hSplit:∀z,(line z v p).Splits):
 ∃r:ℝ→Fin p.totalDegree→ℝ,∀a,Monotone (r a)∧poly (r a)=line (fun i=>x i+a*w i) v p:=by
 choose r hr using fun a:ℝ=>source_roots p (fun i=>x i+a*w i) v hNorm (hSplit _)
 exact ⟨r,hr⟩
theorem source_negative (p:Poly (ι:=ι))(w v:ι→ℝ)
 (hRay:∀t:ℝ,0≤t→MvPolynomial.eval (fun i=>w i+t*v i) (top p)≠0)
 (b:Fin p.totalDegree→ℝ)(hb:poly b=line w v (top p)):
 ∀i,b i<0:=by
 intro i
 by_contra! hi
 have H:(poly b).eval (b i)=0:=by rw [source_eval];exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
 rw [hb,source_line_eval] at H
 exact hRay (b i) hi H
theorem source_top_deriv (p:Poly (ι:=ι))(w v:ι→ℝ)(hNorm:MvPolynomial.eval v (top p)=1)
 (hd:0<p.totalDegree)(hSplit:∀z,(line z v p).Splits)
 (hRay:∀t:ℝ,0≤t→MvPolynomial.eval (fun i=>w i+t*v i) (top p)≠0):
 0<MvPolynomial.eval w (D v (top p)):=by
 obtain ⟨r,hr⟩:=source_root_family p (fun _=>0) w v hNorm hSplit
 obtain ⟨b,hm,hb,hlim⟩:=source_top_limit p (fun _=>0) w v r hr atTop tendsto_inv_atTop_zero ((eventually_gt_atTop (0:ℝ)).mono (fun a ha=>ha.ne'))
 have hneg:=source_negative p w v hRay b hb
 have hProd:poly b=∏i:Fin p.totalDegree,(X+C (-b i)):=by unfold poly;apply Finset.prod_congr rfl;intro i _;rw [map_neg,sub_eq_add_neg]
 have hD:=LeeYangRootsSign.source_positive_derivative hd (fun i=>-b i) (fun i=>neg_pos.mpr (hneg i))
 rw [←hProd,hb,source_derivative,source_line_eval] at hD
 simpa only [zero_mul,add_zero] using hD
theorem source_right {d:ℕ}(r:ℝ→Fin d→ℝ)(b:Fin d→ℝ)(hb:∀i,b i<0)
 (hlim:Tendsto (fun a=>rescale a (r a)) atTop (𝓝 b)):
 ∀i,Tendsto (fun a=>r a i) atTop atBot:=by
 intro i
 have hcoord: Tendsto (fun a=>rescale a (r a) i) atTop (𝓝 (b i)):=((continuous_apply i).tendsto b).comp hlim
 have hc:b i<b i/2:=by linarith [hb i]
 have hnear:=hcoord.eventually_lt_const hc
 apply tendsto_atBot.mpr
 intro y
 filter_upwards [hnear,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (y/(b i/2))] with a ha ha0 haY
 simp only [rescale,if_pos ha0.le] at ha
 have H: r a i<b i/2*a:=(div_lt_iff₀ ha0).mp ha
 have hb':b i/2<0:=by linarith [hb i]
 have HY:= (div_le_iff_of_neg hb').mp haY
 linarith
theorem source_left {d:ℕ}(r:ℝ→Fin d→ℝ)(b:Fin d→ℝ)(hb:∀i,b i<0)
 (hlim:Tendsto (fun a=>rescale a (r a)) atBot (𝓝 b)):
 ∀i,Tendsto (fun a=>r a i) atBot atTop:=by
 intro i
 let j:=Fin.rev i
 have hcoord:Tendsto (fun a=>rescale a (r a) j) atBot (𝓝 (b j)):=((continuous_apply j).tendsto b).comp hlim
 have hc:b j<b j/2:=by linarith [hb j]
 have hnear:=hcoord.eventually_lt_const hc
 apply tendsto_atTop.mpr
 intro y
 filter_upwards [hnear,eventually_lt_atBot (0:ℝ),eventually_le_atBot (y/(b j/2))] with a ha ha0 haY
 simp only [rescale,if_neg (not_le_of_gt ha0),j,Fin.rev_rev] at ha
 have H: b j/2*a<r a i:=(div_lt_iff_of_neg ha0).mp ha
 have hb':b j/2<0:=by linarith [hb j]
 have HY:= (le_div_iff_of_neg hb').mp haY
 linarith
theorem source_simple_transfer (p:Poly (ι:=ι))(x w v:ι→ℝ)(hNorm:MvPolynomial.eval v (top p)=1)
 (hSplit:∀z,(line z v p).Splits)(hSimple:∀z,(line z v p).roots.Nodup)
 (hRay:∀t:ℝ,0≤t→MvPolynomial.eval (fun i=>w i+t*v i) (top p)≠0)
 (hw:MvPolynomial.eval w (top p)≠0):
 (line x w p).roots.toFinset.card=p.totalDegree:=by
 obtain ⟨r,hr⟩:=source_root_family p x w v hNorm hSplit
 obtain ⟨b,_,hb,hlim⟩:=source_top_limit p x w v r hr atTop tendsto_inv_atTop_zero ((eventually_gt_atTop (0:ℝ)).mono fun a ha=>ha.ne')
 obtain ⟨c,_,hc,hlim'⟩:=source_top_limit p x w v r hr atBot tendsto_inv_atBot_zero ((eventually_lt_atBot (0:ℝ)).mono fun a ha=>ha.ne)
 have hright:=source_right r b (source_negative p w v hRay b hb) hlim
 have hleft:=source_left r c (source_negative p w v hRay c hc) hlim'
 have hcont:∀i,Continuous (fun a=>r a i):=fun i=>(continuous_apply i).comp (source_root_cont p x w v r hr)
 have hinj:∀a,Function.Injective (r a):=by
   intro a
   have H:=hSimple (fun i=>x i+a*w i)
   rw [←(hr a).2,LeeYangRootFactor.source_roots] at H
   exact List.nodup_ofFn.mp (Multiset.coe_nodup.mp H)
 have hRoot:∀a i,r a i=0→(line x w p).eval a=0:=by
   intro a i hi
   have H:(poly (r a)).eval 0=0:=by rw [source_eval];exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,sub_zero])
   rw [(hr a).2,source_line_eval] at H
   rw [source_line_eval]
   simpa only [zero_mul,add_zero] using H
 have hdeg:=source_degree_exact x w p hw
 have hp:(line x w p)≠0:=by intro h;have H:=source_top_coeff x w p;rw [h,coeff_zero] at H;exact hw H.symm
 exact LeeYangDirectionCross.source_degree_crossing (fun i a=>r a i) (line x w p) hp hdeg hcont hleft hright hinj hRoot
#print axioms source_top_deriv
#print axioms source_simple_transfer
end
end LeeYangDirectionNormalized


