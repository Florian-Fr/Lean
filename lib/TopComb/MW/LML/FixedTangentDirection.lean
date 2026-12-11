module

public import TopComb.MW.LML.FixedRegularHeight

@[expose] public section

/-! # Angular directions tangent to all previous wall levels -/

noncomputable section
open Set Metric Topology Filter TauCeti

namespace TopComb.MW.LinearFrame.LML
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem affine_along_lines {x v : E} {w : F} {r : ℝ} {f : E → F} {ι : Type*} [Finite ι]
    (hf : ContinuousOn f (ball x r)) (A : ι → E →ᴬ[ℝ] F)
    (active : ∀ z ∈ ball x r, ∃ i, f z = A i z ∧ (A i).contLinear v = w)
    (z : E) (hz : z ∈ ball x r) (t : ℝ) (ht : z+t • v ∈ ball x r) : f (z+t • v) = f z+t • w := by
  let line (s : ℝ) := z+s • (t • v)
  have hm : MapsTo line (Icc 0 1) (ball x r) := by
    intro s hs
    have h := (convex_ball x r) hz ht (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    rw [smul_add,sub_smul,one_smul] at h
    change z+s • t • v ∈ ball x r
    convert h using 1
    abel
  let h (s : ℝ) := f (line s)-(s*t) • w
  have hc : ContinuousOn h (Icc 0 1) := (hf.comp ((continuous_const.add
    (continuous_id.smul continuous_const)).continuousOn) hm).sub ((continuousOn_id.mul continuousOn_const).smul continuousOn_const)
  have fin : (h '' Icc 0 1).Finite := by
    refine (finite_range (fun i => A i z)).subset ?_
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨i,hi,hv⟩ := active _ (hm hs)
    refine ⟨i,?_⟩
    change A i z = f (line s)-(s*t) • w
    rw [hi]
    change A i z = A i (z+s • (t • v))-(s*t) • w
    rw [add_comm z,← vadd_eq_add,(A i).map_vadd,vadd_eq_add,map_smul,map_smul,hv,smul_smul]
    abel
  have sub : (h '' Icc 0 1).Subsingleton := by
    by_contra! hne
    exact ((isPreconnected_Icc.image h hc).infinite_of_nontrivial hne) fin
  have h0 := sub (mem_image_of_mem h (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))
    (mem_image_of_mem h (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))
  simpa [h,line,sub_eq_iff_eq_add,add_comm] using h0

/-- Choose the angular direction while preserving a fixed value of an entire
vector of PL functions. Only finitely many angular levels must be excluded. -/
theorem exists_tangent_directions {P : Set E} {f : E → ℝ} {g : E → F}
    (hf : IsPiecewiseAffineOn f P) (hg : IsPiecewiseAffineOn g P) (a : F) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ x ∈ interior P, g x = a → f x ∉ bad → ∃ v : E, ∃ r > 0,
      ball x r ⊆ P ∧ ∀ z ∈ ball x r, ∀ t : ℝ, z+t • v ∈ ball x r →
        f (z+t • v) = f z+t ∧ g (z+t • v) = g z := by
  classical
  obtain ⟨N,C,B,hC,cov,agree⟩ := isPiecewiseAffineOn_iff.1 (hf.prodMk hg)
  let K (I : Finset (Fin N)) := {z ∈ P | g z=a ∧ ∀ i ∈ I, z∈C i}
  let point (I : Finset (Fin N)) := if h : (K I).Nonempty then h.choose else 0
  let bad := range (fun I => f (point I))
  refine ⟨bad,finite_range _,fun x hx he hfx => ?_⟩
  let I := Finset.univ.filter (fun i => x ∈ C i)
  have hi (i) : i∈I ↔ x∈C i := by simp [I]
  have hne : (K I).Nonempty := ⟨x,interior_subset hx,he,fun i h => (hi i).1 h⟩
  let y := point I
  have hy : y∈K I := by simpa [y,point,hne] using hne.choose_spec
  have diff : f y - f x ≠ 0 := sub_ne_zero.2 (fun h => hfx ⟨I,h⟩)
  let v := (f y-f x)⁻¹ • (y-x)
  have near : ∀ᶠ z in 𝓝 x, ∀ i, z∈C i → x∈C i := by
    apply eventually_all.2
    intro i
    by_cases hit : x∈C i
    · exact Eventually.of_forall fun _ _ => hit
    · filter_upwards [(hC i).isClosed.isOpen_compl.mem_nhds hit] with z hz
      exact fun h => False.elim (hz h)
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (mem_interior_iff_mem_nhds.1 hx) near)
  have hp : ball x r ⊆ P := hw.trans inter_subset_left
  have active (z) (hz : z∈ball x r) : ∃ i, (f z,g z)=B i z ∧ (B i).contLinear v=((1:ℝ),(0:F)) := by
    obtain ⟨i,hi'⟩ := mem_iUnion.1 (cov (hp hz))
    have hix := (hw hz).2 i hi'
    have hiy := hy.2.2 i ((hi i).2 hix)
    refine ⟨i,agree i ⟨hp hz,hi'⟩,?_⟩
    have dx : (B i).contLinear (y-x) = (f y-f x,(0:F)) := by
      rw [show (B i).contLinear (y-x) = B i y - B i x from (B i).toAffineMap.linear_apply_vsub y x,
        ← agree i ⟨hy.1,hiy⟩,← agree i ⟨interior_subset hx,hix⟩]
      change (f y-f x,g y-g x)=_
      rw [hy.2.1,he,sub_self]
    change (B i).contLinear ((f y-f x)⁻¹ • (y-x))= _
    rw [map_smul,dx,Prod.smul_mk,smul_zero,smul_eq_mul,inv_mul_cancel₀ diff]
  refine ⟨v,r,hr,hp,fun z hz t ht => ?_⟩
  have e := affine_along_lines ((hf.prodMk hg).continuousOn.mono hp) B active z hz t ht
  exact ⟨by simpa using congrArg Prod.fst e,by simpa using congrArg Prod.snd e⟩

end TopComb.MW.LinearFrame.LML
