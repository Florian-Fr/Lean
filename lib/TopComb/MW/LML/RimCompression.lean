module

public import TopComb.MW.LML.RibbonScaling
public import TopComb.PLMfd.LinkInvariance

@[expose] public section

/-!
# Compressing the whole model rim inside the product boundary

Linear contraction of the transverse block takes the outer product cube to
a rectangle. Pseudo-radial projection identifies its boundary with the
original cube boundary and fixes their common part pointwise. That common
part contains the entire contracted rim.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti SwapModel

local notation "V" => fun n : ℕ => Fin n → ℝ

theorem productBoundary_sphere (k p : ℕ) :
    plBoundary (k+1+p) (Cube (k+1) ×ˢ Cube p) = sphere (0 : V (k+1) × V p) 1 := by
  have he : Cube (k+1) ×ˢ Cube p = closedBall (0 : V (k+1) × V p) 1 := by
    ext z
    simp only [Cube, mem_prod, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  rw [he, plBoundary_eq_frontier_of_finrank (by simp [Module.finrank_prod]) (isPLBall_closedBall_prod _ _)
    isClosed_closedBall, frontier_closedBall _ one_ne_zero]

/-- A self-homeomorphism of the full model product, linear on every point of the marked rim. -/
theorem exists_rimCompression (k p : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    ∃ F : PLEquiv (Cube (k+1) ×ˢ Cube p) (Cube (k+1) ×ˢ Cube p),
      ∀ u : diskRim k p, (F.toHomeomorph ⟨u,diskRim_subset u.property⟩ : V (k+1) × V p) =
        (scaleRim ρ hρ h1 u).val := by
  let W := V (k+1) × V p
  let S := sphere (0 : W) 1
  let f := scaleSecond (V (k+1)) (V p) ρ
  let g := scaleSecond (V (k+1)) (V p) ρ⁻¹
  let S' := f '' S
  have hf := scaleSecond_injective (V (k+1)) (V p) hρ
  have hr (z : W) : f (g z) = z := Prod.ext rfl (smul_inv_smul₀ hρ.ne' z.2)
  have norm_f (z : W) : ‖f z‖ ≤ ‖z‖ := by
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le_max le_rfl (scale_norm_le hρ.le h1 z.2 le_rfl)
  have hSp : IsCompactPolyhedron S := isCompactPolyhedron_S (k := k) (q := p) (ca := 0)
  have hfp := isPLOn_continuousAffineMap f.toContinuousAffineMap S
  have hS'p : IsCompactPolyhedron S' := hSp.image hfp
  have hs0 : (0 : W) ∉ S := by simp [S]
  have hs'0 : (0 : W) ∉ S' := by
    rintro ⟨x,hx,h⟩
    exact hs0 (hf (h.trans f.map_zero.symm) ▸ hx)
  have hi : IsConeInjective (0 : W) S := isConeInjective_zero_sphere
  have hi' : IsConeInjective (0 : W) S' := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t ht s hs he
    simp only [smul_zero,add_zero] at he
    have he' : t • x = s • y := hf (by simpa only [map_smul] using he)
    rcases hi x hx y hy t ht s hs (by simpa only [smul_zero,add_zero] using he') with h | ⟨h,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,rfl⟩
  obtain ⟨z,hz⟩ := exists_mem_S (k := k) (q := p) (ca := 0)
  have hsub : S' ⊆ coneSet 0 S := by
    rw [coneSet_zero_sphere (show z ∈ S from hz)]
    rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall_zero_iff.2 ((norm_f x).trans (mem_sphere_zero_iff_norm.1 hx).le)
  have hsurj : ∀ y ∈ S, ∃ x ∈ S', IsRadial (0 : W) S x y := by
    intro y hy
    have hn := norm_f (g y)
    rw [hr,mem_sphere_zero_iff_norm.1 hy] at hn
    have hpos : 0 < ‖g y‖ := zero_lt_one.trans_le hn
    let t := ‖g y‖⁻¹
    refine ⟨t • y,⟨t • g y, mem_sphere_zero_iff_norm.2 ?_, by rw [map_smul,hr]⟩,hy,t,
      ⟨inv_pos.2 hpos,inv_le_one_of_one_le₀ hn⟩,by simp⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hpos),inv_mul_cancel₀ hpos.ne']
  obtain ⟨e,he,_⟩ := exists_plEquiv_section_fix hSp hS'p hs0 hs'0 hi hi' hsub hsurj (hSp.inter hS'p)
    (Y := ∅) (by simp [coneSet]) (by rw [inter_empty]; exact isCompactPolyhedron_empty)
  let a : PLEquiv S S' := PLEquiv.ofInjOn' hSp hfp hf.injOn rfl
  let b := (a.trans e).cast (productBoundary_sphere k p).symm (productBoundary_sphere k p).symm
  have hball : IsPLBallE (k+p+1) (Cube (k+1) ×ˢ Cube p) := by
    rw [show k+p+1 = k+1+(p+0) by omega]
    exact cupProduct_ball
  have hd : k+1+p = k+p+1 := by omega
  let d := b.cast (congrArg (fun m => plBoundary m (Cube (k+1) ×ˢ Cube p)) hd)
    (congrArg (fun m => plBoundary m (Cube (k+1) ×ˢ Cube p)) hd)
  obtain ⟨F,hF⟩ := PLEquiv.exists_extend_plBoundary hball hball d
  refine ⟨F,fun u => ?_⟩
  have us (w : diskRim k p) : w.val ∈ S := mem_sphere_zero_iff_norm.2 (by
    rw [Prod.norm_def,mem_sphere_zero_iff_norm.1 w.property.1, max_eq_left (mem_closedBall_zero_iff.1 w.property.2)])
  have hb : u.val ∈ plBoundary (k+p+1) (Cube (k+1) ×ˢ Cube p) :=
    Eq.mpr (congrArg (fun U => u.val ∈ U) ((congrArg (fun m => plBoundary m (Cube (k+1) ×ˢ Cube p)) hd).symm.trans
      (productBoundary_sphere k p))) (us u)
  rw [hF _ hb,PLEquiv.cast_apply,PLEquiv.cast_apply]
  let v : S := ⟨u,us u⟩
  have hav : (a.toHomeomorph v : W) = f u.val := PLEquiv.ofInjOn'_apply _ _ _ _ _
  change (e.toHomeomorph (a.toHomeomorph v) : W) = f u.val
  exact (he _ (hav.symm ▸ us (scaleRim ρ hρ h1 u))).trans hav

theorem exists_scaleRim_of_norm_le {k p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (u : diskRim k p) (hu : ‖u.val.2‖ ≤ ρ) : ∃ v, scaleRim ρ hρ h1 v = u := by
  have hv : ρ⁻¹ • u.val.2 ∈ Cube p := by
    rw [Cube,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hρ),← div_eq_inv_mul]
    exact (div_le_one hρ).2 hu
  exact ⟨⟨(u.val.1,ρ⁻¹ • u.val.2),u.property.1,hv⟩,Subtype.ext (Prod.ext rfl (smul_inv_smul₀ hρ.ne' u.val.2))⟩

end TopComb.MW.LinearFrame.LML
