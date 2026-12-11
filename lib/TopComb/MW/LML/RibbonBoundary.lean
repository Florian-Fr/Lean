module

public import TopComb.MW.LML.RimCompression

@[expose] public section

/-!
# The intrinsic side of a compact ribbon

A point with interior transverse coordinate has a neighborhood in the ambient
product sphere contained in any copy of the ribbon through its chart. At a corner,
one can move the sphere coordinate inward while keeping the transverse coordinate
on its boundary. Thus every PL ribbon equivalence carries its side onto its side.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti SwapModel

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p : ℕ}

private theorem rim_not_nhds_at_corner (z : diskRim k p) (hy : z.val.2 ∈ CubeBd p) :
    diskRim k p ∉ 𝓝[sphere (0 : V (k+1) × V p) 1] z.val := by
  let f (t : ℝ) := (t • z.val.1,z.val.2)
  have h₁ := mem_sphere_zero_iff_norm.1 z.2.1
  have h₂ := mem_sphere_zero_iff_norm.1 hy
  have hn (t : ℝ) (ht : 0 < t) : ‖(f t).1‖ = t := by
    change ‖t • z.val.1‖ = t
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,h₁,mul_one]
  have tend : Tendsto f (𝓝[<] 1) (𝓝[sphere (0 : V (k+1) × V p) 1] z.val) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hc : Continuous f := by dsimp [f]; fun_prop
      simpa [f] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      rw [mem_sphere_zero_iff_norm,Prod.norm_def,hn t ht.1]
      exact max_eq_right (ht.2.le.trans h₂.ge) |>.trans h₂
  intro h
  obtain ⟨t,hin,ht⟩ := ((tend.eventually_mem h).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact (ne_of_lt ht.2) ((hn t ht.1).symm.trans (mem_sphere_zero_iff_norm.1 hin.1))

private theorem rim_maps_interior (hp : 0 < p) (δ : PLEquiv (diskRim k p) (diskRim k p))
    (z : diskRim k p) (hl : ‖z.val.2‖ < 1) : ‖(δ.toHomeomorph z).val.2‖ < 1 := by
  let S := sphere (0 : V (k+1) × V p) 1
  have hball : IsPLBallE ((k+p)+1) (Cube (k+1) ×ˢ Cube p) := by
    rw [show k+p+1 = k+1+(p+0) by omega]
    exact cupProduct_ball
  have hs : IsPLManifold (k+p) S := by
    have h := hball.isPLSphere_plBoundary.isPLManifold
    rw [show k+p+1 = k+1+p by omega,productBoundary_sphere] at h
    exact h
  have sub : diskRim k p ⊆ S := by
    rintro u ⟨hx,hy⟩
    exact mem_sphere_zero_iff_norm.2 ((Prod.norm_def _).trans
      ((max_eq_left ((mem_closedBall_zero_iff.1 hy).trans (mem_sphere_zero_iff_norm.1 hx).ge)).trans
        (mem_sphere_zero_iff_norm.1 hx)))
  have hv := ribbon_mem_nhdsWithin hp hs δ sub z hl
  exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (δ.toHomeomorph z).2.2) fun he =>
    rim_not_nhds_at_corner _ (mem_sphere_zero_iff_norm.2 he) hv

/-- Every PL automorphism of the compact ribbon preserves its sphere-product side,
including maps which move the base coordinate away from the zero section. -/
theorem diskRim_maps_side (δ : PLEquiv (diskRim k p) (diskRim k p)) :
    δ.MapsPair (CubeBd (k+1) ×ˢ CubeBd p) (CubeBd (k+1) ×ˢ CubeBd p) := by
  by_cases hp : 0 < p
  · intro z
    simp only [mem_prod, z.2.1, (δ.toHomeomorph z).2.1, true_and, CubeBd, mem_sphere_zero_iff_norm]
    constructor
    · intro h
      by_contra ne
      exact (ne_of_lt (rim_maps_interior hp δ z (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2.2) ne))) h
    · intro h
      by_contra ne
      have hl := rim_maps_interior hp δ.symm (δ.toHomeomorph z)
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (δ.toHomeomorph z).2.2) ne)
      change ‖(δ.toHomeomorph.symm (δ.toHomeomorph z)).val.2‖ < 1 at hl
      rw [Homeomorph.symm_apply_apply] at hl
      exact (ne_of_lt hl) h
  · obtain rfl : p=0 := by omega
    intro z
    have h (y : V 0) : y ∉ CubeBd 0 := by
      rw [CubeBd,mem_sphere_zero_iff_norm,Subsingleton.elim y 0,norm_zero]
      norm_num
    exact iff_of_false (fun u => h _ u.2) (fun u => h _ u.2)

end TopComb.MW.LinearFrame.LML
