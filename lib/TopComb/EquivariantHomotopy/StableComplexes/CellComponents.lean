module

public import TopComb.EquivariantHomotopy.StableComplexes.ComponentBasis
public import TopComb.GCW.Topology

/-!
# Components of the fixed point sets of a `G`-complex

Let `G` be a discrete group, `X` a `G`-complex and `H` a subgroup of `G`. The path components of
`X^H` are open in `X^H` (`TopComb.RelGCWComplex.hasOpenFixedComponents`). For the proof one shows
that each union of path components of `X^H` is closed in `X`: an open cell `{g} × int Dⁿ` of `X`
either lies in `X^H` together with its closure, or it does not meet `X^H`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

namespace RelGCWComplex

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A union of path components of the fixed point set `X^H` of a `G`-complex `X` is closed in `X`,
for a discrete group `G`. -/
theorem isClosed_of_joinedIn (K : GCWComplex G (univ : Set X)) (H : Subgroup G) {S : Set X}
    (hSH : S ⊆ MulAction.fixedPoints H X)
    (hS : ∀ x ∈ S, ∀ y, JoinedIn (MulAction.fixedPoints H X) x y → y ∈ S) : IsClosed S := by
  refine K.isClosed_of_inter S (subset_univ _) fun n ↦ ?_
  induction n with
  | zero =>
    rw [K.skeletonLT_zero, inter_empty]
    exact isClosed_empty
  | succ n ih =>
  refine (K.cells n).isClosed_of _ inter_subset_right ?_ fun j ↦ ?_
  · rwa [inter_assoc, inter_eq_right.2 (K.skeletonLT_subset_succ n)]
  -- it suffices to consider the disk `{g} × Dⁿ`
  suffices h : ∀ g : G, IsClosed {x : CubeDisk n | g • K.charMap n j x ∈ S} by
    have h1 : {p : G × CubeDisk n | p.1 • (K.cells n).charMap j p.2 ∈ S ∩ K.skeletonLT (n + 1)} =
        {p : G × CubeDisk n | p.1 • K.charMap n j p.2 ∈ S} := by
      ext p
      exact and_iff_left ((K.cells n).smul_charMap_mem j p.1 p.2)
    rw [h1, ← isOpen_compl_iff, isOpen_prod_iff]
    intro g x hx
    exact ⟨{g}, {x | g • K.charMap n j x ∈ S}ᶜ, isOpen_discrete _, (h g).isOpen_compl, rfl, hx, by
      rintro ⟨g', y⟩ ⟨hg, hy⟩
      obtain rfl : g' = g := hg
      exact hy⟩
  intro g
  have hc : Continuous fun x : CubeDisk n ↦ g • K.charMap n j x :=
    (K.charMap n j).continuous.const_smul g
  by_cases hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K.isotropy n j
  · -- the disk lies in `X^H`
    have hfix (x : CubeDisk n) : g • K.charMap n j x ∈ MulAction.fixedPoints H X := fun h ↦ by
      have h1 := (K.cells n).smul_charMap j _ (hg h h.2) x
      rw [mul_smul, mul_smul, inv_smul_eq_iff] at h1
      exact h1
    have : PathConnectedSpace (CubeDisk n) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall _ _).isPathConnected (Metric.nonempty_closedBall.2 zero_le_one))
    rcases eq_empty_or_nonempty {x : CubeDisk n | g • K.charMap n j x ∈ S} with h | ⟨x, hx⟩
    · rw [h]
      exact isClosed_empty
    · rw [eq_univ_of_forall (s := {x : CubeDisk n | g • K.charMap n j x ∈ S}) fun y ↦ hS _ hx _ ?_]
      · exact isClosed_univ
      exact ⟨(PathConnectedSpace.somePath x y).map hc, fun t ↦ hfix _⟩
  · -- only the boundary of the disk can meet `X^H`
    have h1 : {x : CubeDisk n | g • K.charMap n j x ∈ S} =
        {x : CubeDisk n | g • K.charMap n j x ∈ S ∩ K.skeletonLT n} := by
      ext x
      refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
      rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h | h
      · refine absurd (fun k hk ↦ ?_) hg
        have h2 : (k⁻¹ * g) • K.charMap n j x = g • K.charMap n j x := by
          rw [mul_smul]
          exact hSH hx ⟨k⁻¹, H.inv_mem hk⟩
        have h3 := ((K.cells n).injective h h h2).2.2
        rwa [mul_inv_rev, inv_inv] at h3
      · exact K.smul_mem_skeletonLT g ((K.cells n).charMap_mem_base j x h)
    rw [h1]
    exact ih.preimage hc

/-- **The path components of the fixed point sets of a `G`-complex are open**, for a discrete group
`G`. -/
theorem hasOpenFixedComponents (K : GCWComplex G (univ : Set X)) : HasOpenFixedComponents G X := by
  intro H y
  have h := K.isClosed_of_joinedIn H (S := Subtype.val '' (pathComponent y)ᶜ)
    (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by
      rintro _ ⟨z, hz, rfl⟩ w hw
      refine ⟨⟨w, hw.target_mem⟩, fun h ↦ hz ?_, rfl⟩
      exact Joined.trans h ((joinedIn_iff_joined z.2 hw.target_mem).1 hw).symm)
  have h1 := h.preimage (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints H X)))
  rw [preimage_image_eq _ Subtype.val_injective] at h1
  exact isClosed_compl_iff.1 h1

/-- A `G`-complex is a Hausdorff space. -/
theorem t2Space_of_univ (K : GCWComplex G (univ : Set X)) : T2Space X := by
  have := K.t2Space
  exact (Homeomorph.Set.univ X).t2Space

end RelGCWComplex

end TopComb
