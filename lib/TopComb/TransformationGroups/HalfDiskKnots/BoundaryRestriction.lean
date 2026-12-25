module

public import TopComb.TransformationGroups.CollaringBoundary
public import TopComb.TransformationGroups.LocallySmoothTube

/-!
# Restriction of linear boundary slices to the boundary

Let `M` be a `G`-space with an invariant subspace `B`. A linear boundary slice `S ≅ ℝᵐ × [0, ∞)` of
`M` at a point of `B` meets `B` in a linear slice `S ∩ B ≅ ℝᵐ` of `B`
(`TopComb.IsLinearBoundarySlice.restrict`), so the boundary of a locally smooth manifold with
boundary is locally smooth (`TopComb.IsLocallySmoothWithBoundary.isLocallySmooth_boundary`).
Equivariant homeomorphisms carry linear boundary slices to linear boundary slices
(`TopComb.IsLinearBoundarySlice.map`).

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.1, p. 229.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M Y : Type*} [TopologicalSpace M] [T1Space M] [MulAction G M] [ContinuousSMul G M]
  [TopologicalSpace Y] [T1Space Y] [MulAction G Y] [ContinuousSMul G Y] {B : Set M} {f : Y → M}

/-- **Linear boundary slices give linear slices of the boundary**: let `f : Y → M` be an equivariant
embedding with image `B`. If `S` is a linear boundary slice of `M` at `f(y)`, then `f⁻¹(S)` is a
linear slice of `Y` at `y`. -/
theorem IsLinearBoundarySlice.restrict (hf : IsEmbedding f)
    (hfe : ∀ (g : G) y, f (g • y) = g • f y) (hfB : range f = B) {y : Y} {S : Set M}
    (hS : IsLinearBoundarySlice G B (f y) S) : IsLinearSlice G y (f ⁻¹' S) := by
  obtain ⟨hS, m, ρ, e, hρ, he, heB⟩ := hS
  have hst := stabilizer_eq_of_injective hf.injective hfe (G := G) y
  let z : Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have hg (v : EuclideanSpace ℝ (Fin m)) : ∃ w, f w = e.symm (v, z) := by
    rw [← mem_range, hfB]
    exact (heB _).2 rfl
  choose g hg using hg
  have hgS (v) : f (g v) ∈ S := (hg v).symm ▸ (e.symm (v, z)).2
  have h₀ (w : (f ⁻¹' S : Set Y)) : e ⟨f w, w.2⟩ = ((e ⟨f w, w.2⟩).1, z) := by
    refine Prod.ext rfl (Subtype.ext ((heB _).1 ?_))
    rw [e.symm_apply_apply, ← hfB]
    exact mem_range_self _
  let E : (f ⁻¹' S : Set Y) ≃ₜ EuclideanSpace ℝ (Fin m) :=
    { toFun := fun w => (e ⟨f w, w.2⟩).1
      invFun := fun v => ⟨g v, hgS v⟩
      left_inv := fun w => Subtype.ext (hf.injective (by
        change f (g _) = _
        rw [hg, ← h₀, e.symm_apply_apply]))
      right_inv := fun v => by
        have h : (⟨f (g v), hgS v⟩ : S) = e.symm (v, z) := Subtype.ext (hg v)
        change (e ⟨f (g v), hgS v⟩).1 = v
        rw [h, e.apply_symm_apply]
      continuous_toFun := (e.continuous.comp
        ((hf.continuous.comp continuous_subtype_val).subtype_mk _)).fst
      continuous_invFun := by
        refine Continuous.subtype_mk (hf.continuous_iff.2 ?_) _
        rw [show f ∘ g = fun v => (e.symm (v, z) : M) from funext hg]
        fun_prop }
  refine ⟨hS.comap hf.continuous hf.injective hfe, m, ρ.comp (Subgroup.inclusion hst.ge), E,
    hρ.comp (continuous_subtype_val.subtype_mk _), fun k v => hf.injective ?_⟩
  change f (g (orthogonalOp ρ (Subgroup.inclusion hst.ge k) v)) = f ((k : G) • g v)
  rw [hg, hfe, hg, he]
  rfl

/-- **The boundary of a locally smooth manifold with boundary is locally smooth.** -/
theorem IsLocallySmoothWithBoundary.isLocallySmooth_boundary {P : SubMulAction G M}
    (h : IsLocallySmoothWithBoundary G M (P : Set M)) : IsLocallySmooth G P := fun p => by
  obtain ⟨S, hS⟩ := h.2 p p.2
  exact ⟨_, hS.restrict (f := Subtype.val) .subtypeVal (fun _ _ => rfl) Subtype.range_val⟩

/-- **Linear boundary slices along equivariant homeomorphisms.** -/
theorem IsLinearBoundarySlice.map (θ : EquivariantHomeomorph G M Y) {B' : Set Y}
    (hB : ∀ x, θ x ∈ B' ↔ x ∈ B) {x : M} {S : Set M} (hS : IsLinearBoundarySlice G B x S) :
    IsLinearBoundarySlice G B' (θ x) (θ '' S) := by
  obtain ⟨hS, m, ρ, e, hρ, he, heB⟩ := hS
  have hst := stabilizer_eq_of_injective θ.toHomeomorph.injective (fun g x => θ.map_smul g x)
    (G := G) x
  let E : S ≃ₜ (θ '' S : Set Y) := θ.toHomeomorph.image S
  refine ⟨hS.map θ.toHomeomorph.isOpenEmbedding fun g x => θ.map_smul g x, m,
    ρ.comp (Subgroup.inclusion hst.le), E.symm.trans e,
    hρ.comp (continuous_subtype_val.subtype_mk _), fun k v t => ?_, fun p => ?_⟩
  · change θ (e.symm (orthogonalOp ρ (Subgroup.inclusion hst.le k) v, t)) =
      (k : G) • θ (e.symm (v, t))
    rw [he, θ.map_smul]
    rfl
  · exact (hB _).trans (heB p)

end TopComb
