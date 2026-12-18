module

public import TopComb.TransformationGroups.LocallySmoothTube
public import TopComb.TransformationGroups.OrthogonalOrbitTypes
public import TopComb.TransformationGroups.TubeExistence

/-!
# Orbit types of locally smooth actions

Proposition IV.1.2 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972): for a locally smooth action of a compact Lie group `G`, only finitely many orbit
types meet a compact set.

* `stabilizer_eq_map_of_linearSlice`: for a linear slice `S ≅ ℝᵐ` at `x` and `s ∈ S`, the
  isotropy group `G_s` is the image in `G` of the isotropy group of the corresponding vector of
  `ℝᵐ` under the orthogonal action of `G_x` (Bredon, II.(3.4));
* `IsLinearSlice.finite_image_orbitTypeOf`: only finitely many orbit types meet `G(S)`; this uses
  that orthogonal actions have finitely many orbit types (Exercise II.2,
  `finite_range_orbitTypeOf_orthogonalMulAction`);
* `IsLocallySmooth.finite_image_orbitTypeOf`: Proposition IV.1.2.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Pointwise

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- **Isotropy groups in a linear slice** (Bredon, *Introduction to Compact Transformation
Groups*, II.(3.4) (p. 82)). Let `S` be a slice at `x` with a homeomorphism `e : S ≃ₜ ℝᵐ`
conjugating the action of `G_x` to the orthogonal action of `ρ`. For `s ∈ S`, the isotropy group
`G_s` is the image in `G` of the isotropy group of `e(s)` for the orthogonal action of `G_x`. -/
theorem stabilizer_eq_map_of_linearSlice {x : X} {S : Set X} (hS : IsSlice G x S) {m : ℕ}
    (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (e : S ≃ₜ EuclideanSpace ℝ (Fin m))
    (he : ∀ (h : stabilizer G x) v, ((e.symm (orthogonalOp ρ h v) : S) : X) =
      (h : G) • (e.symm v : X)) (s : S) :
    letI := orthogonalMulAction ρ
    stabilizer G (s : X) = (stabilizer (stabilizer G x) (e s)).map (stabilizer G x).subtype := by
  let _ := orthogonalMulAction ρ
  ext g
  constructor
  · intro hg
    have hg' : g • (s : X) = s := hg
    have hgx : g ∈ stabilizer G x := hS.mem_stabilizer s.2 (by rw [hg']; exact s.2)
    refine ⟨⟨g, hgx⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff, orthogonalMulAction_smul]
    apply e.symm.injective
    apply Subtype.ext
    rw [he, e.symm_apply_apply]
    exact hg'
  · rintro ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff, orthogonalMulAction_smul] at hh
    have := he h (e s)
    rw [hh, e.symm_apply_apply] at this
    exact this.symm

variable [CompactSpace G] [ContinuousSMul G X] [T1Space X]

/-- **Orbit types near a linear slice** (Bredon, *Introduction to Compact Transformation Groups*,
p. 172, before Proposition IV.1.2). If `S` is a linear slice at `x` for an action of a compact
Lie group `G`, then only finitely many orbit types meet the open set `G(S)`. -/
theorem IsLinearSlice.finite_image_orbitTypeOf (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {x : X} {S : Set X} (hS : IsLinearSlice G x S) :
    (orbitTypeOf G '' ((univ : Set G) • S)).Finite := by
  have := hG.isTopologicalGroup
  obtain ⟨m, ρ, e, hρ, he⟩ := hS.2
  have hH : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  have : CompactSpace (stabilizer G x) := isCompact_iff_compactSpace.mp hH.isCompact
  have hfin := finite_range_orbitTypeOf_orthogonalMulAction ρ
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hH) hρ
  let _ := orthogonalMulAction ρ
  refine (hfin.image (orbitTypeMap (stabilizer G x).subtype)).subset ?_
  rintro _ ⟨_, ⟨g, -, s, hs, rfl⟩, rfl⟩
  refine ⟨orbitTypeOf (stabilizer G x) (e ⟨s, hs⟩), mem_range_self _, ?_⟩
  change orbitTypeMap _ (OrbitType.mk _) = orbitTypeOf G (g • s)
  rw [orbitTypeOf_smul, orbitTypeMap_mk,
    ← stabilizer_eq_map_of_linearSlice hS.1 ρ e he ⟨s, hs⟩]
  rfl

/-- **Proposition IV.1.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 173). Let
`X` be a locally smooth `G`-space, `G` a compact Lie group, and let `C ⊆ X` be compact. Then the
orbit types of orbits meeting `C` are finite in number. -/
theorem IsLocallySmooth.finite_image_orbitTypeOf (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) {C : Set X} (hC : IsCompact C) :
    (orbitTypeOf G '' C).Finite := by
  have := hG.isTopologicalGroup
  choose S hS using hX
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x => (univ : Set G) • S x)
    (fun x => (hS x).1.isOpen_smul isOpen_univ)
    (fun x _ => mem_iUnion.2 ⟨x, 1, mem_univ _, x, (hS x).1.mem, one_smul _ _⟩)
  refine (t.finite_toSet.biUnion fun i _ => (hS i).finite_image_orbitTypeOf hG).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
  exact mem_iUnion₂.2 ⟨i, hi, y, hyi, rfl⟩

end TopComb
