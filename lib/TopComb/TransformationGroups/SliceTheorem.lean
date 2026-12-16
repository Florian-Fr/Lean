module

public import TopComb.TransformationGroups.LinearSlice
public import TopComb.TransformationGroups.NearbySubgroups
public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.CompactLie.Stabilizer

/-!
# The slice theorem for compact Lie groups

Theorem II.5.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), and its consequences in Section II.5, for a compact Lie group `G`: a group with a smooth
structure `LieGroup I ∞ G` modelled on a finite-dimensional real space.

* `exists_isSlice_of_lieGroup`, `exists_isTube_of_lieGroup`: there is a slice at every point of a
  completely regular Hausdorff `G`-space, hence a tube about every orbit (Theorem II.5.4);
* `exists_nhds_conj_le_of_lieGroup`, `exists_isOpen_conj_le_of_lieGroup`: the isotropy groups
  near `x` are subconjugate to `G_x` (Corollary II.5.5);
* `subconjugateNear_of_lieGroup`, `subconjugateNear_of_isFiniteDimRealLieGroup`: subgroups near a
  closed subgroup `H` are subconjugate to `H` (Corollary II.5.6);
* `finite_orbitRel_fixedPointsNormalizer_of_lieGroup`: `(G/H)^K / N(K)` is finite for closed
  subgroups `K` and `H` (Corollary II.5.7);
* `exists_localTrivialization_of_lieGroup`, `exists_equivariantMap_equiv_section_of_lieGroup`:
  for a completely regular `G`-space with one orbit type `G/H`, the local products of
  Theorem II.5.8 and the sections of Theorem II.5.13.

## The argument

For `x ∈ X`, Theorem 0.5.2 gives an orthogonal representation `ρ : G → O(m)` and `v ∈ ℝᵐ` with
`G_v = G_x` (`exists_orthogonalHom_stabilizer_eq_of_lieGroup`). The set `V_ε` of Lemma II.5.1 is
a slice at `v` (`exists_isSlice_orthogonalNormalBall`); its retraction `G(V_ε) → G(v)`
(Corollary II.5.3) and the Tietze–Gleason extension of `g x ↦ ρ(g) v` (Exercise I.8) give a slice
at `x` (`exists_isSlice_of_orthogonal`). Corollary II.5.6 is the slice at `v` in `ℝᵐ`
(`subconjugateNear_stabilizer_of_isSlice`); for Corollary II.5.7 the closed subgroup `H` is a
compact Lie group, isomorphic to a closed subgroup of `O(N)` through a faithful representation of
`G` (Corollary 0.4.5), and Corollary II.5.6 holds in `H`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Function Manifold

open scoped ContDiff

namespace TopComb

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

include I

/-! ### Theorem II.5.4 -/

/-- **The slice theorem** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.5.4 (p. 86)). For a compact Lie group `G` acting on a completely regular Hausdorff
space `X`, there is a slice at every point `x ∈ X`. -/
theorem exists_isSlice_of_lieGroup [CompletelyRegularSpace X] [T2Space X] (x : X) :
    ∃ S : Set X, IsSlice G x S := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨m, ρ, v, hρ, hstab⟩ := exists_orthogonalHom_stabilizer_eq_of_lieGroup I
    (stabilizer G x) (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨ε, hε, hS⟩ := exists_isSlice_orthogonalNormalBall I ρ hρ v
  set S := orthogonalNormalBall I ρ v ε
  have hSv : IsSlice G v S := hS ε hε le_rfl
  obtain ⟨f, hfG, hfid, -⟩ := hSv.exists_retraction
  let W : Set (EuclideanSpace ℝ (Fin m)) := (univ : Set G) • S
  have hvW : v ∈ W := subset_saturation S hSv.mem
  have hWG : ∀ g : G, ∀ w ∈ W, g • w ∈ W := fun g w hw => (saturation G S).smul_mem g hw
  classical
  let r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun w =>
    if hw : w ∈ W then ((f ⟨w, hw⟩ : orbit G v) : EuclideanSpace ℝ (Fin m)) else w
  have hrW : ∀ w (hw : w ∈ W), r w = ((f ⟨w, hw⟩ : orbit G v) : EuclideanSpace ℝ (Fin m)) :=
    fun w hw => by simp only [r, hw, dite_true]
  refine exists_isSlice_of_orthogonal ρ hρ x v (fun g => ?_) (isOpen_univ_smul_of_isSlice hSv)
    hvW hWG r ?_ (fun g w hw => ?_) (fun w hw => ?_) ?_
  · exact (Set.ext_iff.mp hstab g).trans Iff.rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict r = fun w : W =>
        ((f ⟨w, w.2⟩ : orbit G v) : EuclideanSpace ℝ (Fin m)) := funext fun w => hrW w w.2
    rw [this]
    exact continuous_subtype_val.comp (f.continuous.comp (continuous_subtype_val.subtype_mk _))
  · change r (g • w) = g • r w
    rw [hrW _ (hWG g w hw), hrW w hw]
    exact congrArg Subtype.val (hfG g ⟨w, hw⟩)
  · obtain ⟨g, hg⟩ := (f ⟨w, hw⟩).2
    exact ⟨g, (hrW w hw).trans hg.symm⟩
  · rw [hrW v hvW, hfid ⟨v, hvW⟩ (mem_orbit_self v)]

/-- **Tubes about the orbits** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.5.4 (p. 86)). For a compact Lie group `G` acting on a completely regular Hausdorff
space `X`, there is a tube `G ×_{G_x} T → X`, `[g, t] ↦ g t`, about every orbit `G(x)`. -/
theorem exists_isTube_of_lieGroup [CompletelyRegularSpace X] [T2Space X] (x : X) :
    ∃ T : SubMulAction (stabilizer G x) X, IsTube (TwistedProduct.twistedSMul T) (orbit G x) := by
  obtain ⟨S, hS⟩ := exists_isSlice_of_lieGroup (G := G) I x
  exact ⟨subMulActionOfSMulSubset (stabilizer G x) S hS.2.1.subset, hS.isTube _⟩

/-! ### Corollary II.5.5 -/

/-- **Isotropy groups near a point** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary II.5.5, second sentence (p. 86)). For a compact Lie group `G` acting on a completely
regular Hausdorff space `X`, a point `x` and a neighborhood `U` of `e` in `G`, there is a
neighborhood `V` of `x` such that every `y ∈ V` has `u⁻¹ G_y u ⊆ G_x` for some `u ∈ U`. -/
theorem exists_nhds_conj_le_of_lieGroup [CompletelyRegularSpace X] [T2Space X] (x : X)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∃ u ∈ U,
      (stabilizer G y).map (MulAut.conj u⁻¹).toMonoidHom ≤ stabilizer G x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨S, hS⟩ := exists_isSlice_of_lieGroup (G := G) I x
  exact hS.exists_nhds_conj_le hU

/-- **Orbit types near an orbit** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary II.5.5, first sentence (p. 86)). For a compact Lie group `G` acting on a completely
regular Hausdorff space `X`, the orbit `P = G(x)` has an open neighborhood all of whose orbits `Q`
have `type(Q) ≥ type(P)`: every isotropy group `G_y` in it is conjugate to a subgroup of `G_x`. -/
theorem exists_isOpen_conj_le_of_lieGroup [CompletelyRegularSpace X] [T2Space X] (x : X) :
    ∃ N : Set X, IsOpen N ∧ orbit G x ⊆ N ∧ ∀ y ∈ N, ∃ g : G,
      (stabilizer G y).map (MulAut.conj g).toMonoidHom ≤ stabilizer G x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨S, hS⟩ := exists_isSlice_of_lieGroup (G := G) I x
  exact hS.exists_isOpen_conj_le

/-! ### Corollary II.5.6 -/

/-- **Subgroups near a closed subgroup** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary II.5.6 (p. 87)). For a closed subgroup `H` of a compact Lie group `G` and a
neighborhood `U` of `e`, there is a neighborhood `W ⊆ U` of `e` such that every subgroup `K` of
`G` with `K ⊆ W H` satisfies `u⁻¹ K u ⊆ H` for some `u ∈ U`. -/
theorem subconjugateNear_of_lieGroup (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    SubconjugateNear H := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨m, ρ, v, hρ, hstab⟩ := exists_orthogonalHom_stabilizer_eq_of_lieGroup I H hH
  let _ := orthogonalMulAction ρ
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨ε, hε, hS⟩ := exists_isSlice_orthogonalNormalBall I ρ hρ v
  have hHv : H = stabilizer G v := by
    ext g
    exact (Set.ext_iff.mp hstab g).symm
  rw [hHv]
  exact subconjugateNear_stabilizer_of_isSlice
    (fun g => (Matrix.toEuclideanLin (ρ g : Matrix (Fin m) (Fin m) ℝ)).isLinear) (hS ε hε le_rfl)

end LieGroup

/-- **Corollary II.5.6 for `IsFiniteDimRealLieGroup`** (Bredon, *Introduction to Compact
Transformation Groups*, Corollary II.5.6 (p. 87)). A closed subgroup `H` of a compact group `G`
that is a Lie group in the sense of PaperLib's `IsFiniteDimRealLieGroup` satisfies the conclusion
of Corollary II.5.6. -/
theorem subconjugateNear_of_isFiniteDimRealLieGroup {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : SubconjugateNear H := by
  obtain ⟨-, d, cs, hL⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := hL
  exact subconjugateNear_of_lieGroup (𝓡 d) H hH

/-! ### Corollary II.5.7 -/

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

include I
/-- **Fixed points of a subgroup on `G/H`** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary II.5.7 (p. 87)). For closed subgroups `K` and `H` of a compact Lie group `G`,
the orbit space `(G/H)^K / N(K)` of the action of the normalizer `N(K)` on `(G/H)^K` by left
translation is finite. -/
theorem finite_orbitRel_fixedPointsNormalizer_of_lieGroup {K H : Subgroup G}
    (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G)) :
    Finite (orbitRel.Quotient (Subgroup.normalizer (K : Set G)) (fixedPointsNormalizer K H)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨N, ι, hι, hinj⟩ :=
    exists_orthogonalHom_injective (isFiniteDimRealLieGroup_of_lieGroup I G).hasNoSmallSubgroups
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  -- `H` is a compact Lie group, isomorphic to the closed subgroup `ι(H)` of `O(N)`.
  let ιH := ι.comp H.subtype
  have hιH : Continuous ιH := hι.comp continuous_subtype_val
  have hinjH : Injective ιH := hinj.comp Subtype.val_injective
  have hcl : IsClosed (SetLike.coe ιH.range) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range hιH).isClosed
  have hHLie : TopologicalGroup.IsFiniteDimRealLieGroup H :=
    (isFiniteDimRealLieGroup_of_isClosed hcl).of_continuousMulEquiv
      (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨ιH, hιH⟩
        (hιH.isClosedEmbedding hinjH).isEmbedding)
  exact finite_orbitRel_fixedPointsNormalizer ι hι hinj hK hH
    fun L hL => subconjugateNear_of_isFiniteDimRealLieGroup hHLie L hL

/-! ### Theorems II.5.8 and II.5.13 -/

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [CompletelyRegularSpace X] [T2Space X] {H : Subgroup G}

/-- **Local products for one orbit type** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem II.5.8, first part (p. 88)). Let a compact Lie group `G` act on a completely
regular Hausdorff space `X` all of whose orbits have type `G/H`. Then `X / G` is covered by open
sets `A` with `G`-equivariant homeomorphisms `φ : (G/H) × A ≅ π⁻¹(A)` over `A`. -/
theorem exists_localTrivialization_of_lieGroup (hX : ∀ x : X, IsOrbitOfType (orbit G x) H)
    (q : orbitRel.Quotient G X) :
    ∃ (A : Set (orbitRel.Quotient G X))
      (φ : (G ⧸ H) × A ≃ₜ ↥(Quotient.mk (orbitRel G X) ⁻¹' A)),
      IsOpen A ∧ q ∈ A ∧ (∀ p, Quotient.mk (orbitRel G X) (φ p : X) = p.2) ∧
        ∀ (g : G) (p : (G ⧸ H) × A), (φ (g • p.1, p.2) : X) = g • (φ p : X) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact exists_localTrivialization_of_isSlice hX (exists_isSlice_of_lieGroup (G := G) I) q

variable (Y : Type*) [MulAction G Y] [TopologicalSpace Y] [ContinuousSMul G Y]

/-- **Equivariant maps and sections for one orbit type** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.5.13 (p. 90)). Let a compact Lie group `G` act on a completely
regular Hausdorff space `X` all of whose orbits have type `G/H`, and let `K = N(H)/H`. For every
`G`-space `Y`, the equivariant maps `f : X → Y` correspond to the sections `f̄` of
`Y^H ×_K X^H → X^H / K`, characterized by `f̄(K(x)) = [f(x), x]` for `x ∈ X^H`. -/
theorem exists_equivariantMap_equiv_section_of_lieGroup
    (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    ∃ e : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} ≃
      {s : C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        TauCeti.BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y)
          (fixedSubMulAction H X)) // ∀ q, balancedFixedProj Y (s q) = q},
      ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
        (e f).1 (Quotient.mk _ x) = TauCeti.BalancedProduct.mk _ y x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact exists_equivariantMap_equiv_section Y hX (exists_isSlice_of_lieGroup (G := G) I)

end LieGroup

end TopComb
