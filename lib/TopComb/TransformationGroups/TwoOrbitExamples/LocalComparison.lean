module

public import TopComb.TransformationGroups.SecondClassificationProper
public import TopComb.TransformationGroups.UnitaryOverDiskClutching
public import TopComb.TransformationGroups.LocallySmoothTube
public import TopComb.Cech.ManifoldCells

/-!
# Local comparison of `G`-spaces with two orbit types

Used for G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Examples V.5.2 and V.6.3 (pp. 251 and 257): the `G`-spaces over a disk with orbit types `G/K` on
the boundary and `G/H` inside are manifolds with locally smooth action. The book obtains this from
the linear tubes `M_π`. Here any two such spaces are compared near each point of the base, so that
one locally smooth manifold among them, a sphere with a linear action, gives the statement for all.

* `TopComb.exists_equivalent_restrict_collar`: let `(G/K)^H` be connected. Two `G`-spaces over a
  space with a collar of its connected boundary, with orbit type `G/K` on the boundary and `G/H`
  off it, are equivalent over a neighbourhood of each boundary point.
* `TopComb.equivalent_restrict_of_contractible`: two `G`-spaces are equivalent over a contractible
  subset with one orbit type `G/H`.
* `TopComb.exists_equivalent_restrict_of_collar`: both together, for a contractible interior.
* `TopComb.IsLocallySmooth.of_locally_equivalent`,
  `TopComb.Cech.IsLocallyEuclidean.of_locally_equivalent`: local smoothness and the property of
  being locally Euclidean pass between `G`-spaces over `X` that are equivalent near each point.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval

namespace TopComb

section Compare

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}
  {W W' : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W'] [T2Space W']

/-- **Cross sections with equal isotropy groups give equivalences.** -/
theorem SpaceOver.equivalent_of_sections (s : SpaceOver τ W) (s' : SpaceOver τ W')
    (x : C(X, W)) (x' : C(X, W')) (hx : ∀ p, s.proj (x p) = p) (hx' : ∀ p, s'.proj (x' p) = p)
    (hstab : ∀ p, stabilizer G (x p) = stabilizer G (x' p)) :
    ∃ θ : EquivariantHomeomorph G W W', (∀ w, s'.proj (θ w) = s.proj w) ∧
      ∀ p, θ (x p) = x' p := by
  have hs : IsOrbitSection G ⟨s.proj, s.continuous_proj⟩ x := ⟨s.proj_smul, hx, fun w => by
    obtain ⟨g, hg⟩ := s.mem_orbit_of_proj_eq (w := x (s.proj w)) (w' := w) (hx _)
    exact ⟨g, hg⟩⟩
  have hs' : IsOrbitSection G ⟨s'.proj, s'.continuous_proj⟩ x' := ⟨s'.proj_smul, hx', fun w => by
    obtain ⟨g, hg⟩ := s'.mem_orbit_of_proj_eq (w := x' (s'.proj w)) (w' := w) (hx' _)
    exact ⟨g, hg⟩⟩
  obtain ⟨Θ, h1, h2, h3⟩ := hs.exists_homeomorph hs' hstab
  exact ⟨⟨Θ, h1⟩, h3, h2⟩

/-- **Two `G`-spaces are equivalent over a contractible subset with one orbit type** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem II.7.4 (p. 98), for a contraction). -/
theorem equivalent_restrict_of_contractible (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (s : SpaceOver τ W) (s' : SpaceOver τ W')
    {O : Set X} [T2Space O] [ContractibleSpace O] (hO : HereditarilyParacompact O)
    (hτ : ∀ x : O, τ x = OrbitType.mk H) : (s.restrict O).Equivalent (s'.restrict O) :=
  ((s.restrict O).equivalent_productSpaceOver hG hH hO hτ).trans
    ((s'.restrict O).equivalent_productSpaceOver hG hH hO hτ).symm

/-- The image `c(U × [0, 1))` of an open subset `U ⊆ B` is open. -/
theorem BoundaryCollar.isOpen_image_onI {B : Type*} [TopologicalSpace B]
    (c : BoundaryCollar B X) {U : Set B} (hU : IsOpen U) :
    IsOpen (c.onI '' {p | p.1 ∈ U ∧ (p.2 : ℝ) < 1}) := by
  obtain ⟨V, hV, hVU⟩ := c.isEmbedding_onI.isInducing.isOpen_iff.1 (hU.preimage continuous_fst)
  convert c.isOpen_image_lt_one.inter hV using 1
  ext x
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨p, h2, rfl⟩, by
      change p ∈ c.onI ⁻¹' V
      rw [hVU]
      exact h1⟩
  · rintro ⟨⟨p, h2, rfl⟩, h1⟩
    refine ⟨p, ⟨?_, h2⟩, rfl⟩
    have h : p ∈ c.onI ⁻¹' V := h1
    rwa [hVU] at h

/-- **Cross sections over the collar** with the isotropy groups `K` and `H` exist near each
boundary point, if `(G/K)^H` is connected (Bredon, *Introduction to Compact Transformation Groups*,
p. 254). -/
theorem SpaceOver.hasCylinderSections_collarPart {B : Type*} [TopologicalSpace B]
    [ConnectedSpace B] (c : BoundaryCollar B X) (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K)))
    (hBp : HereditarilyParacompact (I × B))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hτH : ∀ b (t : I), t ≠ 0 → τ (c.onI (b, t)) = OrbitType.mk H) (s : SpaceOver τ W) :
    HasCylinderSections H K (s.collarPart c) := by
  have := t2Space_of_spaceOver (s.collarPart c)
  have hBt : T2Space B := (isEmbedding_prodMkRight (0 : I)).t2Space
  obtain ⟨-, H', hH'K, -, hH'H, hs'⟩ := exists_hasCylinderSections (H := H) (K := K)
    (s.collarPart c) hG hBp hτK fun z hz => hτH z.2 z.1 hz
  exact hasCylinderSections_of_isPreconnected hHK (s.collarPart c) hG hH hK hc hH'K hH'H hs'

/-- **Two `G`-spaces with orbit types `G/K` on the boundary and `G/H` off it are equivalent near
each boundary point** (compare Bredon, *Introduction to Compact Transformation Groups*, p. 251,
where the tubes are linear). Let `G` be a compact Lie group, `H ⊆ K` closed subgroups with
`(G/K)^H` connected and `X` a space with a collar `c` of its connected boundary `B`, `I × B`
hereditarily paracompact, with orbit types `G/K` on `c(B × {0})` and `G/H` on `c(B × (0, 1])`.
Then any two Hausdorff `G`-spaces over `X` are equivalent over an open set containing `c(b, 0)`. -/
theorem exists_equivalent_restrict_collar {B : Type*} [TopologicalSpace B] [ConnectedSpace B]
    (c : BoundaryCollar B X) (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K)))
    (hBp : HereditarilyParacompact (I × B))
    (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)
    (hτH : ∀ b (t : I), t ≠ 0 → τ (c.onI (b, t)) = OrbitType.mk H)
    (s : SpaceOver τ W) (s' : SpaceOver τ W') (b : B) :
    ∃ O : Set X, IsOpen O ∧ c.onI (b, 0) ∈ O ∧ (s.restrict O).Equivalent (s'.restrict O) := by
  obtain ⟨U, hU, hbU, x, hx, hxH, hxK⟩ :=
    s.hasCylinderSections_collarPart c hG hHK hH hK hc hBp hτK hτH b
  obtain ⟨U', hU', hbU', x', hx', hxH', hxK'⟩ :=
    s'.hasCylinderSections_collarPart c hG hHK hH hK hc hBp hτK hτH b
  set O : Set X := c.onI '' {p | p.1 ∈ U ∩ U' ∧ (p.2 : ℝ) < 1}
  have hr : ∀ p : O, (p : X) ∈ range c.onI := fun p => image_subset_range _ _ p.2
  let q : C(O, B × I) := ⟨fun p => c.isEmbedding_onI.toHomeomorph.symm ⟨p, hr p⟩,
    c.isEmbedding_onI.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk hr)⟩
  have hq : ∀ p : O, c.onI (q p) = p := fun p =>
    congrArg Subtype.val (c.isEmbedding_onI.toHomeomorph.apply_symm_apply ⟨(p : X), hr p⟩)
  have hqU : ∀ p : O, (q p).1 ∈ U ∩ U' := fun p => by
    obtain ⟨r, hr, hrp⟩ := p.2
    have : q p = r := c.injective_onI ((hq p).trans hrp.symm)
    rw [this]
    exact hr.1
  let y : C(O, I × U) := ⟨fun p => ((q p).2, ⟨(q p).1, (hqU p).1⟩),
    (continuous_snd.comp q.continuous).prodMk ((continuous_fst.comp q.continuous).subtype_mk _)⟩
  let y' : C(O, I × U') := ⟨fun p => ((q p).2, ⟨(q p).1, (hqU p).2⟩),
    (continuous_snd.comp q.continuous).prodMk ((continuous_fst.comp q.continuous).subtype_mk _)⟩
  have hy : ∀ p : O, s.proj (x (y p) : W) = p := fun p => by
    rw [← s.onI_collarPart_proj c, hx]
    exact hq p
  have hy' : ∀ p : O, s'.proj (x' (y' p) : W') = p := fun p => by
    rw [← s'.onI_collarPart_proj c, hx']
    exact hq p
  have ha : ∀ p : O, (x (y p) : W) ∈ s.part O := fun p => by
    rw [SpaceOver.mem_part, hy]
    exact p.2
  have ha' : ∀ p : O, (x' (y' p) : W') ∈ s'.part O := fun p => by
    rw [SpaceOver.mem_part, hy']
    exact p.2
  let a : C(O, s.part O) := ⟨fun p => ⟨x (y p), ha p⟩,
    (continuous_subtype_val.comp (x.continuous.comp y.continuous)).subtype_mk ha⟩
  let a' : C(O, s'.part O) := ⟨fun p => ⟨x' (y' p), ha' p⟩,
    (continuous_subtype_val.comp (x'.continuous.comp y'.continuous)).subtype_mk ha'⟩
  refine ⟨O, c.isOpen_image_onI (hU.inter hU'), ⟨(b, 0), ⟨⟨hbU, hbU'⟩, zero_lt_one⟩, rfl⟩, ?_⟩
  obtain ⟨θ, hθ, -⟩ := (s.restrict O).equivalent_of_sections (s'.restrict O) a a'
    (fun p => Subtype.ext (hy p)) (fun p => Subtype.ext (hy' p)) fun p => by
      rw [SubMulAction.stabilizer_of_subMul, SubMulAction.stabilizer_of_subMul]
      change stabilizer G (x (y p) : W) = stabilizer G (x' (y' p) : W')
      rw [← SubMulAction.stabilizer_of_subMul, ← SubMulAction.stabilizer_of_subMul]
      by_cases hp : (q p).2 = 0
      · have h1 : y p = (0, (y p).2) := Prod.ext hp rfl
        have h2 : y' p = (0, (y' p).2) := Prod.ext hp rfl
        rw [h1, h2, hxK, hxK']
      · rw [hxH _ hp, hxH' _ hp]
  exact ⟨θ, hθ⟩

/-- **Two `G`-spaces with orbit types `G/K` on the boundary and `G/H` off it are equivalent near
each point**, if `(G/K)^H` is connected and the interior `X - c(B × {0})` is contractible (compare
Bredon, *Introduction to Compact Transformation Groups*, p. 251). -/
theorem exists_equivalent_restrict_of_collar {B : Type*} [TopologicalSpace B] [ConnectedSpace B]
    (c : BoundaryCollar B X) (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (hc : IsPreconnected (fixedPointsNormalizer H K : Set (G ⧸ K)))
    (hBp : HereditarilyParacompact (I × B)) (hB : IsClosed (range c.bottom))
    [T2Space ↥(range c.bottom)ᶜ] [ContractibleSpace ↥(range c.bottom)ᶜ]
    (hO : HereditarilyParacompact ↥(range c.bottom)ᶜ)
    (hτK : ∀ b, τ (c.bottom b) = OrbitType.mk K)
    (hτH : ∀ x ∉ range c.bottom, τ x = OrbitType.mk H)
    (s : SpaceOver τ W) (s' : SpaceOver τ W') (x : X) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ (s.restrict O).Equivalent (s'.restrict O) := by
  by_cases hx : x ∈ range c.bottom
  · obtain ⟨b, rfl⟩ := hx
    refine exists_equivalent_restrict_collar c hG hHK hH hK hc hBp hτK (fun b t ht => hτH _ ?_)
      s s' b
    rintro ⟨b', hb'⟩
    exact ht (congrArg Prod.snd (c.injective_onI hb')).symm
  · exact ⟨_, hB.isOpen_compl, hx,
      equivalent_restrict_of_contractible hG hH s s' hO fun x => hτH x x.2⟩

/-! ### Transfer of local properties -/

/-- **Local smoothness passes between locally equivalent `G`-spaces over `X`.** -/
theorem IsLocallySmooth.of_locally_equivalent {s : SpaceOver τ W} {s' : SpaceOver τ W'}
    (h : ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ (s.restrict O).Equivalent (s'.restrict O))
    (hW' : IsLocallySmooth G W') : IsLocallySmooth G W := fun w => by
  obtain ⟨O, hO, hw, θ, -⟩ := h (s.proj w)
  have h1 : IsLocallySmooth G (s.part O) := (isLocallySmooth_congr θ.toHomeomorph θ.map_smul).2
    (hW'.subtype _ (s'.isOpen_part hO))
  obtain ⟨S, hS⟩ := h1 ⟨w, hw⟩
  exact ⟨_, hS.map (f := ((↑) : s.part O → W)) (s.isOpen_part hO).isOpenEmbedding_subtypeVal
    fun _ _ => rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space W] [T2Space W'] in
/-- **The property of being locally Euclidean passes between locally equivalent `G`-spaces over
`X`.** -/
theorem Cech.IsLocallyEuclidean.of_locally_equivalent {n : ℕ} {s : SpaceOver τ W}
    {s' : SpaceOver τ W'}
    (h : ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ (s.restrict O).Equivalent (s'.restrict O))
    (hW' : Cech.IsLocallyEuclidean n W') : Cech.IsLocallyEuclidean n W := by
  rw [Cech.isLocallyEuclidean_iff]
  intro w
  obtain ⟨O, hO, hw, θ, -⟩ := h (s.proj w)
  have h1 : Cech.IsLocallyEuclidean n (s.part O) :=
    (hW'.subtype (s'.isOpen_part hO)).homeomorph θ.toHomeomorph.symm
  obtain ⟨φ, hφ, v, hv⟩ := Cech.isLocallyEuclidean_iff.1 h1 ⟨w, hw⟩
  exact ⟨_, (s.isOpen_part hO).isOpenEmbedding_subtypeVal.comp hφ, v, congrArg Subtype.val hv⟩

end Compare

end TopComb
