module

public import TopComb.AdditiveInvariant.RetractsOver.Fibre
public import TopComb.EquivariantRetracts.Characterization
public import TopComb.EquivariantHomotopy.StableComplexes.CellComponents

/-!
# Components of the fixed point sets of a `G`-complex for a compact Lie group

Let `G` be a compact Lie group, `X` a `G`-complex and `H` a subgroup of `G`.

* `TopComb.isOpen_pathComponent_fixedPoints_quotient`: the path components of `(G/L)^H` are open,
  for each closed subgroup `L`, since `(G/L)^H` is a Euclidean neighbourhood retract.
* `TopComb.RelGCWComplex.hasOpenFixedComponents_lie`: the path components of `X^H` are open in
  `X^H`. For the proof one shows that each union `S` of path components of `X^H` is closed in `X`:
  the points of a cell `G/L × Dⁿ` which are mapped to `S` consist of a closed set `T × Dⁿ`, where
  `T ⊆ (G/L)^H` is a union of path components, and of points of `G/L × Sⁿ⁻¹`.

This is the assertion that the component category `π₀(G, X)` describes the topological components of
the fixed point sets; compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, I.10.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The path components of the fixed point set `(G/L)^H` are open, for a closed subgroup `L` of a
compact Lie group `G`. -/
theorem isOpen_pathComponent_fixedPoints_quotient
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (H : Subgroup G) {L : Subgroup G}
    (hL : IsClosed (L : Set G)) (q : fixedPoints H (G ⧸ L)) : IsOpen (pathComponent q) := by
  have : IsClosed (L : Set G) := hL
  have h : IsGENR G (G ⧸ L) := isGENR_of_isPretransitive hG
  have h1 : LocallyPathConnectedSpace (fixedSubMulAction H (G ⧸ L)) :=
    (h.fixedPoints H).isENR.locallyPathConnectedSpace
  let e : fixedSubMulAction H (G ⧸ L) ≃ₜ fixedPoints H (G ⧸ L) :=
    { toFun := fun y ↦ ⟨y.1, fun g ↦ y.2 g g.2⟩
      invFun := fun y ↦ ⟨y.1, fun g hg ↦ y.2 ⟨g, hg⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := e.locallyPathConnectedSpace
  exact IsOpen.pathComponent q

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The coset `gL` is fixed by `H` if and only if `g⁻¹ H g ⊆ L`. -/
theorem coset_mem_fixedPoints_iff {H L : Subgroup G} (g : G) :
    (g : G ⧸ L) ∈ fixedPoints H (G ⧸ L) ↔ ∀ h ∈ H, g⁻¹ * h * g ∈ L := by
  have h1 (h : G) : h • (g : G ⧸ L) = g ↔ g⁻¹ * h * g ∈ L := by
    rw [eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_assoc]
  exact ⟨fun hg h hh ↦ (h1 h).1 (hg ⟨h, hh⟩), fun hg h ↦ (h1 h).2 (hg h h.2)⟩

/-- A union of path components of a space with open path components is closed. -/
theorem isClosed_of_forall_joined {Y : Type*} [TopologicalSpace Y]
    (hY : ∀ y : Y, IsOpen (pathComponent y)) {S : Set Y} (hS : ∀ y ∈ S, ∀ z, Joined y z → z ∈ S) :
    IsClosed S :=
  ⟨isOpen_iff_forall_mem_open.2 fun y hy ↦ ⟨pathComponent y, fun _ hz hzS ↦
    hy (hS _ hzS _ (Joined.symm hz)), hY y, mem_pathComponent_self y⟩⟩

namespace RelGCWComplex

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A union of path components of the fixed point set `X^H` of a `G`-complex `X` is closed in `X`,
for a compact Lie group `G`. -/
theorem isClosed_of_joinedIn_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : GCWComplex G (univ : Set X)) (H : Subgroup G) {S : Set X}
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
  have h1 : {p : G × CubeDisk n | p.1 • (K.cells n).charMap j p.2 ∈ S ∩ K.skeletonLT (n + 1)} =
      {p : G × CubeDisk n | p.1 • K.charMap n j p.2 ∈ S} := by
    ext p
    exact and_iff_left ((K.cells n).smul_charMap_mem j p.1 p.2)
  rw [h1]
  let L := K.isotropy n j
  have : PathConnectedSpace (CubeDisk n) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall _ _).isPathConnected (Metric.nonempty_closedBall.2 zero_le_one))
  -- the points of the disks over `(G/L)^H` are fixed by `H`
  have hfix (g : G) (hg : (g : G ⧸ L) ∈ MulAction.fixedPoints H (G ⧸ L)) (x : CubeDisk n) :
      g • K.charMap n j x ∈ MulAction.fixedPoints H X := fun h ↦ by
    have h2 := (coset_mem_fixedPoints_iff g).1 hg h h.2
    have h1 := (K.cells n).smul_charMap j _ h2 x
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h1
    exact h1
  have hj (g : G) (hg : (g : G ⧸ L) ∈ MulAction.fixedPoints H (G ⧸ L)) (x y : CubeDisk n) :
      JoinedIn (MulAction.fixedPoints H X) (g • K.charMap n j x) (g • K.charMap n j y) :=
    ⟨(PathConnectedSpace.somePath x y).map ((K.charMap n j).continuous.const_smul g),
      fun t ↦ hfix g hg _⟩
  let c := CubeDisk.center n
  have hc : K.charMap n j c ∈ fixedSet L X := fun l hl ↦ (K.cells n).smul_charMap j l hl c
  let f : EquivariantMap G (G ⧸ L) X := OrbitComponent.pointMap L hc
  let T : Set (MulAction.fixedPoints H (G ⧸ L)) := {q | f q ∈ S}
  have hT : IsClosed T := by
    refine isClosed_of_forall_joined
      (isOpen_pathComponent_fixedPoints_quotient hG H ((K.cells n).isClosed_isotropy j)) ?_
    rintro q hq r ⟨γ⟩
    refine hS _ hq _ ⟨(γ.map continuous_subtype_val).map f.continuous, fun t h ↦ ?_⟩
    exact (f.map_smul _ _).symm.trans (congrArg f ((γ t).2 h))
  have : IsClosed (L : Set G) := (K.cells n).isClosed_isotropy j
  have hF : IsClosed (MulAction.fixedPoints H (G ⧸ L)) := by
    rw [show MulAction.fixedPoints H (G ⧸ L) = ⋂ h : H, {y | h • y = y} from
      Set.ext fun y ↦ by rw [mem_iInter]; rfl]
    exact isClosed_iInter fun h ↦ isClosed_eq (continuous_const_smul h) continuous_id
  have hT' : IsClosed ((fun g : G ↦ (g : G ⧸ L)) ⁻¹' (Subtype.val '' T)) :=
    (hF.isClosedEmbedding_subtypeVal.isClosedMap _ hT).preimage QuotientGroup.continuous_mk
  have h2 : {p : G × CubeDisk n | p.1 • K.charMap n j p.2 ∈ S} =
      Prod.fst ⁻¹' ((fun g : G ↦ (g : G ⧸ L)) ⁻¹' (Subtype.val '' T)) ∪
        {p : G × CubeDisk n | p.1 • K.charMap n j p.2 ∈ S ∩ K.skeletonLT n} := by
    ext ⟨g, x⟩
    constructor
    · intro hx
      rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h | h
      · left
        have hg : (g : G ⧸ L) ∈ MulAction.fixedPoints H (G ⧸ L) := by
          refine (coset_mem_fixedPoints_iff g).2 fun k hk ↦ ?_
          have h2 : (k⁻¹ * g) • K.charMap n j x = g • K.charMap n j x := by
            rw [mul_smul]
            exact hSH hx ⟨k⁻¹, H.inv_mem hk⟩
          have h3 := ((K.cells n).injective h h h2).2.2
          rwa [mul_inv_rev, inv_inv] at h3
        exact ⟨⟨_, hg⟩, hS (g • K.charMap n j x) hx (g • K.charMap n j c) (hj g hg x c), rfl⟩
      · exact Or.inr ⟨hx, K.smul_mem_skeletonLT g ((K.cells n).charMap_mem_base j x h)⟩
    · rintro (⟨⟨q, hq⟩, hqS, rfl⟩ | hx)
      · exact hS (g • K.charMap n j c) hqS (g • K.charMap n j x) (hj g hq c x)
      · exact hx.1
  rw [h2]
  refine (hT'.preimage continuous_fst).union (ih.preimage ?_)
  exact continuous_fst.smul ((K.charMap n j).continuous.comp continuous_snd)

/-- **The path components of the fixed point sets of a `G`-complex are open**, for a compact Lie
group `G`. -/
theorem hasOpenFixedComponents_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : GCWComplex G (univ : Set X)) : HasOpenFixedComponents G X := by
  intro H y
  have h := K.isClosed_of_joinedIn_lie hG H (S := Subtype.val '' (pathComponent y)ᶜ)
    (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by
      rintro _ ⟨z, hz, rfl⟩ w hw
      refine ⟨⟨w, hw.target_mem⟩, fun h ↦ hz ?_, rfl⟩
      exact Joined.trans h ((joinedIn_iff_joined z.2 hw.target_mem).1 hw).symm)
  have h1 := h.preimage (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints H X)))
  rw [preimage_image_eq _ Subtype.val_injective] at h1
  exact isClosed_compl_iff.1 h1

end RelGCWComplex

end TopComb
