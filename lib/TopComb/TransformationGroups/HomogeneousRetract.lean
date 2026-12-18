module

public import TopComb.TransformationGroups.UniversalSpace
public import TopComb.TransformationGroups.LinearSlice
public import TopComb.CompactLie.Stabilizer
public import TopComb.Homotopy.EuclideanRetract

/-!
# Homogeneous spaces as orthogonal neighborhood retracts

For a compact Lie group `L` (PaperLib's `IsFiniteDimRealLieGroup`), every Hausdorff homogeneous
`L`-space `Y` embeds in an orthogonal action of `L` on some `ℝᵐ` as a neighborhood equivariant
retract (`IsOrthogonalNeighborhoodRetract`, p. 106 of G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972). This is how Bredon shows that the spaces `Y` of
Section II.9 have this property (p. 106): there `Y` is a coset space of a compact Lie group.

* `exists_retraction_orbit_of_isFiniteDimRealLieGroup`: Corollary II.5.3 for a compact
  `IsFiniteDimRealLieGroup`: an orbit of an orthogonal action is an equivariant retract of an
  invariant open neighborhood;
* `isOrthogonalNeighborhoodRetract_of_isPretransitive`: a transitive Hausdorff `L`-space is an
  orthogonal neighborhood retract (Theorem 0.5.2 embeds `Y = L ⧸ L_y` as an orbit, and Corollary
  II.5.3 retracts a neighborhood onto it);
* `IsOrthogonalNeighborhoodRetract.of_monoidHom`: restriction along a continuous homomorphism;
* `IsOrthogonalNeighborhoodRetract.isEuclideanNeighborhoodRetract`: forgetting the action;
* `isFiniteDimRealLieGroup_prod`, `isFiniteDimRealLieGroup_orthogonalGroup`: products of Lie
  groups and the orthogonal groups `O(N)` are Lie groups.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TopologicalGroup

open scoped Manifold ContDiff

namespace TopComb

/-! ### Forgetting and restricting the action -/

section Restrict

variable {G L Y : Type*} [Group G] [TopologicalSpace G] [Group L] [TopologicalSpace L]
  [TopologicalSpace Y]

/-- **Orthogonal neighborhood retracts are Euclidean neighborhood retracts.** Forgetting the
action of `G`, a neighborhood equivariant retract of an orthogonal action is a Euclidean
neighborhood retract. -/
theorem IsOrthogonalNeighborhoodRetract.isEuclideanNeighborhoodRetract [MulAction G Y]
    (h : IsOrthogonalNeighborhoodRetract G Y) : IsEuclideanNeighborhoodRetract Y := by
  obtain ⟨m, -, e, N, r, -, he, -, hN, heN, -, hr, hre, -⟩ := h
  exact ⟨m, e, N, r, he, hN, heN, hr, hre⟩

/-- **Restriction of orthogonal neighborhood retracts.** If `G` acts on `Y` through a continuous
homomorphism `φ : G →* L` and `Y` is a neighborhood equivariant retract of an orthogonal action of
`L`, then it is one of the orthogonal action of `G` through `φ`. -/
theorem IsOrthogonalNeighborhoodRetract.of_monoidHom [MulAction G Y] [MulAction L Y]
    (φ : G →* L) (hφ : Continuous φ) (hφY : ∀ (g : G) (y : Y), φ g • y = g • y)
    (h : IsOrthogonalNeighborhoodRetract L Y) : IsOrthogonalNeighborhoodRetract G Y := by
  obtain ⟨m, ρ, e, N, r, hρ, he, heq, hN, heN, hNinv, hr, hre, hreq⟩ := h
  refine ⟨m, ρ.comp φ, e, N, r, hρ.comp hφ, he, fun g y => ?_, hN, heN,
    fun g v hv => hNinv (φ g) v hv, hr, hre, fun g v hv => ?_⟩
  · rw [← hφY]
    exact heq (φ g) y
  · rw [← hφY]
    exact hreq (φ g) v hv

end Restrict

/-! ### Lie groups -/

section Lie

/-- **Products of Lie groups.** The product of two groups with `IsFiniteDimRealLieGroup` is one,
with the product of the smooth structures. -/
theorem isFiniteDimRealLieGroup_prod {G L : Type*} [Group G] [TopologicalSpace G] [Group L]
    [TopologicalSpace L] (hG : IsFiniteDimRealLieGroup G) (hL : IsFiniteDimRealLieGroup L) :
    IsFiniteDimRealLieGroup (G × L) := by
  obtain ⟨_, d, cs, hG'⟩ := hG
  obtain ⟨_, d', cs', hL'⟩ := hL
  let _ := cs
  let _ := cs'
  have : LieGroup (𝓡 d) ∞ G := hG'
  have : LieGroup (𝓡 d') ∞ L := hL'
  exact isFiniteDimRealLieGroup_of_lieGroup ((𝓡 d).prod (𝓡 d')) (G × L)

/-- **The orthogonal groups are Lie groups.** `O(N)` has `IsFiniteDimRealLieGroup`, as a closed
subgroup of itself (`isFiniteDimRealLieGroup_of_isClosed`). -/
theorem isFiniteDimRealLieGroup_orthogonalGroup (N : ℕ) :
    IsFiniteDimRealLieGroup (Matrix.orthogonalGroup (Fin N) ℝ) :=
  (isFiniteDimRealLieGroup_of_isClosed
      (K := (⊤ : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ))) isClosed_univ).of_continuousMulEquiv
    { toMulEquiv := Subgroup.topEquiv.symm
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }

end Lie

/-! ### Orbits of orthogonal actions -/

section Orbit

variable {L : Type*} [Group L] [TopologicalSpace L] [CompactSpace L]

/-- **The retraction onto an orbit, for `IsFiniteDimRealLieGroup`** (Bredon, *Introduction to
Compact Transformation Groups*, Corollary II.5.3 (p. 86)). For a continuous orthogonal
representation `σ : L →* O(m)` of a compact Lie group and `v ∈ ℝᵐ`, the orbit `L(v)` has an
invariant open neighborhood `N` and a map `r : ℝᵐ → ℝᵐ`, continuous on `N`, mapping `N`
equivariantly into `L(v)` and fixing the points of `L(v)`. -/
theorem exists_retraction_orbit_of_isFiniteDimRealLieGroup (hL : IsFiniteDimRealLieGroup L)
    {m : ℕ} (σ : L →* Matrix.orthogonalGroup (Fin m) ℝ) (hσ : Continuous σ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃ (N : Set (EuclideanSpace ℝ (Fin m)))
      (r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      IsOpen N ∧ range (fun ℓ => orthogonalOp σ ℓ v) ⊆ N ∧
      (∀ ℓ : L, ∀ w ∈ N, orthogonalOp σ ℓ w ∈ N) ∧ ContinuousOn r N ∧
      (∀ w ∈ N, r w ∈ range (fun ℓ => orthogonalOp σ ℓ v)) ∧
      (∀ ℓ : L, r (orthogonalOp σ ℓ v) = orthogonalOp σ ℓ v) ∧
      ∀ ℓ : L, ∀ w ∈ N, r (orthogonalOp σ ℓ w) = orthogonalOp σ ℓ (r w) := by
  classical
  obtain ⟨_, d, cs, hlie⟩ := hL
  let _ := cs
  have : LieGroup (𝓡 d) ∞ L := hlie
  let _ := orthogonalMulAction σ
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_retraction_orthogonalNormalBall (𝓡 d) σ hσ v
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_isOpenEmbedding_twistedSMul_orthogonalNormalBall (𝓡 d) σ hσ v
  obtain ⟨r₀, hr₀eq, -, hr₀orb⟩ := h₁ (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_left _ _)
  obtain ⟨-, -, hopen, horb⟩ := h₂ (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_right _ _)
  let S := saturation L (orthogonalNormalBall (𝓡 d) σ v (min ε₁ ε₂))
  let r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun w =>
    if h : w ∈ S then (r₀ ⟨w, h⟩ : EuclideanSpace ℝ (Fin m)) else w
  have hr : ∀ (w) (h : w ∈ S), r w = r₀ ⟨w, h⟩ := fun w h => dite_eq_left h
  refine ⟨(S : Set _), r, hopen, horb, fun ℓ w hw => S.smul_mem ℓ hw, ?_, fun w hw => ?_,
    fun ℓ => ?_, fun ℓ w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (S : Set _).domRestrict r = fun w : S => (r₀ w : EuclideanSpace ℝ (Fin m)) :=
      funext fun w => hr w w.2
    rw [this]
    exact continuous_subtype_val.comp r₀.continuous
  · rw [hr w hw]
    exact (r₀ ⟨w, hw⟩).2
  · have hmem : orthogonalOp σ ℓ v ∈ orbit L v := ⟨ℓ, rfl⟩
    rw [hr _ (horb hmem)]
    exact congrArg Subtype.val (hr₀orb ⟨_, horb hmem⟩ hmem)
  · rw [hr w hw, hr (orthogonalOp σ ℓ w) (S.smul_mem ℓ hw)]
    exact congrArg Subtype.val (hr₀eq ℓ ⟨w, hw⟩)

end Orbit

/-! ### Homogeneous spaces -/

section Homogeneous

private theorem smul_eq_smul_iff_inv_mul {L α : Type*} [Group L] [MulAction L α] (ℓ ℓ' : L)
    (a : α) : ℓ • a = ℓ' • a ↔ (ℓ⁻¹ * ℓ') • a = a := by
  rw [mul_smul, inv_smul_eq_iff, eq_comm]

variable {L Y : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [TopologicalSpace Y] [T2Space Y] [MulAction L Y] [ContinuousSMul L Y]

/-- **Homogeneous spaces are orthogonal neighborhood retracts.** A nonempty Hausdorff space `Y`
with a continuous transitive action of a compact Lie group `L` embeds in an orthogonal action of
`L` on some `ℝᵐ` as a neighborhood equivariant retract. By Theorem 0.5.2 the isotropy group
`L_y` is the isotropy group of a vector `v` of an orthogonal representation, so `Y ≅ L ⧸ L_y` is
equivalent to the orbit `L(v)`, and Corollary II.5.3 retracts a neighborhood onto it. -/
theorem isOrthogonalNeighborhoodRetract_of_isPretransitive (hL : IsFiniteDimRealLieGroup L)
    [IsPretransitive L Y] [Nonempty Y] : IsOrthogonalNeighborhoodRetract L Y := by
  classical
  have : T2Space L := hL.t2Space
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hS : IsClosed ((stabilizer L y₀ : Subgroup L) : Set L) :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  obtain ⟨m, σ, v, hσ, hstab⟩ := exists_orthogonalHom_stabilizer_eq hL _ hS
  let _ := orthogonalMulAction σ
  have := continuousSMul_orthogonalMulAction σ hσ
  have hfix : ∀ ℓ : L, ℓ • v = v ↔ ℓ • y₀ = y₀ := fun ℓ => by
    exact Iff.of_eq (congrArg (ℓ ∈ ·) hstab)
  have key : ∀ ℓ ℓ' : L, ℓ • v = ℓ' • v ↔ ℓ • y₀ = ℓ' • y₀ := fun ℓ ℓ' => by
    rw [smul_eq_smul_iff_inv_mul, smul_eq_smul_iff_inv_mul ℓ ℓ' y₀, hfix]
  have hπ : Continuous fun ℓ : L => ℓ • y₀ := continuous_id.smul continuous_const
  have hsurj : Surjective fun ℓ : L => ℓ • y₀ := fun y => exists_smul_eq L y₀ y
  have hq : IsQuotientMap fun ℓ : L => ℓ • y₀ := hπ.isClosedMap.isQuotientMap hπ hsurj
  have : CompactSpace Y := ⟨by rw [← hsurj.range_eq]; exact isCompact_range hπ⟩
  let e : Y → EuclideanSpace ℝ (Fin m) := fun y => (hsurj y).choose • v
  have he_mk : ∀ ℓ : L, e (ℓ • y₀) = ℓ • v := fun ℓ => (key _ _).2 (hsurj (ℓ • y₀)).choose_spec
  have hec : Continuous e := hq.continuous_iff.2 <| by
    have : e ∘ (fun ℓ : L => ℓ • y₀) = fun ℓ => ℓ • v := funext he_mk
    rw [this]
    exact continuous_id.smul continuous_const
  have hinj : Injective e := by
    intro y y' h
    obtain ⟨ℓ, rfl⟩ := hsurj y
    obtain ⟨ℓ', rfl⟩ := hsurj y'
    rw [he_mk, he_mk] at h
    exact (key _ _).1 h
  have heq : ∀ (g : L) (y : Y), e (g • y) = g • e y := by
    intro g y
    obtain ⟨ℓ, rfl⟩ := hsurj y
    rw [smul_smul, he_mk, he_mk, mul_smul]
  have hemb : IsEmbedding e := (hec.isClosedEmbedding hinj).isEmbedding
  have hrange : range e = range fun ℓ : L => orthogonalOp σ ℓ v := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨ℓ, rfl⟩ := hsurj y
      exact ⟨ℓ, (he_mk ℓ).symm⟩
    · rintro ⟨ℓ, rfl⟩
      exact ⟨ℓ • y₀, he_mk ℓ⟩
  obtain ⟨N, r₀, hN, horbN, hNinv, hr₀, hr₀orb, hr₀id, hr₀eq⟩ :=
    exists_retraction_orbit_of_isFiniteDimRealLieGroup hL σ hσ v
  let Φ := hemb.toHomeomorph
  let r' : N → Y := fun w => Φ.symm ⟨r₀ w, hrange ▸ hr₀orb w w.2⟩
  have hr'c : Continuous r' := Φ.symm.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.1 hr₀).subtype_mk _)
  have hr'e : ∀ w : N, e (r' w) = r₀ w := fun w =>
    congrArg Subtype.val (Φ.apply_symm_apply ⟨r₀ w, hrange ▸ hr₀orb w w.2⟩)
  let r : EuclideanSpace ℝ (Fin m) → Y := fun w => if h : w ∈ N then r' ⟨w, h⟩ else y₀
  have hr : ∀ (w) (h : w ∈ N), r w = r' ⟨w, h⟩ := fun w h => dite_eq_left h
  have heN : range e ⊆ N := hrange ▸ horbN
  refine ⟨m, σ, e, N, r, hσ, hemb, heq, hN, heN, hNinv, ?_, fun y => ?_, fun g w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : N.domRestrict r = r' := funext fun w => hr w w.2
    rw [this]
    exact hr'c
  · apply hinj
    obtain ⟨ℓ, rfl⟩ := hsurj y
    have h1 : e (ℓ • y₀) ∈ N := heN ⟨_, rfl⟩
    calc e (r (e (ℓ • y₀))) = r₀ (e (ℓ • y₀)) := by rw [hr _ h1]; exact hr'e ⟨_, h1⟩
      _ = e (ℓ • y₀) := by rw [he_mk]; exact hr₀id ℓ
  · apply hinj
    have hgw : orthogonalOp σ g w ∈ N := hNinv g w hw
    calc e (r (orthogonalOp σ g w)) = r₀ (orthogonalOp σ g w) := by
          rw [hr _ hgw]; exact hr'e ⟨_, hgw⟩
      _ = orthogonalOp σ g (r₀ w) := hr₀eq g w hw
      _ = orthogonalOp σ g (e (r w)) := by rw [hr w hw, hr'e]
      _ = e (g • r w) := (heq g (r w)).symm

end Homogeneous

end TopComb
