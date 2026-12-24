module

public import TopComb.GCW.HopfTheoremLie.TopologicalDimension

/-!
# The Hopf theorem for compact Lie groups and for finite groups

For a finite group `G` the assumptions `TopComb.HopfAssumptions` of the equivariant Hopf theorem of
`TopComb.GCW.HopfTheorem.Classification` imply the assumptions `TopComb.CellHopfAssumptions` for
compact groups, and orientations in the two senses are the same. So the theorems for finite groups,
for all `n(K) ≥ 1`, are special cases of those for compact groups:
`TopComb.HopfAssumptions.exists_degree_eq_of_cellular`,
`TopComb.HopfAssumptions.degree_modEq_of_cellular` and
`TopComb.HopfAssumptions.isGHomotopic_iff_of_cellular`. Conversely, for finite groups the
assumptions `TopComb.LieHopfAssumptions` with the topological dimension imply
`TopComb.HopfAssumptions` (`TopComb.LieHopfAssumptions.hopfAssumptions`).
-/

@[expose] public section

noncomputable section

open TauCeti Set Topology MulAction unitInterval

namespace TopComb

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] {n : Subgroup G → ℕ}

omit [TopologicalSpace X] in
/-- For finite `G`, the set `φ(G, X, Y)` consists of all isotropy groups `K` with
`π_{n(K)}(Y^K) ≠ 0`. -/
theorem weylSupport_eq_hopfSupport [Finite G] : weylSupport X Y n = hopfSupport X Y n :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- Orientations for a finite group as orientations over the set `φ(G, X, Y)`. -/
def HopfOrientation.orientationOn (O : HopfOrientation G X Y n) :
    HopfOrientationOn (degreeSupport X Y n) X Y n :=
  ⟨fun H hH ↦ O.source H hH.1.1 hH.2, fun H hH ↦ O.target H hH.1.1 hH.2⟩

@[simp] theorem HopfOrientation.degree_orientationOn (O : HopfOrientation G X Y n)
    (f : GMap G X Y) (H : degreeSupport X Y n) :
    O.orientationOn.degree f H = O.degree H.2.1.1 H.2.2 f := rfl

variable [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y]
  {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {H : Subgroup G}

namespace HopfAssumptions

variable (A : HopfAssumptions K Y n)

include A

/-- The assumptions of the Hopf theorem for finite groups imply those for compact groups. -/
theorem cellular [Finite G] : CellHopfAssumptions K Y n where
  dim_le H hH := (A.dim_le H hH).trans subset_union_right
  dim_lt _ _ hW := (not_finite_iff_infinite.2 hW inferInstance).elim
  nonempty := A.nonempty
  connected := A.connected
  cohomology H hH := A.cohomology H hH.1.1 hH.2
  homotopy_equiv H hH := A.homotopy_equiv H hH.1.1
  behaviour H hH := A.behaviour H hH.1.1 hH.2

variable [Finite G] [T2Space X] (O : HopfOrientation G X Y n)

/-- **Theorem II(4.11)(ii)** for finite `G` and `n(K) ≥ 1`, as a special case of the theorem for
compact Lie groups. -/
theorem exists_degree_eq_of_cellular (hH : H ∈ hopfSupport X Y n) (hp : 0 < n H)
    (hdim : fixedAbove H X ⊆ K.skeletonLT (n H)) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ O.degree hH hp f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH hp h = d ∧ ∀ x ∈ fixedAbove H X, h.1 x = f.1 x :=
  A.cellular.exists_degree_eq O.orientationOn ⟨H, ⟨hH, inferInstance⟩, hp⟩ hdim f hd

/-- **Theorem II(4.11)(iii)** for finite `G` and `n(K) ≥ 1`, as a special case of the theorem for
compact Lie groups. -/
theorem degree_modEq_of_cellular (hH : H ∈ hopfSupport X Y n) (hp : 0 < n H) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)))
    (hG : ∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
      (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x)
    (h1 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) :
    O.degree hH hp f₀ ≡ O.degree hH hp f₁ [ZMOD Nat.card (NormalizerQuotient H)] :=
  A.cellular.degree_modEq O.orientationOn ⟨H, ⟨hH, inferInstance⟩, hp⟩ f₀ f₁ h hc hG h0 h1

/-- **Theorem II(4.11)(iv)** for finite `G`, as a special case of the theorem for compact Lie
groups. -/
theorem isGHomotopic_iff_of_cellular
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y) :
    IsGHomotopic G f₀.1 f₁.1 ↔ ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n),
      O.degree hH (hdim H hH).1 f₀ = O.degree hH (hdim H hH).1 f₁ := by
  have := Fintype.ofFinite G
  rw [A.cellular.isGHomotopic_iff O.orientationOn (Set.toFinite _) (fun H hH ↦ hdim H hH.1)]
  exact ⟨fun h H hH ↦ congrFun h ⟨H, ⟨hH, inferInstance⟩, (hdim H hH).1⟩,
    fun h ↦ funext fun H ↦ h H H.2.1.1⟩

end HopfAssumptions

/-- For a finite group, the assumptions II(4.10) with the topological dimension imply the
assumptions of the Hopf theorem for finite groups, for every structure of a `G`-complex on `X`. -/
theorem LieHopfAssumptions.hopfAssumptions [Finite G] [T2Space X]
    (A : LieHopfAssumptions G X Y n) (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) :
    HopfAssumptions K Y n where
  dim_le H hH := (K.fixedPoints_subset_of_hasCoveringDimLE (A.dim_le H hH)).trans
    (empty_union _).le
  nonempty := A.nonempty
  connected := A.connected
  cohomology H hH h0 := A.cohomology H ⟨⟨hH, inferInstance⟩, h0⟩
  homotopy_equiv H hH m hm := A.homotopy_equiv H ⟨⟨hH, inferInstance⟩, by omega⟩ m hm
  behaviour H hH h0 := A.behaviour H ⟨⟨hH, inferInstance⟩, h0⟩

end TopComb
