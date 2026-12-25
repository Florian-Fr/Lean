module

public import TopComb.EquivariantHopf.ExtensionClasses.OrbitTypes
public import TopComb.EquivariantHopf.ExtensionClasses.RelativeGluing
public import TopComb.EquivariantHopf.ExtensionClasses.TripleClass
public import TopComb.GCW.BorelCofibration

/-!
# Equivariant extensions of a map on a subcomplex and their classes on fixed point sets

Let `(X, A)` be a relative `G`-complex for a compact Lie group `G`, for example a `G`-complex `X`
with a `G`-subcomplex `A`, and let `Y` be a `G`-space. The set `Φ(G, X ∖ A, Y)` consists of the
isotropy groups `H` of the points of `X ∖ A` with finite `W(H) = N(H)/H` and `π_{n(H)}(Y^H) ≠ 0`,
where the cells of type `G/H` of `(X, A)` have dimension at most `n(H) = m(H) + 1 ≥ 1` and `Y^H` is
`(n(H) - 1)`-connected. For these groups let `π_{n(H)}(Y^H) ≅ ℤ`, let `O_H` be a generator of
`H^{n(H)}(Y^H; ℤ)`, and let `ω_H = Σ_w e_H(w⁻¹) w` with the orientation behaviour `e_H` of `Y^H`.
Two `G`-maps `f₁, f₂ : X → Y` that agree on `A` have the classes
`(f₁^H - f₂^H)^* O_H ∈ H^{n(H)}(X^H, A^H; ℤ)`.

This is the relative form of Theorem 5.4 in A. Kushkuley and Z. Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, pp. 105–106, which
Remark 5.5 there describes. For `A = ∅` it is the statement of
`TopComb.EquivariantHopf.ExtensionClasses.OrbitTypes`.

* `TopComb.RelativeExtensionAssumptions`: the assumptions; they concern only the points of `X ∖ A`.
* `TopComb.RelativeExtensionAssumptions.exists_extension` (a): every `G`-map `A → Y` extends to `X`.
* `TopComb.RelativeExtensionAssumptions.exists_weightedNorm_eq` (b): the classes of two `W(H)`-maps
  that are homotopic on `X^{>H} ∪ A^H` relative to `A^H` belong to `ω_H · H^{n(H)}(X^H, A^H; ℤ)`.
  `TopComb.RelativeExtensionAssumptions.exists_absoluteWeightedNorm_eq_pairToSpace` is the form for
  maps that are homotopic on `X^{>H} ∪ A^H`.
* `TopComb.RelativeExtensionAssumptions.exists_fixedDifference_eq` (c): the elements `ω_H · β` are
  classes of `G`-maps, for the images `β` of classes in `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`;
  `TopComb.RelativeExtensionAssumptions.pairToPair_surjective`: these are all classes if
  `dim (X^{>H} ∖ A) < n(H)`.
* `TopComb.RelativeOrbitInjective`: injectivity of
  `𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; π_{n(H)} Y^H) → H^{n(H)}(X^H, A^H; ℤ)`;
  `TopComb.RelativeExtensionAssumptions.relativeOrbitInjective_iff_kernel`: a description by the
  kernel of a map of ordinary cohomology groups.
* `TopComb.RelativeExtensionAssumptions.equivariantHomotopicRel_iff` (d): under this condition the
  classes on the sets `X^H` classify the extensions up to `G`-homotopy relative to `A`;
  `TopComb.RelativeExtensionAssumptions.relativeOrbitInjective_iff`: the equivalence for each `H`.
* `TopComb.RelativeExtensionAssumptions.exists_relativeClasses_equiv`,
  `TopComb.RelativeExtensionAssumptions.exists_relativeClasses_map`: the classification of the
  extensions `X^H → Y^H` of a `W(H)`-map on `X^{>H} ∪ A^H` by classes of this pair.
* `TopComb.RelativeExtensionAssumptions.isGHomotopic_of_homotopy`: maps that are `G`-homotopic on
  `A`.
* `TopComb.CellExtensionAssumptions.relative`: the case of a subcomplex of a `G`-complex;
  `TopComb.relativeOrbitInjective_empty_iff`: the case `A = ∅`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y]

/-- The set `Φ(G, X ∖ A, Y)` of the isotropy groups `H` of points of `X ∖ A` with finite `W(H)` and
`π_{n(H)}(Y^H) ≠ 0`. -/
def relativeWeylSupport (A : Set X) (Y : Type) [MulAction G Y] [TopologicalSpace Y]
    (n : Subgroup G → ℕ) : Set (Subgroup G) :=
  {H | H ∈ isotropyTypesOff G A ∧ (∃ y : MulAction.fixedPoints H Y,
    Nontrivial (HomotopyGroup (Fin (n H)) (MulAction.fixedPoints H Y) y)) ∧
      Finite (NormalizerQuotient H)}

theorem relativeWeylSupport_subset (A : Set X) [TopologicalSpace Y] (n : Subgroup G → ℕ) :
    relativeWeylSupport A Y n ⊆ weylSupport X Y n :=
  fun _ h ↦ ⟨⟨isotropyTypesOff_subset A h.1, h.2.1⟩, h.2.2⟩

theorem relativeWeylSupport_empty [TopologicalSpace Y] (n : Subgroup G → ℕ) :
    relativeWeylSupport (∅ : Set X) Y n = weylSupport X Y n :=
  Subset.antisymm (relativeWeylSupport_subset ∅ n) fun _ h ↦
    ⟨isotropyTypesOff_empty.ge h.1.1, h.1.2, h.2⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousSMul G X] [ContinuousSMul G Y] {A : Set X}

/-- **The assumptions of the relative form of Theorem 5.4** on a relative `G`-complex `(X, A)`, a
`G`-space `Y` and the integers `n(H) = m(H) + 1 ≥ 1`. Let `H` be the isotropy group of a point of
`X ∖ A`. If `W(H)` is finite, the cells of type `G/H` have dimension at most `n(H)` and `Y^H` is
`(n(H) - 1)`-connected. If `W(H)` is infinite, these cells have dimension at most `q` and `Y^H` is
`q`-connected, for some `q`. For `H` in `Φ(G, X ∖ A, Y)` the group `π_{n(H)}(Y^H)` is infinite
cyclic. -/
structure RelativeExtensionAssumptions (K : RelGCWComplex.{0, 0} G (univ : Set X) A) (Y : Type)
    [MulAction G Y] [TopologicalSpace Y] [ContinuousSMul G Y] (m : Subgroup G → ℕ) : Prop where
  nonempty : ∀ H ∈ isotropyTypesOff G A, Nonempty (MulAction.fixedPoints H Y)
  dim_le : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) →
    MulAction.fixedPoints H X ⊆ A ∪ fixedAbove H X ∪ K.skeletonLT (m H + 2)
  connected : ∀ H ∈ isotropyTypesOff G A, Finite (NormalizerQuotient H) → ∀ k < m H + 1,
    ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  infinite : ∀ H ∈ isotropyTypesOff G A, Infinite (NormalizerQuotient H) →
    ∃ q, MulAction.fixedPoints H X ⊆ A ∪ fixedAbove H X ∪ K.skeletonLT (q + 1) ∧
      ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
        Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  homotopy_equiv : ∀ H ∈ relativeWeylSupport A Y (fun H ↦ m H + 1),
    ∀ y : MulAction.fixedPoints H Y,
      Nonempty (HomotopyGroup (Fin (m H + 1)) (MulAction.fixedPoints H Y) y ≃* Multiplicative ℤ)

/-! ### The classes on the fixed point sets -/

section Classes

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- The set `A^H` as a subspace of `X^H`. -/
abbrev fixedTrace (A : Set X) (H : Subgroup G) : Set (MulAction.fixedPoints H X) := (↑) ⁻¹' A

theorem GMap.eqOn_fixed {f₁ f₂ : GMap G X Y} (h : EqOn f₁.1 f₂.1 A) (H : Subgroup G) :
    EqOn (f₁.fixed H) (f₂.fixed H) (fixedTrace A H) :=
  fun _ hx ↦ Subtype.ext (h hx)

/-- The class `(f₁^H - f₂^H)^* v ∈ Hⁿ(X^H, A^H; ℤ)` of two `G`-maps `f₁, f₂ : X → Y` that agree on
`A`, for `v ∈ Hⁿ(Y^H; ℤ)`. -/
def fixedDifference {f₁ f₂ : GMap G X Y} (h : EqOn f₁.1 f₂.1 A) (H : Subgroup G) {n : ℕ}
    (v : integralCohomology (MulAction.fixedPoints H Y) n) :
    integralPairCohomology (fixedTrace A H) n :=
  differenceClass (GMap.eqOn_fixed h H) v

/-- `j^* (f₁^H - f₂^H)^* v = (f₁^H)^* v - (f₂^H)^* v`. -/
theorem pairToSpace_fixedDifference {f₁ f₂ : GMap G X Y} (h : EqOn f₁.1 f₂.1 A) (H : Subgroup G)
    {n : ℕ} (v : integralCohomology (MulAction.fixedPoints H Y) n) :
    pairToSpace (fixedTrace A H) n (fixedDifference h H v) =
      integralPullback (f₁.fixed H) n v - integralPullback (f₂.fixed H) n v :=
  pairToSpace_differenceClass _ v

/-- `G`-maps that are `G`-homotopic relative to `A` have the same classes. -/
theorem fixedDifference_eq_zero {f₁ f₂ : GMap G X Y} (h : EqOn f₁.1 f₂.1 A)
    (hF : EquivariantHomotopicRel G f₁.1 f₂.1 A) (H : Subgroup G) {n : ℕ}
    (v : integralCohomology (MulAction.fixedPoints H Y) n) : fixedDifference h H v = 0 := by
  obtain ⟨F, hG, hA⟩ := hF
  refine differenceClass_eq_zero_of_homotopicRel _ ⟨?_⟩ v
  exact
    { toFun := fun p ↦ ⟨F (p.1, p.2), fun l ↦ (hG l p.1 p.2).symm.trans
        (congrArg (fun x ↦ F (p.1, x)) (p.2.2 l))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (F.map_zero_left x)
      map_one_left := fun x ↦ Subtype.ext (F.map_one_left x)
      prop' := fun t _ hx ↦ Subtype.ext (hA t _ hx) }

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The set `A^H` is invariant under `W(H)` for an invariant subspace `A`. -/
theorem smul_mem_fixedTrace (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (H : Subgroup G)
    (w : NormalizerQuotient H) : ∀ x ∈ fixedTrace A H, w • x ∈ fixedTrace A H := by
  intro x hx
  induction w using QuotientGroup.induction_on with | H n =>
  exact hA n _ hx

end Classes

/-- The translations of `X^H` preserve `A^H`, for an invariant subspace `A`. -/
theorem mapsTo_translation_fixedTrace (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (H : Subgroup G)
    (w : NormalizerQuotient H) :
    MapsTo (translation (MulAction.fixedPoints H X) w) (fixedTrace A H) (fixedTrace A H) :=
  smul_mem_fixedTrace hA H w

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
/-- The set `X^{>H} ∪ A^H` is invariant under `W(H)`, for an invariant subspace `A`. -/
theorem smul_mem_union_fixedAbove (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (H : Subgroup G)
    (w : NormalizerQuotient H) :
    ∀ x ∈ fixedTrace (A ∪ fixedAbove H X) H, w • x ∈ fixedTrace (A ∪ fixedAbove H X) H := by
  rintro x (hx | hx)
  · exact .inl (smul_mem_fixedTrace hA H w x hx)
  · refine .inr ⟨(w • x).2, fun h ↦ hx.2 ?_⟩
    induction w using QuotientGroup.induction_on with | H n =>
    change MulAction.stabilizer G ((n : G) • (x : X)) = H at h
    refine le_antisymm (fun l hl ↦ ?_) fun l hl ↦ x.2 ⟨l, hl⟩
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj] at h
    exact (Subgroup.mem_normalizer_iff.1 n.2 l).2 (h.le ⟨l, hl, rfl⟩)

/-- The translations of `X^H` preserve `X^{>H} ∪ A^H`. -/
theorem mapsTo_translation_union_fixedAbove (hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (H : Subgroup G)
    (w : NormalizerQuotient H) : MapsTo (translation (MulAction.fixedPoints H X) w)
      (fixedTrace (A ∪ fixedAbove H X) H) (fixedTrace (A ∪ fixedAbove H X) H) :=
  smul_mem_union_fixedAbove hA H w

omit [IsTopologicalGroup G] in
theorem isClosed_of_mem_isotropyTypesOff [T2Space X] {H : Subgroup G}
    (hH : H ∈ isotropyTypesOff G A) : IsClosed (H : Set G) := by
  obtain ⟨x, -, hx⟩ := hH
  exact hx ▸ isClosed_stabilizer_of_continuousSMul x

section Orbit

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [T2Space X]
  (K : RelGCWComplex.{0, 0} G (univ : Set X) A) {H : Subgroup G} {q : ℕ}

/-- The relative `W(H)`-complex `(X^H, X^{>H} ∪ A^H)` for a closed subgroup `H`. -/
def relativeOrbitComplex (hHc : IsClosed (H : Set G)) :
    RelGCWComplex.{0, 0} (NormalizerQuotient H) (univ : Set (MulAction.fixedPoints H X))
      (fixedTrace (A ∪ fixedAbove H X) H) :=
  ((K.isSubcomplex_union_isotropyIn isClosedFamily_aboveFamily).rel.closedWeylPair hHc).copy rfl
    (preimage_union_isotropyIn (notMem_aboveFamily_of_isClosed hHc)
      (fun _ ↦ mem_aboveFamily_of_lt) A).symm

theorem univ_subset_relativeOrbitComplex (hHc : IsClosed (H : Set G)) {n : ℕ}
    (hdim : MulAction.fixedPoints H X ⊆ A ∪ fixedAbove H X ∪ K.skeletonLT n) :
    univ ⊆ (relativeOrbitComplex K hHc).skeletonLT n := fun x _ ↦ by
  refine ((K.isSubcomplex_union_isotropyIn isClosedFamily_aboveFamily).rel
    |>.mem_closedWeylPair_skeletonLT hHc n x).2 ?_
  exact (hdim x.2).imp_left (Or.imp_right
    fun h ↦ fixedAbove_subset_isotropyIn (fun _ ↦ mem_aboveFamily_of_lt) h)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]
  [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [T2Space X] in
theorem fixedTrace_subset (A : Set X) (H : Subgroup G) :
    fixedTrace A H ⊆ fixedTrace (A ∪ fixedAbove H X) H :=
  fun _ hx ↦ .inl hx

/-- **The relative form of the condition (5.25), p. 106, for one subgroup** `H` with finite `W(H)`,
`n(H) = q + 1` and a generator of `H^{n(H)}(Y^H; ℤ) ≅ ℤ`: the map
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; H_{n(H)}(Y^H)) → H^{n(H)}(X^H, A^H; ℤ)` is injective. -/
def RelativeOrbitInjective (hHc : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H))
    (hdim : MulAction.fixedPoints H X ⊆ A ∪ fixedAbove H X ∪ K.skeletonLT (q + 2))
    (o : CohomologyOrientation (MulAction.fixedPoints H Y) (q + 1)) : Prop :=
  haveI := discreteTopology_normalizerQuotient hHc
  Function.Injective ((relativeOrbitComplex K hHc).tripleForgetClass
    (univ_subset_relativeOrbitComplex K hHc hdim) (fixedTrace_subset A H) o)

end Orbit

/-- A choice of generators `O_H` of the groups `H^{n(H)}(Y^H; ℤ)`, for `H` in `Φ(G, X ∖ A, Y)`. -/
abbrev RelativeOrientations (A : Set X) (Y : Type) [MulAction G Y] [TopologicalSpace Y]
    (m : Subgroup G → ℕ) : Type :=
  ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
    CohomologyOrientation (MulAction.fixedPoints H.1 Y) (m H + 1)

namespace RelativeExtensionAssumptions

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) A} {m : Subgroup G → ℕ}
  (P : RelativeExtensionAssumptions K Y m)

include P

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The space `Y^H` for `H` in `Φ(G, X ∖ A, Y)` as a target for obstruction theory. -/
theorem cyclicTarget (H : relativeWeylSupport A Y (fun H ↦ m H + 1)) :
    CyclicTarget (MulAction.fixedPoints H.1 Y) (m H) :=
  have := P.nonempty H H.2.1
  .of_homotopy (P.connected H H.2.1 H.2.2.2) (P.homotopy_equiv H H.2)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The groups `H^{n(H)}(Y^H; ℤ)` are infinite cyclic, for `H` in `Φ(G, X ∖ A, Y)`. -/
theorem nonempty_relativeOrientations : Nonempty (RelativeOrientations A Y m) :=
  ⟨fun H ↦ (P.cyclicTarget H).nonempty_cohomologyOrientation.some⟩

/-! ### Extension of maps -/

omit [IsTopologicalGroup G] in
/-- A `G`-map on `A ∪ X(𝔉)`, for a closed family `𝔉`, extends to `X`. -/
theorem exists_extension_union {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (κ : X → Y)
    (hκ : ContinuousOn κ (A ∪ isotropyIn 𝔉))
    (hκG : ∀ (g : G), ∀ x ∈ A ∪ isotropyIn (X := X) 𝔉, κ (g • x) = g • κ x) :
    ∃ f : GMap G X Y, ∀ x ∈ A ∪ isotropyIn (X := X) 𝔉, f.1 x = κ x := by
  have hA := K.isSubcomplex_union_isotropyIn h𝔉
  have hiso (k : ℕ) (j : hA.rel.cell k) : hA.rel.isotropy k j ∈ isotropyTypesOff G A :=
    ⟨_, fun h ↦ (hA.rel.charMap_center_mem k j).2
      (hA.rel.base_subset_skeletonLT k (.inl h)), hA.rel.stabilizer_charMap_center k j⟩
  have hk (k : ℕ) (j : hA.rel.cell k) (q : ℕ) (hq : MulAction.fixedPoints (hA.rel.isotropy k j) X ⊆
      A ∪ fixedAbove (hA.rel.isotropy k j) X ∪ K.skeletonLT (q + 1)) : k ≤ q := by
    by_contra h
    have h1 := hA.rel.charMap_center_mem k j
    have h2 := hA.rel.stabilizer_charMap_center k j
    rcases hq (fun l ↦ h2.ge l.2) with (h3 | h3) | h3
    · exact h1.2 (hA.rel.base_subset_skeletonLT k (.inl h3))
    · exact h3.2 h2
    · exact h1.2 (.inr (K.skeletonLT_mono (by omega) h3))
  obtain ⟨L, hLc, hLG, hL⟩ := hA.rel.exists_extend_of_connected
    (fun k j ↦ P.nonempty _ (hiso k j)) (fun k j i hi ↦ by
      rcases finite_or_infinite (NormalizerQuotient (hA.rel.isotropy k j)) with hW | hW
      · exact P.connected _ (hiso k j) hW i
          (hi.trans_le (hk k j _ (P.dim_le _ (hiso k j) hW)))
      · obtain ⟨q, hq, hY⟩ := P.infinite _ (hiso k j) hW
        exact hY i (hi.trans_le ((hk k j q hq).trans (Nat.le_succ q)))) κ hκ hκG
  exact ⟨⟨⟨L, continuousOn_univ.1 hLc⟩, fun g x ↦ hLG g x (mem_univ x)⟩, hL⟩

omit [IsTopologicalGroup G] in
/-- **Theorem 5.4(a), relative form.** Every `G`-map `A → Y` extends to a `G`-map `X → Y`. -/
theorem exists_extension (κ : X → Y) (hκ : ContinuousOn κ A)
    (hκG : ∀ (g : G), ∀ x ∈ A, κ (g • x) = g • κ x) :
    ∃ f : GMap G X Y, ∀ x ∈ A, f.1 x = κ x := by
  have h : A ∪ isotropyIn (X := X) (∅ : Set (Subgroup G)) = A := union_empty A
  obtain ⟨f, hf⟩ := P.exists_extension_union isClosedFamily_empty κ (by rwa [h]) (by rwa [h])
  exact ⟨f, fun x hx ↦ hf x (.inl hx)⟩

variable [T2Space X] [CompactSpace G]

omit [ContinuousSMul G Y] P in
theorem stabilizer_relativeOrbit (H : Subgroup G) :
    ∀ x ∉ fixedTrace (A ∪ fixedAbove H X) H,
      MulAction.stabilizer (NormalizerQuotient H) x = ⊥ := fun x hx ↦
  CellExtensionAssumptions.stabilizer_closedOrbitComplex H x fun h ↦ hx (.inr h)

omit P in
include K in
/-- **Maps on `X^H` and `G`-maps.** Let `f : X → Y` be a `G`-map and `H` a closed subgroup. A
`W(H)`-map `X^H → Y^H` which agrees with `f^H` on `X^{>H} ∪ A^H` is the restriction of a `G`-map on
`A ∪ X(𝔉) ∪ G X^H`, for the family `𝔉` of the subgroups larger than a conjugate of `H`, which agrees
with `f` on `A ∪ X(𝔉)`; if the assumptions of Theorem 5.4 hold, it is the restriction of a `G`-map
on `X`. -/
theorem exists_gMap_of_weylMap (P : RelativeExtensionAssumptions K Y m) {H : Subgroup G}
    (hHc : IsClosed (H : Set G)) (f : GMap G X Y)
    (ψ : C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y))
    (hψ : ∀ (w : NormalizerQuotient H) x, ψ (w • x) = w • ψ x)
    (hf : EqOn ψ (f.fixed H) (fixedTrace (A ∪ fixedAbove H X) H)) :
    ∃ f' : GMap G X Y, f'.fixed H = ψ ∧
      EqOn f'.1 f.1 (A ∪ isotropyIn (aboveFamily H)) := by
  have hH := notMem_aboveFamily_of_isClosed hHc
  have hH' : ∀ L, H < L → L ∈ aboveFamily H := fun _ ↦ mem_aboveFamily_of_lt
  have hA := K.isSubcomplex_union_isotropyIn (isClosedFamily_aboveFamily (H := H))
  obtain ⟨F, hFc, hFG, hF1, hF2⟩ := exists_glue_fixedPoints_of_invariant (T := Unit) hA.isClosed
    hA.smul_mem (fun x hx h ↦ stabilizer_eq_of_notMem hH' hx fun h' ↦ h (.inr h'))
    (isClosed_fixedPoints_of_subgroup H) (fun p ↦ f.1 p.2) (by fun_prop)
    (fun g _ x _ ↦ f.2 g x) (ψ.comp ⟨Prod.snd, continuous_snd⟩) (fun w _ x ↦ hψ w x)
    fun _ x hx ↦ (congrArg Subtype.val
      (hf ((preimage_union_isotropyIn hH hH' A).le hx))).symm
  rw [← union_isotropyIn_addClass isClosedFamily_aboveFamily hH'] at hFc hFG
  obtain ⟨f', hf'⟩ := P.exists_extension_union (isClosedFamily_aboveFamily.addClass hH')
    (fun x ↦ F ((), x)) (hFc.comp (by fun_prop) fun x hx ↦ ⟨mem_univ _, hx⟩)
    fun g x hx ↦ hFG g () x hx
  refine ⟨f', ContinuousMap.ext fun x ↦ Subtype.ext ?_, fun x hx ↦ ?_⟩
  · refine (hf' x ?_).trans (hF2 () x)
    rw [union_isotropyIn_addClass isClosedFamily_aboveFamily hH']
    exact .inr ⟨1, by rw [inv_one, one_smul]; exact x.2⟩
  · exact (hf' x (hx.imp_right fun h ↦ Or.inl h)).trans (hF1 () x hx)

variable [T2Space G] [FiniteFixedOrbits G] (O : RelativeOrientations A Y m)

/-! ### The classes of maps on one fixed point set -/

/-- **Theorem 5.4(b), relative form.** Let `H` be in `Φ(G, X ∖ A, Y)`, and let
`f₁, f₂ : X^H → Y^H` be `W(H)`-maps which agree on `A^H` and whose restrictions to `X^{>H} ∪ A^H`
are `W(H)`-homotopic relative to `A^H`. Then `(f₁ - f₂)^* O_H = ω_H · β` for some
`β ∈ H^{n(H)}(X^H, A^H; ℤ)`, which is the image of a class in `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. -/
theorem exists_weightedNorm_eq (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    (hA : ∀ w : NormalizerQuotient H.1, MapsTo (translation (MulAction.fixedPoints H.1 X) w)
      (fixedTrace A H.1) (fixedTrace A H.1))
    {f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (hf₂ : ∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x)
    (he : EqOn f₁ f₂ (fixedTrace A H.1))
    (h : I × MulAction.fixedPoints H.1 X → MulAction.fixedPoints H.1 Y)
    (hc : ContinuousOn h (univ ×ˢ fixedTrace (A ∪ fixedAbove H.1 X) H.1))
    (hG : ∀ (w : NormalizerQuotient H.1) t, ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1,
      h (t, w • x) = w • h (t, x))
    (h0 : ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1, h (0, x) = f₁ x)
    (h1 : ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1, h (1, x) = f₂ x)
    (hr : ∀ t, ∀ x ∈ fixedTrace A H.1, h (t, x) = f₁ x) :
    ∃ u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1),
      differenceClass he (O H).generator =
        weightedNorm hA (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)
          (pairToPair (fixedTrace_subset A H.1) (m H + 1) u) :=
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  (relativeOrbitComplex K hHc).exists_weightedNorm_eq_of_homotopy
    (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)) (fixedTrace_subset A H.1)
    (P.cyclicTarget H) (O H) (stabilizer_relativeOrbit H.1) hA hf₁ hf₂ he h hc hG h0 h1 hr

/-- **Theorem 5.4(b) relative to `X^{>H} ∪ A^H`.** Let `H` be in `Φ(G, X ∖ A, Y)`, and let
`f₁, f₂ : X^H → Y^H` be `W(H)`-maps whose restrictions to `X^{>H} ∪ A^H` are `W(H)`-homotopic. Then
`f₁^* O_H - f₂^* O_H = ω_H · j^* u` for some `u ∈ H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` and its image
`j^* u ∈ H^{n(H)}(X^H; ℤ)`. -/
theorem exists_absoluteWeightedNorm_eq_pairToSpace
    (H : relativeWeylSupport A Y (fun H ↦ m H + 1)) [Fintype (NormalizerQuotient H.1)]
    {f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (hf₂ : ∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x)
    (h : I × MulAction.fixedPoints H.1 X → MulAction.fixedPoints H.1 Y)
    (hc : ContinuousOn h (univ ×ˢ fixedTrace (A ∪ fixedAbove H.1 X) H.1))
    (hG : ∀ (w : NormalizerQuotient H.1) t, ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1,
      h (t, w • x) = w • h (t, x))
    (h0 : ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1, h (0, x) = f₁ x)
    (h1 : ∀ x ∈ fixedTrace (A ∪ fixedAbove H.1 X) H.1, h (1, x) = f₂ x) :
    ∃ u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1),
      integralPullback f₁ (m H + 1) (O H).generator -
          integralPullback f₂ (m H + 1) (O H).generator =
        absoluteWeightedNorm (MulAction.fixedPoints H.1 X)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)
            (pairToSpace _ (m H + 1) u) :=
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  (relativeOrbitComplex K hHc).exists_absoluteWeightedNorm_eq_pairToSpace
    (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)) (P.cyclicTarget H) (O H)
    (stabilizer_relativeOrbit H.1) hf₁ hf₂ h hc hG h0 h1

/-- **Theorem 5.4(c), relative form.** Let `H` be in `Φ(G, X ∖ A, Y)`, let `f₂ : X → Y` be a `G`-map
and let `β ∈ H^{n(H)}(X^H, A^H; ℤ)` be the image of a class in `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`.
There is a `G`-map `f₁ : X → Y` which agrees with `f₂` on `A` and on `X^{>H}` and satisfies
`(f₁^H - f₂^H)^* O_H = ω_H · β`. -/
theorem exists_fixedDifference_eq (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    (hA : ∀ w : NormalizerQuotient H.1, MapsTo (translation (MulAction.fixedPoints H.1 X) w)
      (fixedTrace A H.1) (fixedTrace A H.1))
    (f₂ : GMap G X Y)
    (u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1)) :
    ∃ (f₁ : GMap G X Y) (h : EqOn f₁.1 f₂.1 A), EqOn f₁.1 f₂.1 (fixedAbove H.1 X) ∧
      fixedDifference h H.1 (O H).generator =
        weightedNorm hA (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)
          (pairToPair (fixedTrace_subset A H.1) (m H + 1) u) := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  obtain ⟨ψ, hψ, h, hu⟩ :=
    (relativeOrbitComplex K hHc).exists_differenceClass_eq_weightedNorm_pairToPair
      (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2))
      (fixedTrace_subset A H.1) (P.cyclicTarget H) (O H) (stabilizer_relativeOrbit H.1) hA
      (fixedPointsMap_smul f₂.1 f₂.2 H.1) u
  obtain ⟨f₁, rfl, hf₁⟩ := exists_gMap_of_weylMap P hHc f₂ ψ hψ h
  exact ⟨f₁, fun x hx ↦ hf₁ (.inl hx), fun x hx ↦ hf₁
    (.inr (fixedAbove_subset_isotropyIn (fun _ ↦ mem_aboveFamily_of_lt) hx)), hu _⟩

/-- **Theorem 5.4(c), relative form, for maps on `X^H`.** Let `H` be in `Φ(G, X ∖ A, Y)`, let
`f : X^{>H} ∪ A^H → Y^H` be a `W(H)`-map and let `β ∈ H^{n(H)}(X^H, A^H; ℤ)` be the image of a class
in `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. Then `f` has extensions to `W(H)`-maps `f₁, f₂ : X^H → Y^H`
with `(f₁ - f₂)^* O_H = ω_H · β`. -/
theorem exists_pair_weightedNorm (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    (hA : ∀ w : NormalizerQuotient H.1, MapsTo (translation (MulAction.fixedPoints H.1 X) w)
      (fixedTrace A H.1) (fixedTrace A H.1))
    (f : C(fixedTrace (A ∪ fixedAbove H.1 X) H.1, MulAction.fixedPoints H.1 Y))
    (hf : ∀ (w : NormalizerQuotient H.1) (x x' : fixedTrace (A ∪ fixedAbove H.1 X) H.1),
      x'.1 = w • x.1 → f x' = w • f x)
    (u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1)) :
    ∃ (f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y))
      (h : EqOn f₁ f₂ (fixedTrace A H.1)),
      (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) ∧
      (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) ∧
      (∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, f₁ x = f x) ∧
      (∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, f₂ x = f x) ∧
      differenceClass h (O H).generator =
        weightedNorm hA (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)
          (pairToPair (fixedTrace_subset A H.1) (m H + 1) u) := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  have hd := univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)
  obtain ⟨f₂, hf₂, h₂⟩ := (relativeOrbitComplex K hHc).exists_equivariant_extension hd
    (P.cyclicTarget H) (stabilizer_relativeOrbit H.1) f fun w x ↦ hf w x _ rfl
  obtain ⟨f₁, hf₁, h, hu⟩ :=
    (relativeOrbitComplex K hHc).exists_differenceClass_eq_weightedNorm_pairToPair hd
      (fixedTrace_subset A H.1) (P.cyclicTarget H) (O H) (stabilizer_relativeOrbit H.1) hA hf₂ u
  exact ⟨f₁, f₂, h.mono (fixedTrace_subset A H.1), hf₁, hf₂, fun x ↦ (h x.2).trans (h₂ x), h₂,
    hu _⟩

omit [ContinuousSMul G Y] P in
variable (K) in
/-- If the cells of `(X, A)` in `X^{>H}` have dimension less than `n(H)`, every class in
`H^{n(H)}(X^H, A^H; ℤ)` is the image of a class in `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. -/
theorem pairToPair_surjective {H : Subgroup G} (hHc : IsClosed (H : Set G))
    [Finite (NormalizerQuotient H)] {n : ℕ} (hdim : fixedAbove H X ⊆ A ∪ K.skeletonLT (n + 1)) :
    Function.Surjective (pairToPair (fixedTrace_subset A H) (n + 1)) := by
  have := discreteTopology_normalizerQuotient hHc
  have hH := notMem_aboveFamily_of_isClosed hHc
  have hH' : ∀ L, H < L → L ∈ aboveFamily H := fun _ ↦ mem_aboveFamily_of_lt
  have hS := K.isSubcomplex_union_isotropyIn (isClosedFamily_aboveFamily (H := H))
  have hB := preimage_union_isotropyIn hH hH' A
  refine TopComb.pairToPair_surjective (fixedTrace_subset A H)
    ((hS.toRelGCWComplex.closedWeylPair hHc).copy hB.symm rfl) fun x hx ↦ ?_
  refine (hS.toRelGCWComplex.mem_closedWeylPair_skeletonLT hHc (n + 1) x).2 ⟨hB.ge hx, ?_⟩
  rcases hx with hx | hx
  · exact K.base_subset_skeletonLT _ hx
  · exact (hdim hx).elim (fun h ↦ K.base_subset_skeletonLT _ h) id

/-! ### The classes of the pair `(X^H, X^{>H} ∪ A^H)` -/

/-- **The extensions over one orbit type.** Let `H` be in `Φ(G, X ∖ A, Y)`, and let `f₁` be an
extension of a `W(H)`-map `f : X^{>H} ∪ A^H → Y^H` to `X^H`. The `W(H)`-homotopy classes, relative
to `X^{>H} ∪ A^H`, of the equivariant extensions of `f` correspond to the elements of
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; H_{n(H)}(Y^H))`. -/
theorem exists_relativeClasses_equiv (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    {f : C(fixedTrace (A ∪ fixedAbove H.1 X) H.1, MulAction.fixedPoints H.1 Y)}
    {f₁ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (h₁ : ∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, f₁ x = f x) :
    haveI := H.2.2.2
    haveI := discreteTopology_normalizerQuotient (isClosed_of_mem_isotropyTypesOff H.2.1)
    haveI := P.nonempty H H.2.1
    ∃ Φ : EquivariantExtensionClasses (U := MulAction.fixedPoints H.1 X)
          (NormalizerQuotient H.1) f ≃
        (relativeOrbitComplex K (isClosed_of_mem_isotropyTypesOff H.2.1)).cellularCohomology ℤ
          (homologyRep (NormalizerQuotient H.1) ℤ (MulAction.fixedPoints H.1 Y) (m H + 1))
          (m H + 1),
      ∀ g : {g : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y) //
          (∀ (w : NormalizerQuotient H.1) x, g (w • x) = w • g x) ∧
            ∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, g x = f x},
        Φ (Quotient.mk (equivariantExtensionSetoid _ f) g) =
          (relativeOrbitComplex K (isClosed_of_mem_isotropyTypesOff H.2.1)).wholeDifference
            (P.cyclicTarget H) (stabilizer_relativeOrbit H.1) g.2.1 hf₁
              (eqOn_of_extends g.2.2 h₁) := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := H.2.2.2
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  exact (relativeOrbitComplex K hHc).exists_equivariantExtensionClasses_equiv
    (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)) (P.cyclicTarget H)
    (stabilizer_relativeOrbit H.1) hf₁ h₁

/-- **The extensions over one orbit type in ordinary cohomology.** In the situation of
`exists_relativeClasses_equiv` the map `g ↦ (g - f₁)^* O_H` from the classes of the extensions to
`H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` has the image `ω_H · H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)`. It is
injective if and only if the forgetful map
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; H_{n(H)}(Y^H)) → H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` is
injective. -/
theorem exists_relativeClasses_map (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    (hB : ∀ w : NormalizerQuotient H.1, MapsTo (translation (MulAction.fixedPoints H.1 X) w)
      (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (fixedTrace (A ∪ fixedAbove H.1 X) H.1))
    {f : C(fixedTrace (A ∪ fixedAbove H.1 X) H.1, MulAction.fixedPoints H.1 Y)}
    {f₁ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (h₁ : ∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, f₁ x = f x) :
    haveI := discreteTopology_normalizerQuotient (isClosed_of_mem_isotropyTypesOff H.2.1)
    ∃ Θ : EquivariantExtensionClasses (U := MulAction.fixedPoints H.1 X)
          (NormalizerQuotient H.1) f →
        integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1),
      (∀ g : {g : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y) //
          (∀ (w : NormalizerQuotient H.1) x, g (w • x) = w • g x) ∧
            ∀ x : fixedTrace (A ∪ fixedAbove H.1 X) H.1, g x = f x},
        Θ (Quotient.mk (equivariantExtensionSetoid _ f) g) =
          differenceClass (eqOn_of_extends g.2.2 h₁) (O H).generator) ∧
      range Θ = range (weightedNorm hB
        (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1)) ∧
      (Function.Injective Θ ↔ Function.Injective
        ((relativeOrbitComplex K (isClosed_of_mem_isotropyTypesOff H.2.1)).forgetClass
          (univ_subset_relativeOrbitComplex K _ (P.dim_le H H.2.1 H.2.2.2))
          (repEvaluation (NormalizerQuotient H.1) (O H)))) := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  exact (relativeOrbitComplex K hHc).exists_equivariantExtensionClasses_map
    (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)) (P.cyclicTarget H) (O H)
    (stabilizer_relativeOrbit H.1) hf₁ h₁

/-- **The relative form of (5.25) and the printed condition.** The relative form of (5.25) for `H`
holds if and only if the forgetful map from
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H} ∪ A^H; H_{n(H)}(Y^H))` to `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` is
injective and the kernel of `H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ) → H^{n(H)}(X^H, A^H; ℤ)` meets
`ω_H · H^{n(H)}(X^H, X^{>H} ∪ A^H; ℤ)` only in `0`. -/
theorem relativeOrbitInjective_iff_kernel (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    (hB : ∀ w : NormalizerQuotient H.1, MapsTo (translation (MulAction.fixedPoints H.1 X) w)
      (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (fixedTrace (A ∪ fixedAbove H.1 X) H.1)) :
    haveI := discreteTopology_normalizerQuotient (isClosed_of_mem_isotropyTypesOff H.2.1)
    RelativeOrbitInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
        (P.dim_le H H.2.1 H.2.2.2) (O H) ↔
      Function.Injective
        ((relativeOrbitComplex K (isClosed_of_mem_isotropyTypesOff H.2.1)).forgetClass
          (univ_subset_relativeOrbitComplex K _ (P.dim_le H H.2.1 H.2.2.2))
          (repEvaluation (NormalizerQuotient H.1) (O H))) ∧
      ∀ u : integralPairCohomology (fixedTrace (A ∪ fixedAbove H.1 X) H.1) (m H + 1),
        pairToPair (fixedTrace_subset A H.1) (m H + 1) (weightedNorm hB
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) u) = 0 →
        weightedNorm hB (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) u = 0 := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := discreteTopology_normalizerQuotient hHc
  exact (relativeOrbitComplex K hHc).tripleForgetClass_injective_iff
    (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)) (fixedTrace_subset A H.1)
    (P.cyclicTarget H) (O H) (stabilizer_relativeOrbit H.1)

/-! ### Classification -/

/-- **The step of the relative form of Theorem 5.4(d)** for a subgroup `H` in `Φ(G, X ∖ A, Y)`: if
the relative form of (5.25) holds for `H` and `(f₁^H - f₂^H)^* O_H = 0`, a `G`-homotopy on
`A ∪ X(𝔉)` which is constant on `A` extends to one on `A ∪ X(𝔉 ∪ (H))`. -/
theorem exists_isGHomotopyOnSet_addClass (H : relativeWeylSupport A Y (fun H ↦ m H + 1))
    (hinj : RelativeOrbitInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
      (P.dim_le H H.2.1 H.2.2.2) (O H))
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (hH : H.1 ∉ 𝔉) (hH' : ∀ L, H.1 < L → L ∈ 𝔉)
    {f₁ f₂ : GMap G X Y} (he : EqOn f₁.1 f₂.1 A)
    (hd : fixedDifference he H.1 (O H).generator = 0) {h : I × X → Y}
    (hh : IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn 𝔉) h) (hc : ∀ t, ∀ x ∈ A, h (t, x) = f₁.1 x) :
    ∃ h', IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn (addClass 𝔉 H.1)) h' ∧
      ∀ t, ∀ x ∈ A ∪ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := H.2.2.2
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  have hS := K.isSubcomplex_union_isotropyIn h𝔉
  rw [union_isotropyIn_addClass h𝔉 hH']
  refine hh.exists_union_fixedPoints hS.isClosed hS.smul_mem
    (fun x hx h ↦ stabilizer_eq_of_notMem hH' hx fun h' ↦ h (.inr h'))
    (isClosed_fixedPoints_of_subgroup H.1) ?_
  rw [preimage_union_isotropyIn hH hH' A]
  exact fun h' hc' hG h0 h1 hv ↦
    (relativeOrbitComplex K hHc).exists_equivariant_homotopy_of_triple
      (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)) (fixedTrace_subset A H.1)
      (P.cyclicTarget H) (O H) (stabilizer_relativeOrbit H.1) hinj (fixedPointsMap_smul f₁.1 f₁.2 H)
      (fixedPointsMap_smul f₂.1 f₂.2 H) (GMap.eqOn_fixed he H.1) hd h' hc' hG h0 h1
      fun t x hx ↦ Subtype.ext ((hv t x (.inl hx)).trans (hc t x hx))

omit P in
/-- **The step without obstructions**: let `H` be the isotropy group of a point of `X ∖ A`. If the
cells of type `G/H` have dimension at most `q` and `Y^H` is `q`-connected, every `G`-homotopy on
`A ∪ X(𝔉)` extends to one on `A ∪ X(𝔉 ∪ (H))`. -/
theorem _root_.TopComb.exists_isGHomotopyOnSet_addClass_of_connected
    (K : RelGCWComplex.{0, 0} G (univ : Set X) A) {H : Subgroup G} (hHc : IsClosed (H : Set G))
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) {q : ℕ}
    (hdim : MulAction.fixedPoints H X ⊆ A ∪ fixedAbove H X ∪ K.skeletonLT (q + 1))
    (hne : Nonempty (MulAction.fixedPoints H Y))
    (hY : ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    {f₁ f₂ : GMap G X Y} {h : I × X → Y} (hh : IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn 𝔉) h) :
    ∃ h', IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn (addClass 𝔉 H)) h' ∧
      ∀ t, ∀ x ∈ A ∪ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) := by
  have hS := K.isSubcomplex_union_isotropyIn h𝔉
  rw [union_isotropyIn_addClass h𝔉 hH']
  refine hh.exists_union_fixedPoints hS.isClosed hS.smul_mem
    (fun x hx h ↦ stabilizer_eq_of_notMem hH' hx fun h' ↦ h (.inr h'))
    (isClosed_fixedPoints_of_subgroup H) fun h' hc hG h0 h1 _ ↦ ?_
  refine RelGCWComplex.exists_homotopy_of_connected (K := (hS.rel.closedWeylPair hHc).copy rfl rfl)
    (n := q) (fun x _ ↦ (hS.rel.mem_closedWeylPair_skeletonLT hHc _ x).2 ?_)
    (fun u hu ↦ weyl_stabilizer_eq_bot hH' u fun h' ↦ hu (.inr h')) hY
    (fixedPointsMap_smul f₁.1 f₁.2 H) (fixedPointsMap_smul f₂.1 f₂.2 H) h' hc hG h0 h1
  exact (hdim x.2).imp_left (Or.imp_right (fixedAbove_subset_isotropyIn hH' ·))

/-- For an isotropy group `H` of a point of `X ∖ A` that is not in `Φ(G, X ∖ A, Y)` there are no
obstructions: every `G`-homotopy on `A ∪ X(𝔉)` extends to one on `A ∪ X(𝔉 ∪ (H))`. -/
theorem exists_isGHomotopyOnSet_addClass_of_notMem {H : Subgroup G} (hi : H ∈ isotropyTypesOff G A)
    (hs : H ∉ relativeWeylSupport A Y (fun H ↦ m H + 1)) {𝔉 : Set (Subgroup G)}
    (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) {f₁ f₂ : GMap G X Y} {h : I × X → Y}
    (hh : IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn 𝔉) h) :
    ∃ h', IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn (addClass 𝔉 H)) h' ∧
      ∀ t, ∀ x ∈ A ∪ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) := by
  obtain ⟨q, hq, hY⟩ : ∃ q, MulAction.fixedPoints H X ⊆ A ∪ fixedAbove H X ∪ K.skeletonLT (q + 1) ∧
      ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
        Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y) := by
    rcases finite_or_infinite (NormalizerQuotient H) with hf | hf
    · refine ⟨m H + 1, P.dim_le H hi hf, fun k hk y ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · exact P.connected H hi hf k hk' y
      · by_contra hn
        exact hs ⟨hi, ⟨y, not_subsingleton_iff_nontrivial.1 hn⟩, hf⟩
    · exact P.infinite H hi hf
  exact exists_isGHomotopyOnSet_addClass_of_connected K (isClosed_of_mem_isotropyTypesOff hi) h𝔉 hH'
    hq (P.nonempty H hi) hY hh

/-- **Theorem 5.4(d), relative form, sufficiency.** Let `X ∖ A` have finitely many orbit types, let
the relative form of (5.25) hold for all `H` in `Φ(G, X ∖ A, Y)`, and let `f₁, f₂ : X → Y` be
`G`-maps which agree on `A`. If `(f₁^H - f₂^H)^* O_H = 0` in `H^{n(H)}(X^H, A^H; ℤ)` for all `H` in
`Φ(G, X ∖ A, Y)`, then `f₁` and `f₂` are `G`-homotopic relative to `A`. -/
theorem equivariantHomotopicRel_of_fixedDifference
    (hfin : (orbitTypeOf G '' Aᶜ : Set (OrbitType G)).Finite)
    (hinj : ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
      RelativeOrbitInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
        (P.dim_le H H.2.1 H.2.2.2) (O H))
    {f₁ f₂ : GMap G X Y} (he : EqOn f₁.1 f₂.1 A)
    (hd : ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
      fixedDifference he H.1 (O H).generator = 0) :
    EquivariantHomotopicRel G f₁.1 f₂.1 A := by
  let R : Set X → Prop := fun S ↦ ∃ h : I × X → Y, IsGHomotopyOnSet f₁ f₂ S h ∧
    ∀ t, ∀ x ∈ A, h (t, x) = f₁.1 x
  suffices hP : R univ by
    obtain ⟨h, hh, hA⟩ := hP
    have hc : Continuous h := by
      rw [← continuousOn_univ, ← univ_prod_univ]
      exact hh.continuousOn
    exact ⟨{ toFun := h
             continuous_toFun := hc
             map_zero_left := fun x ↦ hh.map_zero x (mem_univ x)
             map_one_left := fun x ↦ hh.map_one x (mem_univ x) },
      fun g t x ↦ hh.map_smul g t x (mem_univ x), hA⟩
  refine isotropyTypesOff_induction (fun g _ hx ↦ K.smul_mem_base g hx)
    (fun H hH ↦ isClosed_of_mem_isotropyTypesOff hH) hfin
    ⟨fun p ↦ f₁.1 p.2, ⟨by fun_prop, fun g _ x _ ↦ f₁.2 g x, fun _ _ ↦ rfl, fun _ h ↦ he h⟩,
      fun _ _ _ ↦ rfl⟩ ?_
  rintro 𝔉 H h𝔉 hi hH hH' ⟨h, hh, hA⟩
  suffices h' : ∃ h', IsGHomotopyOnSet f₁ f₂ (A ∪ isotropyIn (addClass 𝔉 H)) h' ∧
      ∀ t, ∀ x ∈ A ∪ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) by
    obtain ⟨h', h1, h2⟩ := h'
    exact ⟨h', h1, fun t x hx ↦ (h2 t x (.inl hx)).trans (hA t x hx)⟩
  by_cases hs : H ∈ relativeWeylSupport A Y (fun H ↦ m H + 1)
  · exact P.exists_isGHomotopyOnSet_addClass O ⟨H, hs⟩ (hinj ⟨H, hs⟩) h𝔉 hH hH' he (hd ⟨H, hs⟩)
      hh hA
  · exact P.exists_isGHomotopyOnSet_addClass_of_notMem hi hs h𝔉 hH' hh

/-- **Theorem 5.4(d), relative form, classification.** Let `X ∖ A` have finitely many orbit types,
and let the relative form of (5.25) hold for all `H` in `Φ(G, X ∖ A, Y)`. Two `G`-maps
`f₁, f₂ : X → Y` which agree on `A` are `G`-homotopic relative to `A` if and only if
`(f₁^H - f₂^H)^* O_H = 0` in `H^{n(H)}(X^H, A^H; ℤ)` for all `H` in `Φ(G, X ∖ A, Y)`. -/
theorem equivariantHomotopicRel_iff
    (hfin : (orbitTypeOf G '' Aᶜ : Set (OrbitType G)).Finite)
    (hinj : ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
      RelativeOrbitInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
        (P.dim_le H H.2.1 H.2.2.2) (O H))
    {f₁ f₂ : GMap G X Y} (he : EqOn f₁.1 f₂.1 A) :
    EquivariantHomotopicRel G f₁.1 f₂.1 A ↔
      ∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
        fixedDifference he H.1 (O H).generator = 0 :=
  ⟨fun h H ↦ fixedDifference_eq_zero he h H.1 _,
    P.equivariantHomotopicRel_of_fixedDifference O hfin hinj he⟩

/-- **Theorem 5.4(d), relative form, the equivalence for one subgroup.** Suppose that there is a
`G`-map `A → Y`. For `H` in `Φ(G, X ∖ A, Y)` the relative form of the condition (5.25) holds if and
only if any two `W(H)`-maps `f₁, f₂ : X^H → Y^H` which agree on `X^{>H} ∪ A^H` and satisfy
`(f₁ - f₂)^* O_H = 0` in `H^{n(H)}(X^H, A^H; ℤ)` are `W(H)`-homotopic relative to
`X^{>H} ∪ A^H`. -/
theorem relativeOrbitInjective_iff (f : GMap G X Y)
    (H : relativeWeylSupport A Y (fun H ↦ m H + 1)) :
    RelativeOrbitInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
        (P.dim_le H H.2.1 H.2.2.2) (O H) ↔
      ∀ f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y),
        (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) →
        (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) →
        EqOn f₁ f₂ (fixedTrace (A ∪ fixedAbove H.1 X) H.1) →
        (∀ h : EqOn f₁ f₂ (fixedTrace A H.1), differenceClass h (O H).generator = 0) →
        EquivariantHomotopicRel (NormalizerQuotient H.1) f₁ f₂
          (fixedTrace (A ∪ fixedAbove H.1 X) H.1) := by
  have hHc := isClosed_of_mem_isotropyTypesOff H.2.1
  have := H.2.2.2
  have := discreteTopology_normalizerQuotient hHc
  have := P.nonempty H H.2.1
  exact (relativeOrbitComplex K hHc).tripleForgetClass_injective_iff_homotopicRel
    (univ_subset_relativeOrbitComplex K hHc (P.dim_le H H.2.1 H.2.2.2)) (fixedTrace_subset A H.1)
    (P.cyclicTarget H) (O H) (stabilizer_relativeOrbit H.1)
    ⟨f.fixed H.1, fixedPointsMap_smul f.1 f.2 H.1⟩

/-! ### Maps that are homotopic on `A` -/

omit P in
omit [T2Space X] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [IsTopologicalGroup G] in
variable (K) in
include K in
/-- **Homotopies over `A`.** Let the restrictions of the `G`-maps `f₁, f₂ : X → Y` to `A` be
`G`-homotopic. Then `f₁` is `G`-homotopic to a map `f₁'` which agrees with `f₂` on `A`, by an
extension of the given homotopy. -/
theorem _root_.TopComb.exists_homotopic_eqOn_base {f₁ f₂ : GMap G X Y} {h : I × X → Y}
    (hh : IsGHomotopyOnSet f₁ f₂ A h) :
    ∃ (f₁' : GMap G X Y) (F : f₁.1.Homotopy f₁'.1), (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧
      (∀ t, ∀ x ∈ A, F (t, x) = h (t, x)) ∧ EqOn f₁'.1 f₂.1 A := by
  obtain ⟨F, hFc, hFG, hF0, hFA⟩ := K.exists_equivariant_homotopy_extension f₁.1 h
    f₁.1.continuous.continuousOn (fun g x _ ↦ f₁.2 g x) hh.continuousOn hh.map_smul hh.map_zero
  rw [univ_prod_univ, continuousOn_univ] at hFc
  exact ⟨⟨⟨fun x ↦ F (1, x), by fun_prop⟩, fun g x ↦ hFG g 1 x (mem_univ x)⟩,
    { toFun := F
      continuous_toFun := hFc
      map_zero_left := fun x ↦ hF0 x (mem_univ x)
      map_one_left := fun _ ↦ rfl },
    fun g t x ↦ hFG g t x (mem_univ x), hFA, fun x hx ↦ (hFA 1 x hx).trans (hh.map_one x hx)⟩

/-- **Maps that are `G`-homotopic on `A`.** Let the restrictions of the `G`-maps `f₁, f₂ : X → Y`
to `A` be `G`-homotopic by `h`. There is a map `f₁'` which is `G`-homotopic to `f₁` by an extension
of `h` and agrees with `f₂` on `A`. For every `H` and every `v ∈ Hⁿ(Y^H; ℤ)` the class
`(f₁'^H - f₂^H)^* v ∈ Hⁿ(X^H, A^H; ℤ)` is mapped to `(f₁^H)^* v - (f₂^H)^* v`. If the relative form
of (5.25) holds for all `H` in `Φ(G, X ∖ A, Y)` and the classes for `v = O_H` vanish, then `f₁` and
`f₂` are `G`-homotopic. -/
theorem isGHomotopic_of_homotopy {f₁ f₂ : GMap G X Y} {h : I × X → Y}
    (hh : IsGHomotopyOnSet f₁ f₂ A h) :
    ∃ (f₁' : GMap G X Y) (F : f₁.1.Homotopy f₁'.1) (he : EqOn f₁'.1 f₂.1 A),
      (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧ (∀ t, ∀ x ∈ A, F (t, x) = h (t, x)) ∧
      (∀ (H : Subgroup G) (n : ℕ) (v : integralCohomology (MulAction.fixedPoints H Y) n),
        pairToSpace (fixedTrace A H) n (fixedDifference he H v) =
          integralPullback (f₁.fixed H) n v - integralPullback (f₂.fixed H) n v) ∧
      ((orbitTypeOf G '' Aᶜ : Set (OrbitType G)).Finite →
        (∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
          RelativeOrbitInjective K (isClosed_of_mem_isotropyTypesOff H.2.1) H.2.2.2
            (P.dim_le H H.2.1 H.2.2.2) (O H)) →
        (∀ H : relativeWeylSupport A Y (fun H ↦ m H + 1),
          fixedDifference he H.1 (O H).generator = 0) → IsGHomotopic G f₁.1 f₂.1) := by
  obtain ⟨f₁', F, hFG, hFA, he⟩ := exists_homotopic_eqOn_base K hh
  have h1 : IsGHomotopic G f₁.1 f₁'.1 :=
    ⟨F.toContinuousMap, hFG, F.map_zero_left, F.map_one_left⟩
  refine ⟨f₁', F, he, hFG, hFA, fun H n v ↦ ?_, fun hfin hinj hd ↦ h1.trans ?_⟩
  · rw [pairToSpace_fixedDifference]
    refine congrArg (· - _) (LinearMap.congr_fun (integralPullback_eq_of_homotopic ⟨?_⟩ _) _).symm
    exact
      { toFun := fun p ↦ ⟨F (p.1, p.2), fun l ↦ (hFG l p.1 p.2).symm.trans
          (congrArg (fun x ↦ F (p.1, x)) (p.2.2 l))⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x ↦ Subtype.ext (F.map_zero_left x)
        map_one_left := fun x ↦ Subtype.ext (F.map_one_left x) }
  · obtain ⟨F', hG', -⟩ := P.equivariantHomotopicRel_of_fixedDifference O hfin hinj he hd
    exact ⟨F'.toContinuousMap, hG', F'.map_zero_left, F'.map_one_left⟩

end RelativeExtensionAssumptions

/-! ### Subcomplexes of a `G`-complex -/

omit [IsTopologicalGroup G] in
/-- **The assumptions for a subcomplex.** Let `A` be a subcomplex of the `G`-complex `X`. If `X` and
`Y` satisfy the assumptions of Theorem 5.4, the relative complex `(X, A)` satisfies the assumptions
of the relative form. -/
theorem CellExtensionAssumptions.relative {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅}
    {m : Subgroup G → ℕ} (P : CellExtensionAssumptions K Y m) (hA : K.IsSubcomplex A ∅) :
    RelativeExtensionAssumptions hA.rel Y m where
  nonempty H hH := P.nonempty H (isotropyTypesOff_subset A hH)
  dim_le H hH hW x hx := (P.dim_le H (isotropyTypesOff_subset A hH) hW hx).imp
    (fun h ↦ Or.inr h) fun h ↦ Or.inr h
  connected H hH := P.connected H (isotropyTypesOff_subset A hH)
  infinite H hH hW := by
    obtain ⟨q, hq, hY⟩ := P.infinite H (isotropyTypesOff_subset A hH) hW
    exact ⟨q, fun x hx ↦ (hq hx).imp (fun h ↦ Or.inr h) fun h ↦ Or.inr h, hY⟩
  homotopy_equiv H hH := P.homotopy_equiv H (relativeWeylSupport_subset A _ hH)

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [T2Space X]

/-- **The case `A = ∅`.** The relative form of the condition (5.25) for `A = ∅` is the condition
(5.25), if there is a `W(H)`-map `X^H → Y^H`. -/
theorem relativeOrbitInjective_empty_iff (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅)
    {H : Subgroup G} {q : ℕ} (hHc : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H))
    (hdim : MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (q + 2))
    (hdim' : MulAction.fixedPoints H X ⊆ ∅ ∪ fixedAbove H X ∪ K.skeletonLT (q + 2))
    [Nonempty (MulAction.fixedPoints H Y)] (T : CyclicTarget (MulAction.fixedPoints H Y) q)
    (o : CohomologyOrientation (MulAction.fixedPoints H Y) (q + 1))
    (hex : ∃ f : C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
      ∀ (w : NormalizerQuotient H) x, f (w • x) = w • f x) :
    RelativeOrbitInjective K hHc hW hdim' o ↔ OrbitInjective K hHc hW hdim o := by
  have := discreteTopology_normalizerQuotient hHc
  have h1 := (relativeOrbitComplex K hHc).tripleForgetClass_injective_iff_homotopicRel
    (univ_subset_relativeOrbitComplex K hHc hdim') (fixedTrace_subset ∅ H) T o
    (RelativeExtensionAssumptions.stabilizer_relativeOrbit H) hex
  have h2 := (closedOrbitComplex K hHc).absoluteForgetClass_injective_iff_homotopicRel
    (univ_subset_closedOrbitComplex K hHc hdim) T o
    (CellExtensionAssumptions.stabilizer_closedOrbitComplex H) hex
  refine h1.trans (Iff.trans ?_ h2.symm)
  have hB : fixedTrace (∅ ∪ fixedAbove H X) H = (↑) ⁻¹' fixedAbove H X :=
    congrArg (preimage _) (empty_union _)
  rw [hB]
  refine forall_congr' fun f ↦ forall_congr' fun g ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_left ?_
  have he : EqOn f g (fixedTrace ∅ H) := fun _ h ↦ absurd h (notMem_empty _)
  exact ⟨fun h ↦ (differenceClass_empty_eq_zero_iff he _).1 (h he),
    fun h _ ↦ (differenceClass_empty_eq_zero_iff he _).2 h⟩

end TopComb
