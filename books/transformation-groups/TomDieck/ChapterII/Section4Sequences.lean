module

public import TopComb.GCW.HopfTheorem.TopDegree
public import TopComb.GCW.HopfTheorem.OrbitStep

/-!
# Chapter II, Section 4: the primary obstruction and the top cohomology groups

T. tom Dieck, *Transformation Groups*, Section II.4, pp. 122–125, displays (4.1)–(4.4) and
(4.6)–(4.8) and Proposition (4.9). The book works with a compact Lie group `G`; here `G` is a finite
group, so that all groups `WH = NH/H` are finite.

**The primary obstruction.** Let `X` be a `G`-complex, `Y` a `G`-space and `H` a subgroup of `G`.
The Weyl group `WH` acts on `X^H` and `Y^H`, and `(X^H, X^{>H})` is a relative `WH`-complex with
free cells (`TomDieck.weylComplex`), where `X^{>H}` is the set of the points of `X^H` with
isotropy group larger than `H`. If `Y^H` is `(n - 1)`-connected, (4.1), and `f`, `h` are `G`-maps
which agree on `X^{>H}`, the obstruction (4.2) is `TomDieck.primaryObstruction`. The coefficients
`πₙ(Y^H)` are written as `Hₙ(Y^H; ℤ)`, which is the same `WH`-module by the Hurewicz theorem, and
`n ≥ 2` is written as `m + 2`. If the cells of `(X^H, X^{>H})` have dimension at most `n`, (4.3),
the obstruction is zero if and only if `f^H` and `h^H` are `WH`-homotopic relative to `X^{>H}`
(`TomDieck.display_II_4_2`).

**The top cohomology groups.** The hypotheses (4.4) on a relative `W`-complex `(U, B)` and a
`ℤW`-module `M` are `TopComb.TopDegreePair`, with `n = m + 1 ≥ 1`. As `U = Uₙ`, we write the pair
`(U, B)` as the pair `(Uₙ, B)` of the skeletal filtration (`TomDieck.pair_II_4_4`). The chain
groups `Hₙ(Uₙ, Uₙ₋₁)` are the groups of `TopComb.RelGCWComplex.cellularChains`.

In (4.8) we assume that `dim B ≤ n - 2` and that `Hₙ(U; ℤ) ≅ ℤ`. Then `Hₙ(U, B) = Hₙ(U)`, which is
used in the argument on p. 124. Proposition (4.9) needs no further hypothesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TomDieck

open TopComb RelGCWComplex Fundamental

attribute [local instance 2000] ModuleCat.instLinear

section Obstruction

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [ContinuousSMul G X] [ContinuousSMul G Y]

/-- The relative `WH`-complex `(X^H, X^{>H})`. Here `X^{>H}` is written as the set of the points of
`X^H` whose isotropy group is larger than a conjugate of `H` (see `base_weylComplex`). -/
def weylComplex (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (H : Subgroup G) :
    RelGCWComplex.{0, 0} (NormalizerQuotient H) (univ : Set (MulAction.fixedPoints H X))
      ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H)) :=
  (K.isSubcomplex_of_isClosedFamily isClosedFamily_aboveFamily).weylRel H

omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [T2Space X]
  [ContinuousSMul G X] in
/-- The base of `weylComplex` is `X^{>H}`, the set of the points of `X^H` with isotropy group
different from `H`. -/
theorem base_weylComplex (H : Subgroup G) :
    ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set (MulAction.fixedPoints H X)) =
      {x : MulAction.fixedPoints H X | MulAction.stabilizer G (x : X) ≠ H} := by
  have h := isotropyIn_inter_fixedPoints (X := X) (H := H) notMem_aboveFamily
    fun _ ↦ mem_aboveFamily_of_lt
  ext x
  exact ⟨fun hx ↦ (h.le ⟨hx, x.2⟩).2, fun hx ↦ (h.ge ⟨x.2, hx⟩).1⟩

variable (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (H : Subgroup G) {m : ℕ}

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [T2Space X]
  [ContinuousSMul G X] in
/-- The cells of `(X^H, X^{>H})` are free `WH`-cells. -/
theorem free_weylComplex (x : MulAction.fixedPoints H X)
    (_ : x ∈ (univ : Set (MulAction.fixedPoints H X)))
    (hx : x ∉ ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set (MulAction.fixedPoints H X))) :
    MulAction.stabilizer (NormalizerQuotient H) x = ⊥ :=
  weyl_stabilizer_eq_bot (fun _ ↦ mem_aboveFamily_of_lt) x hx

/-- The constant homotopy on `X^{>H}` between maps `f^H` and `h^H` which agree there. -/
def baseConstant (f h : GMap G X Y)
    (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x) :
    ((weylComplex K H).ofWhole (f.fixed H) (fixedPointsMap_smul f.1 f.2 H) (m + 2)).baseMap.Homotopy
      ((weylComplex K H).ofWhole (h.fixed H) (fixedPointsMap_smul h.1 h.2 H) (m + 2)).baseMap where
  toFun p := f.fixed H p.2.1
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left x := Subtype.ext (hfh x.1 x.1.2 ((base_weylComplex H).le x.2))

/-- **The primary obstruction (4.2)** (p. 123)
`γ(f^H, h^H) ∈ 𝔥ⁿ_{WH}(X^H, X^{>H}; πₙ(Y^H))`, `n = m + 2`, for `G`-maps `f`, `h` which agree on
`X^{>H}`, if `Y^H` is nonempty and `(n - 1)`-connected (4.1). -/
def primaryObstruction [Nonempty (MulAction.fixedPoints H Y)]
    (hY : ∀ k < m + 2, ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)) (f h : GMap G X Y)
    (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x) :
    (weylComplex K H).cellularCohomology ℤ
      (homologyRep (NormalizerQuotient H) ℤ (MulAction.fixedPoints H Y) (m + 2)) (m + 2) :=
  SkeletonGMap.gammaBase hY (free_weylComplex H)
    ((weylComplex K H).ofWhole_extendable _ (fixedPointsMap_smul f.1 f.2 H) _)
    ((weylComplex K H).ofWhole_extendable _ (fixedPointsMap_smul h.1 h.2 H) _)
    (baseConstant K H f h hfh) fun w _ x ↦ fixedPointsMap_smul f.1 f.2 H w x.1

/-- **Displays (4.1)–(4.3)** (p. 123) for finite `G` and `n = n(H) = m + 2 ≥ 2`. Let `Y^H` be
nonempty and `(n - 1)`-connected (4.1), and let `X^H` have dimension at most `n` (4.3). For `G`-maps
`f`, `h` which agree on `X^{>H}`, the primary obstruction (4.2) is the only obstruction against a
`WH`-homotopy between `f^H` and `h^H` relative to `X^{>H}`. -/
theorem display_II_4_2 [Nonempty (MulAction.fixedPoints H Y)]
    (hY : ∀ k < m + 2, ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    (hX : MulAction.fixedPoints H X ⊆ K.skeletonLT (m + 3)) (f h : GMap G X Y)
    (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x) :
    primaryObstruction K H hY f h hfh = 0 ↔
      ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
        (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
        (∀ x, F (0, x) = f.fixed H x) ∧ (∀ x, F (1, x) = h.fixed H x) ∧
        ∀ t (x : MulAction.fixedPoints H X), MulAction.stabilizer G (x : X) ≠ H →
          F (t, x) = f.fixed H x := by
  have hd : univ ⊆ (weylComplex K H).skeletonLT (m + 3) :=
    (K.isSubcomplex_of_isClosedFamily isClosedFamily_aboveFamily).univ_subset_weylRel H hX
  refine (SkeletonGMap.gammaBase_zero_iff _ _ _ _ _ _).trans ?_
  constructor
  · rintro ⟨F, hF, hFb⟩
    let j : C(I × MulAction.fixedPoints H X, I × (weylComplex K H).skeletonLT (m + 3)) :=
      ⟨fun p ↦ (p.1, ⟨p.2, hd (mem_univ _)⟩), by fun_prop⟩
    refine ⟨F.toContinuousMap.comp j, fun w t x ↦ hF w t ⟨x, hd (mem_univ _)⟩, fun x ↦ ?_,
      fun x ↦ ?_, fun t x hx ↦ hFb t ⟨x, (base_weylComplex H).ge hx⟩⟩
    · exact F.map_zero_left _
    · exact F.map_one_left _
  · rintro ⟨F, hF, hF0, hF1, hFb⟩
    refine ⟨⟨F.comp ⟨fun p ↦ (p.1, p.2.1), by fun_prop⟩, fun x ↦ hF0 x.1, fun x ↦ hF1 x.1⟩,
      fun w t x ↦ hF w t x.1, fun t x ↦ hFb t x.1 ((base_weylComplex H).le x.2)⟩

end Obstruction

section TopDegree

variable {W U : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]
  [TopologicalSpace U] [T2Space U] [MulAction W U] [ContinuousSMul W U] {B : Set U}
  {K : RelGCWComplex.{0, 0} W (univ : Set U) B} {M : Rep.{0} ℤ W} {m : ℕ}

/-- If `dim U ≤ n = m + 1`, the inclusion of the pair `(Uₙ, B)` into `(U, B)` is an
isomorphism. -/
theorem pair_II_4_4 (hU : (univ : Set U) ⊆ K.skeletonLT (m + 2)) :
    letI := K.toRelCWComplex
    IsIso (skeletonBasePairToComplex (univ : Set U) (m + 1)) := by
  let := K.toRelCWComplex
  apply isIso_skeletonBasePairToComplex
  rw [K.coe_skeletonLT_toRelCWComplex]
  exact hU

section Sequences

variable (K M) [IsEmpty (K.cell (m + 2))]

/-- **Display (4.6), first sequence** (p. 124), for a relative complex without `(n + 1)`-cells,
`n = m + 1`: the sequence
`Hom_W(Hₙ₋₁(Uₙ₋₁, Uₙ₋₂), M) → Hom_W(Hₙ(Uₙ, Uₙ₋₁), M) → 𝔥ⁿ_W(U, B; M) → 0` is exact. -/
theorem display_II_4_6_equivariant : Function.Surjective (K.topClass M m) ∧
    ∀ φ, K.topClass M m φ = 0 ↔
      ∃ b : (K.cellularChains ℤ).X m ⟶ M, (K.cellularChains ℤ).d (m + 1) m ≫ b = φ :=
  ⟨K.topClass_surjective M m, K.topClass_eq_zero_iff M m⟩

omit [IsEmpty (K.cell (m + 2))] in
/-- **Display (4.6), second sequence** (p. 124): the sequence
`Hom(Hₙ₋₁(Uₙ₋₁, Uₙ₋₂), M) → Hom(Hₙ(Uₙ, Uₙ₋₁), M) → Hⁿ(Uₙ, B; M) → 0` is exact. -/
theorem display_II_4_6_ordinary :
    letI := K.toRelCWComplex
    Function.Surjective (onSkeletonHom (univ : Set U) Z (ModuleCat.of ℤ M) m) ∧
      ∀ a, onSkeletonHom (univ : Set U) Z (ModuleCat.of ℤ M) m a = 0 ↔
        ∃ b : cellularChainGroup (univ : Set U) Z m ⟶ ModuleCat.of ℤ M,
          cellularDifferential (univ : Set U) Z m ≫ b = a := by
  let := K.toRelCWComplex
  exact ⟨onSkeleton_surjective _ Z _ m, onSkeletonHom_eq_zero_iff _ Z _ m⟩

/-- **The map `t`** (p. 123) forgets the equivariance of a cochain. -/
theorem forget_II_4_6 (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    letI := K.toRelCWComplex
    K.topForget m (𝟙 (ModuleCat.of ℤ M)) (K.topClass M m φ) =
      onSkeletonHom (univ : Set U) Z (ModuleCat.of ℤ M) m (K.forgetCochain φ) := by
  let := K.toRelCWComplex
  rw [K.topForget_topClass, Category.comp_id]

/-- **The map `N` after (4.6)** (p. 124). The norm of cochains induces a map
`N : Hⁿ(U, B; M) → 𝔥ⁿ_W(U, B; M)`; if the `n`-cells are free, it is surjective; and `N t` is the
multiplication by `|W|`. -/
theorem norm_II_4_6 [Fintype W] (hfree : ∀ j, K.isotropy (m + 1) j = ⊥) :
    letI := K.toRelCWComplex
    (∀ a, K.topNorm M m (onSkeletonHom (univ : Set U) Z (ModuleCat.of ℤ M) m a) =
        K.topClass M m (K.cochainNorm a)) ∧
      Function.Surjective (K.topNorm M m) ∧
      ∀ v, K.topNorm M m (K.topForget m (𝟙 (ModuleCat.of ℤ M)) v) = Fintype.card W • v :=
  ⟨K.topNorm_onSkeletonHom M m, K.topNorm_surjective M m hfree, K.topNorm_topForget M m⟩

omit [IsEmpty (K.cell (m + 2))] in
/-- **Display (4.7)** (p. 124), `n = m + 1`: the sequence
`0 → Hₙ(Uₙ, B) → Hₙ(Uₙ, Uₙ₋₁) → Hₙ₋₁(Uₙ₋₁, Uₙ₋₂)` is exact. -/
theorem display_II_4_7 :
    letI := K.toRelCWComplex
    Function.Injective ((skeletonBasePair (univ : Set U) (m + 1)).singularHomologyMap
        (skeletonBasePairToSkeletonPair (univ : Set U) (m + 1)) Z (m + 1)).hom ∧
      ∀ x : (cellularChainGroup (univ : Set U) Z (m + 1) : ModuleCat.{0} ℤ),
        (cellularDifferential (univ : Set U) Z m).hom x = 0 ↔
          ∃ y, ((skeletonBasePair (univ : Set U) (m + 1)).singularHomologyMap
            (skeletonBasePairToSkeletonPair (univ : Set U) (m + 1)) Z (m + 1)).hom y = x := by
  let := K.toRelCWComplex
  exact ⟨injective_basePair_to_skeletonPair _ Z (m + 1),
    range_eq_ker_cellularDifferential _ Z m⟩

end Sequences

variable [Fintype W] {K₀ : RelGCWComplex.{0, 0} W (univ : Set U) ∅}

/-- **Display (4.8)** (p. 124), `n = m + 1`. Let `(U, B)` satisfy (4.4), `dim B ≤ n - 2` and
`Hₙ(U; ℤ) ≅ ℤ`. An equivariant cochain `φ : Hₙ(Uₙ, Uₙ₋₁) → M` vanishes on `Hₙ(U, B)` if and only
if it is the coboundary of an equivariant cochain: the sequence (4.8) is exact at
`Hom_W(Hₙ(Uₙ, Uₙ₋₁), M)`. -/
theorem display_II_4_8 (hB : K₀.IsSubcomplex B ∅) (P : TopDegreePair hB.rel M m)
    (hdim : B ⊆ K₀.skeletonLT m) (hU : homology Z (TopCat.of U) (m + 1) ≅ Z)
    (φ : (hB.rel.cellularChains ℤ).X (m + 1) ⟶ M) :
    letI := hB.rel.toRelCWComplex
    (skeletonBasePair (univ : Set U) (m + 1)).singularHomologyMap
        (skeletonBasePairToSkeletonPair (univ : Set U) (m + 1)) Z (m + 1) ≫
          hB.rel.forgetCochain φ = 0 ↔
      ∃ b : (hB.rel.cellularChains ℤ).X m ⟶ M, (hB.rel.cellularChains ℤ).d (m + 1) m ≫ b = φ := by
  let := hB.rel.toRelCWComplex
  constructor
  · exact P.exists_boundary_of_comp_eq_zero
      (hB.isZero_integralCohomology_of_subset hdim le_rfl) hU φ
  · rintro ⟨b, rfl⟩
    rw [hB.rel.forgetCochain_d, ← Category.assoc]
    refine Eq.trans (congrArg (· ≫ hB.rel.forgetCochain b) ?_) zero_comp
    refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
    exact (range_eq_ker_cellularDifferential (univ : Set U) Z m _).2 ⟨y, rfl⟩

/-- **The injective map `j`** after (4.8) (p. 124): under the same hypotheses, a class in
`𝔥ⁿ_W(U, B; M)` is zero if a representing cochain vanishes on `Hₙ(U, B)`. -/
theorem injective_II_4_8 (hB : K₀.IsSubcomplex B ∅) (P : TopDegreePair hB.rel M m)
    (hdim : B ⊆ K₀.skeletonLT m) (hU : homology Z (TopCat.of U) (m + 1) ≅ Z)
    (φ : (hB.rel.cellularChains ℤ).X (m + 1) ⟶ M) :
    letI := hB.rel.toRelCWComplex
    haveI := P.isEmpty_cell
    (skeletonBasePair (univ : Set U) (m + 1)).singularHomologyMap
        (skeletonBasePairToSkeletonPair (univ : Set U) (m + 1)) Z (m + 1) ≫
          hB.rel.forgetCochain φ = 0 ↔ hB.rel.topClass M m φ = 0 := by
  have := P.isEmpty_cell
  exact (display_II_4_8 hB P hdim hU φ).trans (hB.rel.topClass_eq_zero_iff M m φ).symm

/-- **Proposition (4.9)(i)** (p. 125). Let `(U, B)` satisfy (4.4). If `dim B ≤ n - 1`, the image of
`𝔥ⁿ_W(U, B; M) → Hⁿ(U, B; M) → Hⁿ(U; M) ≅ ℤ` consists of the multiples of `|W|`. The group `M` is
identified with `ℤ`, so that the target is `Hⁿ(U; ℤ)`, with the chosen generator `z(U)`. -/
theorem proposition_II_4_9_i (hB : K₀.IsSubcomplex B ∅) (P : TopDegreePair hB.rel M m)
    (hdim : B ⊆ K₀.skeletonLT (m + 1)) :
    P.absolute.range =
      AddSubgroup.zmultiples ((Fintype.card W : ℤ) • P.orientation.generator) :=
  P.range_absolute (hB.isZero_integralCohomology_of_subset hdim le_rfl)

/-- **Proposition (4.9)(ii)** (p. 125). Let `(U, B)` satisfy (4.4). If `dim B ≤ n - 2`, the groups
`𝔥ⁿ_W(U, B; M)` and `Hⁿ(U, B; M)` are isomorphic to `ℤ`. -/
theorem proposition_II_4_9_ii (hB : K₀.IsSubcomplex B ∅) (P : TopDegreePair hB.rel M m)
    (hdim : B ⊆ K₀.skeletonLT m) :
    letI := hB.rel.toRelCWComplex
    Nonempty (hB.rel.cellularCohomology ℤ M (m + 1) ≃+ ℤ) ∧
      Nonempty ((skeletonBasePair (univ : Set U) (m + 1)).singularCohomology Z ℤ
        (ModuleCat.of ℤ M) (m + 1) ≃+ ℤ) := by
  let := hB.rel.toRelCWComplex
  have h1 := hB.isZero_integralCohomology_of_subset hdim le_rfl
  have h2 := hB.isZero_integralCohomology_of_subset hdim m.le_succ
  obtain ⟨e⟩ := nonempty_coefficientEquiv (univ : Set U) Z (ModuleCat.of ℤ M) m P.coefficient
  exact ⟨P.nonempty_equiv h1 h2, ⟨(e.trans (AddEquiv.ofBijective P.toAbsolute
    (P.toAbsolute_bijective h1 h2))).trans P.orientation.toAddEquiv⟩⟩

end TopDegree

end TomDieck
