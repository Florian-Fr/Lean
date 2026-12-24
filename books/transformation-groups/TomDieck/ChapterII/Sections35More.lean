module

public import TomDieck.ChapterII.Section5Circle
public import TopComb.EquivariantHopf.CircleTargets.FundamentalClass
public import TopComb.EquivariantHopf.SimpleTargets.ObstructionCochain
public import TopComb.EquivariantHopf.RepresentationSpheres.KernelSummands
public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.Basic

/-!
# Chapter II, Sections 3 and 5: further results

T. tom Dieck, *Transformation Groups*, pp. 114–121 and 139. The obstruction theory of Section
II.3 for a discrete group `G` and all degrees `n ≥ 1`. The files `Section3.lean`,
`Section3Realization.lean` and `Section3Fundamental.lean` treat `n ≥ 2`.

**Targets.** `TopComb.HurewiczTarget Y n` collects the properties of the target `Y` which are used
with the coefficients `Hₙ(Y; ℤ)`. By `target_II_3_general` and `target_II_3_one` it holds for
`(n - 1)`-connected spaces if `n ≥ 2`, and for path connected spaces with commutative fundamental
group if `n = 1`. These are the path connected `1`-simple spaces (`target_II_3_one_simple`), so that
for `n = 1` there is no restriction in comparison with the book. By the Hurewicz theorem
`Hₙ(Y; ℤ)` is isomorphic to `πₙ(Y)`.

**`n`-simple targets, `n ≥ 2`.** For path connected `n`-simple spaces without a hypothesis on the
homotopy groups below dimension `n` the coefficients are `πₙ(Y)` itself, and the obstruction cochain
is defined by the classes in `[Sⁿ, Y]` of the attaching maps. Display II(3.11) with exactness and
naturality and Lemma II(3.12) are proved in this generality (`display_II_3_11_simple_exact`,
`lemma_II_3_12_simple`). The results from (3.15) on assume in the book that `Y` is
`(n - 1)`-connected.

**Exercise II(5.19), 1.** The "if" part is `exercise_II_5_19_1_if` in `Section5Circle.lean`. Here
the "only if" part is proved, for complex representations as there, and both parts together.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TopComb TopComb.RelGCWComplex unitInterval TauCeti
open TopComb.RelGCWComplex.SkeletonGMap TopComb.Fundamental

attribute [local instance 2000] ModuleCat.instLinear

section Targets

variable {Y : Type} [TopologicalSpace Y]

/-- **Targets for `n ≥ 2`** (p. 119): the `(n - 1)`-connected spaces. -/
theorem target_II_3_general {n : ℕ} (hn : 2 ≤ n)
    (hY : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) : HurewiczTarget Y n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact .of_connected hY

/-- **Targets for `n = 1`** (p. 119): path connected spaces with commutative fundamental group. -/
theorem target_II_3_one [PathConnectedSpace Y]
    (hc : ∀ (y : Y) (a b : FundamentalGroup Y y), a * b = b * a) : HurewiczTarget Y 1 :=
  .one hc

/-- For `n = 1` the targets are all path connected `1`-simple spaces (p. 114). -/
theorem target_II_3_one_simple [PathConnectedSpace Y] (hY : TopologicalSpace.IsNSimple 1 Y) :
    HurewiczTarget Y 1 :=
  .one fun y ↦ TopologicalSpace.isNSimpleAt_one_iff_mul_comm.1 (hY y)

end Targets

section SimpleTargets

open SimpleTarget

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {m : ℕ} (hY : TopologicalSpace.IsNSimple (m + 2) Y) (y₀ : Y)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- **The coefficients `πₙ(Y)`** (p. 114) of a path connected `n`-simple `G`-space, `n = m + 2`: an
element `g` acts on the free homotopy classes of maps `Sⁿ → Y` by composition with the translation.
The bijection of `[Sⁿ, Y]` with `πₙ(Y, y₀)` is `TopComb.SimpleTarget.sphereValue`. -/
theorem coefficients_II_3_simple (g : G) (x) :
    (homotopyRep G hY y₀).ρ g (Additive.ofMul (sphereValue hY y₀ x)) =
      Additive.ofMul (sphereValue hY y₀ (.mapRight (translation g) x)) :=
  homotopyRep_ρ_sphereValue G hY y₀ g x

/-- **Display II(3.11)** (pp. 115–116), for a path connected `n`-simple `Y`, `n = m + 2`: the
obstruction cochain `c^{n+1}(h) : Hₙ₊₁(Xₙ₊₁, Xₙ) → πₙ(Y)` of a `G`-map `h : Xₙ → Y` takes on the
basis vector of a cell the class of `h` composed with the attaching map `Sⁿ → Xₙ`. -/
theorem display_II_3_11_simple (h : SkeletonGMap K (Y := Y) (m + 2)) (i : K.OrdCell (m + 3)) :
    (K.simpleObstructionCochain hY y₀ h).hom (K.cellularBasis ℤ (m + 3) i) =
      Additive.ofMul (sphereValue hY y₀ (.mk (h.attach i))) :=
  K.simpleObstructionCochain_basis hY y₀ h i

/-- **Display II(3.11), exactness** (pp. 115–116), for a path connected `n`-simple `Y`, `n = m + 2`,
and free `(n + 1)`-cells: `h : Xₙ → Y` extends to a `G`-map `Xₙ₊₁ → Y` if and only if
`c^{n+1}(h) = 0`. -/
theorem display_II_3_11_simple_exact (hfree : ∀ j, K.isotropy (m + 3) j = ⊥)
    (h : SkeletonGMap K (Y := Y) (m + 2)) :
    K.simpleObstructionCochain hY y₀ h = 0 ↔ ∃ h' : SkeletonGMap K (Y := Y) (m + 3),
      ∀ x : K.skeletonLT (m + 3),
        h'.toFun ⟨x.1, K.skeletonLT_subset_succ (m + 3) x.2⟩ = h.toFun x :=
  K.simpleObstructionCochain_eq_zero_iff_exists_extend hY y₀ hfree h

/-- **Display II(3.11)** (p. 115): `c^{n+1}` is defined on homotopy classes of maps `Xₙ → Y`. -/
theorem display_II_3_11_simple_homotopy {h h' : SkeletonGMap K (Y := Y) (m + 2)}
    (hh : h.toFun.Homotopic h'.toFun) :
    K.simpleObstructionCochain hY y₀ h = K.simpleObstructionCochain hY y₀ h' :=
  K.simpleObstructionCochain_congr hY y₀ hh

/-- **Display II(3.11), naturality** (p. 116), in `Y`: `c^{n+1}(k h) = k_* c^{n+1}(h)`, where `k_*`
is the composition with `k` on `[Sⁿ, Y]` (`TopComb.SimpleTarget.valueMap_sphereValue`). -/
theorem display_II_3_11_simple_naturality {Y' : Type} [TopologicalSpace Y'] [PathConnectedSpace Y']
    [MulAction G Y'] [ContinuousConstSMul G Y'] (hY' : TopologicalSpace.IsNSimple (m + 2) Y')
    (y₁ : Y') (h : SkeletonGMap K (Y := Y) (m + 2)) (k : C(Y, Y'))
    (hk : ∀ (g : G) y, k (g • y) = g • k y) (x : (K.cellularChains ℤ).X (m + 3)) :
    (K.simpleObstructionCochain hY' y₁ (SkeletonGMap.postcomp K h k hk)).hom x =
      valueMap y₀ hY' y₁ k ((K.simpleObstructionCochain hY y₀ h).hom x) :=
  K.simpleObstructionCochain_comp hY y₀ hY' y₁ h k hk x

/-- **Display II(3.11), naturality** (p. 116), in the complex: for a cellular `G`-map
`f : (X', A') → (X, A)`, `c^{n+1}(h f) = c^{n+1}(h) ∘ f_♯`. -/
theorem display_II_3_11_simple_naturality_complex {X' : Type} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (h : SkeletonGMap K (Y := Y) (m + 2)) (f : CellularGMap K' K) :
    K'.simpleObstructionCochain hY y₀ (h.precomp f) =
      (cellularChainsMap ℤ f).f (m + 3) ≫ K.simpleObstructionCochain hY y₀ h :=
  K.simpleObstructionCochain_precomp hY y₀ h f

/-- **Lemma II(3.12)** (p. 116), for a path connected `n`-simple `Y`, `n = m + 2`: the obstruction
cochain is a cocycle of `C_G(X, A; πₙ Y)`. -/
theorem lemma_II_3_12_simple (h : SkeletonGMap K (Y := Y) (m + 2)) :
    (K.cellularCochains ℤ (homotopyRep G hY y₀)).d (m + 3) (m + 4)
      (K.simpleObstructionCochain hY y₀ h) = 0 :=
  K.simpleObstructionCochain_mem_cycles hY y₀ h

end SimpleTargets

section Obstruction

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n m : ℕ}

/-- **Display II(3.11), exactness** (pp. 115–116), for `n ≥ 1`. If the `(n + 1)`-cells are free, a
`G`-map `h : Xₙ → Y` extends over `Xₙ₊₁` if and only if `c^{n+1}(h) = 0`. -/
theorem display_II_3_11_general (hY : HurewiczTarget Y n) (hs : ∀ j, K.isotropy (n + 1) j = ⊥)
    (h : SkeletonGMap K (Y := Y) n) :
    K.obstructionCochain ℤ h = 0 ↔ ∃ h' : SkeletonGMap K (Y := Y) (n + 1),
      ∀ x : K.skeletonLT (n + 1),
        h'.toFun ⟨x.1, K.skeletonLT_subset_succ (n + 1) x.2⟩ = h.toFun x :=
  hY.exists_extend_iff hs h

variable [Nonempty Y]

/-- **Theorem II(3.10)** for `n = m + 1 ≥ 1`. In the image of `[Xₙ, Y]_G → [Xₙ₋₁, Y]_G` the elements
with obstruction zero are the restrictions of elements of `[Xₙ₊₁, Y]_G`. -/
theorem theorem_II_3_10_general (hY : HurewiczTarget Y (m + 1))
    (hs : ∀ j, K.isotropy (m + 2) j = ⊥) (hn : ∀ j, K.isotropy (m + 1) j = ⊥)
    (q : Set.range (K.skeletalRestriction Y m)) :
    K.obstructionOnRange Y m q = 0 ↔ q ∈ Set.range (K.restrictionToRange Y m) :=
  hY.obstructionOnRange_exact hs hn q

/-- **Proposition II(3.13)(iv)** for `n ≥ 1`. Every cochain is the difference of the given map `a`
and a map which agrees with `b` on `Xₙ₋₁`, with respect to the given homotopy on `Xₙ₋₁`. -/
theorem proposition_II_3_13_general (hY : HurewiczTarget Y n) (hn : ∀ j, K.isotropy n j = ⊥)
    {a b : SkeletonGMap K (Y := Y) n} (k : a.BelowHomotopy b)
    (c : (K.cellularChains ℤ).X n ⟶ homologyRep G ℤ Y n) :
    ∃ b' : SkeletonGMap K (Y := Y) n, b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.difference ℤ = c :=
  hY.realize_difference hn k c

variable (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)

/-- **The primary obstruction, p. 119**, for `n ≥ 1`. A `G`-map `f : A → Y` extends over `Xₙ₊₁` if
and only if `γ[f] = 0`. -/
theorem primary_II_3_general (hY : HurewiczTarget Y n) (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    K.primaryObstruction hfree hY.connected ℤ f hf = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (n + 1), b.baseMap = f :=
  hY.primaryObstruction_exact hfree f hf

variable {a b : SkeletonGMap K (Y := Y) (m + 1)}

include hfree in
/-- **Proposition II(3.16)** for `n = m + 1 ≥ 1`: the class `γ(f₀, k, f₁)` depends only on the
homotopy `k` on `A`, and it vanishes if and only if `k` extends to a homotopy on `Xₙ`. -/
theorem proposition_II_3_16_general (hY : HurewiczTarget Y (m + 1)) (ha : a.Extendable)
    (hb : b.Extendable) (k : a.BelowHomotopy b) :
    (∀ l : a.BelowHomotopy b, (∀ t x, k.atBase t x = l.atBase t x) →
      k.gammaExtended ha hb = l.gammaExtended ha hb) ∧
    (k.gammaExtended ha hb = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x) :=
  ⟨fun l h ↦ hY.gammaExtended_eq_of_eqOnBase hfree k l ha hb h,
    hY.gammaExtended_zero_iff hfree k ha hb⟩

include hfree in
/-- **Proposition II(3.16)(iv)** for `n = m + 1 ≥ 1`: every class is the class `γ(f₀, k, f₁)` for a
suitable map `f₁` with the given restriction to `Xₙ₋₁`. -/
theorem proposition_II_3_16_iv_general (hY : HurewiczTarget Y (m + 1)) (k : a.BelowHomotopy b)
    (ha : a.Extendable) (v : K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 1)) (m + 1)) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 1), b'.EqOnBelow b ∧
      ∃ (k' : a.BelowHomotopy b') (hb' : b'.Extendable),
        (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.gammaExtended ha hb' = v :=
  hY.realize_gammaExtended hfree k ha v

/-- **Theorem II(3.17)** for `n = m + 1 ≥ 1`. The assignment `[f] ↦ γ(f₀, f)` is a bijection from
the homotopy classes relative to `A` of the extendable maps `f : Xₙ → Y` with `f | A = f₀ | A` to
`𝔥ⁿ_G(X, A; Hₙ(Y; ℤ))`. If `X = Xₙ`, all maps are extendable. -/
theorem theorem_II_3_17_general (hY : HurewiczTarget Y (m + 1)) (ha : a.Extendable) :
    ∃ Φ : a.ExtendableClasses ≃ K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 1)) (m + 1),
      ∀ b : {b : SkeletonGMap K (Y := Y) (m + 1) // b.baseMap = a.baseMap ∧ b.Extendable},
        Φ (Quotient.mk a.extendableSetoid b) =
          hY.relativeDifference hfree ha b.2.2 b.2.1.symm :=
  hY.exists_classification hfree ha

variable (K) {M : ModuleCat.{0} ℤ}

/-- **Proposition II(3.18)** for `n = m + 1 ≥ 1`. Let `ι(Y)` in `Hⁿ(Y; M)` be the class with
evaluation `e : Hₙ(Y; ℤ) → M`. After forgetting the action, the primary obstruction of `f : A → Y`
is `δ f^* ι(Y)`. For `e` the inverse of the Hurewicz isomorphism this is the statement of the
book. -/
theorem proposition_II_3_18_general (hY : HurewiczTarget Y (m + 1))
    (e : homology Z (TopCat.of Y) (m + 1) ⟶ M) (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    letI := K.toRelCWComplex
    K.singularComparison (M := homologyRep G ℤ Y (m + 1)) e m
        (K.primaryObstruction hfree hY.connected ℤ f hf) =
      (complexBasePair C).singularCohomologyδ Z ℤ M (m + 1) (m + 2) rfl
        (TopCat.singularCohomologyMap (K.baseTop f) (m + 1)
          (classOf (R := Z) (T := TopCat.of Y) (n := m + 1) e)) :=
  hY.primaryObstruction_eq_δ K e hfree f hf

end Obstruction

section Degree

open Topology

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [TopologicalSpace Y] [Nonempty Y] {m : ℕ}

/-- **Display II(3.20), general coefficients**, for `n = m + 1 ≥ 1`. On a CW complex `X` of
dimension at most `n`, two maps `f, g : X → Y` are homotopic if and only if
`f^* ι(Y) = g^* ι(Y)`. -/
theorem display_II_3_20_fundamental_general (hY : HurewiczTarget Y (m + 1))
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (Set.univ : Set X) ((m + 2 : ℕ) : ℕ∞) : Set X))
    {M : ModuleCat.{0} ℤ} (e : homology Z (TopCat.of Y) (m + 1) ≅ M) (f g : C(X, Y)) :
    f.Homotopic g ↔
      TopCat.singularCohomologyMap (TopCat.ofHom f) (m + 1)
          (classOf (R := Z) (T := TopCat.of Y) (n := m + 1) e.hom) =
        TopCat.singularCohomologyMap (TopCat.ofHom g) (m + 1)
          (classOf (R := Z) (T := TopCat.of Y) (n := m + 1) e.hom) :=
  hY.homotopic_iff_pull hX e f g

/-- **Display II(3.20)** for `n = m + 1 ≥ 1`. Let `X` be a CW complex of dimension at most `n` and
`Y` an `(n - 1)`-connected space with `πₙ(Y) ≅ ℤ`. For a generator `z(Y)` of `Hⁿ(Y; ℤ)`, two maps
`f, g : X → Y` are homotopic if and only if `f^* z(Y) = g^* z(Y)`. -/
theorem display_II_3_20_general
    (hY : ∀ k < m + 1, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (hc : ∀ y : Y, Nonempty (HomotopyGroup (Fin (m + 1)) Y y ≃* Multiplicative ℤ))
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (Set.univ : Set X) ((m + 2 : ℕ) : ℕ∞) : Set X))
    (oY : CohomologyOrientation Y (m + 1)) (f g : C(X, Y)) :
    f.Homotopic g ↔ integralPullback f (m + 1) oY.generator =
      integralPullback g (m + 1) oY.generator :=
  (CyclicTarget.of_homotopy hY hc).homotopic_iff_integralPullback hX oY f g

/-- **The degree on p. 121** for `n = m + 1 ≥ 1` and oriented `X`: two maps `f, g : X → Y` are
homotopic if and only if `d(f) = d(g)`. -/
theorem display_II_3_20_degree_general
    (hY : ∀ k < m + 1, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (hc : ∀ y : Y, Nonempty (HomotopyGroup (Fin (m + 1)) Y y ≃* Multiplicative ℤ))
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (Set.univ : Set X) ((m + 2 : ℕ) : ℕ∞) : Set X))
    (oX : CohomologyOrientation X (m + 1)) (oY : CohomologyOrientation Y (m + 1)) (f g : C(X, Y)) :
    f.Homotopic g ↔ mapDegree oX oY f = mapDegree oX oY g :=
  display_II_3_20_general hY hc hX oY f g |>.trans oX.injective.eq_iff.symm

end Degree

/-! ### Exercise II(5.19), 1 -/

section Exercise

open TopComb.UnitaryRep

variable {G : Type} [CommGroup G] [Finite G] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : G →* (V ≃ₗᵢ[ℂ] V)} {τ : G →* (W ≃ₗᵢ[ℂ] W)}

/-- **Exercise II(5.19), 1** (p. 139), the "only if" part. Let `G` be a finite abelian group. If
`S V` and `S W` are `G`-homotopy equivalent, then `S V(H)` and `S W(H)` are `G`-homotopy equivalent,
for all subgroups `H`, where `V(H)` is the direct summand of `V` which contains the irreducible
submodules with kernel `H`. -/
theorem exercise_II_5_19_1_only_if
    (h : ∃ f : C(Sphere ρ, Sphere τ), MilnorJoin.IsEquivariantHomotopyEquiv G f) (H : Subgroup G) :
    ∃ f : C(partSphere ρ (kernelPart ρ H) (map_mem_kernelPart H),
      partSphere τ (kernelPart τ H) (map_mem_kernelPart H)),
      MilnorJoin.IsEquivariantHomotopyEquiv G f :=
  exists_isEquivariantHomotopyEquiv_iff.2
    (gHomotopyEquivalent_kernelPart (exists_isEquivariantHomotopyEquiv_iff.1 h) H)

/-- **Exercise II(5.19), 1** (p. 139). Let `G` be a finite abelian group. The unit spheres `S V` and
`S W` are `G`-homotopy equivalent if and only if for each `H` such that `G / H` is cyclic, the
spheres `S V(H)` and `S W(H)` are `G`-homotopy equivalent. -/
theorem exercise_II_5_19_1 :
    (∃ f : C(Sphere ρ, Sphere τ), MilnorJoin.IsEquivariantHomotopyEquiv G f) ↔
      ∀ H : Subgroup G, IsCyclic (G ⧸ H) →
        ∃ f : C(partSphere ρ (kernelPart ρ H) (map_mem_kernelPart H),
          partSphere τ (kernelPart τ H) (map_mem_kernelPart H)),
          MilnorJoin.IsEquivariantHomotopyEquiv G f :=
  ⟨fun h H _ ↦ exercise_II_5_19_1_only_if h H, exercise_II_5_19_1_if⟩

end Exercise

end TomDieck
