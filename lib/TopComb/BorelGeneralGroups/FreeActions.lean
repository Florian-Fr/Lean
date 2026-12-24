module

public import TopComb.BorelGeneralGroups.Restriction
public import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups

/-!
# Borel cohomology of free actions of topological groups

Let `G` be a topological group and `X` a numerable principal `G`-space
(`TopComb.MilnorJoin.IsNumerablePrincipal`); for a compact Lie group these are the free `G`-spaces
with a partition of unity by invariant functions subordinate to a cover by trivial pieces, for
example the free `G`-spaces with paracompact orbit space. For an invariant subset `A` the projection
`(EG ×_G X, EG ×_G A) → (X/G, A/G)` induces isomorphisms `H*(X/G, A/G) ≅ H*_G(X, A)`, natural in
`(X, A)`. The structure of a module over `H*(BG)` corresponds to the one that is given by a
classifying map `X/G → BG` of `X → X/G`. This is T. tom Dieck, *Transformation Groups*, de Gruyter
1987, III.(1.11).

* `TopComb.JoinBorel.orbitPair`: the pair `(X/G, A/G)`;
* `TopComb.JoinBorel.toOrbitPair`: the projection, `TopComb.JoinBorel.toOrbitPair_naturality`;
* `TopComb.JoinBorel.isIso_toOrbitPair`: the isomorphism;
* `TopComb.JoinBorel.toOrbitPair_cup`: compatibility with the actions of `H*(BG)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set Topology MulAction TauCeti TopCat

namespace TopComb.JoinBorel

open MilnorJoin

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The map `A/G → X/G` for an invariant subset `A`. -/
def orbitIncl (A : SubMulAction G X) : C(orbitRel.Quotient G A, orbitRel.Quotient G X) :=
  MilnorJoin.onOrbits (Volovikov.subMulActionIncl A).toContinuousMap
    (Volovikov.subMulActionIncl A).map_smul'

omit [TopologicalSpace G] in
/-- For an invariant subset `A` the space `A/G` is a subspace of `X/G`. -/
theorem isEmbedding_orbitIncl [ContinuousConstSMul G X] (A : SubMulAction G X) :
    IsEmbedding (orbitIncl A) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G X)) := isOpenQuotientMap_quotientMk
  have hq' : IsOpenQuotientMap (Quotient.mk (orbitRel G A)) := isOpenQuotientMap_quotientMk
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (map_continuous _)) fun U hU ↦ ?_⟩, ?_⟩
  · obtain ⟨V, hV, hVU⟩ := (IsEmbedding.subtypeVal (p := (· ∈ A))).isOpen_iff.1
      (hU.preimage hq'.continuous)
    refine ⟨Quotient.mk _ '' V, hq.isOpenMap _ hV, ?_⟩
    ext z
    obtain ⟨a, rfl⟩ := hq'.surjective z
    constructor
    · rintro ⟨x, hx, hxa⟩
      obtain ⟨g, hg⟩ := Quotient.exact hxa
      have h : g • a ∈ (Subtype.val ⁻¹' V : Set A) :=
        show g • a.1 ∈ V from mem_of_eq_of_mem hg hx
      rw [hVU] at h
      exact mem_of_eq_of_mem (Quotient.sound (s := orbitRel G A) ⟨g⁻¹, inv_smul_smul g a⟩) h
    · intro ha
      have h : a ∈ (Subtype.val ⁻¹' V : Set A) := hVU.symm.subset ha
      exact ⟨a.1, h, rfl⟩
  · intro a b h
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Quotient.sound ⟨g, Subtype.ext hg⟩

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- The pair `(X/G, A/G)` of orbit spaces. -/
def orbitPair (A : SubMulAction G X) : TopPair :=
  TopPair.of (ofHom (orbitIncl A)) (isEmbedding_orbitIncl A)

variable (G X) in
/-- The projection `EG ×_G X → X/G`, `[e, x] ↦ [x]`. -/
def toOrbit : C(Space G X, orbitRel.Quotient G X) :=
  MilnorJoin.onOrbits (ContinuousMap.snd : C(MilnorJoin G × X, X)) fun (_ : G) _ ↦ rfl

/-- The projection of pairs `(EG ×_G X, EG ×_G A) → (X/G, A/G)`. -/
def toOrbitPair (A : SubMulAction G X) : pair A ⟶ orbitPair A :=
  TopPair.ofHom (X := pair A) (Y := orbitPair A) (ofHom (toOrbit G X)) (ofHom (toOrbit G A))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The map of the pairs of orbit spaces of an equivariant map of pairs. -/
def orbitPairMap {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (A : SubMulAction G X) (B : SubMulAction G Y) (f : EquivariantMap G X Y)
    (hf : ∀ x ∈ A, f x ∈ B) : orbitPair A ⟶ orbitPair B :=
  TopPair.ofHom (X := orbitPair A) (Y := orbitPair B)
    (ofHom (MilnorJoin.onOrbits f.toContinuousMap f.map_smul'))
    (ofHom (MilnorJoin.onOrbits (⟨fun x ↦ ⟨f x, hf x x.2⟩, by fun_prop⟩ : C(A, B))
      fun g x ↦ Subtype.ext (f.map_smul' g x)))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The projections `(X_G, A_G) → (X/G, A/G)` are natural in equivariant maps of pairs. -/
theorem toOrbitPair_naturality {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (A : SubMulAction G X) (B : SubMulAction G Y) (f : EquivariantMap G X Y)
    (hf : ∀ x ∈ A, f x ∈ B) :
    inducedPair A B f hf ≫ toOrbitPair B = toOrbitPair A ≫ orbitPairMap A B f hf :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- For a numerable principal `G`-space `X` the projection `EG ×_G X → X/G` is a homotopy
equivalence (T. tom Dieck, *Transformation Groups*, III.(1.11)). -/
theorem exists_homotopyEquiv_toOrbit (hX : IsNumerablePrincipal G X) :
    ∃ e : ContinuousMap.HomotopyEquiv (Space G X) (orbitRel.Quotient G X),
      e.toFun = toOrbit G X := by
  obtain ⟨l, hl⟩ := hX
  obtain ⟨r, hr⟩ := borel_projection l hl
  exact ⟨r, ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun z ↦ hr z.1 z.2⟩

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- A free action of a compact Lie group on a paracompact Hausdorff space is a numerable principal
action. -/
theorem isNumerablePrincipal_of_free [CompactSpace G] [T2Space X] [ParacompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) : IsNumerablePrincipal G X :=
  isNumerablePrincipal_iff_isFamilyNumerable.2 (isFamilyNumerable_of_paracompactSpace hG
    fun x ↦ (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ hfree g x hg)

/-- **Free actions** (T. tom Dieck, *Transformation Groups*, III.(1.11)): for a numerable principal
`G`-space `X` and an invariant subset `A` the projection induces isomorphisms
`H*(X/G, A/G) ≅ H*_G(X, A)`. -/
theorem isIso_toOrbitPair (hX : IsNumerablePrincipal G X) (A : SubMulAction G X) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (toOrbitPair A) n) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_toOrbit hX
  have hA : IsNumerablePrincipal G A := hX.comap (Volovikov.subMulActionIncl A).toContinuousMap
    (Volovikov.subMulActionIncl A).map_smul'
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_toOrbit hA
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m ↦ ?_) (fun m ↦ ?_) n
  · have hs : TopPair.Hom.fst (toOrbitPair A) = ofHom e.toFun := (congrArg ofHom he).symm
    rw [hs]
    exact e.isIso_singularCohomologyMap R k M m
  · have hs : TopPair.Hom.snd (toOrbitPair A) = ofHom e'.toFun := (congrArg ofHom he').symm
    rw [hs]
    exact e'.isIso_singularCohomologyMap R k M m

/-! ### The module structures -/

section Module

variable {k : Type} [CommRing k]

/-- The classifying map `X/G → BG`, `[x] ↦ [l(x)]`, of an equivariant map `l : X → EG`. -/
def orbitClassifyingMap (l : EquivariantMap G X (MilnorJoin G)) :
    C(orbitRel.Quotient G X, MilnorJoin.Base G) :=
  MilnorJoin.onOrbits l.toContinuousMap l.map_smul'

/-- The composite `X_G → X/G → BG` with a classifying map is homotopic to the projection
`X_G → BG`. -/
theorem homotopic_orbitClassifyingMap (l : EquivariantMap G X (MilnorJoin G)) :
    ((orbitClassifyingMap l).comp (toOrbit G X)).Homotopic (proj G X) := by
  have hc := (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := G))).2
  have hP : IsNumerablePrincipal G (MilnorJoin G × X) :=
    ⟨ContinuousMap.fst, fun _ _ ↦ rfl⟩
  let a : EquivariantMap G (MilnorJoin G × X) (MilnorJoin G) :=
    ⟨l.toContinuousMap.comp ContinuousMap.snd, fun g z ↦ l.map_smul' g z.2⟩
  let b : EquivariantMap G (MilnorJoin G × X) (MilnorJoin G) := ⟨ContinuousMap.fst, fun _ _ ↦ rfl⟩
  obtain ⟨H⟩ := (nonempty_map_and_homotopic_of_contractible hc hP).2 a b
  exact MilnorJoin.homotopy_onOrbits (F₀ := a.toContinuousMap) (F₁ := b.toContinuousMap)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨⟨H.toHomotopy, H.prop'⟩⟩

/-- **The module structure** (T. tom Dieck, *Transformation Groups*, III.(1.11)): the projection
carries the action of `x ∈ H*(BG)` on `H*(X/G, A/G)` along a classifying map `κ : X/G → BG` of the
principal space `X` to the action on `H*_G(X, A)`. -/
theorem toOrbitPair_cup (l : EquivariantMap G X (MilnorJoin G)) (A : SubMulAction G X) {p q n : ℕ}
    (h : p + q = n) (x : CohomologyGroup k (of (MilnorJoin.Base G)) p)
    (y : PairCohomology.Group k (orbitPair A) q) :
    PairLocalization.rel (ModuleCat.of k k) (toOrbitPair A) n
        (PairCohomology.cup (P := orbitPair A) h
          (cohomologyMap (ofHom (orbitClassifyingMap l)) p x) y) =
      baseAct A h x (PairLocalization.rel (ModuleCat.of k k) (toOrbitPair A) q y) := by
  let x' : CohomologyGroup k (of (orbitRel.Quotient G X)) p :=
    cohomologyMap (ofHom (orbitClassifyingMap l)) p x
  have h₀ : cohomologyMap (TopPair.Hom.fst (toOrbitPair A)) p x' =
      cohomologyMap (projHom G X) p x := by
    refine (cohomologyMap_comp (ofHom (toOrbit G X)) (ofHom (orbitClassifyingMap l)) p
      x).symm.trans ?_
    obtain ⟨H⟩ := homotopic_orbitClassifyingMap l
    exact ConcreteCategory.congr_hom (TopCat.Homotopy.congr_singularCohomologyMap
      (f := ofHom ((orbitClassifyingMap l).comp (toOrbit G X))) (g := projHom G X) H
      (ModuleCat.of k k) k (ModuleCat.of k k) p) x
  have h₁ := TopPair.singularCup_naturality k (toOrbitPair A) (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (λ_ (𝟙_ (ModuleCat.{0} k))).hom p q n h x' y
  exact h₁.symm.trans (congrArg (fun z ↦ PairCohomology.cup (P := pair A) h z
    (PairLocalization.rel (ModuleCat.of k k) (toOrbitPair A) q y)) h₀)

end Module

end TopComb.JoinBorel
