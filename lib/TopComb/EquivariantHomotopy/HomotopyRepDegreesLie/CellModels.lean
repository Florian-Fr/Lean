module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.CellDimensions
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.FixedSetLifting
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.ProductGroupJoin
public import TopComb.EquivariantHomotopy.HomotopyRepLie.SphericalJoins
public import TopComb.GCW.HopfTheoremLie.WeylFixedPoints

/-!
# Cell models of homotopy representations of compact Lie groups

Let `G` be a compact Lie group. The join of two `G`-complexes is in general not a `G`-complex in a
natural way, since the products `G/H × G/K` have to be decomposed into cells. It is however a
complex of the group `G × G`, and `G` acts through the diagonal. This leads to the following class
of spaces with an action of `G`, which contains the homotopy representations and is closed under
joins, up to `G`-homotopy equivalence.

* `TopComb.HomotopyRep.CellModel G T d`: the space `T` is a finite dimensional complex of a compact
  Lie group `Γ`, and `G` acts through a homomorphism `G → Γ`. The fixed sets `T^H` are homotopy
  spheres of dimension `d(H) - 1`, and the cells contribute to `T^H` only spaces of dimension at
  most `d(H) - 1`. If `WK` is finite, `T^K` is `WK`-homotopy equivalent to a homotopy representation
  of the finite group `WK`.
* `TopComb.HomotopyRep.CellModel.spherical`: such a space has spherical fixed sets in the sense of
  `TopComb.HomotopyRep.SphericalSpace`.
* `TopComb.HomotopyRep.HasCellModel G X d`: the `G`-space `X` is `G`-homotopy equivalent to a space
  of this type.
* `TopComb.HomotopyRep.HasCellModel.join`: the class is closed under joins, and the dimension
  functions are added (T. tom Dieck, *Transformation Groups*, II (10.5), p. 169).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped unitInterval

namespace TopComb

/-! ### Equivariant homotopy equivalences for related groups -/

/-- A homotopy equivalence for a group `Γ` is one for each group which acts through `Γ`. -/
theorem GHomotopyEquivalent.of_hom {G Γ X Y : Type*} [Group G] [Group Γ] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction Γ X] [MulAction Γ Y] [MulAction G X] [MulAction G Y]
    (φ : G →* Γ) (hX : ∀ (g : G) (x : X), g • x = φ g • x) (hY : ∀ (g : G) (y : Y), g • y = φ g • y)
    (h : GHomotopyEquivalent Γ X Y) : GHomotopyEquivalent G X Y := by
  obtain ⟨f, g, ⟨F, hF, h0, h1⟩, ⟨F', hF', h0', h1'⟩⟩ := h
  exact ⟨⟨f.1, fun k x => by rw [hX, hY, f.2]⟩, ⟨g.1, fun k y => by rw [hX, hY, g.2]⟩,
    ⟨F, fun k t x => by rw [hX, hX, hF], h0, h1⟩, ⟨F', fun k t x => by rw [hY, hY, hF'], h0', h1'⟩⟩

section Weyl

variable {G X Y : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
  [MulAction G Y]

/-- The map `X^K → Y^K` of `WK`-spaces given by a `G`-map. -/
def GMap.weyl (f : GMap G X Y) (K : Subgroup G) :
    GMap (NormalizerQuotient K) (fixedPoints K X) (fixedPoints K Y) :=
  ⟨fixedPointsMap f.1 f.2 K, fixedPointsMap_smul f.1 f.2 K⟩

/-- A `G`-homotopy restricts to a `WK`-homotopy of the fixed sets of `K`. -/
theorem IsGHomotopic.weyl {f f' : GMap G X Y} (h : IsGHomotopic G f.1 f'.1) (K : Subgroup G) :
    IsGHomotopic (NormalizerQuotient K) (f.weyl K).1 (f'.weyl K).1 := by
  obtain ⟨F, hF, h0, h1⟩ := h
  refine ⟨⟨fun p => ⟨F (p.1, p.2), fun k => (hF k _ _).symm.trans
    (congrArg (fun x => F (p.1, x)) (p.2.2 k))⟩, by fun_prop⟩, fun w t x => ?_,
    fun x => Subtype.ext (h0 x), fun x => Subtype.ext (h1 x)⟩
  induction w using QuotientGroup.induction_on with | H n => exact Subtype.ext (hF n t x)

/-- The fixed sets of `G`-homotopy equivalent spaces are `WK`-homotopy equivalent. -/
theorem GHomotopyEquivalent.weyl (h : GHomotopyEquivalent G X Y) (K : Subgroup G) :
    GHomotopyEquivalent (NormalizerQuotient K) (fixedPoints K X) (fixedPoints K Y) := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  exact ⟨f.weyl K, g.weyl K, IsGHomotopic.weyl (f := g.comp f) (f' := GMap.id) h₁ K,
    IsGHomotopic.weyl (f := f.comp g) (f' := GMap.id) h₂ K⟩

/-- The identity `(X * Y)^K = X^K * Y^K` is compatible with the actions of `WK`. -/
theorem PairJoin.weyl_gHomotopyEquivalent (K : Subgroup G) :
    GHomotopyEquivalent (NormalizerQuotient K) (fixedPoints K (PairJoin X Y))
      (PairJoin (fixedPoints K X) (fixedPoints K Y)) :=
  .of_homeomorph (PairJoin.fixed K) fun w x => by
    induction w using QuotientGroup.induction_on with | H n => rfl

end Weyl

namespace HomotopyRep

open HomotopySphere

/-- The dimension function of the `WK`-space `X^K`: its value at `L ≤ WK` is the value of `d` at the
preimage of `L` in `NK`. -/
def weylDimFunction {G : Type*} [Group G] (d : Subgroup G → ℕ) (K : Subgroup G)
    (L : Subgroup (NormalizerQuotient K)) : ℕ :=
  d (weylPreimage K L)

/-- **Cell models.** A `G`-space `T` with the structure of a finite dimensional complex of a compact
Lie group `Γ`, such that `G` acts through a continuous homomorphism `G → Γ`, with the following
properties.

* There are finitely many `G`-orbit types.
* For every subgroup `H` the fixed set `T^H` is a homotopy sphere of dimension `d(H) - 1`.
* If `Γ/Λ × Dⁿ` is a cell and `(Γ/Λ)^H` is not empty, then `dim (Γ/Λ)^H + n < d(H)`.
* If `WK` is finite, for a closed subgroup `K`, then `T^K` is `WK`-homotopy equivalent to a
  homotopy representation of the finite group `WK`, with the corresponding dimension function. -/
structure CellModel (G : Type) [Group G] [TopologicalSpace G] (T : Type) [TopologicalSpace T]
    [MulAction G T] (d : Subgroup G → ℕ) where
  /-- The group which acts cellularly. -/
  Γ : Type
  [group : Group Γ]
  [topologicalSpace : TopologicalSpace Γ]
  [compactSpace : CompactSpace Γ]
  isLie : TopologicalGroup.IsFiniteDimRealLieGroup Γ
  [action : MulAction Γ T]
  [continuousSMul : ContinuousSMul Γ T]
  /-- The homomorphism `G → Γ`. -/
  hom : G →* Γ
  continuous_hom : Continuous hom
  smul_eq : ∀ (g : G) (x : T), g • x = hom g • x
  /-- The structure of a `Γ`-complex. -/
  complex : GCWComplex.{0, 0} Γ (univ : Set T)
  /-- A bound for the dimension. -/
  bound : ℕ
  skeletonLT_bound : complex.skeletonLT bound = univ
  orbitTypes : (range (orbitTypeOf G : T → OrbitType G)).Finite
  spheres : ∀ H : Subgroup G, HasIndex (fixedPoints H T) (d H)
  orbitBound : ∀ n (j : complex.cell n) (H : Subgroup G),
    OrbitBound hom H (complex.isotropy n j) n (d H)
  weyl : ∀ K : Subgroup G, IsClosed (K : Set G) → Finite (NormalizerQuotient K) →
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction (NormalizerQuotient K) Z),
      Geometric Z (weylDimFunction d K) ∧
        GHomotopyEquivalent (NormalizerQuotient K) (fixedPoints K T) Z

attribute [instance] CellModel.group CellModel.topologicalSpace CellModel.compactSpace
  CellModel.action CellModel.continuousSMul

namespace CellModel

variable {G T : Type} [Group G] [TopologicalSpace G] [TopologicalSpace T] [MulAction G T]
  {d : Subgroup G → ℕ} (M : CellModel G T d)

include M

/-- A space with a cell model has spherical fixed sets. -/
theorem spherical : SphericalSpace T d := by
  have := M.isLie.isTopologicalGroup
  have := Lashof.t2_of_complex M.complex
  have := Lashof.paracompact_of_complex M.complex
  have hG : ContinuousSMul G T := continuousSMul_of_hom M.continuous_hom M.smul_eq
  have hc (H : Subgroup G) : IsClosed (fixedPoints H T) := isClosed_fixedPoints_of_subgroup H
  refine ⟨hG, inferInstance, inferInstance, M.orbitTypes, M.spheres, fun H => ?_⟩
  refine hasExpectedDimension_iff.mpr ⟨GCWComplex.hasCoveringDimLT_fixedPoints M.isLie M.complex
    M.smul_eq M.skeletonLT_bound (hc H) fun n j => M.orbitBound n j H, fun m hm hlt => ?_⟩
  have : ParacompactSpace (fixedPoints H T) := (hc H).isClosedEmbedding_subtypeVal.paracompactSpace
  exact absurd ((M.spheres H).le_of_hasCoveringDimLT hlt) (not_le.mpr hm)

end CellModel

/-- The `G`-space `X` is `G`-homotopy equivalent to a space with a cell model with the dimension
function `d`. -/
def HasCellModel (G : Type) [Group G] [TopologicalSpace G] (X : Type) [TopologicalSpace X]
    [MulAction G X] (d : Subgroup G → ℕ) : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T), GHomotopyEquivalent G X T ∧
    Nonempty (CellModel G T d)

/-- Having a cell model is a property of the `G`-homotopy type. -/
theorem HasCellModel.congr {G X Y : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}
    (h : HasCellModel G X d) (e : GHomotopyEquivalent G Y X) : HasCellModel G Y d :=
  let ⟨T, _, _, h, M⟩ := h
  ⟨T, _, _, e.trans h, M⟩

/-- The fixed sets of a space with a cell model are homotopy spheres. -/
theorem HasCellModel.spheres {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] {d : Subgroup G → ℕ} (h : HasCellModel G X d) (H : Subgroup G) :
    HasIndex (fixedPoints H X) (d H) :=
  let ⟨_, _, _, e, ⟨M⟩⟩ := h
  ⟨(e.fixed H).some.trans (M.spheres H).some⟩

/-! ### Joins -/

section Join

variable {G S T : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace S]
  [MulAction G S] [TopologicalSpace T] [MulAction G T] {d d' : Subgroup G → ℕ}

/-- **Joins of cell models** (tom Dieck, II (10.5)). The join of two spaces with cell models has a
cell model up to `G`-homotopy equivalence, for the product of the two groups. -/
theorem CellModel.join (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (M : CellModel G S d)
    (N : CellModel G T d') : HasCellModel G (PairJoin S T) (d + d') := by
  have := hG.isTopologicalGroup
  have := M.isLie.isTopologicalGroup
  have := N.isLie.isTopologicalGroup
  have hS := M.spherical
  have hT := N.spherical
  have := hS.t2
  have := hT.t2
  have := hS.continuous
  have := hT.continuous
  obtain ⟨Z, _, _, _, Q, he, hQ, ⟨f, hf, hfG⟩, hcell⟩ :=
    GCWComplex.exists_prodJoin M.complex N.complex M.skeletonLT_bound N.skeletonLT_bound
  let φ : G →* M.Γ × N.Γ := M.hom.prod N.hom
  let _ : MulAction G Z := MulAction.compHom Z φ
  have he' : GHomotopyEquivalent G (PairJoin S T) Z :=
    let _ := PairJoin.prodAction (G₁ := M.Γ) (G₂ := N.Γ) (X := S) (Y := T)
    .of_hom φ (fun g p => PairJoin.ext rfl (fun _ _ => M.smul_eq g _) fun _ _ => N.smul_eq g _)
      (fun _ _ => rfl) he.symm
  have hst (z : Z) : stabilizer G z = stabilizer G (f z) := by
    let _ := PairJoin.prodAction (G₁ := M.Γ) (G₂ := N.Γ) (X := S) (Y := T)
    ext g
    have h1 : f (g • z) = g • f z := (hfG (φ g) z).trans
      (PairJoin.ext rfl (fun _ _ => (M.smul_eq g _).symm) fun _ _ => (N.smul_eq g _).symm)
    exact ⟨fun h => h1.symm.trans (congrArg f h), fun h => hf (h1.trans h)⟩
  refine ⟨Z, inferInstance, inferInstance, he', ⟨{
    Γ := M.Γ × N.Γ
    isLie := isFiniteDimRealLieGroup_prod M.isLie N.isLie
    hom := φ
    continuous_hom := M.continuous_hom.prodMk N.continuous_hom
    smul_eq := fun _ _ => rfl
    complex := Q
    bound := M.bound + N.bound
    skeletonLT_bound := hQ
    orbitTypes := ?_
    spheres := fun H => ⟨(he'.fixed H).some.symm.trans ((PairJoin.fixed H).toHomotopyEquiv.trans
      ((M.spheres H).join (N.spheres H)).some)⟩
    orbitBound := fun n j H => ?_
    weyl := fun K hK hW => ?_ }⟩⟩
  · refine (PairJoin.finite_orbitTypes_of_lie hG hS.isClosed_stabilizer hT.isClosed_stabilizer
      M.orbitTypes N.orbitTypes).subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨f z, congrArg OrbitType.mk (hst z).symm⟩
  · obtain ⟨g, A, hA, h⟩ := hcell n j
    have h1 (a : M.complex.cell n) := M.orbitBound n a H
    have hc1 {n} (a : M.complex.cell n) := (M.complex.cells n).isClosed_isotropy a
    have hc2 {n} (a : N.complex.cell n) := (N.complex.cells n).isClosed_isotropy a
    have hprod := isFiniteDimRealLieGroup_prod M.isLie N.isLie
    rw [hA]
    rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨p, q, a, b, rfl, rfl⟩
    · exact ((OrbitBound.prod_top M.isLie (hc1 a) (M.orbitBound n a H)).mono
        (Nat.le_add_right _ _)).conj hprod ((hc1 a).prod isClosed_univ) g
    · exact ((OrbitBound.top_prod N.isLie (hc2 b) (N.orbitBound n b H)).mono
        (Nat.le_add_left _ _)).conj hprod (isClosed_univ.prod (hc2 b)) g
    · exact (OrbitBound.prod M.isLie N.isLie (hc1 a) (hc2 b) (M.orbitBound p a H)
        (N.orbitBound q b H)).conj hprod ((hc1 a).prod (hc2 b)) g
  · have := discreteTopology_normalizerQuotient hK
    obtain ⟨Z₁, _, _, h₁, e₁⟩ := M.weyl K hK hW
    obtain ⟨Z₂, _, _, h₂, e₂⟩ := N.weyl K hK hW
    obtain ⟨Z₃, _, _, e₃, -, h₃, -⟩ := h₁.toGeneralized.exists_join h₂.toGeneralized
    exact ⟨Z₃, _, _, h₃ h₁ h₂, (he'.weyl K).symm.trans ((PairJoin.weyl_gHomotopyEquivalent K).trans
      ((PairJoin.gHomotopyEquivalent e₁ e₂).trans e₃.symm))⟩

/-- **II (10.5) for spaces with cell models.** The class of these spaces is closed under joins,
and the dimension functions are added. -/
theorem HasCellModel.join (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : HasCellModel G S d) (h' : HasCellModel G T d') :
    HasCellModel G (PairJoin S T) (d + d') := by
  obtain ⟨S', _, _, e, ⟨M⟩⟩ := h
  obtain ⟨T', _, _, e', ⟨N⟩⟩ := h'
  exact (M.join hG N).congr (PairJoin.gHomotopyEquivalent e e')

end Join

end HomotopyRep

end TopComb
