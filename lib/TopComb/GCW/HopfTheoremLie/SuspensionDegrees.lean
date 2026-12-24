module

public import TopComb.GCW.HopfTheoremLie.TopologicalDimension
public import TopComb.GCW.HopfTheorem.DegreeImage

/-!
# The image of the degree homomorphism for compact Lie groups

Let `G` be a compact Lie group, `X = ΣA` the suspension of a pointed `G`-complex with finitely many
orbit types, and `Y` a `G`-space such that the assumptions `TopComb.CellHopfAssumptions` hold,
`1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)`, and `Y^G` is simply connected. The set
`φ(G, X, Y)` consists of the isotropy groups `K` of `X` with finite `WK` and `π_{n(K)}(Y^K) ≠ 0`.
Let `R` be a set of representatives for the conjugacy classes in `φ(G, X, Y)`. T. tom Dieck,
*Transformation Groups*, pp. 129–130.

* `TopComb.ConjRepresentatives`: sets of representatives for the conjugacy classes in a set `Φ` of
  subgroups; they exist (`TopComb.exists_conjRepresentatives`), and
  `TopComb.ConjRepresentatives.equivClasses` is the bijection with the classes.
* `TopComb.CellSuspensionHopf`: the assumptions above, with orientations;
  `TopComb.LieHopfAssumptions.suspensionHopf`: they follow from conditions on the topological
  dimension of the fixed sets.
* `TopComb.CellSuspensionHopf.degreeVector`: the map `f ↦ (d(f^H))_H` to `ℤ^R`; it is injective on
  pointed `G`-homotopy classes (`TopComb.CellSuspensionHopf.isPointedGHomotopic_iff`) and additive
  (`TopComb.CellSuspensionHopf.degreeVector_add`) (II(4.16)).
* `TopComb.CellSuspensionHopf.addCommGroup`, `TopComb.CellSuspensionHopf.degreeHom`: the group
  `[ΣA, Y]⁰_G` and the degree homomorphism.
* `TopComb.CellSuspensionHopf.degreeSubgroup`, `TopComb.CellSuspensionHopf.index_degreeSubgroup`:
  its image has index `∏ |WH|` (II(4.18)).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)
open scoped GSuspension

variable {G : Type} [Group G]

/-! ### Representatives of conjugacy classes -/

section Representatives

/-- A set `R` of representatives for the conjugacy classes of the subgroups in `Φ`. -/
structure ConjRepresentatives (Φ R : Set (Subgroup G)) : Prop where
  subset : R ⊆ Φ
  exists_conj : ∀ L ∈ Φ, ∃ g : G, mapConjSubgroup g L ∈ R
  eq_of_conj : ∀ H ∈ R, ∀ g : G, mapConjSubgroup g H ∈ R → mapConjSubgroup g H = H

/-- Sets of representatives for the conjugacy classes in `Φ` exist. -/
theorem exists_conjRepresentatives (Φ : Set (Subgroup G)) : ∃ R, ConjRepresentatives Φ R := by
  let S : Setoid Φ :=
    { r := fun H L ↦ ∃ g, mapConjSubgroup g H.1 = L.1
      iseqv :=
        { refl := fun H ↦ ⟨1, mapConjSubgroup_one H.1⟩
          symm := fun {H L} ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, mapConjSubgroup_inv_mapConjSubgroup]⟩
          trans := fun {H L M} ⟨g, hg⟩ ⟨g', hg'⟩ ↦
            ⟨g' * g, by rw [mapConjSubgroup_mul, hg, hg']⟩ } }
  refine ⟨range fun c : Quotient S ↦ c.out.1, ?_, fun L hL ↦ ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact c.out.2
  · obtain ⟨g, hg⟩ := S.symm (Quotient.mk_out (s := S) ⟨L, hL⟩)
    exact ⟨g, _, hg.symm⟩
  · rintro _ ⟨c, rfl⟩ g ⟨c', hc'⟩
    have h : c = c' := by
      rw [← c.out_eq, ← c'.out_eq]
      exact Quotient.sound ⟨g, hc'.symm⟩
    subst h
    exact hc'.symm

/-- Every subgroup in `Φ` belongs to a set of representatives. -/
theorem exists_conjRepresentatives_mem {Φ : Set (Subgroup G)} {H : Subgroup G} (hH : H ∈ Φ) :
    ∃ R, ConjRepresentatives Φ R ∧ H ∈ R := by
  obtain ⟨R, hR⟩ := exists_conjRepresentatives Φ
  refine ⟨{L | L = H ∨ L ∈ R ∧ ∀ g : G, mapConjSubgroup g H ≠ L}, ⟨?_, fun L hL ↦ ?_, ?_⟩, .inl rfl⟩
  · rintro L (rfl | ⟨hL, -⟩)
    · exact hH
    · exact hR.subset hL
  · obtain ⟨g, hg⟩ := hR.exists_conj L hL
    by_cases hc : ∃ k : G, mapConjSubgroup k H = mapConjSubgroup g L
    · obtain ⟨k, hk⟩ := hc
      refine ⟨k⁻¹ * g, .inl ?_⟩
      rw [mapConjSubgroup_mul, ← hk, mapConjSubgroup_inv_mapConjSubgroup]
    · exact ⟨g, .inr ⟨hg, not_exists.mp hc⟩⟩
  · rintro L (rfl | ⟨hL, hL'⟩) g (h | ⟨h, h'⟩)
    · exact h
    · exact absurd rfl (h' g)
    · refine absurd ?_ (hL' g⁻¹)
      rw [← h, mapConjSubgroup_inv_mapConjSubgroup]
    · exact hR.eq_of_conj L hL g h

namespace ConjRepresentatives

variable {Φ R : Set (Subgroup G)} (hR : ConjRepresentatives Φ R)

include hR

/-- Different representatives have different orbit types. -/
theorem injective_orbitType : Function.Injective fun H : R ↦ OrbitType.mk H.1 := fun H L h ↦ by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 h
  refine Subtype.ext ?_
  change mapConjSubgroup g H.1 = L.1 at hg
  rw [← hg]
  exact (hR.eq_of_conj H.1 H.2 g (hg ▸ L.2)).symm

/-- If `X` has finite orbit type, a set of representatives of classes of isotropy groups of `X` is
finite. -/
theorem finite {X : Type} [MulAction G X] (hΦ : Φ ⊆ isotropyTypes G X)
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) : Finite R := by
  have := hfin.to_subtype
  refine Finite.of_injective (fun H : R ↦ (⟨OrbitType.mk H.1, ?_⟩ :
    range (orbitTypeOf G : X → OrbitType G))) fun H L h ↦
      hR.injective_orbitType (congrArg Subtype.val h)
  obtain ⟨x, hx⟩ := hΦ (hR.subset H.2)
  exact ⟨x, congrArg OrbitType.mk hx⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The bijection between a set of representatives and the conjugacy classes of the groups in `Φ`,
if all groups in `Φ` are closed. -/
def equivClasses (hc : ∀ H ∈ Φ, IsClosed (H : Set G)) : R ≃ subgroupClasses Φ :=
  Equiv.ofBijective (fun H ↦ ⟨.mk (.mk H.1 (hc _ (hR.subset H.2))),
    mk_mem_subgroupClasses (hR.subset H.2)⟩) (by
    constructor
    · intro H L h
      obtain ⟨g, hg⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 (congrArg Subtype.val h)
      have h1 : mapConjSubgroup g L.1 = H.1 := congrArg SubgroupSpace.toSubgroup hg
      refine Subtype.ext ?_
      rw [← h1]
      exact hR.eq_of_conj L.1 L.2 g (h1 ▸ H.2)
    · rintro ⟨_, L, hL, rfl⟩
      obtain ⟨g, hg⟩ := hR.exists_conj _ hL
      exact ⟨⟨_, hg⟩, Subtype.ext (SubgroupClassSpace.mk_eq_mk_iff.2
        ⟨g, SubgroupSpace.toSubgroup_injective rfl⟩)⟩)

variable [CompactSpace G]

/-- For closed subgroups of a compact group, subconjugation is an order on a set of representatives
of conjugacy classes. The number of representatives which are subconjugate to `H` is strictly
monotone. -/
theorem eq_or_card_lt [Finite R] (hc : ∀ H ∈ Φ, IsClosed (H : Set G)) {H L : R}
    (h : ∃ g : G, mapConjSubgroup g H.1 ≤ L.1) :
    L = H ∨ Nat.card {M : R | ∃ g : G, mapConjSubgroup g M.1 ≤ H.1} <
      Nat.card {M : R | ∃ g : G, mapConjSubgroup g M.1 ≤ L.1} := by
  by_cases he : L = H
  · exact .inl he
  obtain ⟨g, hg⟩ := h
  refine .inr (Set.ncard_lt_ncard ⟨?_, fun hs ↦ he ?_⟩ (toFinite _))
  · rintro M ⟨k, hk⟩
    exact ⟨g * k, by
      rw [mapConjSubgroup_mul]
      exact (mapConjSubgroup_mono g hk).trans hg⟩
  · obtain ⟨k, hk⟩ := hs (show L ∈ {M : R | ∃ g : G, mapConjSubgroup g M.1 ≤ L.1} from
      ⟨1, (mapConjSubgroup_one L.1).le⟩)
    have h1 := mapConjSubgroup_eq_of_le_of_le (hc _ (hR.subset L.2)) hg hk
    refine Subtype.ext ?_
    rw [← h1]
    exact hR.eq_of_conj H.1 H.2 g (h1 ▸ L.2)

end ConjRepresentatives

end Representatives

/-! ### The degree homomorphism -/

/-- The groups in `φ(G, X, Y)` are closed. -/
theorem isClosed_of_mem_degreeSupport [TopologicalSpace G] {X Y : Type} [MulAction G X]
    [TopologicalSpace X] [ContinuousSMul G X] [T2Space X] [MulAction G Y] [TopologicalSpace Y]
    {n : Subgroup G → ℕ} : ∀ H ∈ degreeSupport X Y n, IsClosed (H : Set G) := by
  rintro H ⟨⟨⟨⟨x, rfl⟩, -⟩, -⟩, -⟩
  exact isClosed_stabilizer_of_continuousSMul x

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {A : Type} [MulAction G A]
  [TopologicalSpace A] [ContinuousSMul G A] {a₀ : A} {ha : ∀ g : G, g • a₀ = a₀}
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {n : Subgroup G → ℕ} {R : Set (Subgroup G)}

variable (ha K y₀ n R) in
/-- The assumptions for the degree homomorphism of tom Dieck II(4.16) on the maps from the
suspension `X = ΣA` of the pointed `G`-complex `A` to `Y`, together with orientations and a set `R`
of representatives for the conjugacy classes in `φ(G, X, Y)`. -/
structure CellSuspensionHopf where
  assumptions : CellHopfAssumptions (GSuspension.complex ha K) Y n
  finite_orbitTypes : (range (orbitTypeOf G : GSuspension ha → OrbitType G)).Finite
  /-- The orientations `z(K, X)` and `z(K, Y)`. -/
  orientation : HopfOrientationOn (degreeSupport (GSuspension ha) Y n) (GSuspension ha) Y n
  dim_conj : ∀ (g : G), ∀ H ∈ degreeSupport (GSuspension ha) Y n, n (mapConjSubgroup g H) = n H
  dim_above : ∀ H ∈ weylSupport (GSuspension ha) Y n, 0 < n H ∧
    fixedAbove H (GSuspension ha) ⊆ (GSuspension.complex ha K).skeletonLT (n H - 1)
  base_fixed : y₀ ∈ MulAction.fixedPoints G Y
  simplyConnected : SimplyConnectedSpace (MulAction.fixedPoints G Y)
  representatives : ConjRepresentatives (degreeSupport (GSuspension ha) Y n) R

/-- The assumptions for the degree homomorphism, for a compact Lie group `G` and conditions on the
topological dimension of the fixed sets of `X = ΣA`: the assumptions II(4.10), and
`1 + dim X^{>H} < n(H)` for `H` in `φ(G, X, Y)`. -/
def LieHopfAssumptions.suspensionHopf [T2Space A]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀})
    (P : LieHopfAssumptions G (GSuspension ha) Y n)
    (O : HopfOrientationOn (degreeSupport (GSuspension ha) Y n) (GSuspension ha) Y n)
    (hn : ∀ (g : G), ∀ H ∈ degreeSupport (GSuspension ha) Y n, n (mapConjSubgroup g H) = n H)
    (hdim : ∀ H ∈ weylSupport (GSuspension ha) Y n,
      0 < n H ∧ HasCoveringDimLT (fixedAbove H (GSuspension ha)) (n H - 1))
    (hy : y₀ ∈ MulAction.fixedPoints G Y) (hY : SimplyConnectedSpace (MulAction.fixedPoints G Y))
    (hR : ConjRepresentatives (degreeSupport (GSuspension ha) Y n) R) :
    CellSuspensionHopf ha y₀ K n R where
  assumptions := P.cellular hG _
  finite_orbitTypes := P.finite_orbitTypes
  orientation := O
  dim_conj := hn
  dim_above H hH := ⟨(hdim H hH).1, ((GSuspension.complex ha K).fixedAbove_subset_skeletonLT
    (hdim H hH).2).trans (empty_union _).le⟩
  base_fixed := hy
  simplyConnected := hY
  representatives := hR

namespace CellSuspensionHopf

variable (P : CellSuspensionHopf ha y₀ K n R)

/-- The degrees `d(f^H)` for `H ∈ R`. -/
def degreeVector (f : GMap G (GSuspension ha) Y) (H : R) : ℤ :=
  P.orientation.degree f ⟨H, P.representatives.subset H.2⟩

include P in
/-- The set of representatives is finite. -/
theorem finite_representatives : Finite R :=
  P.representatives.finite (fun _ hH ↦ hH.1.1.1) P.finite_orbitTypes

/-- **tom Dieck II(4.16), additivity.** -/
theorem degreeVector_add (f f' : PointedGMap G (GSuspension.pt ha) y₀) :
    P.degreeVector (GSuspension.add ha f f').toGMap =
      P.degreeVector f.toGMap + P.degreeVector f'.toGMap :=
  funext fun H ↦ GSuspension.mapDegree_add ha (GSuspension.isGCofibration ha K)
    (P.representatives.subset H.2).2 P.base_fixed _ _ f f'

theorem degreeVector_neg (f : PointedGMap G (GSuspension.pt ha) y₀) :
    P.degreeVector (GSuspension.neg ha f).toGMap = -P.degreeVector f.toGMap :=
  funext fun H ↦ GSuspension.mapDegree_neg ha (GSuspension.isGCofibration ha K)
    (P.representatives.subset H.2).2 P.base_fixed _ _ f

theorem degreeVector_zero : P.degreeVector (GSuspension.zero ha P.base_fixed).toGMap = 0 :=
  funext fun H ↦ GSuspension.mapDegree_zero ha
    (P.representatives.subset H.2).2 P.base_fixed _ _

variable [T2Space G] [FiniteFixedOrbits G] [T2Space A]

/-- `G`-maps with the same degrees for all `H ∈ R` are `G`-homotopic. -/
theorem isGHomotopic_iff (f f' : GMap G (GSuspension ha) Y) :
    IsGHomotopic G f.1 f'.1 ↔ P.degreeVector f = P.degreeVector f' := by
  rw [P.assumptions.isGHomotopic_iff P.orientation P.finite_orbitTypes P.dim_above f f']
  refine ⟨fun h ↦ funext fun H ↦ congrFun h _, fun h ↦ funext fun L ↦ ?_⟩
  obtain ⟨g, hg⟩ := P.representatives.exists_conj L L.2
  exact P.orientation.degree_eq_of_conj (H := ⟨_, P.representatives.subset hg⟩)
    (P.dim_conj g L L.2).symm g rfl
    (congrFun h ⟨_, hg⟩)

/-- **tom Dieck II(4.16), injectivity.** Pointed `G`-maps with the same degrees for all `H ∈ R` are
pointed `G`-homotopic. -/
theorem isPointedGHomotopic_iff (f f' : PointedGMap G (GSuspension.pt ha) y₀) :
    IsPointedGHomotopic G (GSuspension.pt ha) y₀ f.1 f'.1 ↔
      P.degreeVector f.toGMap = P.degreeVector f'.toGMap := by
  have := P.simplyConnected
  rw [← P.isGHomotopic_iff]
  exact ⟨fun h ↦ h.isGHomotopic, fun h ↦
    h.isPointedGHomotopic (GSuspension.isGCofibration ha K) f.2.2 f'.2.2⟩

/-- The degrees of a pointed `G`-homotopy class. -/
def classDegree (v : PointedGHomotopySet G (GSuspension.pt ha) y₀) : R → ℤ :=
  Quotient.lift (fun f : PointedGMap G (GSuspension.pt ha) y₀ ↦ P.degreeVector f.toGMap)
    (fun f f' h ↦ (P.isPointedGHomotopic_iff f f').1 h) v

theorem classDegree_mk (f : PointedGMap G (GSuspension.pt ha) y₀) :
    P.classDegree (.mk G f) = P.degreeVector f.toGMap := rfl

theorem classDegree_injective : Function.Injective P.classDegree := by
  intro v w h
  obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
  obtain ⟨f', rfl⟩ := PointedGHomotopySet.mk_surjective w
  exact PointedGHomotopySet.mk_eq_mk_iff.2 ((P.isPointedGHomotopic_iff f f').2 h)

theorem classDegree_add (v w : PointedGHomotopySet G (GSuspension.pt ha) y₀) :
    P.classDegree (v + w) = P.classDegree v + P.classDegree w := by
  obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
  obtain ⟨f', rfl⟩ := PointedGHomotopySet.mk_surjective w
  exact P.degreeVector_add f f'

/-- **The group `[ΣA, Y]⁰_G`.** The sum of maps makes the set of pointed `G`-homotopy classes an
abelian group. Under the assumptions of this section the group laws follow from the injectivity and
the additivity of the degrees. -/
@[implicit_reducible]
def addCommGroup : AddCommGroup (PointedGHomotopySet G (GSuspension.pt ha) y₀) :=
  let : Zero (PointedGHomotopySet G (GSuspension.pt ha) y₀) :=
    ⟨.mk G (GSuspension.zero ha P.base_fixed)⟩
  have h0 : P.classDegree 0 = 0 := P.degreeVector_zero
  have hneg (v : PointedGHomotopySet G (GSuspension.pt ha) y₀) :
      P.classDegree (-v) = -P.classDegree v := by
    obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
    exact P.degreeVector_neg f
  { AddGroup.ofLeftAxioms
      (fun u v w ↦ P.classDegree_injective (by simp only [classDegree_add, add_assoc]))
      (fun v ↦ P.classDegree_injective (by rw [classDegree_add, h0, zero_add]))
      (fun v ↦ P.classDegree_injective (by rw [classDegree_add, hneg, h0, neg_add_cancel])) with
    add_comm := fun v w ↦ P.classDegree_injective (by
      rw [classDegree_add, classDegree_add, add_comm]) }

/-- **The degree homomorphism** `φ : [ΣA, Y]⁰_G → ℤ^R` (tom Dieck II(4.16)). -/
def degreeHom : letI := P.addCommGroup
    PointedGHomotopySet G (GSuspension.pt ha) y₀ →+ (R → ℤ) :=
  letI := P.addCommGroup
  AddMonoidHom.mk' P.classDegree P.classDegree_add

/-- The degree homomorphism is injective. -/
theorem degreeHom_injective : Function.Injective (letI := P.addCommGroup; P.degreeHom) :=
  P.classDegree_injective

omit [T2Space G] [FiniteFixedOrbits G] [T2Space A] in
/-- The image of the degree homomorphism in `ℤ^R`. -/
def degreeSubgroup : AddSubgroup (R → ℤ) where
  carrier := range fun f : PointedGMap G (GSuspension.pt ha) y₀ ↦ P.degreeVector f.toGMap
  zero_mem' := ⟨_, P.degreeVector_zero⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
    exact ⟨_, P.degreeVector_add f f'⟩
  neg_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, P.degreeVector_neg f⟩

omit [T2Space G] [FiniteFixedOrbits G] [T2Space A] in
/-- The degrees of all `G`-maps `ΣA → Y` belong to the image of the degree homomorphism. -/
theorem degreeVector_mem (f : GMap G (GSuspension ha) Y) :
    P.degreeVector f ∈ P.degreeSubgroup := by
  have := P.simplyConnected
  obtain ⟨f', hf'⟩ := exists_pointed_of_isGCofibration (GSuspension.isGCofibration ha K)
    P.base_fixed f
  exact ⟨f', funext fun H ↦ (congrFun (P.orientation.degree_eq_of_isGHomotopic hf') _).symm⟩

/-- If the degrees `d(f^K)` vanish for all `K ∈ R` which contain a conjugate of `H` and are
different from `H`, then `d(f^H)` is divisible by `|WH|`. -/
theorem dvd_degreeVector (f : GMap G (GSuspension ha) Y) (H : R)
    (hf : ∀ L : R, L ≠ H → (∃ g : G, mapConjSubgroup g H.1 ≤ L.1) → P.degreeVector f L = 0) :
    (Nat.card (NormalizerQuotient H.1) : ℤ) ∣ P.degreeVector f H := by
  have hHc := isClosed_of_mem_degreeSupport H.1 (P.representatives.subset H.2)
  let c := (GSuspension.zero ha P.base_fixed).toGMap
  obtain ⟨h, hh, -⟩ := P.assumptions.exists_isGHomotopyOn P.orientation P.finite_orbitTypes
    isClosedFamily_empty (isClosedFamily_aboveFamily (H := H.1)) (empty_subset _)
    (fun L hL _ _ ↦ P.dim_above L hL) (f₀ := f) (f₁ := c) (by
      rintro L ⟨g, hg⟩ -
      obtain ⟨g', hg'⟩ := P.representatives.exists_conj L L.2
      refine P.orientation.degree_eq_of_conj (H := ⟨_, P.representatives.subset hg'⟩)
        (P.dim_conj g' L L.2).symm g' rfl ?_
      have h1 : mapConjSubgroup (g' * g) H.1 < mapConjSubgroup g' L := by
        rw [mapConjSubgroup_mul]
        exact mapConjSubgroup_lt g' hg
      refine (hf ⟨_, hg'⟩ (fun h ↦ ?_) ⟨g' * g, h1.le⟩).trans
        (congrFun P.degreeVector_zero ⟨_, hg'⟩).symm
      rw [show mapConjSubgroup g' L = H.1 from congrArg Subtype.val h] at h1
      exact h1.ne (mapConjSubgroup_eq_of_le hHc h1.le)) (h₀ := fun p ↦ f.1 p.2)
      ⟨by fun_prop, fun g _ x _ ↦ f.2 g x, fun _ _ ↦ rfl, fun _ h ↦ absurd h (notMem_empty _)⟩
  have h1 := P.assumptions.degree_modEq_of_isGHomotopyOn P.orientation
    ⟨H, P.representatives.subset H.2⟩ isClosedFamily_aboveFamily (fun _ ↦ mem_aboveFamily_of_lt) hh
  have h2 : P.degreeVector c H = 0 := congrFun P.degreeVector_zero H
  have h3 : P.degreeVector f H ≡ 0 [ZMOD Nat.card (NormalizerQuotient H.1)] :=
    h1.trans (h2 ▸ Int.ModEq.refl _)
  exact Int.modEq_zero_iff_dvd.1 h3

/-- For `H ∈ R` there is a pointed `G`-map with `d(f^H) = |WH|` and `d(f^K) = 0` for all `K ∈ R`
which are not conjugate to a subgroup of `H`. -/
theorem exists_degreeVector_eq (H : R) : ∃ f : PointedGMap G (GSuspension.pt ha) y₀,
    P.degreeVector f.toGMap H = Nat.card (NormalizerQuotient H.1) ∧
      ∀ L : R, (¬ ∃ g : G, mapConjSubgroup g L.1 ≤ H.1) → P.degreeVector f.toGMap L = 0 := by
  have hH := P.representatives.subset H.2
  have hHc := isClosed_of_mem_degreeSupport H.1 hH
  have := P.simplyConnected
  let c := (GSuspension.zero ha P.base_fixed).toGMap
  let 𝔉 : Set (Subgroup G) := {L | ¬ ∃ g : G, mapConjSubgroup g L ≤ H.1}
  have h𝔉 : IsClosedFamily 𝔉 :=
    { conj := fun L hL g ⟨g', h⟩ ↦ hL ⟨g' * g, by rwa [mapConjSubgroup_mul]⟩
      mono := fun L hL L' hLL ⟨g, h⟩ ↦ hL ⟨g, (mapConjSubgroup_mono g hLL).trans h⟩ }
  obtain ⟨f, hf, hfc⟩ := P.assumptions.exists_degree_eq_of_family P.orientation ⟨H, hH⟩
    ((P.dim_above H hH.1).2.trans ((GSuspension.complex ha K).skeletonLT_mono (Nat.sub_le _ _))) h𝔉
    (fun h ↦ h ⟨1, (mapConjSubgroup_one H.1).le⟩)
    (fun L hL ⟨g, h⟩ ↦ by
      have h1 := (mapConjSubgroup_lt g hL).trans_le h
      exact h1.ne (mapConjSubgroup_eq_of_le hHc h1.le))
    c (d := Nat.card (NormalizerQuotient H.1)) (by
      rw [show P.orientation.degree c ⟨H, hH⟩ = 0 from congrFun P.degreeVector_zero H]
      exact Int.modEq_zero_iff_dvd.2 dvd_rfl)
  obtain ⟨f', hf'⟩ := exists_pointed_of_isGCofibration (GSuspension.isGCofibration ha K)
    P.base_fixed f
  have he := (P.isGHomotopic_iff f f'.toGMap).1 hf'
  refine ⟨f', (congrFun he H).symm.trans hf, fun L hL ↦ (congrFun he L).symm.trans ?_⟩
  refine Eq.trans ?_ (congrFun P.degreeVector_zero L)
  refine congrArg (mapDegree _ _) (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
  exact hfc x (h𝔉.mono L.1 hL _ fun l hl ↦ x.2 ⟨l, hl⟩)

/-- **tom Dieck II(4.18).** The image of the degree homomorphism has index `∏ |WH|` in `ℤ^R`, the
product over the representatives `H ∈ R` of the conjugacy classes in `φ(G, X, Y)`. -/
theorem index_degreeSubgroup [Fintype R] :
    P.degreeSubgroup.index = ∏ H : R, Nat.card (NormalizerQuotient H.1) := by
  refine index_eq_prod_of_triangular _ _ (fun H L ↦ ∃ g : G, mapConjSubgroup g H.1 ≤ L.1)
    (fun H ↦ Nat.card {M : R | ∃ g : G, mapConjSubgroup g M.1 ≤ H.1})
    (fun _ _ h ↦ P.representatives.eq_or_card_lt isClosed_of_mem_degreeSupport h) ?_ fun H ↦ ?_
  · rintro _ ⟨f, rfl⟩ H hf
    exact P.dvd_degreeVector f.toGMap H hf
  · obtain ⟨f, h1, h2⟩ := P.exists_degreeVector_eq H
    exact ⟨_, ⟨f, rfl⟩, h1, h2⟩

theorem range_degreeHom : letI := P.addCommGroup
    P.degreeHom.range = P.degreeSubgroup := by
  let := P.addCommGroup
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨f, rfl⟩ := PointedGHomotopySet.mk_surjective v
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨.mk G f, rfl⟩

end CellSuspensionHopf

end TopComb
