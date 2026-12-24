module

public import TopComb.GCW.HopfTheorem.SuspensionDegree
public import TopComb.GCW.HopfTheorem.TriangularIndex
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The image of the degree homomorphism

Let `G` be a finite group, `X = ΣA` the suspension of a pointed `G`-complex, and `Y` a `G`-space
such that the assumptions `TopComb.HopfAssumptions` hold, `1 + dim X^{>K} < n(K)` and `n(K) ≠ 1` for
all `K` in `φ(G, X, Y)`, and `Y^G` is simply connected. Let `R` be a set of representatives for the
conjugacy classes in `φ(G, X, Y)`. T. tom Dieck, *Transformation Groups*, p. 130.

* `TopComb.HopfRepresentatives`: sets of representatives; they exist
  (`TopComb.exists_hopfRepresentatives`).
* `TopComb.SuspensionHopf`: the assumptions above, with orientations.
* `TopComb.SuspensionHopf.degreeVector`: the map `f ↦ (d(f^H))_H` to `ℤ^R`; it is injective on
  pointed `G`-homotopy classes (`TopComb.SuspensionHopf.isPointedGHomotopic_iff`) and additive
  (`TopComb.SuspensionHopf.degreeVector_add`) (II(4.16)).
* `TopComb.SuspensionHopf.addCommGroup`, `TopComb.SuspensionHopf.degreeHom`: the group
  `[ΣA, Y]⁰_G` and the degree homomorphism.
* `TopComb.SuspensionHopf.degreeSubgroup`, `TopComb.SuspensionHopf.index_degreeSubgroup`: its
  image has index `∏ |WH|` (II(4.18)).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)
open scoped GSuspension

variable {G : Type} [Group G]

theorem card_mapConjSubgroup (g : G) (H : Subgroup G) :
    Nat.card (mapConjSubgroup g H) = Nat.card H :=
  Nat.card_image_of_injective (MulAut.conj g).injective (H : Set G)

theorem card_lt_of_lt [Finite G] {H L : Subgroup G} (h : H < L) : Nat.card H < Nat.card L :=
  Set.ncard_lt_ncard (s := (H : Set G)) (t := L) h (toFinite _)

section Conjugation

variable {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousConstSMul G X] [ContinuousConstSMul G Y] {n : Subgroup G → ℕ} {H L : Subgroup G}

/-- If two `G`-maps have the same degree on `X^H`, they have the same degree on `X^L` for the groups
`L` which are conjugate to `H`. -/
theorem HopfOrientation.degree_eq_of_conj (O : HopfOrientation G X Y n)
    (hn : ∀ g H, n (mapConjSubgroup g H) = n H) (hL : L ∈ hopfSupport X Y n)
    (hH : H ∈ hopfSupport X Y n) (h0L : 0 < n L) (h0 : 0 < n H) (g : G)
    (h : mapConjSubgroup g L = H)
    {f f' : GMap G X Y} (hd : O.degree hH h0 f = O.degree hH h0 f') :
    O.degree hL h0L f = O.degree hL h0L f' := by
  obtain ⟨oX, oY, ho⟩ := exists_transport (X := X) (Y := Y) g h (q := n H)
    ((hn g L).symm.trans (congrArg n h)) (O.source L hL h0L) (O.target L hL h0L)
  refine (ho f).symm.trans (Eq.trans ?_ (ho f'))
  rw [mapDegree_eq_iff, (O.target H hH h0).eq_smul_generator oY.generator, map_zsmul, map_zsmul,
    (mapDegree_eq_iff (O.source H hH h0) (O.target H hH h0) _ _).1 hd]

variable (X Y) in
/-- A set of representatives for the conjugacy classes in `φ(G, X, Y)`. -/
structure HopfRepresentatives (n : Subgroup G → ℕ) (R : Set (Subgroup G)) : Prop where
  subset : R ⊆ hopfSupport X Y n
  exists_conj : ∀ L ∈ hopfSupport X Y n, ∃ g : G, mapConjSubgroup g L ∈ R
  eq_of_conj : ∀ H ∈ R, ∀ g : G, mapConjSubgroup g H ∈ R → mapConjSubgroup g H = H

omit [TopologicalSpace X] [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
variable (X Y) in
/-- Sets of representatives for the conjugacy classes in `φ(G, X, Y)` exist. -/
theorem exists_hopfRepresentatives (n : Subgroup G → ℕ) : ∃ R, HopfRepresentatives X Y n R := by
  let S : Setoid (hopfSupport X Y n) :=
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

end Conjugation

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] {A : Type} [MulAction G A]
  [TopologicalSpace A] [T2Space A] [ContinuousSMul G A] {a₀ : A} {ha : ∀ g : G, g • a₀ = a₀}
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {n : Subgroup G → ℕ} {R : Set (Subgroup G)}

variable (ha K y₀ n R) in
/-- The assumptions for the degree homomorphism of tom Dieck II(4.16) on the maps from the
suspension `X = ΣA` of the pointed `G`-complex `A` to `Y`, together with orientations and a set `R`
of representatives for the conjugacy classes in `φ(G, X, Y)`. -/
structure SuspensionHopf where
  assumptions : HopfAssumptions (GSuspension.complex ha K) Y n
  /-- The orientations `z(K, X)` and `z(K, Y)`. -/
  orientation : HopfOrientation G (GSuspension ha) Y n
  dim_conj : ∀ g H, n (mapConjSubgroup g H) = n H
  dim_above : ∀ H ∈ hopfSupport (GSuspension ha) Y n, 0 < n H ∧
    fixedAbove H (GSuspension ha) ⊆ (GSuspension.complex ha K).skeletonLT (n H - 1)
  dim_ne_one : ∀ H ∈ hopfSupport (GSuspension ha) Y n, n H ≠ 1
  base_fixed : y₀ ∈ MulAction.fixedPoints G Y
  simplyConnected : SimplyConnectedSpace (MulAction.fixedPoints G Y)
  representatives : HopfRepresentatives (GSuspension ha) Y n R

namespace SuspensionHopf

variable (P : SuspensionHopf ha y₀ K n R)

/-- The degrees `d(f^H)` for `H ∈ R`. -/
def degreeVector (f : GMap G (GSuspension ha) Y) (H : R) : ℤ :=
  P.orientation.degree (P.representatives.subset H.2)
    (P.dim_above H (P.representatives.subset H.2)).1 f

/-- `G`-maps with the same degrees for all `H ∈ R` are `G`-homotopic. -/
theorem isGHomotopic_iff (f f' : GMap G (GSuspension ha) Y) :
    IsGHomotopic G f.1 f'.1 ↔ P.degreeVector f = P.degreeVector f' := by
  rw [P.assumptions.isGHomotopic_iff P.orientation P.dim_above P.dim_ne_one f f']
  refine ⟨fun h ↦ funext fun H ↦ h H.1 (P.representatives.subset H.2), fun h L hL ↦ ?_⟩
  obtain ⟨g, hg⟩ := P.representatives.exists_conj L hL
  exact P.orientation.degree_eq_of_conj P.dim_conj hL (P.representatives.subset hg) _
    (P.dim_above _ (P.representatives.subset hg)).1 g rfl (congrFun h ⟨_, hg⟩)

/-- **tom Dieck II(4.16), injectivity.** Pointed `G`-maps with the same degrees for all `H ∈ R` are
pointed `G`-homotopic. -/
theorem isPointedGHomotopic_iff (f f' : PointedGMap G (GSuspension.pt ha) y₀) :
    IsPointedGHomotopic G (GSuspension.pt ha) y₀ f.1 f'.1 ↔
      P.degreeVector f.toGMap = P.degreeVector f'.toGMap := by
  have := P.simplyConnected
  rw [← P.isGHomotopic_iff]
  exact ⟨fun h ↦ h.isGHomotopic, fun h ↦
    h.isPointedGHomotopic (GSuspension.isGCofibration ha K) f.2.2 f'.2.2⟩

omit [T2Space A] in
/-- **tom Dieck II(4.16), additivity.** -/
theorem degreeVector_add (f f' : PointedGMap G (GSuspension.pt ha) y₀) :
    P.degreeVector (GSuspension.add ha f f').toGMap =
      P.degreeVector f.toGMap + P.degreeVector f'.toGMap :=
  funext fun H ↦ GSuspension.mapDegree_add ha (GSuspension.isGCofibration ha K)
    (P.dim_above H (P.representatives.subset H.2)).1 P.base_fixed _ _ f f'

omit [T2Space A] in
theorem degreeVector_neg (f : PointedGMap G (GSuspension.pt ha) y₀) :
    P.degreeVector (GSuspension.neg ha f).toGMap = -P.degreeVector f.toGMap :=
  funext fun H ↦ GSuspension.mapDegree_neg ha (GSuspension.isGCofibration ha K)
    (P.dim_above H (P.representatives.subset H.2)).1 P.base_fixed _ _ f

omit [T2Space A] in
theorem degreeVector_zero : P.degreeVector (GSuspension.zero ha P.base_fixed).toGMap = 0 :=
  funext fun H ↦ GSuspension.mapDegree_zero ha
    (P.dim_above H (P.representatives.subset H.2)).1 P.base_fixed _ _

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

/-- If the degrees `d(f^K)` vanish for all `K ∈ R` which contain a conjugate of `H` and are
different from `H`, then `d(f^H)` is divisible by `|WH|`. -/
theorem dvd_degreeVector (f : GMap G (GSuspension ha) Y) (H : R)
    (hf : ∀ L : R, L ≠ H → (∃ g : G, mapConjSubgroup g H.1 ≤ L.1) → P.degreeVector f L = 0) :
    (Nat.card (NormalizerQuotient H.1) : ℤ) ∣ P.degreeVector f H := by
  have hH := P.representatives.subset H.2
  let c := (GSuspension.zero ha P.base_fixed).toGMap
  obtain ⟨h, hh⟩ := P.assumptions.exists_isGHomotopyOn P.orientation P.dim_above P.dim_ne_one f c
    (isClosedFamily_aboveFamily (H := H.1)) (by
      rintro L hL ⟨g, hg⟩
      obtain ⟨g', hg'⟩ := P.representatives.exists_conj L hL
      refine P.orientation.degree_eq_of_conj P.dim_conj hL (P.representatives.subset hg') _
        (P.dim_above _ (P.representatives.subset hg')).1 g' rfl ?_
      have h1 : mapConjSubgroup (g' * g) H.1 < mapConjSubgroup g' L := by
        rw [mapConjSubgroup_mul]
        exact mapConjSubgroup_lt g' hg
      refine (hf ⟨_, hg'⟩ (fun h ↦ ?_) ⟨g' * g, h1.le⟩).trans
        (congrFun P.degreeVector_zero ⟨_, hg'⟩).symm
      have h2 := card_lt_of_lt h1
      rw [card_mapConjSubgroup, show mapConjSubgroup g' L = H.1 from congrArg Subtype.val h] at h2
      exact h2.false)
  have h1 := P.assumptions.degree_modEq_of_isGHomotopyOn P.orientation hH (by
    have := P.dim_above H hH
    have := P.dim_ne_one H hH
    omega) isClosedFamily_aboveFamily (fun _ ↦ mem_aboveFamily_of_lt) hh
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
  have := P.simplyConnected
  have h2 : 2 ≤ n H.1 := by
    have := P.dim_above H hH
    have := P.dim_ne_one H hH
    omega
  let c := (GSuspension.zero ha P.base_fixed).toGMap
  let 𝔉 : Set (Subgroup G) := {L | ¬ ∃ g : G, mapConjSubgroup g L ≤ H.1}
  have h𝔉 : IsClosedFamily 𝔉 :=
    { conj := fun L hL g ⟨g', h⟩ ↦ hL ⟨g' * g, by rwa [mapConjSubgroup_mul]⟩
      mono := fun L hL L' hLL ⟨g, h⟩ ↦ hL ⟨g, (mapConjSubgroup_mono g hLL).trans h⟩ }
  obtain ⟨f, hf, hfc⟩ := P.assumptions.exists_degree_eq_of_family P.orientation hH h2
    ((P.dim_above H hH).2.trans ((GSuspension.complex ha K).skeletonLT_mono (Nat.sub_le _ _))) h𝔉
    (fun h ↦ h ⟨1, (mapConjSubgroup_one H.1).le⟩)
    (fun L hL ⟨g, h⟩ ↦ by
      have h1 := (card_lt_of_lt hL).trans_le
        ((card_mapConjSubgroup g L).symm.le.trans (Subgroup.card_le_of_le h))
      exact h1.false) c (d := Nat.card (NormalizerQuotient H.1)) (by
      rw [show P.orientation.degree hH _ c = 0 from congrFun P.degreeVector_zero H]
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
    (fun H ↦ Nat.card H.1) ?_ ?_ fun H ↦ ?_
  · rintro H L ⟨g, hg⟩
    rcases hg.eq_or_lt with h | h
    · refine .inl (Subtype.ext ?_)
      rw [← h]
      exact P.representatives.eq_of_conj H.1 H.2 g (h ▸ L.2)
    · have h1 := card_lt_of_lt h
      rw [card_mapConjSubgroup] at h1
      exact .inr h1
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

end SuspensionHopf

end TopComb
