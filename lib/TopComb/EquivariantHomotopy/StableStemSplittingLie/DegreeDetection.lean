module

public import TopComb.AdditiveInvariant.Over.Group
public import TopComb.EquivariantHomotopy.FamilyHomology.JoinSaturation
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.IndexClasses
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.PointBasis

/-!
# Detection of the elements of `ω₀ᴳ(X⁺)` by degrees

Let `G` be a compact Lie group and `X` a Hausdorff `G`-space such that the path components of the
fixed point sets are open, for example a `G`-complex. For a closed subgroup `H` and a point
`x ∈ X^H` let `C` be the path component of `x` in `X^H`.

* `TopComb.LiePlusClasses.lieDegree_pointClass`: the degree `d_{H,C}` of the element `x(f)` of
  `f : G/K → X` is the Euler characteristic of the space of cosets in `(G/K)^H` which `f` maps
  to `C`.
* `TopComb.LiePlusClasses.eq_of_lieDegree`: the degrees `d_{H,C}`, for all closed subgroups `H` and
  all path components `C` of `X^H`, detect the elements of `ω₀ᴳ(X⁺)`.
* `TopComb.LiePlusClasses.lieTransfer_pointClass`: **the transfer is transitive** on the elements
  `x(f)`: for closed subgroups `J ⊂ H ⊂ G` and `x ∈ X^J` the transfer of `H ⊂ G` maps the element
  of `H/J → X` to the element of `G/J → X`.

For `X` a point the first two statements are the determination of `ω₀ᴳ` by the degrees
`deg f^H` and the values `χ((G/K)^H)` in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II.(8.4), p. 157.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

universe v

namespace TopComb

open OrbitComponent

/-- The path component of `x` in the space `X^H`. -/
def fixedPathComponent {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    (H : Subgroup G) (x : X) : Set (FixedCopy H X) := {y | JoinedIn (fixedSet H X) x y.1}

theorem isClopen_fixedPathComponent {G : Type} [Group G] {X : Type*} [TopologicalSpace X]
    [MulAction G X] (hX : HasOpenFixedComponents G X) {H : Subgroup G} {x : X}
    (hx : x ∈ fixedSet H X) : IsClopen (fixedPathComponent H x) := by
  have h1 : fixedPathComponent H x = pathComponent (⟨x, fun h ↦ hx h h.2⟩ : fixedPoints H X) :=
    Set.ext fun y ↦ joinedIn_fixedSet_iff (G := G) (H := H) (X := X) ⟨x, fun h ↦ hx h h.2⟩ y
  rw [h1]
  exact isClopen_pathComponent (hX H) _

/-- For a closed subgroup `H` with finite `NH/H` the set `(G/H)^H` is finite. -/
theorem finite_fixedPoints_quotient_self {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)] :
    Finite (fixedPoints H (G ⧸ H)) := by
  refine Set.Finite.subset (Set.finite_range (normalizerQuotientToCoset (H := H))) fun q hq ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨((⟨g, mem_normalizer_of_coset_mem_fixedPoints hG hH hq⟩ :
    Subgroup.normalizer (H : Set G)) : NormalizerQuotient H), normalizerQuotientToCoset_mk _⟩

namespace LiePlusClasses

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

section Degrees

variable {X : Type v} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- **The degrees of the elements** `x(f)`: for `f : G/K → X`, `gK ↦ g y`, and an open and closed
subset `C` of `X^H`, `d_{H,C}(x(f)) = χ({gK ∈ (G/K)^H | g y ∈ C})`. -/
theorem lieDegree_pointClass {H K : Subgroup G} (hK : IsClosed (K : Set G)) {y : X}
    (hy : y ∈ fixedSet K X) {C : Set (FixedCopy H X)} (hC : IsClopen C) :
    lieDegree hC (pointClass K hK y hy) = Cech.eulerChar
      {q : FixedCopy H (G ⧸ K) | fixedCopyMap H (OrbitComponent.pointMap K hy) q ∈ C} ∅ :=
  (isIndexClass_pointMap hK hy).lieDegree_eq hC

end Degrees

section Detection

variable {X : GSpaceCat.{0} G} [T2Space X]

/-- **Detection by degrees**: an element of `ω₀ᴳ(X⁺)` is zero if its degrees `d_{H,C}` vanish for
all closed subgroups `H` and all path components `C` of `X^H`. -/
theorem eq_zero_of_lieDegree (hX : HasOpenFixedComponents G X) (z : LiePlusClasses G X)
    (h : ∀ (H : Subgroup G) (_ : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X),
      lieDegree (isClopen_fixedPathComponent hX hx) z = 0) : z = 0 := by
  classical
  let b := lieComponentBasis (G := G) (X := X) hX
  by_contra hz
  have hne : (b.repr z).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h ↦ hz (b.repr.map_eq_zero_iff.1 h)
  obtain ⟨p, hp⟩ := Finset.exists_maximalFor (fun d : {c : ComponentClass G X //
    c.orbitType.HasFiniteWeylGroup} ↦ d.1) _ hne
  obtain ⟨x, hx⟩ := p.1.out.component_nonempty
  have hx' := p.1.out.component_subset hx
  have h1 := h p.1.out.sub p.1.out.isClosed_sub x hx'
  have hb (d : {c : ComponentClass G X // c.orbitType.HasFiniteWeylGroup}) {y : X}
      (hy : y ∈ d.1.out.component) : b d = pointClass d.1.out.sub d.1.out.isClosed_sub y
        (d.1.out.component_subset hy) := by
    refine (lieComponentBasis_apply hX d).trans ?_
    rw [← ComponentClass.lieTransferElement_ofPoint]
    refine congrArg _ (d.1.mk_out.symm.trans ?_)
    exact congrArg ComponentClass.mk (OrbitComponent.eq_ofPoint hy)
  rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    Finset.sum_eq_single p] at h1
  · rw [map_zsmul, hb p hx, lieDegree_pointClass, smul_eq_mul] at h1
    refine (mul_ne_zero (Finsupp.mem_support_iff.1 hp.1) ?_) h1
    have hf : Finite (NormalizerQuotient p.1.out.sub) := by
      have h2 := p.2
      rw [← p.1.mk_out] at h2
      exact h2
    have hf' := finite_fixedPoints_quotient_self hG.out p.1.out.isClosed_sub
    have hf'' : Finite (FixedCopy p.1.out.sub (G ⧸ p.1.out.sub)) := hf'
    have hT : T2Space (FixedCopy p.1.out.sub (G ⧸ p.1.out.sub)) := by
      have : IsClosed (p.1.out.sub : Set G) := p.1.out.isClosed_sub
      exact inferInstanceAs (T2Space (fixedPoints p.1.out.sub (G ⧸ p.1.out.sub)))
    rw [(Cech.eulerChar_of_finite _).2, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
    refine ⟨⟨⟨⟨((1 : G) : G ⧸ p.1.out.sub),
      fun h ↦ unitCoset_mem_fixedSet p.1.out.sub (h : G) h.2⟩, ?_⟩⟩, inferInstance⟩
    change JoinedIn _ x ((1 : G) • x)
    rw [one_smul]
    exact JoinedIn.refl hx'
  · intro d hd hdp
    obtain ⟨y, hy⟩ := d.1.out.component_nonempty
    rw [map_zsmul, hb d hy, lieDegree_pointClass, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    have : IsEmpty {q : FixedCopy p.1.out.sub (G ⧸ d.1.out.sub) | fixedCopyMap p.1.out.sub
        (OrbitComponent.pointMap d.1.out.sub (d.1.out.component_subset hy)) q ∈
          fixedPathComponent p.1.out.sub x} := by
      refine ⟨fun ⟨⟨q, hq⟩, hq'⟩ ↦ hdp ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hle : p.1 ≤ d.1 := nonempty_hom_iff.2 ⟨g, fun h hh ↦ ?_, y, hy,
        (mem_component_iff_joinedIn hx).2 hq'⟩
      · exact Subtype.ext (ComponentClass.le_antisymm' (hp.2 hd hle) hle)
      · have h2 : ((h * g : G) : G ⧸ d.1.out.sub) = (g : G ⧸ d.1.out.sub) := hq ⟨h, hh⟩
        have h3 := QuotientGroup.eq.1 h2.symm
        rwa [← mul_assoc] at h3
    rw [(Cech.eulerChar_of_finite _).2, Nat.card_of_isEmpty, Nat.cast_zero]
  · exact fun hp' ↦ (hp' hp.1).elim

/-- **Detection by degrees**: the elements of `ω₀ᴳ(X⁺)` are determined by their degrees `d_{H,C}`,
for all closed subgroups `H` and all path components `C` of `X^H`. -/
theorem eq_of_lieDegree (hX : HasOpenFixedComponents G X) {z w : LiePlusClasses G X}
    (h : ∀ (H : Subgroup G) (_ : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X),
      lieDegree (isClopen_fixedPathComponent hX hx) z =
        lieDegree (isClopen_fixedPathComponent hX hx) w) : z = w :=
  sub_eq_zero.1 (eq_zero_of_lieDegree hX _ fun H hH x hx ↦ by rw [map_sub, h H hH x hx, sub_self])

/-- **The transfer is transitive** on the elements `x(f)`: for closed subgroups `J ⊂ H ⊂ G` and
`x ∈ X^J` the transfer `ω₀ᴴ(X⁺) → ω₀ᴳ(X⁺)` maps the element of `H/J → X`, `hJ ↦ h x`, to the
element of `G/J → X`, `gJ ↦ g x`. -/
theorem lieTransfer_pointClass (hX : HasOpenFixedComponents G X) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [CompactSpace H]
    [Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)] {J : Subgroup H}
    (hJ : IsClosed (J : Set H)) (hJ' : IsClosed ((J.map H.subtype : Subgroup G) : Set G)) {x : X}
    (hx : x ∈ fixedSet J X) (hx' : x ∈ fixedSet (J.map H.subtype) X) :
    lieTransfer H hH (pointClass J hJ x hx) = pointClass (J.map H.subtype) hJ' x hx' := by
  have : CompactSpace (G ⧸ J.map H.subtype) := inferInstance
  exact eq_of_lieDegree hX fun K hK y hy ↦
    ((isIndexClass_lieTransfer_pointMap hH hJ hx hx').lieDegree_eq _).trans
      (lieDegree_pointClass hJ' hx' _).symm

end Detection

end LiePlusClasses

end TopComb
