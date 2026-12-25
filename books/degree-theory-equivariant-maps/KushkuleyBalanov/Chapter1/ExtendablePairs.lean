module

public import TopComb.TransformationGroups.LocallyConnectedExtension
public import TopComb.TransformationGroups.StratumSections

/-!
# Chapter 1, §1.3. Extendable pairs

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, pp. 23 and
28–29. Let `X` and `Y` be `G`-spaces and let `(H₀), …, (H_m)` be an admissible indexing of the set
`Or(X) ∪ Or(Y)` of their orbit types: larger isotropy types come first. The filtrations (1.1) and
(1.2) consist of the subspaces `X_i` and `Y_i` of the points with one of the types `(H₀), …, (H_i)`.

* `IsAdmissibleIndexing`: admissible indexings of `Or(X) ∪ Or(Y)`;
* `orbitTypeStage X H i`: the invariant subspace `X_i`, closed for a compact group
  (`IsAdmissibleIndexing.isClosed_orbitTypeStage`);
* `IsExtendablePair H X Y`: the pair `(X, Y)` is `(G, F_X, F_Y)`-extendable;
* `corollary_1_6_strata`, `corollary_1_6_metric`, `corollary_1_6_metric_finite`: sufficient
  conditions in terms of the connectivity of the sets `Y^{G_x}`.

The book numbers the orbit types from `1`, here the first index is `0`.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction TopComb

namespace KushkuleyBalanov

section Filtration

variable {G : Type*} [Group G] {m : ℕ}

/-- The condition of p. 23 on an indexing of the orbit types: `(H_i) < (H_j)` implies `j < i`. The
order of `OrbitType G` is subconjugacy. Every orbit type of `X` and of `Y` occurs in the list, and
every member of the list is an orbit type of `X` or of `Y`. -/
structure IsAdmissibleIndexing (H : Fin (m + 1) → Subgroup G) (X Y : Type*) [MulAction G X]
    [MulAction G Y] : Prop where
  ordered : ∀ i j, OrbitType.mk (H i) < OrbitType.mk (H j) → j < i
  mem_left : ∀ x : X, ∃ i, orbitTypeOf G x = OrbitType.mk (H i)
  mem_right : ∀ y : Y, ∃ i, orbitTypeOf G y = OrbitType.mk (H i)
  occurs : ∀ i, (∃ x : X, orbitTypeOf G x = OrbitType.mk (H i)) ∨
    ∃ y : Y, orbitTypeOf G y = OrbitType.mk (H i)

/-- The stage `X_i = {x ∈ X | (G_x) = (H_j) for some j ≤ i}` of the filtration (1.1), p. 23. It is
an invariant subspace. -/
def orbitTypeStage (X : Type*) [MulAction G X] (H : Fin (m + 1) → Subgroup G) (i : Fin (m + 1)) :
    SubMulAction G X where
  carrier := {x | ∃ j ≤ i, orbitTypeOf G x = OrbitType.mk (H j)}
  smul_mem' g x := fun ⟨j, hj, h⟩ => ⟨j, hj, (orbitTypeOf_smul _ g x).trans h⟩

theorem mem_orbitTypeStage {X : Type*} [MulAction G X] {H : Fin (m + 1) → Subgroup G}
    {i : Fin (m + 1)} {x : X} :
    x ∈ orbitTypeStage X H i ↔ ∃ j ≤ i, orbitTypeOf G x = OrbitType.mk (H j) := Iff.rfl

theorem orbitTypeStage_mono (X : Type*) [MulAction G X] (H : Fin (m + 1) → Subgroup G) :
    Monotone (orbitTypeStage X H) :=
  fun _ _ hij _ ⟨j, hj, h⟩ => ⟨j, hj.trans hij, h⟩

variable {X Y : Type*} [MulAction G X] [MulAction G Y] {H : Fin (m + 1) → Subgroup G}

/-- The last stage of the filtration is the whole space. -/
theorem IsAdmissibleIndexing.orbitTypeStage_last (h : IsAdmissibleIndexing H X Y) :
    orbitTypeStage X H (Fin.last m) = ⊤ := by
  refine SetLike.ext fun x => ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨j, hj⟩ := h.mem_left x
  exact ⟨j, Fin.le_last j, hj⟩

theorem IsAdmissibleIndexing.symm (h : IsAdmissibleIndexing H X Y) : IsAdmissibleIndexing H Y X :=
  ⟨h.ordered, h.mem_right, h.mem_left, fun i => (h.occurs i).symm⟩

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- In an admissible indexing, a point of `X` whose orbit type lies above `(H_j)` in the order of
`OrbitType G` has one of the types `(H₀), …, (H_j)`. -/
theorem IsAdmissibleIndexing.exists_le_of_mk_le [TopologicalSpace X] [T1Space X]
    [ContinuousSMul G X] (h : IsAdmissibleIndexing H X Y) {j : Fin (m + 1)} {x : X}
    (hx : OrbitType.mk (H j) ≤ orbitTypeOf G x) :
    ∃ l ≤ j, orbitTypeOf G x = OrbitType.mk (H l) := by
  have hc : IsClosed (stabilizer G x : Set G) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const (f := fun g : G => g))
  obtain ⟨l, hl⟩ := h.mem_left x
  by_cases hge : orbitTypeOf G x ≤ OrbitType.mk (H j)
  · exact ⟨j, le_rfl, orbitType_mk_eq_of_le_of_le hc hge hx⟩
  · exact ⟨l, (h.ordered j l (lt_of_le_not_ge (hl ▸ hx) (hl ▸ hge))).le, hl⟩

/-- An equivariant map from `X` to `Y`, defined at a point of `X_i`, takes a value in `Y_i`. -/
theorem IsAdmissibleIndexing.mem_orbitTypeStage_of_stabilizer_le [TopologicalSpace Y] [T1Space Y]
    [ContinuousSMul G Y] (h : IsAdmissibleIndexing H X Y) {i : Fin (m + 1)} {x : X}
    (hx : x ∈ orbitTypeStage X H i) {y : Y} (hy : stabilizer G x ≤ stabilizer G y) :
    y ∈ orbitTypeStage Y H i := by
  obtain ⟨j, hj, hjx⟩ := hx
  obtain ⟨l, hl, hly⟩ := h.symm.exists_le_of_mk_le (hjx.symm.le.trans (orbitType_mk_mono hy))
  exact ⟨l, hl.trans hj, hly⟩

/-- **The filtration (1.1) consists of closed subspaces** (p. 23), for a compact group. -/
theorem IsAdmissibleIndexing.isClosed_orbitTypeStage [TopologicalSpace X] [T2Space X]
    [ContinuousSMul G X] (h : IsAdmissibleIndexing H X Y) (i : Fin (m + 1)) :
    IsClosed (orbitTypeStage X H i : Set X) := by
  have he : (orbitTypeStage X H i : Set X) = ⋃ j ∈ Iic i, pointsOfTypeLE G (H j) := by
    ext x
    simp only [mem_iUnion, SetLike.mem_coe, exists_prop, mem_Iic]
    constructor
    · rintro ⟨j, hj, hjx⟩
      exact ⟨j, hj, pointsOfType_subset_pointsOfTypeLE hjx⟩
    · rintro ⟨j, hj, hjx⟩
      obtain ⟨l, hl, hlx⟩ := h.exists_le_of_mk_le hjx
      exact ⟨l, hl.trans hj, hlx⟩
  rw [he]
  exact (finite_Iic i).isClosed_biUnion fun j _ => isClosed_pointsOfTypeLE

end Filtration

variable {G : Type*} [Group G] {m : ℕ} {H : Fin (m + 1) → Subgroup G} {X Y : Type*}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- **Extendable pairs** (p. 28). The pair `(X, Y)` is `(G, F_X, F_Y)`-extendable, for the
filtrations of `X` and `Y` given by an admissible indexing of their orbit types, if

* there is an equivariant map `X → Y`;
* for every `i`, every equivariant map `X_i → Y_i` has an equivariant extension over `X`. -/
structure IsExtendablePair (H : Fin (m + 1) → Subgroup G) (X Y : Type*) [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y] : Prop where
  exists_map : ∃ f : C(X, Y), ∀ (g : G) (x : X), f (g • x) = g • f x
  exists_extension : ∀ (i : Fin (m + 1)) (f : C(orbitTypeStage X H i, orbitTypeStage Y H i)),
    (∀ (g : G) (x : orbitTypeStage X H i), f (g • x) = g • f x) →
      ∃ F : C(X, Y), (∀ (g : G) (x : X), F (g • x) = g • F x) ∧
        ∀ x : orbitTypeStage X H i, F x = f x

variable [MetrizableSpace X] [MetrizableSpace Y]

/-- **Corollary 1.6** (p. 29) in terms of the orbit strata. Let the compact Lie group `G` act on
the metric spaces `X` and `Y` with finitely many orbit types. Suppose that there is an equivariant
map from the first stage of the filtration of `X` to the first stage of the filtration of `Y`, and
that for each `x` outside the first stage there is a number `n` such that the points of the orbit
type `(G_x)` have an image of dimension at most `n` in `X/G` and `Y^{G_x}` is locally and globally
`k`-connected for each `k < n`. Then `(X, Y)` is an extendable pair. -/
theorem corollary_1_6_strata [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G X] [ContinuousSMul G Y] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsAdmissibleIndexing H X Y)
    (h₁ : ∃ f : C(orbitTypeStage X H 0, orbitTypeStage Y H 0),
      ∀ (g : G) (x : orbitTypeStage X H 0), f (g • x) = g • f x)
    (hd : ∀ x ∉ orbitTypeStage X H 0, ∃ n : ℕ,
      HasCoveringDimLE (Quotient.mk (orbitRel G X) '' pointsOfType G (stabilizer G x) :
        Set (orbitRel.Quotient G X)) n ∧
      IsLocallyConnBelow n (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow n (fixedSubMulAction (stabilizer G x) Y)) :
    IsExtendablePair H X Y := by
  have key : ∀ (i : Fin (m + 1)) (f : C(orbitTypeStage X H i, orbitTypeStage Y H i)),
      (∀ (g : G) (x : orbitTypeStage X H i), f (g • x) = g • f x) →
        ∃ F : C(X, Y), (∀ (g : G) (x : X), F (g • x) = g • F x) ∧
          ∀ x : orbitTypeStage X H i, F x = f x := by
    intro i f hf
    have hfin : (orbitTypeOf G '' (orbitTypeStage X H i : Set X)ᶜ).Finite := by
      refine (finite_range fun j => OrbitType.mk (H j)).subset ?_
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨j, hj⟩ := h.mem_left x
      exact ⟨j, hj.symm⟩
    have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
    exact exists_equivariant_extension_of_isLocallyConnBelow hG (h.isClosed_orbitTypeStage i)
      (fun g x hx => (orbitTypeStage X H i).smul_mem g hx) hfin
      (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨n, hn, hl⟩ := hd x fun hx' => hx (orbitTypeStage_mono X H (Fin.zero_le i) hx')
        exact ⟨n, (IsEmbedding.subtypeVal.codRestrict _ fun q =>
          image_mono sdiff_subset q.2).hasCoveringDimLE hn, hl⟩)
      (⟨fun x => (f x : Y), continuous_subtype_val.comp f.continuous⟩ : C(orbitTypeStage X H i, Y))
      fun g x => congrArg Subtype.val (hf g x)
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨F, hF, -⟩ := key 0 f hf
  exact ⟨⟨F, hF⟩, key⟩

/-- **Corollary 1.6** (p. 29) with the dimension of the fixed point sets. Let the compact Lie group
`G` act on the metric spaces `X` and `Y` with finitely many orbit types. Suppose that there is an
equivariant map from the first stage of the filtration of `X` to the first stage of the filtration
of `Y`, and that for each `x` outside the first stage there is a number `n ≥ dim X^{G_x}` such that
`Y^{G_x}` is locally and globally `k`-connected for each `k ≤ n`. Then `(X, Y)` is an extendable
pair. If the groups `W(G_x)` are finite, this is the statement of the book. -/
theorem corollary_1_6_metric [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G X] [ContinuousSMul G Y] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsAdmissibleIndexing H X Y)
    (h₁ : ∃ f : C(orbitTypeStage X H 0, orbitTypeStage Y H 0),
      ∀ (g : G) (x : orbitTypeStage X H 0), f (g • x) = g • f x)
    (hd : ∀ x ∉ orbitTypeStage X H 0, ∃ n : ℕ,
      HasCoveringDimLE (fixedSubMulAction (stabilizer G x) X) n ∧
      IsLocallyConnBelow (n + 1) (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow (n + 1) (fixedSubMulAction (stabilizer G x) Y)) :
    IsExtendablePair H X Y := by
  refine corollary_1_6_strata hG h h₁ fun x hx => ?_
  obtain ⟨n, hn, hl, hc⟩ := hd x hx
  exact ⟨n, hasCoveringDimLE_orbit_image_of_fixedSubMulAction
    (fun g _ hy => smul_mem_pointsOfType g hy) hG
    (fun _ hy => orbitTypeOf_eq_mk_iff_isOrbitOfType.mp hy) hn,
    hl.mono (Nat.le_succ n), hc.mono (Nat.le_succ n)⟩

/-- **Corollary 1.6** (p. 29) for a finite group `G`. Suppose that there is an equivariant map from
the first stage of the filtration of `X` to the first stage of the filtration of `Y`, and that for
each `x` outside the first stage there is a number `n ≥ dim X^{G_x}` such that `Y^{G_x}` is locally
and globally `k`-connected for each `k ≤ n`. Then `(X, Y)` is an extendable pair. -/
theorem corollary_1_6_metric_finite [Finite G] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (h : IsAdmissibleIndexing H X Y)
    (h₁ : ∃ f : C(orbitTypeStage X H 0, orbitTypeStage Y H 0),
      ∀ (g : G) (x : orbitTypeStage X H 0), f (g • x) = g • f x)
    (hd : ∀ x ∉ orbitTypeStage X H 0, ∃ n : ℕ,
      HasCoveringDimLE (fixedSubMulAction (stabilizer G x) X) n ∧
      IsLocallyConnBelow (n + 1) (fixedSubMulAction (stabilizer G x) Y) ∧
      IsConnBelow (n + 1) (fixedSubMulAction (stabilizer G x) Y)) :
    IsExtendablePair H X Y := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact corollary_1_6_metric (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology G)
    h h₁ hd

end KushkuleyBalanov
