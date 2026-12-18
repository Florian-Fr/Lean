module

public import TopComb.TransformationGroups.StrataDimension
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Dimension estimates for the orbit-type strata

Section IV.3 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 182–185: Theorem IV.3.3 (the strata are topological manifolds), Lemma IV.3.5,
Theorem IV.3.6, Proposition IV.3.7, Theorem IV.3.8 and the estimates (3.10), for a compact Lie
group `G` acting locally smoothly on a Hausdorff, second countable space `X`. Dimension is
covering dimension (`coveringDim`, in `WithBot ℕ∞`), and the dimension bounds are stated
additively: `dim A + k ≤ dim B` for the book's `dim A ≤ dim B - k`.

## Main results

* `IsLocallySmooth.metrizableSpace`, `countable_range_orbitTypeOf`: such an `X` is metrizable and
  has only countably many orbit types;
* `exists_isLocallyEuclideanAt_pointsOfType`, `exists_isLocallyEuclideanAt_quotientPointsOfType`:
  Theorem IV.3.3, `X_(K)` and `X*_(K)` are topological manifolds (of possibly varying dimension);
* `coveringDim_eq_iSup_inter_pointsOfType`, `coveringDim_eq_iSup_inter_quotientPointsOfType`:
  Lemma IV.3.5;
* `coveringDim_closure_diff_connectedComponentIn_add_one_le`,
  `coveringDim_closure_diff_quotientPointsOfType_add_one_le`: Theorem IV.3.6;
* `coveringDim_singularSet_add_two_le`, `coveringDim_exceptionalSet_add_one_le`:
  Proposition IV.3.7;
* `mem_singularSet_iff`, `mem_exceptionalSet_iff`: for a principal isotropy group `H`, `B_(H)` and
  `E_(H)` are the points on singular and on exceptional orbits;
* `coveringDim_orbitSpace_add_eq`, `coveringDim_image_singularSet_union_exceptionalSet_add_le`,
  `isClosed_setOf_not_isPrincipalOrbit_coveringDim_le`,
  `coveringDim_setOf_not_isPrincipalOrbit_coveringDim_le`,
  `coveringDim_singularSet_add_two_le_and_union_add_one_le`: Theorem IV.3.8, for `X` locally
  Euclidean of dimension `n` with connected orbit space;
* `IsSpecialExceptionalOrbit`, `coveringDim_exceptionalSet_diff_add_two_le`,
  `coveringDim_image_exceptionalSet_diff_add_le`: special exceptional orbits and the estimates
  (3.10).

## Method

Every estimate is local. At a point `z` with a linear slice `S ≅ ℝᵐ` on which `G_z` acts by `ρ`,
with `b = dim (ℝᵐ)^ρ` and `c = dim G/G_z`, the stratum `X_(G_z)` is locally Euclidean of dimension
`c + b` and `X*_(G_z)` of dimension `b` (`exists_local_strata`). If `z` lies in the closure of
another stratum `X_(K)`, the slice meets `X_(K)` in a point `s` whose coordinate is not fixed by
`ρ`; moving `s` along the fixed vectors and radially gives an embedded `(b + 1)`-ball of orbits of
type `G/K`, so `dim X*_(K) ≥ b + 1` near `z` and `dim X_(K) ≥ dim G/K + b + 1`. The local bounds
are assembled by the countable sum theorem over the strata, which are locally closed
(`coveringDim_add_le_of_isLocallyEuclideanAt`), in place of the induction over the orbit types
in the proof of Lemma IV.3.5; Lemma IV.3.4 is not needed. For (3.10), a linear slice `ℝᵐ` at an
exceptional point satisfies `dim G/H + m ≤ n`: the finite group `G_x/H` acts freely near a
principal point of the slice, so a small ball embeds in `X*_(H)`, of dimension `n - dim G/H`.
-/

@[expose] public section

noncomputable section

open Set Topology Module TopologicalSpace MulAction Function

open scoped Pointwise

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-! ### Global properties of locally smooth actions -/

section Global

/-- Every point of a locally smooth space has a neighbourhood homeomorphic to a Euclidean
space. -/
theorem IsLocallySmooth.exists_isLocallyEuclideanAt
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) [T2Space X]
    (x : X) :
    ∃ n, IsLocallyEuclideanAt x n := by
  obtain ⟨U, n, hU, hxU, ⟨e⟩⟩ := hX.exists_isOpen_homeomorph hG x
  exact ⟨n, Subtype.val ∘ e.symm, hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding,
    e ⟨x, hxU⟩, by simp⟩

/-- **Locally smooth spaces are metrizable.** A Hausdorff, second countable space with a locally
smooth action of a compact Lie group is metrizable. -/
theorem IsLocallySmooth.metrizableSpace (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [T2Space X] [SecondCountableTopology X] : MetrizableSpace X :=
  metrizableSpace_of_forall_isLocallyEuclideanAt (hX.exists_isLocallyEuclideanAt hG)

/-- **Countably many orbit types** (from Theorem IV.1.2 of Bredon, *Introduction to Compact
Transformation Groups*). A locally smooth action of a compact Lie group on a Hausdorff, second
countable space has only countably many orbit types. -/
theorem countable_range_orbitTypeOf (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [T2Space X] [SecondCountableTopology X] :
    (range (orbitTypeOf G (X := X))).Countable := by
  have := locallyCompactSpace_of_forall_isLocallyEuclideanAt (hX.exists_isLocallyEuclideanAt hG)
  rw [← image_univ, ← iUnion_compactCovering, image_iUnion]
  exact countable_iUnion fun n =>
    (hX.finite_image_orbitTypeOf hG (isCompact_compactCovering X n)).countable

end Global

/-! ### The strata as pieces -/

section Pieces

/-- **The images of the strata are locally closed** in the orbit space. -/
theorem isLocallyClosed_quotientPointsOfType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [CompletelyRegularSpace X] [T2Space X] (K : Subgroup G) :
    IsLocallyClosed (quotientPointsOfType G K : Set (orbitRel.Quotient G X)) := by
  have := hG.isTopologicalGroup
  rw [isLocallyClosed_iff_isOpen_coborder, coborder, ← isQuotientMap_quotient_mk'.isOpen_preimage,
    preimage_compl, preimage_sdiff,
    (isOpenMap_quotient_mk'_mul (Γ := G) (T := X)).preimage_closure_eq_closure_preimage
      continuous_quotient_mk']
  change IsOpen (closure (Quotient.mk (orbitRel G X) ⁻¹' quotientPointsOfType G K) \
    Quotient.mk (orbitRel G X) ⁻¹' quotientPointsOfType G K)ᶜ
  rw [preimage_quotientPointsOfType]
  exact isLocallyClosed_iff_isOpen_coborder.1 (isLocallyClosed_pointsOfType hG K)

/-- **Dimension of a subspace from the strata.** Let `Z ⊆ X` be such that at every `z ∈ Z` the
stratum `X_(G_z)` is locally Euclidean of some dimension `e` with `e + k ≤ d`. Then
`dim Z + k ≤ d`. -/
theorem coveringDim_add_le_of_forall_pointsOfType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [T2Space X] [SecondCountableTopology X] {Z : Set X} {k : ℕ}
    {d : WithBot ℕ∞}
    (h : ∀ z ∈ Z, ∃ e : ℕ, IsLocallyEuclideanAt (⟨z, mem_pointsOfType_stabilizer z⟩ :
      pointsOfTypeSubMulAction G (stabilizer G z)) e ∧ (e : WithBot ℕ∞) + k ≤ d) :
    coveringDim Z + k ≤ d := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have := (countable_range_orbitTypeOf hG hX).to_subtype
  refine coveringDim_add_le_of_isLocallyEuclideanAt (ι := range (orbitTypeOf G (X := X)))
    (P := fun T => {x | orbitTypeOf G x = T}) (fun T => ?_)
    (fun z _ => mem_iUnion.2 ⟨⟨_, z, rfl⟩, rfl⟩) fun T z hz hzT => ?_
  · obtain ⟨T, x, rfl⟩ := T
    exact isLocallyClosed_pointsOfType hG (stabilizer G x)
  · obtain ⟨e, he, hek⟩ := h z hz
    refine ⟨e, ?_, hek⟩
    have hT : ((pointsOfTypeSubMulAction G (stabilizer G z) : SubMulAction G X) : Set X) =
        {x | orbitTypeOf G x = T} := by
      ext x
      change orbitTypeOf G x = orbitTypeOf G z ↔ _
      rw [show orbitTypeOf G z = T from hzT]
      exact Iff.rfl
    exact he.map (Homeomorph.setCongr hT).isOpenEmbedding

/-- **Dimension of a set of orbits from the strata.** Let `Z ⊆ X/G` be such that at every
`G(z) ∈ Z` the set `X*_(G_z)` is locally Euclidean of some dimension `e` with `e + k ≤ d`. Then
`dim Z + k ≤ d`. -/
theorem coveringDim_add_le_of_forall_quotientPointsOfType
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) [T2Space X]
    [SecondCountableTopology X] {Z : Set (orbitRel.Quotient G X)} {k : ℕ} {d : WithBot ℕ∞}
    (h : ∀ z : X, Quotient.mk _ z ∈ Z → ∃ e : ℕ,
      IsLocallyEuclideanAt (⟨Quotient.mk _ z, z, mem_pointsOfType_stabilizer z, rfl⟩ :
        quotientPointsOfType G (stabilizer G z)) e ∧ (e : WithBot ℕ∞) + k ≤ d) :
    coveringDim Z + k ≤ d := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have := (countable_range_orbitTypeOf hG hX).to_subtype
  refine coveringDim_add_le_of_isLocallyEuclideanAt (ι := range (orbitTypeOf G (X := X)))
    (P := fun T => Quotient.mk _ '' {x | orbitTypeOf G x = T}) (fun T => ?_)
    (fun q _ => ?_) fun T q hq hqT => ?_
  · obtain ⟨T, x, rfl⟩ := T
    exact isLocallyClosed_quotientPointsOfType hG (stabilizer G x)
  · induction q using Quotient.inductionOn with
    | h z => exact mem_iUnion.2 ⟨⟨_, z, rfl⟩, z, rfl, rfl⟩
  · obtain ⟨z, hzT, rfl⟩ := hqT
    obtain ⟨e, he, hek⟩ := h z hq
    refine ⟨e, ?_, hek⟩
    have hT : quotientPointsOfType G (stabilizer G z) =
        Quotient.mk (orbitRel G X) '' {x | orbitTypeOf G x = T} := by
      rw [← show orbitTypeOf G z = T from hzT]
      rfl
    exact he.map (Homeomorph.setCongr hT).isOpenEmbedding

end Pieces

/-! ### Theorem IV.3.3: the strata are manifolds -/

section Manifold

/-- **The strata are topological manifolds** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.3.3). For a locally smooth action of a compact Lie group on a Hausdorff space,
every point of `X_(K)` has a neighbourhood in `X_(K)` homeomorphic to a Euclidean space. -/
theorem exists_isLocallyEuclideanAt_pointsOfType
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) [T2Space X]
    (K : Subgroup G) (x : pointsOfTypeSubMulAction G K (X := X)) :
    ∃ n, IsLocallyEuclideanAt x n := by
  have := hG.isTopologicalGroup
  obtain ⟨S, hS, m, ρ, ψ, -, hψ⟩ := hX x
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := (x : X)) (continuous_id.smul continuous_const))
  have hK : ((pointsOfTypeSubMulAction G (stabilizer G (x : X)) : SubMulAction G X) : Set X) =
      ((pointsOfTypeSubMulAction G K : SubMulAction G X) : Set X) :=
    (pointsOfType_eq_of_mem x.2).symm
  exact ⟨_, (isLocallyEuclideanAt_pointsOfType_of_slice hX hS hψ hc).1.map
    (Homeomorph.setCongr hK).isOpenEmbedding⟩

/-- **The images of the strata are topological manifolds** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.3). For a locally smooth action of a compact Lie group on a
Hausdorff space, every point of `X*_(K)` has a neighbourhood in `X*_(K)` homeomorphic to a
Euclidean space. -/
theorem exists_isLocallyEuclideanAt_quotientPointsOfType
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) [T2Space X]
    (K : Subgroup G) (q : quotientPointsOfType G K (X := X)) : ∃ n, IsLocallyEuclideanAt q n := by
  have := hG.isTopologicalGroup
  obtain ⟨_, x, hx, rfl⟩ := q
  obtain ⟨S, hS, m, ρ, ψ, -, hψ⟩ := hX x
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  have hK : quotientPointsOfType G (stabilizer G x) = quotientPointsOfType G K (X := X) := by
    rw [quotientPointsOfType, quotientPointsOfType, pointsOfType_eq_of_mem hx]
  exact ⟨_, (isLocallyEuclideanAt_pointsOfType_of_slice hX hS hψ hc).2.map
    (Homeomorph.setCongr hK).isOpenEmbedding⟩

end Manifold

/-! ### Lemma IV.3.5: dimension from the strata -/

section Sum

/-- **Dimension from the strata** (Bredon, *Introduction to Compact Transformation Groups*,
Lemma IV.3.5). For a locally smooth action of a compact Lie group on a Hausdorff, second countable
space `X` and any `C ⊆ X`, `dim C = max_K dim (C ∩ X_(K))`. -/
theorem coveringDim_eq_iSup_inter_pointsOfType (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [T2Space X] [SecondCountableTopology X] (C : Set X) :
    coveringDim C = ⨆ K : Subgroup G, coveringDim (C ∩ pointsOfType G K : Set X) := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  refine le_antisymm ?_ (iSup_le fun K => (IsEmbedding.inclusion inter_subset_left).coveringDim_le)
  have := (countable_range_orbitTypeOf hG hX).to_subtype
  have h := coveringDim_add_le_of_countable_isLocallyClosed_cover (X := C) (k := 0)
    (d := ⨆ K : Subgroup G, coveringDim (C ∩ pointsOfType G K : Set X))
    (A := fun T : range (orbitTypeOf G (X := X)) => ((↑) : C → X) ⁻¹' {x | orbitTypeOf G x = T})
    (fun T => ?_) (eq_univ_of_forall fun c => mem_iUnion.2 ⟨⟨_, c.1, rfl⟩, rfl⟩) (fun T => ?_)
  · simpa using h
  · obtain ⟨T, x, rfl⟩ := T
    exact (isLocallyClosed_pointsOfType hG (stabilizer G x)).preimage continuous_subtype_val
  · obtain ⟨T, x, rfl⟩ := T
    rw [Nat.cast_zero, add_zero]
    refine le_iSup_of_le (stabilizer G x) ?_
    let f : (((↑) : C → X) ⁻¹' {y | orbitTypeOf G y = orbitTypeOf G x}) →
        (C ∩ pointsOfType G (stabilizer G x) : Set X) := fun t => ⟨t.1.1, t.1.2, t.2⟩
    have hf : IsEmbedding f := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
        IsEmbedding (Subtype.val ∘ Subtype.val))
    exact hf.coveringDim_le

/-- **Dimension from the strata in the orbit space** (Bredon, *Introduction to Compact
Transformation Groups*, Lemma IV.3.5). For a locally smooth action of a compact Lie group on a
Hausdorff, second countable space `X` and any `C ⊆ X/G`, `dim C = max_K dim (C ∩ X*_(K))`. -/
theorem coveringDim_eq_iSup_inter_quotientPointsOfType
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) [T2Space X]
    [SecondCountableTopology X] (C : Set (orbitRel.Quotient G X)) :
    coveringDim C = ⨆ K : Subgroup G, coveringDim (C ∩ quotientPointsOfType G K : Set _) := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  refine le_antisymm ?_ (iSup_le fun K => (IsEmbedding.inclusion inter_subset_left).coveringDim_le)
  have := (countable_range_orbitTypeOf hG hX).to_subtype
  have h := coveringDim_add_le_of_countable_isLocallyClosed_cover (X := C) (k := 0)
    (d := ⨆ K : Subgroup G, coveringDim (C ∩ quotientPointsOfType G K : Set _))
    (A := fun T : range (orbitTypeOf G (X := X)) =>
      ((↑) : C → orbitRel.Quotient G X) ⁻¹' (Quotient.mk _ '' {x | orbitTypeOf G x = T}))
    (fun T => ?_) (eq_univ_of_forall fun c => ?_) (fun T => ?_)
  · simpa using h
  · obtain ⟨T, x, rfl⟩ := T
    exact (isLocallyClosed_quotientPointsOfType hG (stabilizer G x)).preimage
      continuous_subtype_val
  · obtain ⟨c, hc⟩ := c
    induction c using Quotient.inductionOn with
    | h z => exact mem_iUnion.2 ⟨⟨_, z, rfl⟩, z, rfl, rfl⟩
  · obtain ⟨T, x, rfl⟩ := T
    rw [Nat.cast_zero, add_zero]
    refine le_iSup_of_le (stabilizer G x) ?_
    let f : (((↑) : C → orbitRel.Quotient G X) ⁻¹'
        (Quotient.mk _ '' {y | orbitTypeOf G y = orbitTypeOf G x})) →
        (C ∩ quotientPointsOfType G (stabilizer G x) : Set _) := fun t => ⟨t.1.1, t.1.2, t.2⟩
    have hf : IsEmbedding f := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
        IsEmbedding (Subtype.val ∘ Subtype.val))
    exact hf.coveringDim_le

end Sum

/-! ### Theorem IV.3.6: the frontier of a stratum in the orbit space -/

section Frontier

/-- **The frontier of a set of orbits of one type.** Let `D ⊆ X*_(K)` be closed in `X*_(K)` and
contain every preconnected subset of `X*_(K)` that meets it. Then `dim (D̄ - D) + 1 ≤ dim D`. -/
theorem coveringDim_closure_diff_add_one_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [T2Space X] [SecondCountableTopology X] (K : Subgroup G)
    {D : Set (orbitRel.Quotient G X)} (hDK : D ⊆ quotientPointsOfType G K)
    (hDcl : closure D ∩ quotientPointsOfType G K ⊆ D)
    (hDconn : ∀ A, IsPreconnected A → A ⊆ quotientPointsOfType G K → (A ∩ D).Nonempty → A ⊆ D) :
    coveringDim (closure D \ D : Set _) + 1 ≤ coveringDim D := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have h := coveringDim_add_le_of_forall_quotientPointsOfType hG hX (Z := closure D \ D) (k := 1)
    (d := coveringDim D) fun z hz => ?_
  · simpa using h
  obtain ⟨U, b, c, hU, hzU, -, -, -, hb, hA⟩ := exists_local_strata hG hX z
  refine ⟨b, hb, ?_⟩
  have hzK : z ∉ pointsOfType G K := fun hzK => hz.2 (hDcl ⟨hz.1, z, hzK, rfl⟩)
  have hUo : IsOpen (Quotient.mk (orbitRel G X) '' U) := isOpenMap_quotient_mk'_mul _ hU
  obtain ⟨_, ⟨x, hxU, rfl⟩, hxD⟩ := mem_closure_iff.1 hz.1 _ hUo ⟨z, hzU, rfl⟩
  have hxK : x ∈ pointsOfType G K := by
    rw [← preimage_quotientPointsOfType]
    exact hDK hxD
  obtain ⟨A, hApc, hxA, hAK, h1, -⟩ := hA K x hxU hxK hzK
  have := h1 D (hDconn A hApc hAK ⟨_, hxA, hxD⟩)
  rw [Nat.cast_add] at this
  exact this

/-- **The frontier of a component of a stratum in the orbit space** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem IV.3.6). For a locally smooth action of a compact Lie
group on a Hausdorff, second countable space and a component `D` of `X*_(K)`,
`dim (D̄ - D) < dim D`, in the form `dim (D̄ - D) + 1 ≤ dim D`. -/
theorem coveringDim_closure_diff_connectedComponentIn_add_one_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) [T2Space X]
    [SecondCountableTopology X] (K : Subgroup G) (q : orbitRel.Quotient G X) :
    coveringDim (closure (connectedComponentIn (quotientPointsOfType G K) q) \
        connectedComponentIn (quotientPointsOfType G K) q : Set _) + 1 ≤
      coveringDim (connectedComponentIn (quotientPointsOfType G K) q) := by
  set F := quotientPointsOfType G K (X := X)
  by_cases hq : q ∈ F
  swap
  · rw [connectedComponentIn_eq_empty hq, closure_empty, sdiff_empty, coveringDim_of_isEmpty,
      WithBot.bot_add]
  have hD := isPreconnected_connectedComponentIn (F := F) (x := q)
  have hqD := mem_connectedComponentIn hq
  refine coveringDim_closure_diff_add_one_le hG hX K (connectedComponentIn_subset F q)
    (fun y hy => ?_) fun A hA hAF ⟨a, haA, haD⟩ => ?_
  · have hins := (hD.subset_closure (subset_insert y _)
      (insert_subset hy.1 subset_closure)).subset_connectedComponentIn (mem_insert_of_mem y hqD)
      (insert_subset hy.2 (connectedComponentIn_subset F q))
    exact hins (mem_insert y _)
  · have hun := (hA.union a haA haD hD).subset_connectedComponentIn (mem_union_right A hqD)
      (union_subset hAF (connectedComponentIn_subset F q))
    exact subset_union_left.trans hun

/-- **The frontier of a stratum in the orbit space** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.6). For a locally smooth action of a compact Lie group on a
Hausdorff, second countable space, `dim (X̄*_(K) - X*_(K)) < dim X*_(K)`, in the form
`dim (X̄*_(K) - X*_(K)) + 1 ≤ dim X*_(K)`. -/
theorem coveringDim_closure_diff_quotientPointsOfType_add_one_le
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) [T2Space X]
    [SecondCountableTopology X] (K : Subgroup G) :
    coveringDim (closure (quotientPointsOfType G K) \ quotientPointsOfType G K :
        Set (orbitRel.Quotient G X)) + 1 ≤
      coveringDim (quotientPointsOfType G K : Set (orbitRel.Quotient G X)) :=
  coveringDim_closure_diff_add_one_le hG hX K subset_rfl inter_subset_right
    fun _ _ hA _ => hA

end Frontier

/-! ### Proposition IV.3.7: singular and exceptional points -/

section SingularExceptional

/-- **Dimension of the singular points** (Bredon, *Introduction to Compact Transformation
Groups*, Proposition IV.3.7). For a locally smooth action of a compact Lie group on a Hausdorff,
second countable space, `dim B_(K) ≤ dim X_(K) - 2`, in the form `dim B_(K) + 2 ≤ dim X_(K)`. -/
theorem coveringDim_singularSet_add_two_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [T2Space X] [SecondCountableTopology X] (K : Subgroup G) :
    coveringDim (singularSet G K : Set X) + 2 ≤ coveringDim (pointsOfType G K : Set X) := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have h := coveringDim_add_le_of_forall_pointsOfType hG hX (Z := singularSet G K) (k := 2)
    (d := coveringDim (pointsOfType G K : Set X)) fun z hz => ?_
  · simpa using h
  obtain ⟨U, b, c, hU, hzU, -, hcz, hloc, -, hA⟩ := exists_local_strata hG hX z
  refine ⟨c + b, hloc, ?_⟩
  obtain ⟨x, hxU, hxK⟩ := mem_closure_iff.1 hz.1 U hU hzU
  have hdimx : coveringDim (G ⧸ stabilizer G x) = coveringDim (G ⧸ K) :=
    coveringDim_quotient_eq_of_mk_eq hxK
  obtain ⟨c', hc', -⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  have hzorb : coveringDim (orbit G z) = c := (coveringDim_orbit z).trans hcz
  have hlt : (c : WithBot ℕ∞) < c' := by
    rw [← hzorb, ← hc', hdimx]
    exact hz.2
  have hcc : c < c' := by exact_mod_cast hlt
  have hzK : z ∉ pointsOfType G K := fun hzK => hz.2.ne <|
    (coveringDim_orbit z).trans (coveringDim_quotient_eq_of_mk_eq hzK)
  obtain ⟨A, -, -, hAK, -, h2⟩ := hA K x hxU hxK hzK
  have h3 := h2 (pointsOfType G K) (by
    rw [← preimage_quotientPointsOfType]
    exact preimage_mono hAK)
  rw [← hdimx, hc'] at h3
  refine le_trans ?_ h3
  exact_mod_cast (by omega : c + b + 2 ≤ c' + (b + 1))

/-- **Dimension of the exceptional points** (Bredon, *Introduction to Compact Transformation
Groups*, Proposition IV.3.7). For a locally smooth action of a compact Lie group on a Hausdorff,
second countable space, `dim E_(K) ≤ dim X_(K) - 1`, in the form `dim E_(K) + 1 ≤ dim X_(K)`. -/
theorem coveringDim_exceptionalSet_add_one_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [T2Space X] [SecondCountableTopology X] (K : Subgroup G) :
    coveringDim (exceptionalSet G K : Set X) + 1 ≤ coveringDim (pointsOfType G K : Set X) := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have h := coveringDim_add_le_of_forall_pointsOfType hG hX (Z := exceptionalSet G K) (k := 1)
    (d := coveringDim (pointsOfType G K : Set X)) fun z hz => ?_
  · simpa using h
  obtain ⟨U, b, c, hU, hzU, -, hcz, hloc, -, hA⟩ := exists_local_strata hG hX z
  refine ⟨c + b, hloc, ?_⟩
  obtain ⟨x, hxU, hxK⟩ := mem_closure_iff.1 hz.1 U hU hzU
  have hdimx : coveringDim (G ⧸ stabilizer G x) = coveringDim (G ⧸ K) :=
    coveringDim_quotient_eq_of_mk_eq hxK
  obtain ⟨A, -, -, hAK, -, h2⟩ := hA K x hxU hxK hz.2.2
  have h3 := h2 (pointsOfType G K) (by
    rw [← preimage_quotientPointsOfType]
    exact preimage_mono hAK)
  rw [← hz.2.1, coveringDim_orbit, hcz] at h3
  refine le_trans ?_ h3
  exact_mod_cast (by omega : c + b + 1 ≤ c + (b + 1))

end SingularExceptional

/-! ### Theorem IV.3.8: dimensions for the principal orbit type -/

section Principal

/-- If `a + k ≤ n` in `WithBot ℕ∞`, then `a ≤ n - k`. -/
theorem le_natCast_sub_of_add_le {a : WithBot ℕ∞} {k n : ℕ} (h : a + k ≤ n) :
    a ≤ ((n - k : ℕ) : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_add,
      WithBot.coe_le_coe] at h
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
    induction a using ENat.recTopCoe with
    | top => simp at h
    | coe a =>
      norm_cast at h ⊢
      omega

/-- For closed subgroups `K ≤ L` of a compact Lie group, `dim G/L ≤ dim G/K`. -/
theorem coveringDim_quotient_le_of_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K L : Subgroup G} (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G)) (hKL : K ≤ L) :
    coveringDim (G ⧸ L) ≤ coveringDim (G ⧸ K) := by
  have := hG.isTopologicalGroup
  obtain ⟨b, c, hb, -, hbc, -⟩ := exists_coveringDim_quotient_eq_add hG hK hL hKL
  rw [hb, hbc]
  exact_mod_cast Nat.le_add_right b c

/-- **Principal orbits have maximal dimension** (Bredon, *Introduction to Compact Transformation
Groups*, p. 181). For a principal isotropy group `H`, every orbit has dimension at most
`dim G/H`. -/
theorem coveringDim_orbit_le_of_isPrincipalIsotropy
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [T2Space X] {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (x : X) : coveringDim (orbit G x) ≤ coveringDim (G ⧸ H) := by
  have := hG.isTopologicalGroup
  obtain ⟨H', hH', hle⟩ := hH.exists_le x
  rw [coveringDim_orbit, coveringDim_quotient_eq_of_mk_eq (hH.mk_eq hH')]
  exact coveringDim_quotient_le_of_le hG hH'.isClosed
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)) hle

variable [SecondCountableTopology X] [T2Space X]

omit [SecondCountableTopology X] in
/-- **The principal stratum**: for a locally smooth action of a compact Lie group with connected
orbit space, the points of principal type form an open dense set. -/
theorem IsPrincipalIsotropy.isOpen_dense_pointsOfType
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    [PreconnectedSpace (orbitRel.Quotient G X)] [Nonempty X] {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) :
    IsOpen (pointsOfType G H : Set X) ∧ Dense (pointsOfType G H : Set X) := by
  have := hG.isTopologicalGroup
  obtain ⟨H₀, hH₀, ho, hd, -⟩ := exists_isPrincipalIsotropy_of_isLocallySmooth hG hX
  have : (pointsOfType G H : Set X) = pointsOfType G H₀ := by
    ext x
    change orbitTypeOf G x = _ ↔ orbitTypeOf G x = _
    rw [hH.mk_eq hH₀]
  rw [this]
  exact ⟨ho, hd⟩

/-- **Local dimension data for the principal orbit type.** Let a compact Lie group act locally
smoothly on a Hausdorff, second countable space `X`, locally Euclidean of dimension `n`, with
connected orbit space, and let `H` be a principal isotropy group, `d = dim G/H`. For `z ∈ X` with
`c = dim G/G_z ≤ d`, there is `b` such that `X_(G_z)` is locally Euclidean of dimension `c + b`
at `z`, `X*_(G_z)` is locally Euclidean of dimension `b` at `G(z)`, `c + b = n` if `G(z)` is
principal, and `d + b + 1 ≤ n` otherwise. -/
theorem exists_local_principal (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) {n : ℕ} (hn : ∀ x : X, IsLocallyEuclideanAt x n)
    [PreconnectedSpace (orbitRel.Quotient G X)] [Nonempty X] {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (z : X) :
    ∃ b c d : ℕ, coveringDim (G ⧸ stabilizer G z) = c ∧ coveringDim (G ⧸ H) = d ∧ c ≤ d ∧
      IsLocallyEuclideanAt (⟨z, mem_pointsOfType_stabilizer z⟩ :
        pointsOfTypeSubMulAction G (stabilizer G z)) (c + b) ∧
      IsLocallyEuclideanAt (⟨Quotient.mk _ z, z, mem_pointsOfType_stabilizer z, rfl⟩ :
        quotientPointsOfType G (stabilizer G z)) b ∧
      (z ∈ pointsOfType G H → c = d ∧ c + b = n) ∧ (z ∉ pointsOfType G H → d + b + 1 ≤ n) := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  obtain ⟨hHo, hHd⟩ := hH.isOpen_dense_pointsOfType hG hX
  obtain ⟨U, b, c, hU, hzU, -, hcz, hloc, hqloc, hA⟩ := exists_local_strata hG hX z
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH.isClosed
  obtain ⟨H', hH', hH'z⟩ := hH.exists_le z
  have hcd : c ≤ d := by
    have := coveringDim_quotient_le_of_le hG hH'.isClosed
      (TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const)) hH'z
    rw [hcz, coveringDim_quotient_eq_of_mk_eq (hH'.mk_eq hH), hd] at this
    exact_mod_cast this
  have hMH : coveringDim (pointsOfType G H : Set X) = n := by
    obtain ⟨x, hx⟩ := hHd.nonempty
    have : Nonempty (pointsOfType G H : Set X) := ⟨⟨x, hx⟩⟩
    exact coveringDim_eq_of_forall_isLocallyEuclideanAt fun y =>
      (hn y).of_map hHo.isOpenEmbedding_subtypeVal
  refine ⟨b, c, d, hcz, hd, hcd, hloc, hqloc, fun hzH => ⟨?_, ?_⟩, fun hzH => ?_⟩
  · have := coveringDim_quotient_eq_of_mk_eq (K := stabilizer G z) hzH
    rw [hcz, hd] at this
    exact_mod_cast this
  · have hset : ((pointsOfTypeSubMulAction G (stabilizer G z) : SubMulAction G X) : Set X) =
        pointsOfType G H := (pointsOfType_eq_of_mem hzH).symm
    have hopen : IsOpen ((pointsOfTypeSubMulAction G (stabilizer G z) : SubMulAction G X) :
        Set X) := by
      rw [hset]
      exact hHo
    exact hloc.eq ((hn z).of_map hopen.isOpenEmbedding_subtypeVal)
  · obtain ⟨x, hxU, hxH⟩ := (hHd.inter_open_nonempty U hU ⟨z, hzU⟩ :)
    obtain ⟨A, -, -, hAK, -, h2⟩ := hA H x hxU hxH hzH
    have h3 := h2 (pointsOfType G H) (by
      rw [← preimage_quotientPointsOfType]
      exact preimage_mono hAK)
    rw [hd, hMH] at h3
    have : d + (b + 1) ≤ n := by exact_mod_cast h3
    omega

end Principal

/-- Singular and exceptional points for a principal isotropy group are not of principal type. -/
theorem not_mem_pointsOfType_of_mem_union (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [T2Space X] {H : Subgroup G} {x : X}
    (hx : x ∈ singularSet G H ∪ exceptionalSet G H) : x ∉ pointsOfType G H := by
  have := hG.isTopologicalGroup
  rcases hx with hx | hx
  · exact fun hxH => hx.2.ne ((coveringDim_orbit x).trans (coveringDim_quotient_eq_of_mk_eq hxH))
  · exact hx.2.2

/-- The orbits of dimension `> t` form an open set. -/
theorem isOpen_setOf_lt_coveringDim_orbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) [T2Space X] (t : WithBot ℕ∞) :
    IsOpen {x : X | t < coveringDim (orbit G x)} := by
  have := hG.isTopologicalGroup
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨S, hS⟩ := hX x
  refine ⟨(univ : Set G) • S, fun y hy => ?_, ((isSlice_iff hS.1.mem).1 hS.1).2.1,
    subset_saturation _ hS.1.mem⟩
  obtain ⟨g, hgy⟩ := mem_univ_smul_iff.1 hy
  have hle : stabilizer G (g⁻¹ • y) ≤ stabilizer G x := fun k hk =>
    hS.1.mem_stabilizer hgy (by rw [mem_stabilizer_iff.1 hk]; exact hgy)
  have := coveringDim_quotient_le_of_le hG
    (TauCeti.isClosed_stabilizer (x := g⁻¹ • y) (continuous_id.smul continuous_const))
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)) hle
  change t < coveringDim (orbit G y)
  rw [← orbit_smul g⁻¹ y, coveringDim_orbit, ← coveringDim_orbit (G := G) (g⁻¹ • y)]
  rw [← coveringDim_orbit] at this
  exact lt_of_lt_of_le hx (by rwa [coveringDim_orbit (G := G) (g⁻¹ • y)])

section PrincipalTheorem

variable [SecondCountableTopology X] [T2Space X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {n : ℕ}
  (hn : ∀ x : X, IsLocallyEuclideanAt x n) [PreconnectedSpace (orbitRel.Quotient G X)]
  [Nonempty X] {H : Subgroup G} (hH : IsPrincipalIsotropy G X H)
include hG hX hn hH

/-- The image of the principal stratum is open in the orbit space, of dimension `n - d`, and the
other orbits form a set `F` with `dim F + d + 1 ≤ n`, where `d = dim G/H`. -/
theorem coveringDim_quotientPointsOfType_principal :
    ∃ d : ℕ, coveringDim (G ⧸ H) = d ∧ d ≤ n ∧
      IsOpen (quotientPointsOfType G H : Set (orbitRel.Quotient G X)) ∧
      coveringDim (quotientPointsOfType G H : Set (orbitRel.Quotient G X)) = (n - d : ℕ) ∧
      coveringDim ((quotientPointsOfType G H)ᶜ : Set (orbitRel.Quotient G X)) + (d + 1 : ℕ) ≤
        n := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨hHo, hHd⟩ := hH.isOpen_dense_pointsOfType hG hX
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH.isClosed
  set P := quotientPointsOfType G H (X := X)
  have hPo : IsOpen P := by
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    change IsOpen (Quotient.mk _ ⁻¹' P)
    rw [preimage_quotientPointsOfType]
    exact hHo
  have hdd : ∀ d' : ℕ, coveringDim (G ⧸ H) = d' → d' = d := fun d' hd' => by
    exact_mod_cast hd'.symm.trans hd
  obtain ⟨x₀, hx₀⟩ := hHd.nonempty
  obtain ⟨b₀, c₀, d₀, -, hd₀, -, -, -, h₀, -⟩ := exists_local_principal hG hX hn hH x₀
  obtain ⟨hcd₀, hcb₀⟩ := h₀ hx₀
  have hdn : d ≤ n := by
    rw [← hdd d₀ hd₀]
    omega
  refine ⟨d, hd, hdn, hPo, ?_, ?_⟩
  · have : Nonempty P := ⟨⟨_, x₀, hx₀, rfl⟩⟩
    refine coveringDim_eq_of_forall_isLocallyEuclideanAt fun q => ?_
    obtain ⟨_, z, hz, rfl⟩ := q
    obtain ⟨b, c, d', -, hd', -, -, hq, h1, -⟩ := exists_local_principal hG hX hn hH z
    obtain ⟨hcd, hcb⟩ := h1 hz
    have hb : b = n - d := by
      rw [← hdd d' hd']
      omega
    have hset : quotientPointsOfType G (stabilizer G z) = P := by
      change Quotient.mk _ '' _ = Quotient.mk _ '' _
      rw [← pointsOfType_eq_of_mem hz]
    rw [← hb]
    exact hq.map (Homeomorph.setCongr hset).isOpenEmbedding
  · refine coveringDim_add_le_of_forall_quotientPointsOfType hG hX fun z hz => ?_
    obtain ⟨b, c, d', -, hd', -, -, hq, -, h2⟩ := exists_local_principal hG hX hn hH z
    have hzH : z ∉ pointsOfType G H := fun h => hz ⟨z, h, rfl⟩
    refine ⟨b, hq, ?_⟩
    have := h2 hzH
    rw [hdd d' hd'] at this
    exact_mod_cast (by omega : b + (d + 1) ≤ n)

/-- **Dimension of the orbit space** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.3.8). For a locally smooth action of a compact Lie group on a Hausdorff, second
countable space `X` which is locally Euclidean of dimension `n`, with connected orbit space, and
a principal isotropy group `H`, `dim X/G = n - d` for `d = dim G/H`, the dimension of the
principal orbits; in the form `dim X/G + d = n`. -/
theorem coveringDim_orbitSpace_add_eq :
    coveringDim (orbitRel.Quotient G X) + coveringDim (G ⧸ H) = n := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨d, hd, hdn, hPo, hP, hF⟩ := coveringDim_quotientPointsOfType_principal hG hX hn hH
  have hF' : coveringDim ((quotientPointsOfType G H)ᶜ : Set (orbitRel.Quotient G X)) ≤
      ((n - d : ℕ) : WithBot ℕ∞) :=
    (le_natCast_sub_of_add_le hF).trans (by exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ d) n)
  rw [coveringDim_eq_max_of_isClosed hPo.isClosed_compl, compl_compl, hP, max_eq_right hF', hd,
    ← Nat.cast_add, Nat.sub_add_cancel hdn]

/-- **Dimension of the singular and exceptional orbits in the orbit space** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem IV.3.8). In the situation of
`coveringDim_orbitSpace_add_eq`, `dim (B* ∪ E*) ≤ n - d - 1`, in the form
`dim (B* ∪ E*) + d + 1 ≤ n`. -/
theorem coveringDim_image_singularSet_union_exceptionalSet_add_le :
    coveringDim (Quotient.mk _ '' (singularSet G H ∪ exceptionalSet G H) :
      Set (orbitRel.Quotient G X)) + coveringDim (G ⧸ H) + 1 ≤ n := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨d, hd, -, -, -, hF⟩ := coveringDim_quotientPointsOfType_principal hG hX hn hH
  have hsub : Quotient.mk (orbitRel G X) '' (singularSet G H ∪ exceptionalSet G H) ⊆
      (quotientPointsOfType G H)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxH
    rw [← mem_preimage, preimage_quotientPointsOfType] at hxH
    exact not_mem_pointsOfType_of_mem_union hG hx hxH
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hF
  rw [hd]
  exact le_trans (by gcongr; exact (IsEmbedding.inclusion hsub).coveringDim_le) hF

omit [SecondCountableTopology X] hn in
/-- **Nonprincipal orbits of bounded dimension** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.8). In the situation of `coveringDim_orbitSpace_add_eq`, the
union of the nonprincipal orbits of dimension at most `t` is closed. -/
theorem isClosed_setOf_not_isPrincipalOrbit_coveringDim_le (t : ℕ) :
    IsClosed {x : X | ¬ IsPrincipalOrbit G x ∧ coveringDim (orbit G x) ≤ t} := by
  have := hG.isTopologicalGroup
  obtain ⟨hHo, -⟩ := hH.isOpen_dense_pointsOfType hG hX
  have : {x : X | ¬ IsPrincipalOrbit G x ∧ coveringDim (orbit G x) ≤ t}ᶜ =
      pointsOfType G H ∪ {x : X | (t : WithBot ℕ∞) < coveringDim (orbit G x)} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_not, not_le, mem_union,
      isPrincipalOrbit_iff_mem_pointsOfType hH]
  rw [← isOpen_compl_iff, this]
  exact hHo.union (isOpen_setOf_lt_coveringDim_orbit hG hX _)

/-- **Dimension of the nonprincipal orbits of bounded dimension** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem IV.3.8). In the situation of
`coveringDim_orbitSpace_add_eq`, the union of the nonprincipal orbits of dimension at most `t`
has dimension at most `n - d + t - 1`, in the form `dim + d + 1 ≤ n + t`. -/
theorem coveringDim_setOf_not_isPrincipalOrbit_coveringDim_le (t : ℕ) :
    coveringDim {x : X | ¬ IsPrincipalOrbit G x ∧ coveringDim (orbit G x) ≤ t} +
      coveringDim (G ⧸ H) + 1 ≤ (n : WithBot ℕ∞) + t := by
  have := hG.isTopologicalGroup
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH.isClosed
  have h := coveringDim_add_le_of_forall_pointsOfType hG hX (k := d + 1)
    (d := ((n + t : ℕ) : WithBot ℕ∞))
    (Z := {x : X | ¬ IsPrincipalOrbit G x ∧ coveringDim (orbit G x) ≤ t}) fun z hz => ?_
  · rw [hd, add_assoc, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add]
    exact h
  obtain ⟨b, c, d', hc, hd', -, hloc, -, -, h2⟩ := exists_local_principal hG hX hn hH z
  have hzH : z ∉ pointsOfType G H := fun h => hz.1 ((isPrincipalOrbit_iff_mem_pointsOfType hH).2 h)
  have h3 := h2 hzH
  have hdd : d' = d := by exact_mod_cast hd'.symm.trans hd
  have hct : c ≤ t := by
    have := hz.2
    rw [coveringDim_orbit, hc] at this
    exact_mod_cast this
  refine ⟨c + b, hloc, ?_⟩
  exact_mod_cast (by omega : c + b + (d + 1) ≤ n + t)

/-- **Dimension of the singular and exceptional points** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.3.8). In the situation of `coveringDim_orbitSpace_add_eq`,
`dim B ≤ n - 2` and `dim (B ∪ E) ≤ n - 1`, in the form `dim B + 2 ≤ n`, `dim (B ∪ E) + 1 ≤ n`. -/
theorem coveringDim_singularSet_add_two_le_and_union_add_one_le :
    coveringDim (singularSet G H : Set X) + 2 ≤ n ∧
      coveringDim (singularSet G H ∪ exceptionalSet G H : Set X) + 1 ≤ n := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  obtain ⟨hHo, hHd⟩ := hH.isOpen_dense_pointsOfType hG hX
  have hMH : coveringDim (pointsOfType G H : Set X) = n := by
    obtain ⟨x, hx⟩ := hHd.nonempty
    have : Nonempty (pointsOfType G H : Set X) := ⟨⟨x, hx⟩⟩
    exact coveringDim_eq_of_forall_isLocallyEuclideanAt fun y =>
      (hn y).of_map hHo.isOpenEmbedding_subtypeVal
  refine ⟨hMH ▸ coveringDim_singularSet_add_two_le hG hX H, ?_⟩
  have h := coveringDim_add_le_of_forall_pointsOfType hG hX (k := 1) (d := n)
    (Z := singularSet G H ∪ exceptionalSet G H) fun z hz => ?_
  · simpa using h
  obtain ⟨b, c, d, -, -, hcd, hloc, -, -, h2⟩ := exists_local_principal hG hX hn hH z
  have h3 := h2 (not_mem_pointsOfType_of_mem_union hG hz)
  exact ⟨c + b, hloc, by exact_mod_cast (by omega : c + b + 1 ≤ n)⟩

end PrincipalTheorem

/-! ### Singular and exceptional orbits as strata of lower dimension -/

section SingularExceptionalOrbits

variable [T2Space X]

/-- **Special exceptional orbit** (Bredon, *Introduction to Compact Transformation Groups*,
p. 185). The orbit `G(x)` is exceptional and has a linear slice `S ≅ ℝᵐ` in which the fixed set
of `G_x` has codimension `1`. -/
def IsSpecialExceptionalOrbit (G : Type*) [Group G] [TopologicalSpace G] [MulAction G X]
    (x : X) : Prop :=
  IsExceptionalOrbit G x ∧ ∃ (S : Set X) (m : ℕ)
    (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ) (e : S ≃ₜ EuclideanSpace ℝ (Fin m)),
    IsSlice G x S ∧ Continuous ρ ∧
    (∀ (k : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) ∧
    finrank ℝ (orthogonalFixed ρ) + 1 = m

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
  [PreconnectedSpace (orbitRel.Quotient G X)] [Nonempty X] {H : Subgroup G}
  (hH : IsPrincipalIsotropy G X H)
include hG hX hH

/-- **Singular points are the points on singular orbits** (Bredon, *Introduction to Compact
Transformation Groups*, p. 183). For a principal isotropy group `H`, `B_(H)` is the set of points
on singular orbits. -/
theorem mem_singularSet_iff (x : X) : x ∈ singularSet G H ↔ IsSingularOrbit G x := by
  have := hG.isTopologicalGroup
  obtain ⟨-, hHd⟩ := hH.isOpen_dense_pointsOfType hG hX
  obtain ⟨H', hH', hle⟩ := hH.exists_le x
  have hcl : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨h1, h2⟩ := finite_quotient_iff_coveringDim_eq hG hH'.isClosed hcl hle
  obtain ⟨c, hc, -⟩ := exists_coveringDim_quotient_eq hG hcl
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH'.isClosed
  have hdim : coveringDim (G ⧸ H) = coveringDim (G ⧸ H') := coveringDim_quotient_eq_of_mk_eq
    (hH.mk_eq hH')
  rw [isSingularOrbit_iff hG hH' hle, Subgroup.finiteIndex_iff_finite_quotient, singularSet,
    mem_ofPred_eq, hHd.closure_eq, coveringDim_orbit, hdim]
  simp only [mem_univ, true_and]
  constructor
  · intro hlt hfin
    exact hlt.ne (h1.1 hfin).symm
  · intro hfin
    have := h2 hfin
    rw [hc, hd] at this ⊢
    have : c + 1 ≤ d := by exact_mod_cast this
    exact_mod_cast (by omega : c < d)

/-- **Exceptional points are the points on exceptional orbits** (Bredon, *Introduction to Compact
Transformation Groups*, p. 183). For a principal isotropy group `H`, `E_(H)` is the set of points
on exceptional orbits. -/
theorem mem_exceptionalSet_iff (x : X) : x ∈ exceptionalSet G H ↔ IsExceptionalOrbit G x := by
  have := hG.isTopologicalGroup
  obtain ⟨-, hHd⟩ := hH.isOpen_dense_pointsOfType hG hX
  obtain ⟨H', hH', hle⟩ := hH.exists_le x
  have hcl : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const)
  obtain ⟨h1, -⟩ := finite_quotient_iff_coveringDim_eq hG hH'.isClosed hcl hle
  have hdim : coveringDim (G ⧸ H) = coveringDim (G ⧸ H') := coveringDim_quotient_eq_of_mk_eq
    (hH.mk_eq hH')
  rw [isExceptionalOrbit_iff hG hH' hle, Subgroup.finiteIndex_iff_finite_quotient, exceptionalSet,
    mem_ofPred_eq, hHd.closure_eq, coveringDim_orbit, hdim, h1,
    isPrincipalOrbit_iff_mem_pointsOfType hH]
  simp only [mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩

end SingularExceptionalOrbits

/-! ### The estimates (3.10) for exceptional orbits -/

section Special

variable [T2Space X] [SecondCountableTopology X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {n : ℕ}
  (hn : ∀ x : X, IsLocallyEuclideanAt x n) [PreconnectedSpace (orbitRel.Quotient G X)]
  [Nonempty X] {H : Subgroup G} (hH : IsPrincipalIsotropy G X H)
include hG hX hn hH

/-- **The slice of an exceptional orbit** (from p. 185 of Bredon, *Introduction to Compact
Transformation Groups*). In the situation of `coveringDim_orbitSpace_add_eq`, a linear slice
`S ≅ ℝᵐ` at a point of an exceptional orbit has `dim G/H + m ≤ n`. The finite group `G_x/H` acts
freely near a principal point `v` of the slice, so a small ball about `v` embeds in `X*_(H)`,
which has dimension `n - dim G/H`. -/
theorem coveringDim_quotient_add_le_of_isExceptionalOrbit {z : X} (hz : IsExceptionalOrbit G z)
    {S : Set X} {m : ℕ} {ρ : stabilizer G z →* Matrix.orthogonalGroup (Fin m) ℝ}
    {e : S ≃ₜ EuclideanSpace ℝ (Fin m)} (hS : IsSlice G z S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G z) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    coveringDim (G ⧸ H) + m ≤ n := by
  let _ := orthogonalMulAction ρ
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have := compactSpace_stabilizer (G := G) z
  have hK := isFiniteDimRealLieGroup_stabilizer hG z
  obtain ⟨H₁, hH₁, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ hK hρ
  obtain ⟨hH₁G, hsing, hfin⟩ := isPrincipalIsotropy_slice ρ e hG hX hS hρ he H₁ hH₁
  have hns : ¬ IsSingularOrbit G z := by
    rcases hH.trichotomy hG z with h | h | h
    · exact h.2.2
    · exact h.2.2
    · exact absurd hz h.2.1
  have hfi := hsing.1 hns
  obtain ⟨-, hker⟩ := hfin hfi
  obtain ⟨v, hv⟩ := hH₁.1
  have hO : (orbit (stabilizer G z) v).Finite := by
    have : Finite (stabilizer G z ⧸ stabilizer (stabilizer G z) v) := by
      rw [hv]
      exact Subgroup.finiteIndex_iff_finite_quotient.1 hfi
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ (orbitEquivQuotientStabilizer _ v).symm)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.sdiff (t := {v})).isClosed.isOpen_compl v
    fun h => h.2 rfl
  have key : ∀ (k : stabilizer G z) (w w' : EuclideanSpace ℝ (Fin m)), dist w v ≤ ε / 4 →
      dist w' v ≤ ε / 4 → k • w = w' → k ∈ H₁ ∧ w = w' := by
    intro k w w' hw hw' hk
    have hkv : k • v = v := by
      by_contra hne
      have hmem : k • v ∈ Metric.ball v ε := by
        rw [Metric.mem_ball]
        calc dist (k • v) v ≤ dist (k • v) (k • w) + dist (k • w) v := dist_triangle _ _ _
          _ = dist v w + dist w' v := by rw [dist_orthogonalMulAction_smul, hk]
          _ < ε := by rw [dist_comm] at hw; linarith
      exact hball hmem ⟨mem_orbit v k, hne⟩
    have hkH : k ∈ H₁ := by
      rw [← hv]
      exact hkv
    exact ⟨hkH, by rw [← hk, (hker k).1 hkH w]⟩
  let f : EuclideanSpace ℝ (Fin m) → orbitRel.Quotient G X := fun w =>
    Quotient.mk _ (e.symm w : X)
  have hf : Continuous f :=
    continuous_quotient_mk'.comp (continuous_subtype_val.comp e.symm.continuous)
  have hinj : InjOn f (Metric.closedBall v (ε / 4)) := by
    intro w hw w' hw' hww
    obtain ⟨g, hg⟩ := Quotient.exact hww
    have hg' : g • (e.symm w' : X) = e.symm w := hg
    have hgK : g ∈ stabilizer G z :=
      hS.mem_stabilizer (e.symm w').2 (by rw [hg']; exact (e.symm w).2)
    have hk : (⟨g, hgK⟩ : stabilizer G z) • w' = w := by
      apply e.symm.injective
      apply Subtype.ext
      exact (he ⟨g, hgK⟩ w').trans hg'
    exact (key _ w' w hw' hw hk).2.symm
  have himg : f '' Metric.ball v (ε / 4) ⊆
      quotientPointsOfType G (H₁.map (stabilizer G z).subtype) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨e.symm w, ?_, rfl⟩
    have hw' : dist w v ≤ ε / 4 := (Metric.mem_ball.1 hw).le
    have hst : stabilizer (stabilizer G z) w = H₁ :=
      le_antisymm (fun k hk => (key k w w hw' hw' hk).1) fun k hk => (hker k).1 hk w
    change OrbitType.mk (stabilizer G (e.symm w : X)) = _
    rw [stabilizer_coe_symm e hS he w, hst]
  have hm := le_coveringDim_of_injOn (isCompact_closedBall v (ε / 4)) Metric.isOpen_ball
    Metric.ball_subset_closedBall hf hinj (Metric.mem_ball_self (by positivity))
    (isLocallyEuclideanAt_euclideanSpace v) himg
  obtain ⟨d, hd, hdn, -, hP, -⟩ := coveringDim_quotientPointsOfType_principal hG hX hn hH₁G
  rw [hP] at hm
  have hm' : m ≤ n - d := by exact_mod_cast hm
  rw [coveringDim_quotient_eq_of_mk_eq (hH.mk_eq hH₁G), hd]
  exact_mod_cast (by omega : d + m ≤ n)

omit [SecondCountableTopology X] hn [Nonempty X] hH in
/-- At a nonprincipal point, the fixed set of a linear slice is a proper subspace. -/
theorem finrank_orthogonalFixed_lt {z : X} (hz : ¬ IsPrincipalOrbit G z) {S : Set X} {m : ℕ}
    {ρ : stabilizer G z →* Matrix.orthogonalGroup (Fin m) ℝ}
    {e : S ≃ₜ EuclideanSpace ℝ (Fin m)} (hS : IsSlice G z S) (hρ : Continuous ρ)
    (he : ∀ (k : stabilizer G z) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ k v) : S) : X) = (k : G) • (e.symm v : X)) :
    finrank ℝ (orthogonalFixed ρ) < m := by
  have := hG.isTopologicalGroup
  have hle := Submodule.finrank_le (orthogonalFixed ρ)
  rw [finrank_euclideanSpace_fin] at hle
  refine lt_of_le_of_ne hle fun heq => hz ?_
  have htop : orthogonalFixed ρ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [heq, finrank_euclideanSpace_fin])
  refine (isPrincipalOrbit_iff_forall_smul_eq ρ e hG hX hS hρ he).2 fun k v => ?_
  have hv : v ∈ orthogonalFixed ρ := by
    rw [htop]
    exact Submodule.mem_top
  exact mem_orthogonalFixed.1 hv k

/-- **Exceptional points that are not special** (Bredon, *Introduction to Compact Transformation
Groups*, display (3.10), p. 185). In the situation of `coveringDim_orbitSpace_add_eq`,
`dim (E - SE) ≤ n - 2`, in the form `dim (E - SE) + 2 ≤ n`. -/
theorem coveringDim_exceptionalSet_diff_add_two_le :
    coveringDim (exceptionalSet G H \ {x | IsSpecialExceptionalOrbit G x} : Set X) + 2 ≤ n := by
  have := hG.isTopologicalGroup
  have h := coveringDim_add_le_of_forall_pointsOfType hG hX (k := 2) (d := n)
    (Z := exceptionalSet G H \ {x | IsSpecialExceptionalOrbit G x}) fun z hz => ?_
  · simpa using h
  have hzE := (mem_exceptionalSet_iff hG hX hH z).1 hz.1
  obtain ⟨S, hS, m, ρ, e, hρ, he⟩ := hX z
  obtain ⟨c, hc, hcq⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := z) (continuous_id.smul continuous_const))
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH.isClosed
  have hcd : c = d := by
    have := hz.1.2.1
    rw [coveringDim_orbit, hc, hd] at this
    exact_mod_cast this
  have hdm := coveringDim_quotient_add_le_of_isExceptionalOrbit hG hX hn hH hzE hS hρ he
  rw [hd] at hdm
  have hdm' : d + m ≤ n := by exact_mod_cast hdm
  have hlt := finrank_orthogonalFixed_lt hG hX hzE.1 hS hρ he
  have hne : finrank ℝ (orthogonalFixed ρ) + 1 ≠ m := fun h =>
    hz.2 ⟨hzE, S, m, ρ, e, hS, hρ, he, h⟩
  refine ⟨_, (isLocallyEuclideanAt_pointsOfType_of_slice hX hS he hcq).1, ?_⟩
  exact_mod_cast (by omega : c + finrank ℝ (orthogonalFixed ρ) + 2 ≤ n)

/-- **Exceptional orbits that are not special** (Bredon, *Introduction to Compact Transformation
Groups*, display (3.10), p. 185). In the situation of `coveringDim_orbitSpace_add_eq`, with
`d = dim G/H`, the set `E* - SE*` of orbits has `dim (E* - SE*) ≤ n - d - 2`, in the form
`dim (E* - SE*) + d + 2 ≤ n`. -/
theorem coveringDim_image_exceptionalSet_diff_add_le :
    coveringDim (Quotient.mk _ '' (exceptionalSet G H \ {x | IsSpecialExceptionalOrbit G x}) :
      Set (orbitRel.Quotient G X)) + coveringDim (G ⧸ H) + 2 ≤ n := by
  have := hG.isTopologicalGroup
  obtain ⟨d, hd, -⟩ := exists_coveringDim_quotient_eq hG hH.isClosed
  have h := coveringDim_add_le_of_forall_quotientPointsOfType hG hX (k := d + 2) (d := n)
    (Z := Quotient.mk _ '' (exceptionalSet G H \ {x | IsSpecialExceptionalOrbit G x}))
    fun z hz => ?_
  · rw [hd, add_assoc, ← Nat.cast_ofNat, ← Nat.cast_add]
    exact h
  obtain ⟨x, hx, hxz⟩ := hz
  have hxE := (mem_exceptionalSet_iff hG hX hH x).1 hx.1
  obtain ⟨S, hS, m, ρ, e, hρ, he⟩ := hX x
  obtain ⟨c, -, hcq⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  have hdm := coveringDim_quotient_add_le_of_isExceptionalOrbit hG hX hn hH hxE hS hρ he
  rw [hd] at hdm
  have hdm' : d + m ≤ n := by exact_mod_cast hdm
  have hlt := finrank_orthogonalFixed_lt hG hX hxE.1 hS hρ he
  have hne : finrank ℝ (orthogonalFixed ρ) + 1 ≠ m := fun h =>
    hx.2 ⟨hxE, S, m, ρ, e, hS, hρ, he, h⟩
  have hloc := (isLocallyEuclideanAt_pointsOfType_of_slice hX hS he hcq).2
  obtain ⟨g, rfl⟩ := Quotient.exact hxz.symm
  have hset : quotientPointsOfType G (stabilizer G x) (X := X) =
      quotientPointsOfType G (stabilizer G (g • x)) := by
    change Quotient.mk _ '' _ = Quotient.mk _ '' _
    rw [pointsOfType_eq_of_mem (smul_mem_pointsOfType g (mem_pointsOfType_stabilizer x))]
  refine ⟨_, ?_, by exact_mod_cast (by omega : finrank ℝ (orthogonalFixed ρ) + (d + 2) ≤ n)⟩
  have := hloc.map (Homeomorph.setCongr hset).isOpenEmbedding
  convert this using 2
  exact Subtype.ext hxz.symm

end Special

end TopComb
