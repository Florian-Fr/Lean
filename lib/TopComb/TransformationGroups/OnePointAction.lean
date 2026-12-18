module

public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.OrbitSpace
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import PaperLib.Topology.Dimension.TotallyNormal

/-!
# The one-point compactification of a `G`-space

The one-point compactification `X⁺ = OnePoint X` of a locally compact Hausdorff `G`-space, as
used in the proof of Corollary II.10.2 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 112: `G` acts on `X⁺` fixing `∞`.

* `onePointMulAction`: the action `g • x = g x`, `g • ∞ = ∞`;
* `onePoint_continuousSMul`: for compact `G` the action on `X⁺` is continuous (near `∞`: the
  complement of a compact closed set `K` contains the complement of the compact set `G(K)`, which
  is invariant);
* `stabilizer_onePoint_coe`, `stabilizer_onePoint_infty`, `range_orbitTypeOf_onePoint`: the orbit
  types of `X⁺` are those of `X` together with the type of `G/G`;
* `secondCountableTopology_onePoint`, `metrizableSpace_onePoint`: `X⁺` is second countable and
  metrizable for locally compact, Hausdorff, second countable `X`;
* `hasCoveringDimLE_onePoint`: `dim X⁺ ≤ n` when `dim X ≤ n` (`X` totally normal, for instance
  metrizable), since `X⁺` is the union of the closed point `∞` and an open copy of `X`.
-/

@[expose] public section

open Set Topology MulAction Filter TopologicalSpace OnePoint Pointwise

namespace TopComb

section Action

variable {G X : Type*} [Group G] [MulAction G X]

/-- **The action on the one-point compactification**: `g • x = g x` on `X` and `g • ∞ = ∞`. -/
instance onePointMulAction : MulAction G (OnePoint X) where
  smul g := OnePoint.map (g • ·)
  one_smul p := by
    cases p with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (one_smul G x)
  mul_smul g h p := by
    cases p with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (mul_smul g h x)

@[simp]
theorem onePoint_smul_coe (g : G) (x : X) : g • (x : OnePoint X) = ((g • x : X) : OnePoint X) :=
  rfl

@[simp]
theorem onePoint_smul_infty (g : G) : g • (∞ : OnePoint X) = ∞ :=
  rfl

/-- The isotropy group of a point of `X` in `X⁺` is its isotropy group in `X`. -/
theorem stabilizer_onePoint_coe (x : X) :
    stabilizer G (x : OnePoint X) = stabilizer G x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, onePoint_smul_coe, OnePoint.coe_eq_coe]

/-- The point at infinity is fixed by `G`. -/
theorem stabilizer_onePoint_infty : stabilizer G (∞ : OnePoint X) = ⊤ :=
  eq_top_iff.2 fun g _ => onePoint_smul_infty g

theorem orbitTypeOf_onePoint_coe (x : X) :
    orbitTypeOf G (x : OnePoint X) = orbitTypeOf G x := by
  rw [orbitTypeOf, orbitTypeOf, stabilizer_onePoint_coe]

/-- **Orbit types of the one-point compactification**: those of `X` and the type of `G/G` (of
the fixed point `∞`). -/
theorem range_orbitTypeOf_onePoint :
    range (orbitTypeOf G : OnePoint X → OrbitType G) =
      insert (OrbitType.mk ⊤) (range (orbitTypeOf G : X → OrbitType G)) := by
  ext τ
  constructor
  · rintro ⟨p, rfl⟩
    cases p with
    | infty =>
      left
      rw [orbitTypeOf, stabilizer_onePoint_infty]
    | coe x => exact Or.inr ⟨x, (orbitTypeOf_onePoint_coe x).symm⟩
  · rintro (rfl | ⟨x, rfl⟩)
    · exact ⟨∞, by rw [orbitTypeOf, stabilizer_onePoint_infty]⟩
    · exact ⟨x, orbitTypeOf_onePoint_coe x⟩

/-- A `G`-space with finitely many orbit types has a one-point compactification with finitely
many orbit types. -/
theorem finite_range_orbitTypeOf_onePoint
    (h : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    (range (orbitTypeOf G : OnePoint X → OrbitType G)).Finite := by
  rw [range_orbitTypeOf_onePoint]
  exact h.insert _

/-- **Continuity of the action on the one-point compactification.** For a compact group `G`
acting continuously on `X`, the action on `X⁺` is continuous. -/
instance onePoint_continuousSMul [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [ContinuousSMul G X] : ContinuousSMul G (OnePoint X) := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g, p⟩ => ?_⟩
  cases p with
  | coe x =>
    have he : IsOpenEmbedding (Prod.map id ((↑) : X → OnePoint X) : G × X → G × OnePoint X) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    refine he.continuousAt_iff (x := (g, x)).1 ?_
    exact (continuous_coe.comp continuous_smul).continuousAt
  | infty =>
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun K ⟨hKc, hKk⟩ => ?_
    have hK'c : IsClosed ((univ : Set G) • K) := isClosed_univ_smul_of_compactSpace hKc
    have hK'k : IsCompact ((univ : Set G) • K) := isCompact_univ.smul_set hKk
    have hmem : (univ : Set G) ×ˢ
        (((↑) '' ((univ : Set G) • K)ᶜ ∪ {∞}) : Set (OnePoint X)) ∈ 𝓝 (g, ∞) :=
      prod_mem_nhds univ_mem (hasBasis_nhds_infty.mem_of_mem ⟨hK'c, hK'k⟩)
    filter_upwards [hmem]
    rintro ⟨h, q⟩ ⟨-, ⟨x, hx, rfl⟩ | hq⟩
    · refine Or.inl ⟨h • x, fun hk => hx ⟨h⁻¹, mem_univ _, h • x, hk, inv_smul_smul h x⟩, rfl⟩
    · rw [mem_singleton_iff.1 hq]
      exact Or.inr rfl

end Action

/-! ### Metrizability and dimension -/

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- The one-point compactification of a locally compact, Hausdorff, second countable space is
second countable: the images of a countable basis of `X` and the complements of the members of a
compact exhaustion of `X` form a countable basis. -/
theorem secondCountableTopology_onePoint [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] : SecondCountableTopology (OnePoint X) := by
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis X
  let K := CompactExhaustion.choice X
  let B : Set (Set (OnePoint X)) :=
    ((fun U : Set X => ((↑) : X → OnePoint X) '' U) '' b) ∪
      range fun n : ℕ => (((↑) : X → OnePoint X) '' K n)ᶜ
  have hBo : ∀ s ∈ B, IsOpen s := by
    rintro s (⟨U, hU, rfl⟩ | ⟨n, rfl⟩)
    · exact isOpen_image_coe.2 (hb.isOpen hU)
    · exact isOpen_compl_image_coe.2 ⟨(K.isCompact n).isClosed, K.isCompact n⟩
  refine (isTopologicalBasis_of_isOpen_of_nhds hBo fun p W hpW hW => ?_).secondCountableTopology
    ((hbc.image _).union (countable_range _))
  cases p with
  | infty =>
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact ((isOpen_iff_of_mem hpW).1 hW).2
    refine ⟨_, Or.inr ⟨n, rfl⟩, infty_notMem_image_coe, fun q hq => ?_⟩
    cases q with
    | infty => exact hpW
    | coe x => exact not_not.1 fun hxW => hq ⟨x, hn hxW, rfl⟩
  | coe x =>
    obtain ⟨U, hU, hxU, hUW⟩ :=
      hb.isOpen_iff.1 (hW.preimage continuous_coe) x hpW
    exact ⟨_, Or.inl ⟨U, hU, rfl⟩, ⟨x, hxU, rfl⟩, image_subset_iff.2 hUW⟩

/-- The one-point compactification of a locally compact, Hausdorff, second countable space is
metrizable (Urysohn's metrization theorem). -/
theorem metrizableSpace_onePoint [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] : MetrizableSpace (OnePoint X) :=
  have := secondCountableTopology_onePoint (X := X)
  inferInstance

/-- The one-point compactification of a locally compact, separable metrizable space is separable
and metrizable. -/
theorem metrizableSpace_separableSpace_onePoint [LocallyCompactSpace X] [MetrizableSpace X]
    [SeparableSpace X] : MetrizableSpace (OnePoint X) ∧ SeparableSpace (OnePoint X) := by
  let _ := metrizableSpaceMetric X
  have := secondCountableTopology_onePoint (X := X)
  exact ⟨inferInstance, inferInstance⟩

/-- **Dimension of the one-point compactification.** For a locally compact, Hausdorff, totally
normal space `X` (for instance a locally compact metrizable space), `dim X ≤ n` implies
`dim X⁺ ≤ n`: the point `∞` is closed of dimension `0`, and every closed set off `∞` is a subspace
of the open copy of `X`. -/
theorem hasCoveringDimLE_onePoint [LocallyCompactSpace X] [T2Space X] [TotallyNormalSpace X]
    {n : ℕ} (h : HasCoveringDimLE X n) : HasCoveringDimLE (OnePoint X) n := by
  have he := (isOpenEmbedding_coe (X := X)).isEmbedding
  have : TotallyNormalSpace (range ((↑) : X → OnePoint X)) :=
    he.toHomeomorph.symm.isEmbedding.isInducing.totallyNormalSpace
  have hr : HasCoveringDimLE (range ((↑) : X → OnePoint X)) n :=
    (he.toHomeomorph.hasCoveringDimLE n).1 h
  refine hasCoveringDimLE_of_isClosed_of_forall_isClosed_compl isClosed_infty
    ((hasCoveringDimLE_zero_of_subsingleton _).mono (Nat.zero_le n)) fun F _ hF => ?_
  rw [compl_infty] at hF
  exact (IsEmbedding.inclusion hF).hasCoveringDimLE hr

end Topology

end TopComb
