module

public import KushkuleyBalanov.Chapter1.Actions
public import TopComb.TransformationGroups.DenseSection
public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.SliceTheorem

/-!
# Chapter 1, §1.2. Quasi-fundamental domains

The part of Theorem 1.1 preceding the finite-dimensional assertion. The projection
has a section over a dense open set, and the closure of its image suffices.
-/

@[expose] public section

open Set TopComb MulAction
open scoped Pointwise ContDiff

namespace KushkuleyBalanov

/-- The quasi-fundamental domain conditions (a)–(c) on p. 20. -/
structure IsQuasiFundamentalDomain (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (D D₀ : Set X) : Prop where
  subset : D₀ ⊆ D
  cover : (univ : Set G) • D = univ
  disjoint : Pairwise fun g h : G => Disjoint (g • D₀) (h • D₀)
  compl : ((univ : Set G) • D₀)ᶜ = (univ : Set G) • (D \ D₀)

section Local

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X]
  [ContinuousSMul G X]

/-- Closing a section over a dense open set gives a quasi-fundamental domain.
The closed orbit projection ensures coverage over limit points. -/
theorem isQuasiFundamentalDomain_of_dense_section (hfree : IsFreeAction G X)
    {D : Set X} (hD : IsOpenSectionImage (Quotient.mk (orbitRel G X)) D)
    (hd : Dense (Quotient.mk (orbitRel G X) '' D)) :
    IsQuasiFundamentalDomain G (closure D) D := by
  let p := Quotient.mk (orbitRel G X)
  have hp : Continuous p := continuous_quotient_mk'
  have hall (b : orbitRel.Quotient G X) : b ∈ p '' closure D :=
    closure_minimal (image_mono subset_closure)
      (isClosedMap_orbitRel_mk _ isClosed_closure) (hd b)
  refine ⟨subset_closure, ?_, ?_, ?_⟩
  · rw [← preimage_image_orbitRel_mk]
    exact eq_univ_of_forall fun x => hall (p x)
  · intro g k hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_smul_set.mp hz
    obtain ⟨y, hy, hyx⟩ := mem_smul_set.mp hz'
    have hpx : p (g • x) = p x := Quotient.sound (mem_orbit x g)
    have hpy : p (k • y) = p y := Quotient.sound (mem_orbit y k)
    obtain rfl := hD.1 hy hx (hpy.symm.trans ((congrArg p hyx).trans hpx))
    apply hne
    exact inv_mul_eq_one.mp (isFreeAction_iff.mp hfree (g⁻¹ * k) y
      (by rw [mul_smul, hyx, inv_smul_smul]))
  · rw [← preimage_image_orbitRel_mk, ← preimage_image_orbitRel_mk]
    ext x
    change p x ∉ p '' D ↔ p x ∈ p '' (closure D \ D)
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := hall (p x)
      exact ⟨y, ⟨hy, fun h' => hx ⟨y, h', he⟩⟩, he⟩
    · rintro ⟨y, ⟨hy, hy'⟩, he⟩ hx
      apply hy'
      rw [← hD.closure_inter_preimage hp]
      exact ⟨hy, show p y ∈ p '' D from he.symm ▸ hx⟩

/-- Theorem 1.1(a)–(c) for compact groups when the orbit projection has local
sections. We also get that the smaller set projects homeomorphically onto a
dense open subset of orbit space. -/
theorem theorem_1_1_of_local_sections (hfree : IsFreeAction G X)
    (h : ∀ b : orbitRel.Quotient G X, ∃ U : Set (orbitRel.Quotient G X),
      IsOpen U ∧ b ∈ U ∧ ∃ s : U → X, Continuous s ∧
        ∀ u : U, Quotient.mk (orbitRel G X) (s u) = u) :
    ∃ D₀ : Set X, IsQuasiFundamentalDomain G (closure D₀) D₀ ∧
      IsOpenSectionImage (Quotient.mk (orbitRel G X)) D₀ ∧
      Dense (Quotient.mk (orbitRel G X) '' D₀) := by
  obtain ⟨D, hD, hd⟩ := exists_dense_open_section_of_local_sections h
  exact ⟨D, isQuasiFundamentalDomain_of_dense_section hfree hD hd, hD, hd⟩

/-- Local sections of a free action obtained from slices. -/
theorem exists_local_section_of_free_slices (hfree : IsFreeAction G X)
    (hs : ∀ x : X, ∃ S : Set X, IsSlice G x S) (b : orbitRel.Quotient G X) :
    ∃ U : Set (orbitRel.Quotient G X), IsOpen U ∧ b ∈ U ∧ ∃ s : U → X, Continuous s ∧
      ∀ u : U, Quotient.mk (orbitRel G X) (s u) = u := by
  have ht (x : X) : x ∈ orbitStratum X (⊥ : Subgroup G) :=
    congrArg OrbitType.mk (hfree x)
  obtain ⟨φ, hb, -⟩ := lemma_1_1_of_slices ht hs b
  exact ⟨φ.base, φ.isOpen_base, hb, fun u => φ (1, u),
    φ.continuous_apply.comp (continuous_const.prodMk continuous_id), fun _ => φ.proj_apply _⟩

/-- The same result for free actions with slices, including finite group actions. -/
theorem theorem_1_1_of_slices (hfree : IsFreeAction G X)
    (hs : ∀ x : X, ∃ S : Set X, IsSlice G x S) :
    ∃ D₀ : Set X, IsQuasiFundamentalDomain G (closure D₀) D₀ ∧
      IsOpen ((univ : Set G) • D₀) ∧ Dense ((univ : Set G) • D₀) := by
  obtain ⟨D, hD, ho, hd⟩ :=
    theorem_1_1_of_local_sections hfree (exists_local_section_of_free_slices hfree hs)
  refine ⟨D, hD, ?_⟩
  rw [← preimage_image_orbitRel_mk]
  exact ⟨ho.isOpen.preimage continuous_quotient_mk', hd.preimage isOpenMap_quotient_mk'_mul⟩

end Local

/-- **Theorem 1.1** (p. 20), quasi-fundamental domain assertion. Every free compact
Lie group action on a completely regular Hausdorff space, in particular a metric
space, admits a quasi-fundamental domain. Its smaller set has dense open saturation
and its closure serves as the larger set. -/
theorem theorem_1_1_quasi {E M G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
    [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [CompletelyRegularSpace X] [T2Space X] (hfree : IsFreeAction G X) :
    ∃ D₀ : Set X, IsQuasiFundamentalDomain G (closure D₀) D₀ ∧
      IsOpen ((univ : Set G) • D₀) ∧ Dense ((univ : Set G) • D₀) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact theorem_1_1_of_slices hfree (exists_isSlice_of_lieGroup I)

end KushkuleyBalanov
