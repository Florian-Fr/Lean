module

public import TopComb.Cohomology.AlexanderDuality.Duality
public import TopComb.Cech.ClosedSubspace

@[expose] public section

/-!
# Alexander duality for the complement of a closed set

Let `M` be a compact `n`-manifold without boundary, second countable, with a homological
orientation, `A ⊆ M` a closed set and `F` an abelian group. For `p + q = n`,

`Ȟ^p(M, A; F) ≅ H_q(M ∖ A; F)`

(`AlexanderDuality.complDuality`, `AlexanderDuality.bijective_complDuality`). For closed sets
`A ⊆ B` the restriction `Ȟ^p(M, B; F) → Ȟ^p(M, A; F)` corresponds to the homomorphism
`H_q(M ∖ B; F) → H_q(M ∖ A; F)` of the inclusion (`AlexanderDuality.complDuality_naturality`).

The composite with the connecting homomorphism is, for `p + 1 + q = n`, the Alexander duality
homomorphism `Ȟ^p(A; F) → H_q(M ∖ A; F)` (`AlexanderDuality.alexanderDuality`). Its kernel is the
image of `Ȟ^p(M; F)`; it is surjective when `Ȟ^{p+1}(M; F) = 0`, and bijective when moreover
`Ȟ^p(M; F) = 0`. For a cohomology `n`-sphere `M` this is
`H_q(M ∖ A; F) ≅ Ȟ^{n-q-1}(A; F)` for `0 < q < n - 1`, and `H_{n-1}(M ∖ A; F)` is the quotient of
`Ȟ⁰(A; F)` by the image of `Ȟ⁰(M; F)`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti

namespace TopComb.AlexanderDuality

open Cech

/-- The complement of a closed set, as an open set. -/
abbrev complOpens {M : Type} [TopologicalSpace M] {A : Set M} (hA : IsClosed A) : Opens M :=
  ⟨Aᶜ, hA.isOpen_compl⟩

/-- The inclusion `M ∖ B → M ∖ A` for closed sets `A ⊆ B`. -/
def complInclusion {M : Type} [TopologicalSpace M] {A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ⊆ B) : C(complOpens hB, complOpens hA) :=
  ⟨Set.inclusion (compl_subset_compl.2 hAB), continuous_inclusion _⟩

theorem isOpenEmbedding_complInclusion {M : Type} [TopologicalSpace M] {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ⊆ B) :
    IsOpenEmbedding (complInclusion hA hB hAB) :=
  .of_comp _ hA.isOpen_compl.isOpenEmbedding_subtypeVal
    hB.isOpen_compl.isOpenEmbedding_subtypeVal

variable {M E : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (F : ModuleCat.{0} ℤ)
  {A : Set M} (hA : IsClosed A) (p q : ℕ)

/-- The inclusion of the complement of a closed set. -/
abbrev complVal : TopCat.of (complOpens hA) ⟶ TopCat.of M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem compl_range_complVal : (range (complVal hA))ᶜ = A := by
  change (range (Subtype.val : (Aᶜ : Set M) → M))ᶜ = A
  rw [Subtype.range_coe, compl_compl]

/-- **The duality map** `Ȟ^p(M, A; F) → H_q(M ∖ A; F)`, `p + q = n`, of a closed subset `A` of a
compact oriented `n`-manifold `M`. -/
def complDuality (h : p + q = n) :
    cohomology PUnit.{1} M A F p ⟶ singularHomology F q (TopCat.of (complOpens hA)) :=
  duality (o.comap (complOpens hA).isOpenEmbedding') hn F (Z := TopCat.of M) (j := complVal hA)
    hA.isOpen_compl.isOpenEmbedding_subtypeVal (compl_range_complVal hA) p q h

/-- **Lefschetz duality for a closed set**: `Ȟ^p(M, A; F) ≅ H_q(M ∖ A; F)`, `p + q = n`, for a
closed subset `A` of a compact oriented `n`-manifold `M`. -/
theorem bijective_complDuality (h : p + q = n) :
    Function.Bijective (complDuality o hn F hA p q h) :=
  bijective_duality _ hn F _ _ p q h

omit [SecondCountableTopology M] in
/-- **Naturality of duality for closed sets** `A ⊆ B`: the restriction
`Ȟ^p(M, B; F) → Ȟ^p(M, A; F)` corresponds to `H_q(M ∖ B; F) → H_q(M ∖ A; F)`. -/
theorem complDuality_naturality {B : Set M} (hB : IsClosed B) (hAB : A ⊆ B) (h : p + q = n) :
    restrictMap F p hAB ≫ complDuality o hn F hA p q h =
      complDuality o hn F hB p q h ≫
        singularHomologyMap F q (TopCat.ofHom (complInclusion hA hB hAB)) := by
  have e := duality_naturality (o.comap (complOpens hA).isOpenEmbedding') hn F
    (Z := TopCat.of M) (j := complVal hA) hA.isOpen_compl.isOpenEmbedding_subtypeVal
    (compl_range_complVal hA) p q (isOpenEmbedding_complInclusion hA hB hAB)
    hB.isOpen_compl.isOpenEmbedding_subtypeVal (compl_range_complVal hB) hAB h
  have ho : (o.comap (complOpens hA).isOpenEmbedding').comap
      (isOpenEmbedding_complInclusion hA hB hAB) = o.comap (complOpens hB).isOpenEmbedding' :=
    o.comap_comap (complOpens hA).isOpenEmbedding' (isOpenEmbedding_complInclusion hA hB hAB)
  exact e.trans (congrArg (fun o' => duality o' hn F (Z := TopCat.of M) (j := complVal hB)
    hB.isOpen_compl.isOpenEmbedding_subtypeVal (compl_range_complVal hB) p q h ≫ _) ho)

/-- **The Alexander duality homomorphism** `Ȟ^p(A; F) → Ȟ^{p+1}(M, A; F) → H_q(M ∖ A; F)`,
`p + 1 + q = n`, of a closed subset `A` of a compact oriented `n`-manifold `M`. -/
def alexanderDuality (h : p + 1 + q = n) :
    cohomology PUnit.{1} ↥A ∅ F p ⟶ singularHomology F q (TopCat.of (complOpens hA)) :=
  closedConnecting A F p hA ≫ complDuality o hn F hA (p + 1) q h

/-- **The kernel of the Alexander duality homomorphism** `Ȟ^p(A; F) → H_q(M ∖ A; F)` is the image
of `Ȟ^p(M; F)`. -/
theorem exact_alexanderDuality (h : p + 1 + q = n) :
    Function.Exact (cohomologyRestriction A F p) (alexanderDuality o hn F hA p q h) := fun x => by
  rw [alexanderDuality, ConcreteCategory.comp_apply,
    map_eq_zero_iff _ (bijective_complDuality o hn F hA (p + 1) q h).1]
  exact exact_closedPair₂ A F p hA x

/-- **The Alexander duality homomorphism** `Ȟ^p(A; F) → H_q(M ∖ A; F)` is surjective when
`Ȟ^{p+1}(M; F) = 0`. -/
theorem surjective_alexanderDuality (h : p + 1 + q = n)
    (h₁ : Subsingleton (cohomology PUnit.{1} M ∅ F (p + 1))) :
    Function.Surjective (alexanderDuality o hn F hA p q h) := fun y => by
  obtain ⟨z, rfl⟩ := (bijective_complDuality o hn F hA (p + 1) q h).2 y
  obtain ⟨x, rfl⟩ := (exact_closedPair₃ A F p hA z).1 (Subsingleton.elim _ _)
  exact ⟨x, ConcreteCategory.comp_apply _ _ _⟩

/-- **Alexander duality** (homology of the complement): let `A` be a closed subset of a compact
oriented `n`-manifold `M` with `Ȟ^p(M; F) = 0 = Ȟ^{p+1}(M; F)`. Then
`Ȟ^p(A; F) ≅ H_q(M ∖ A; F)` for `p + 1 + q = n`. -/
theorem bijective_alexanderDuality (h : p + 1 + q = n)
    (h₀ : Subsingleton (cohomology PUnit.{1} M ∅ F p))
    (h₁ : Subsingleton (cohomology PUnit.{1} M ∅ F (p + 1))) :
    Function.Bijective (alexanderDuality o hn F hA p q h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    surjective_alexanderDuality o hn F hA p q h h₁⟩
  obtain ⟨y, rfl⟩ := (exact_alexanderDuality o hn F hA p q h x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

/-- **The image of the Alexander duality homomorphism** `Ȟ^p(A; F) → H_q(M ∖ A; F)`,
`p + 1 + q = n`, is the kernel of the homomorphism `H_q(M ∖ A; F) → H_q(M; F)` of the
inclusion. For a cohomology `n`-sphere `M`, `n ≥ 2`, and `q = 0` this is the isomorphism
`Ȟ^{n-1}(A; F) ≅ H̃₀(M ∖ A; F)` onto the reduced group. -/
theorem exact_alexanderDuality_complVal (h : p + 1 + q = n) :
    Function.Exact (alexanderDuality o hn F hA p q h)
      (singularHomologyMap F q (complVal hA)) := fun y => by
  obtain ⟨z, rfl⟩ := (bijective_complDuality o hn F hA (p + 1) q h).2 y
  have hM := bijective_duality o hn F (Z := TopCat.of M) (j := 𝟙 _) (C := ∅) IsOpenEmbedding.id
    (by simp) (p + 1) q h
  have e := duality_naturality o hn F (Z := TopCat.of M) (j := 𝟙 _) IsOpenEmbedding.id (C := ∅)
    (by simp) (p + 1) q (i := ⟨Subtype.val, continuous_subtype_val⟩)
    (complOpens hA).isOpenEmbedding' (complOpens hA).isOpenEmbedding' (compl_range_complVal hA)
    (empty_subset A) h
  have e' : singularHomologyMap F q (complVal hA) (complDuality o hn F hA (p + 1) q h z) =
      duality o hn F (Z := TopCat.of M) (j := 𝟙 _) (C := ∅) IsOpenEmbedding.id
        (by simp) (p + 1) q h (restrictMap F (p + 1) (empty_subset A) z) :=
    (apply_apply_of_comp_eq e z).symm
  rw [e', map_eq_zero_iff _ hM.1]
  refine (exact_closedPair₃ A F p hA z).trans ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, ConcreteCategory.comp_apply _ _ _⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (bijective_complDuality o hn F hA (p + 1) q h).1
      ((ConcreteCategory.comp_apply _ _ _).symm.trans hx)⟩

end TopComb.AlexanderDuality
