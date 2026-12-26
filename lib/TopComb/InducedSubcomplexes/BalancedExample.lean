module

public import TopComb.InducedSubcomplexes.ColorInflation
public import TopComb.Simplicial.PresentationR4
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
import TauCeti.AlgebraicTopology.NotSimplyConnected
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# A balanced complex with highly connected color-selected subcomplexes

* `TopComb.InducedSubcomplexes.exists_balanced_not_isHomotopyCohenMacaulay`: **there is a finite
  complex `Δ` of dimension three, balanced with the colors `0, 1, 2, 3`, such that for every
  nonempty set `J` of colors the subcomplex that is induced on the vertices with colors in `J` is
  `(|J| - 2)`-connected, and such that `Δ` is not homotopy Cohen–Macaulay.** So the condition on the
  links in `TopComb.InducedSubcomplexes.isHomotopyCohenMacaulay_iff_colorSelected` cannot be omitted
  for four colors; by `isHomotopyCohenMacaulay_iff_colorSelected_of_card_le_three` it is not needed
  for three colors.
* `TopComb.InducedSubcomplexes.exists_balanced_isCohenMacaulay_not_isHomotopyCohenMacaulay`: a
  finite balanced complex of dimension two that is Cohen–Macaulay over `ℤ` and not homotopy
  Cohen–Macaulay.

The construction starts with a finite connected complex `K` whose fundamental group is the
alternating group on five letters. The group is perfect, so `H₁(K; ℤ) = 0`. The inflation `L` of `K`
with three colors is a balanced complex of dimension two that is Cohen–Macaulay over `ℤ` with the
same fundamental group. The complex `Δ` is the union of the cone over `L` and of a cone over the
complex of all sets with distinct colors, which contains `L` and is homotopy Cohen–Macaulay. The
link of the apex of the first cone is `L`, which is not simply connected.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorem 11.14.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex TopComb.Nerve
  TopologicalSpace TopComb.ConnectedMaps CategoryTheory

namespace TopComb.InducedSubcomplexes

/-! ### Homology in the degrees at most one -/

/-- The first singular homology group of `X` with integral coefficients vanishes. -/
abbrev HasTrivialFirstHomology (X : Type) [TopologicalSpace X] : Prop :=
  Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))

theorem isAcyclicBelow_three_iff {α : Type} {K : AbstractSimplicialComplex α} :
    IsAcyclicBelow ℤ K.toPreAbstractSimplicialComplex 3 ↔
      IsAcyclicBelow ℤ K.toPreAbstractSimplicialComplex 2 ∧
        HasTrivialFirstHomology K.Realization := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  rw [HasTrivialFirstHomology,
    SimplicialTopology.isZero_singularHomology_iff_subsingleton_reducedHomology,
    SimplicialTopology.isAcyclicBelow_iff_subsingleton_reducedHomology,
    SimplicialTopology.isAcyclicBelow_iff_subsingleton_reducedHomology]
  refine ⟨fun h => ⟨fun j hj => h j (by omega), h 2 (by omega)⟩, fun h j hj => ?_⟩
  obtain hj | rfl : j < 2 ∨ j = 2 := by omega
  · exact h.1 j hj
  · exact h.2

/-- A path-connected space with perfect fundamental group has trivial first homology. -/
theorem hasTrivialFirstHomology_of_abelianization {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X)
    (h : Subsingleton (Group.Abelianization (FundamentalGroup X x))) :
    HasTrivialFirstHomology X := by
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup X x))) := h
  have : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
    (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of X) x).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- There is a finite complex that is not simply connected and whose reduced integral homology
vanishes in the degrees at most one. -/
theorem exists_isAcyclicBelow_not_simplyConnectedSpace : ∃ (V : Type) (_ : Finite V)
    (K : AbstractSimplicialComplex V), IsConnBelow 1 K.Realization ∧
      HasTrivialFirstHomology K.Realization ∧ ¬ SimplyConnectedSpace K.Realization := by
  obtain ⟨L, hL, -, hconn, hπ⟩ :=
    PresentationComplex.exists_geomComplex_of_isFinitelyPresented (alternatingGroup (Fin 5))
  let K : AbstractSimplicialComplex L.vertices :=
    { vertexComplex L with
      singleton_mem := fun v => by
        change ({v} : Finset L.vertices).map _ ∈ L.faces
        rw [map_singleton]
        exact v.2 }
  let e : K.Realization ≃ₜ Poly (vertexComplex L) := realizationHomeomorph K
  have h₁ : PathConnectedSpace K.Realization := e.symm.surjective.pathConnectedSpace
    e.symm.continuous
  obtain ⟨x⟩ : Nonempty K.Realization := inferInstance
  obtain ⟨g⟩ := hπ (e x)
  let g' : FundamentalGroup K.Realization x ≃* alternatingGroup (Fin 5) :=
    (e.toHomotopyEquiv.fundamentalGroupMulEquiv x).trans g
  refine ⟨L.vertices, ?_, K, (isConnBelow_one_iff _).2 ⟨⟨x⟩, h₁⟩,
    hasTrivialFirstHomology_of_abelianization x ?_, fun h => ?_⟩
  · have hf : Function.Injective fun v : L.vertices => (⟨{v.1}, v.2⟩ : L.faces) := fun v w h =>
      Subtype.ext (singleton_injective (congrArg Subtype.val h))
    have := hL.to_subtype
    exact Finite.of_injective _ hf
  · have h : Subsingleton (Group.Abelianization (alternatingGroup (Fin 5))) :=
      QuotientGroup.subsingleton_iff.2 (commutator_alternatingGroup_eq_top (by simp))
    exact g'.abelianizationCongr.injective.subsingleton
  · have := (simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.1 h).2 x
    have := g'.symm.injective.subsingleton
    have := alternatingGroup.nontrivial_of_three_le_card (α := Fin 5) (by simp)
    exact not_subsingleton (alternatingGroup (Fin 5)) inferInstance

/-! ### The inflation with three colors -/

section Inflation

variable {V : Type} [DecidableEq V] {K : AbstractSimplicialComplex V}

/-- The inflation is balanced. -/
theorem isColorBalanced_colorInflation {κ : Type*} [DecidableEq κ] [Fintype κ] :
    IsColorBalanced (colorInflation κ K).toPreAbstractSimplicialComplex Prod.snd univ := by
  refine ⟨fun σ hσ => hσ.2, fun σ hσ => ?_⟩
  have hσ' : σ ∈ colorJoin ((σ.image Prod.fst : Finset V) : Set V) (Set.univ : Set κ) :=
    ⟨image_nonempty.1 (K.isRelLowerSet_faces hσ.1).1, hσ.2, fun p hp =>
      ⟨mem_coe.2 (mem_image_of_mem _ hp), Set.mem_univ _⟩⟩
  obtain ⟨ρ, hρ, hsub, hC⟩ :=
    (isColorBalanced_colorJoin (K.isRelLowerSet_faces hσ.1).1).exists_image_eq σ hσ'
  rw [← fullSub_colorInflation hσ.1] at hρ
  exact ⟨ρ, hρ.1.1, hsub, hC⟩

theorem isConnBelow_colorInflation_iff {κ : Type*} [DecidableEq κ] {J : Finset κ} {n : ℕ}
    (hJ : J.card = n + 1) {m : ℕ} (hm : m ≤ n) :
    IsConnBelow m (Poly (fullSub (colorInflation κ K).toPreAbstractSimplicialComplex
      (Prod.snd ⁻¹' (J : Set κ)))) ↔ IsConnBelow m K.Realization := by
  rw [← isConnBelow_iff_of_isNConnected (isNConnected_inflationProjection (K := K) hJ) hm,
    ← IsConnBelow.homeomorph_iff (restrictHomeomorph _ _),
    ← AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
    ← IsConnBelow.homeomorph_iff (realizationHomeomorph _)]

/-- **The inflation of `K` with three colors is Cohen–Macaulay over `ℤ`** if the reduced homology of
`K` vanishes in the degrees at most one. -/
theorem isCohenMacaulay_colorInflation (h₁ : IsConnBelow 1 K.Realization)
    (h₂ : HasTrivialFirstHomology K.Realization) :
    IsCohenMacaulay ℤ (colorInflation (Fin 3) K).toPreAbstractSimplicialComplex := by
  refine isCohenMacaulay_of_colorSelected isColorBalanced_colorInflation fun J _ => ?_
  have hc : J.card ≤ 3 := (card_le_univ J).trans (by simp)
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · exact isAcyclicBelow_zero
  obtain ⟨n, hn⟩ : ∃ n, J.card = n + 1 := ⟨J.card - 1, by have := hJne.card_pos; omega⟩
  rw [hn]
  have key {m : ℕ} (hm : m ≤ n) (hm1 : m ≤ 1) := isAcyclicBelow_of_isConnBelow (R := ℤ)
    ((isConnBelow_colorInflation_iff (K := K) hn hm).2 (h₁.mono hm1))
  obtain hn1 | rfl : n ≤ 1 ∨ n = 2 := by omega
  · exact key le_rfl hn1
  · rw [isAcyclicBelow_fullSub_iff_restrict,
      ← AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex]
    refine isAcyclicBelow_three_iff.2 ⟨?_, ?_⟩
    · rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
        ← isAcyclicBelow_fullSub_iff_restrict]
      exact key one_le_two le_rfl
    · have := (isNConnected_inflationProjection (K := K) hn).isIso_singularHomologyMap ℤ one_lt_two
      exact h₂.of_iso (asIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (inflationProjection K (J : Set (Fin 3))).realizationMap)))

/-- The inflation of `K` with three colors is not homotopy Cohen–Macaulay if `K` is not simply
connected. -/
theorem not_isHomotopyCohenMacaulay_colorInflation [Nonempty V]
    (h : ¬ SimplyConnectedSpace K.Realization) :
    ¬ IsHomotopyCohenMacaulay (colorInflation (Fin 3) K).toPreAbstractSimplicialComplex := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro hCM
  have hne : (colorInflation (Fin 3) K).toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot =>
    notMem_bot (hbot ▸ (colorInflation (Fin 3) K).singleton_mem (v, 0))
  have h₁ := isConnBelow_fullSub_colorSelected hCM isColorBalanced_colorInflation hne subset_rfl
    univ_nonempty
  exact h (isConnBelow_two_iff_simplyConnectedSpace.1
    ((isConnBelow_colorInflation_iff (J := univ) (n := 2) (by simp) le_rfl).1 h₁))

end Inflation

/-! ### The examples -/

/-- For at most three colors, the complex of all sets with distinct colors is homotopy
Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_colorJoin {V : Type} [DecidableEq V] [Nonempty V] {κ : Type}
    [DecidableEq κ] [Fintype κ] (hκ : Fintype.card κ ≤ 3) :
    IsHomotopyCohenMacaulay (colorJoin (Set.univ : Set V) (Set.univ : Set κ)) := by
  refine isHomotopyCohenMacaulay_of_colorSelected (isColorBalanced_colorJoin Set.univ_nonempty)
    (fun J _ hJ => ?_) fun σ hσ hc => ?_
  · rw [fullSub_colorJoin _ (Set.subset_univ _)]
    exact isConnBelow_colorJoin Set.univ_nonempty (by have := hJ.card_pos; omega)
  · have := hσ.1.card_pos
    rw [card_univ] at hc
    omega

theorem IsColorBalanced.recolor {ι κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
    {K : PreAbstractSimplicialComplex ι} {t : ι → κ} {C : Finset κ} (h : IsColorBalanced K t C)
    (e : κ ↪ κ') : IsColorBalanced K (e ∘ t) (C.map e) := by
  refine ⟨fun σ hσ => e.injective.comp_injOn (h.injOn σ hσ), fun σ hσ => ?_⟩
  obtain ⟨ρ, hρ, hsub, rfl⟩ := h.exists_image_eq σ hσ
  exact ⟨ρ, hρ, hsub, by rw [← image_image, map_eq_image]⟩

/-- **A Cohen–Macaulay complex over `ℤ` that is not homotopy Cohen–Macaulay.** There is a finite
nonempty balanced complex of dimension two that is Cohen–Macaulay over `ℤ`, but not homotopy
Cohen–Macaulay. -/
theorem exists_balanced_isCohenMacaulay_not_isHomotopyCohenMacaulay :
    ∃ (ι : Type) (_ : Finite ι) (_ : DecidableEq ι) (K : PreAbstractSimplicialComplex ι)
      (t : ι → Fin 3), IsColorBalanced K t univ ∧ K ≠ ⊥ ∧ IsCohenMacaulay ℤ K ∧
        ¬ IsHomotopyCohenMacaulay K := by
  classical
  obtain ⟨V, _, K, h₁, h₂, h₃⟩ := exists_isAcyclicBelow_not_simplyConnectedSpace
  obtain ⟨v⟩ : Nonempty V := by
    obtain ⟨v, -⟩ := ((isAcyclicBelow_int_of_realization K h₁).mono one_le_two).exists_mem
    exact ⟨v⟩
  have : Nonempty V := ⟨v⟩
  exact ⟨V × Fin 3, inferInstance, inferInstance, _, Prod.snd, isColorBalanced_colorInflation,
    fun hbot => notMem_bot (hbot ▸ (colorInflation (Fin 3) K).singleton_mem (v, 0)),
    isCohenMacaulay_colorInflation h₁ h₂, not_isHomotopyCohenMacaulay_colorInflation h₃⟩

/-- **The condition on the links in the criterion for homotopy Cohen–Macaulay complexes** (compare
A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, Theorem 11.14). There is a
finite nonempty complex `Δ` of dimension three, balanced with the colors `0, 1, 2, 3`, such that for
every nonempty set `J` of colors the subcomplex that is induced on the vertices with colors in `J`
is `(|J| - 2)`-connected, but `Δ` is not homotopy Cohen–Macaulay. -/
theorem exists_balanced_not_isHomotopyCohenMacaulay :
    ∃ (ι : Type) (_ : Finite ι) (_ : DecidableEq ι) (Δ : PreAbstractSimplicialComplex ι)
      (t : ι → ℕ), IsColorBalanced Δ t (range 4) ∧ Δ ≠ ⊥ ∧
        (∀ J ⊆ range 4, J.Nonempty → IsConnBelow (J.card - 1) (Poly (fullSub Δ (t ⁻¹' J)))) ∧
          ¬ IsHomotopyCohenMacaulay Δ := by
  classical
  obtain ⟨V, _, K, h₁, h₂, h₃⟩ := exists_isAcyclicBelow_not_simplyConnectedSpace
  obtain ⟨v⟩ : Nonempty V := by
    obtain ⟨v, -⟩ := ((isAcyclicBelow_int_of_realization K h₁).mono one_le_two).exists_mem
    exact ⟨v⟩
  have : Nonempty V := ⟨v⟩
  let L := (colorInflation (Fin 3) K).toPreAbstractSimplicialComplex
  let X := colorJoin (Set.univ : Set V) (Set.univ : Set (Fin 3))
  have hL : IsColorBalanced L Prod.snd univ := isColorBalanced_colorInflation
  have hX : IsColorBalanced X Prod.snd univ := isColorBalanced_colorJoin Set.univ_nonempty
  have hLX : L ≤ X := colorInflation_le
  have hΔ : {.inr true} ∈ doubleCone L X := ⟨singleton_nonempty _, true, ∅, .inl rfl, by simp⟩
  have hv : {(v, 0)} ∈ L := (colorInflation (Fin 3) K).singleton_mem (v, 0)
  have hLne : L ≠ ⊥ := fun hbot => notMem_bot (hbot ▸ hv)
  have hXne : X ≠ ⊥ := fun hbot => notMem_bot (hbot ▸ hLX hv)
  let e : Option (Fin 3) ↪ ℕ := ⟨fun o => o.elim 3 (·.val), by decide⟩
  have he : (insertNone (univ : Finset (Fin 3))).map e = range 4 := by decide
  refine ⟨V × Fin 3 ⊕ Bool, inferInstance, inferInstance, doubleCone L X,
    e ∘ coneColoring Prod.snd, he ▸ (isColorBalanced_doubleCone hL hX hLne hXne).recolor e,
    fun hbot => notMem_bot (hbot ▸ hΔ), fun J hJ hJne => ?_,
    not_isHomotopyCohenMacaulay_doubleCone (not_isHomotopyCohenMacaulay_colorInflation h₃)⟩
  rw [← he] at hJ
  obtain ⟨I, hI, rfl⟩ := subset_map_iff.1 hJ
  have := isConnBelow_doubleCone hLX hL hX hLne hXne (isCohenMacaulay_colorInflation h₁ h₂)
    (isHomotopyCohenMacaulay_colorJoin (by simp)) hI (map_nonempty.1 hJne)
  rwa [card_map, Set.preimage_comp, coe_map, e.injective.preimage_image]

end TopComb.InducedSubcomplexes
