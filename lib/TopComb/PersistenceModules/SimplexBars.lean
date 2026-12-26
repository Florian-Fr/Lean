module

public import TopComb.Persistence.SimplexPairing
public import TopComb.PersistenceModules.CriticalValues

/-!
# The barcode of a filtered finite simplicial complex by pairs of simplices

Let `K` be a finite simplicial complex, let `w` be a weight function on its simplices that does not
decrease from a face to a larger simplex, and let `p` be a compatible order of the simplices. The
pairing of the simplices (`TopComb.IsPersistencePair`) describes the barcode of the persistent
homology modulo two of the filtration by the sublevels of `w`: a pair `(σ, τ)` gives the bar
`[w σ, w τ)`, which is empty if `w σ = w τ`, and a positive simplex `σ` without a partner gives the
bar `[w σ, ∞)`.

* `simplexBar`: the bar of a simplex; `simplexBar_eq_Ico`, `simplexBar_eq_Ici`.
* `nonempty_simplexDecomposition`: the interval decomposition of the persistent homology by the bars
  of the positive simplices.

The pairing is from H. Edelsbrunner, D. Letscher and A. Zomorodian, *Topological persistence and
simplification* (2002), and the decomposition from A. Zomorodian and G. Carlsson, *Computing
persistent homology* (2005).
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set PreAbstractSimplicialComplex
open scoped Classical

universe u v

namespace TopComb.PersistenceModules

/-- A persistence module with an interval decomposition has the elements of `C` as critical values
if no bar contains an index before `C`, and no bar separates two indices without an element of `C`
between them. -/
theorem IntervalDecomposition.hasCriticalValues {k : Type u} [Field k] {P : Type*} [LinearOrder P]
    {V : P ⥤ ModuleCat.{v} k} {A : Type*} {I : A → Set P} (D : IntervalDecomposition V I)
    {C : Finset P} (h0 : ∀ a, ∀ t ∈ I a, ∃ c ∈ C, c ≤ t)
    (h : ∀ a s t, s ≤ t → (∀ c ∈ C, ¬ (s < c ∧ c ≤ t)) → (s ∈ I a ↔ t ∈ I a)) :
    HasCriticalValues V C where
  eq_zero {t} ht x := by
    refine D.ext_coord fun a ↦ ?_
    rw [map_zero]
    by_contra hx
    obtain ⟨c, hc, hct⟩ := h0 a t (D.mem_of_coord_ne_zero hx)
    exact (ht c hc).not_ge hct
  bijective {s t} hst hC := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      refine D.ext_coord fun a ↦ ?_
      rw [map_zero]
      by_contra hxa
      exact (D.mem_ker_structureMap_iff hst).1 hx a hxa
        ((h a s t hst hC).1 (D.mem_of_coord_ne_zero hxa))
    · intro y
      refine (D.mem_range_structureMap_iff hst).2 fun a ha ↦ ?_
      exact (h a s t hst hC).2 (D.mem_of_coord_ne_zero ha)

variable {X : Type u} {K : PreAbstractSimplicialComplex X} {P Q : Type*} [LinearOrder P]
  [LinearOrder Q]

/-- The persistent homology modulo two of the sublevel filtration of a finite simplicial complex has
the weights of the simplices as critical values. -/
theorem hasCriticalValues_persistentHomologyDiagram (hK : K.faces.Finite) {w : Finset X → Q}
    (hw : K.IsFaceMonotone w) (n : ℕ) :
    HasCriticalValues (K.persistentHomologyDiagram hw n) (hK.toFinset.image w) where
  eq_zero {t} ht x := by
    have h : K.weightSublevel hw t = ⊥ := le_bot_iff.1 fun σ hσ ↦
      ((ht (w σ) (Finset.mem_image_of_mem w (hK.mem_toFinset.2 hσ.1))).not_ge hσ.2).elim
    have : Subsingleton ((zmodTwoHomologyFunctor X n).obj (K.weightSublevel hw t)) :=
      h ▸ subsingleton_zmodTwoHomology_bot X n
    exact this.elim x 0
  bijective {s t} h hC := by
    have hle : K.weightSublevel hw t ≤ K.weightSublevel hw s := fun σ hσ ↦ ⟨hσ.1, by
      by_contra hs
      exact hC (w σ) (Finset.mem_image_of_mem w (hK.mem_toFinset.2 hσ.1)) ⟨not_le.1 hs, hσ.2⟩⟩
    have h1 : IsIso (homOfLE (K.weightSublevel_mono hw h)) :=
      ⟨homOfLE hle, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact ConcreteCategory.bijective_of_isIso (C := ModuleCat (ZMod 2))
      ((zmodTwoHomologyFunctor X n).map (homOfLE (K.weightSublevel_mono hw h)))

theorem isPointwiseFinite_persistentHomologyDiagram (hK : K.faces.Finite) {w : Finset X → Q}
    (hw : K.IsFaceMonotone w) (n : ℕ) : IsPointwiseFinite (K.persistentHomologyDiagram hw n) :=
  fun a ↦ finiteDimensional_zmodTwoHomology_of_finite (K.finite_faces_weightSublevel hK hw a) n

/-- The bar of a simplex `σ` for the weight function `w` and the order `p` of the simplices: it
begins at the weight of `σ` and ends at the weight of the simplex that is paired with `σ`, if there
is one. -/
def simplexBar (w : Finset X → Q) (p : Finset X → P) {n : ℕ} (σ : K.Simplex n) : Set Q :=
  {a | w σ.1 ≤ a ∧ ∀ τ : K.Simplex (n + 1), IsPersistencePair p σ τ → a < w τ.1}

theorem simplexBar_eq_Ico {w : Finset X → Q} {p : Finset X → P} (hp : InjOn p K.faces) {n : ℕ}
    {σ : K.Simplex n} {τ : K.Simplex (n + 1)} (h : IsPersistencePair p σ τ) :
    simplexBar w p σ = Ico (w σ.1) (w τ.1) := by
  ext a
  exact and_congr_right fun _ ↦ ⟨fun h' ↦ h' τ h, fun h' τ' hτ' ↦ h.unique_right hp hτ' ▸ h'⟩

theorem simplexBar_eq_Ici {w : Finset X → Q} {p : Finset X → P} {n : ℕ} {σ : K.Simplex n}
    (h : ∀ τ : K.Simplex (n + 1), ¬ IsPersistencePair p σ τ) :
    simplexBar w p σ = Ici (w σ.1) := by
  ext a
  exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', fun τ hτ ↦ (h τ hτ).elim⟩⟩

theorem ordConnected_simplexBar (w : Finset X → Q) (p : Finset X → P) {n : ℕ} (σ : K.Simplex n) :
    (simplexBar w p σ).OrdConnected :=
  ⟨fun _ ha _ hb _ hc ↦ ⟨ha.1.trans hc.1, fun τ hτ ↦ hc.2.trans_lt (hb.2 τ hτ)⟩⟩

/-- **The barcode of a filtered finite simplicial complex.** Let the simplices of a finite
simplicial complex have weights such that faces do not have larger weights, and let `p` be an order
of the simplices in which simplices of smaller weight come first. The persistent homology modulo two
of the filtration by the sublevels of the weights is the direct sum of the interval modules of the
bars of the positive simplices: `[w σ, w τ)` for a pair `(σ, τ)`, and `[w σ, ∞)` for a positive
simplex `σ` without a partner. -/
theorem nonempty_simplexDecomposition (hK : K.faces.Finite) {w : Finset X → Q}
    (hw : K.IsFaceMonotone w) {p : Finset X → P} (hp : InjOn p K.faces)
    (hpw : ∀ σ ∈ K, ∀ τ ∈ K, w σ < w τ → p σ < p τ) (n : ℕ) :
    Nonempty (IntervalDecomposition (K.persistentHomologyDiagram hw n)
      fun σ : {σ : K.Simplex n // IsPositive p σ} ↦ simplexBar w p σ.1) := by
  have := finite_simplex_of_finite hK n
  have hconn (σ : {σ : K.Simplex n // IsPositive p σ}) : (simplexBar w p σ.1).OrdConnected :=
    ordConnected_simplexBar w p σ.1
  let D := barcodeDecomposition (ZMod 2) fun σ : {σ : K.Simplex n // IsPositive p σ} ↦
    simplexBar w p σ.1
  have hV := hasCriticalValues_persistentHomologyDiagram hK hw n
  have := isPointwiseFinite_persistentHomologyDiagram hK hw n
  have hfin := D.isPointwiseFinite fun _ ↦ toFinite _
  have hmem {m : ℕ} (σ : K.Simplex m) : w σ.1 ∈ hK.toFinset.image w :=
    Finset.mem_image_of_mem w (hK.mem_toFinset.2 σ.2.1)
  have hW : HasCriticalValues _ (hK.toFinset.image w) := D.hasCriticalValues
    (fun σ t ht ↦ ⟨_, hmem σ.1, ht.1⟩) fun σ s t hst hC ↦ by
      constructor
      · exact fun h ↦ ⟨h.1.trans hst, fun τ hτ ↦ not_le.1 fun h' ↦
          hC _ (hmem τ) ⟨h.2 τ hτ, h'⟩⟩
      · exact fun h ↦ ⟨not_lt.1 fun h' ↦ hC _ (hmem σ.1) ⟨h', h.1⟩, fun τ hτ ↦
          hst.trans_lt (h.2 τ hτ)⟩
  refine (nonempty_intervalDecomposition_iff.2 ((hV.nonempty_iso_iff_rankMap_eq hW).2 ?_))
  intro s t
  by_cases hst : s ≤ t
  swap
  · rw [rankMap, rankMap, dite_eq_right hst, dite_eq_right hst]
  rw [rankMap_eq D hst, rankMap, dite_eq_left hst]
  refine (finrank_range_persistentHomologyDiagram_map hK hw hp hpw n hst).trans ?_
  refine Eq.trans ?_ (ncard_image_of_injective _
    (Subtype.val_injective (p := fun σ : K.Simplex n ↦ IsPositive p σ)))
  congr 1
  ext σ
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨σ, h2⟩, ⟨⟨h1, fun τ hτ ↦ hst.trans_lt (h3 τ hτ)⟩, h1.trans hst, h3⟩, rfl⟩
  · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1.1, σ.2, h2.2⟩

end TopComb.PersistenceModules
