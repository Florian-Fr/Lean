module

public import TopComb.BorsukUlamForms.MatroidSperner

/-!
# Section 13: Sperner's lemma with labels in a matroid

A. Björner, *Topological methods*, pp. 1862–1863.

The manifolds are compact and without boundary, and the matroids have no loops.
-/

public section

open Metric Function

namespace TopologicalMethods

/-- **Section 13, the theorem of Lovász** (1980) (pp. 1862–1863), for `d ≥ 2`: if the vertices of a
triangulation of a compact `(d - 1)`-dimensional manifold without boundary are labeled by the
elements of a matroid of rank `d` without loops, then there is not exactly one `(d - 1)`-dimensional
face whose labels form a basis. For `d = 1` see `section_13_lovasz_sphere` and
`section_13_lovasz_point`. -/
theorem section_13_lovasz {d : ℕ} (hd : 2 ≤ d) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) X] {V : Type}
    {K : AbstractSimplicialComplex V} (h : K.Realization ≃ₜ X) {E : Type*} {M : Matroid E}
    [M.Loopless] (hM : M.eRank = d) {lab : V → E} (hlab : ∀ v, lab v ∈ M.E) :
    ¬ ∃! σ : Finset V, σ ∈ K ∧ σ.card = d ∧ M.IsBase (lab '' σ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_lt hd)
  rintro ⟨σ, ⟨hσ, hc, hB⟩, hu⟩
  obtain ⟨τ, hτ, hne, hτc, hτB⟩ := TopComb.BorsukUlamForms.exists_ne_isBase_of_chartedSpace
    (n := m + 1 - 1) (by omega) h hM hlab hσ hc hB
  exact hne (hu τ ⟨hτ, hτc, hτB⟩)

/-- **Section 13, the theorem of Lovász for spheres** (pp. 1862–1863): for triangulations of the
sphere `Sᵈ⁻¹` the statement holds for all `d ≥ 1`. -/
theorem section_13_lovasz_sphere {d : ℕ} (hd : 1 ≤ d) {V : Type*}
    {K : AbstractSimplicialComplex V}
    (h : K.Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {E : Type*} {M : Matroid E}
    [M.Loopless] (hM : M.eRank = d) {lab : V → E} (hlab : ∀ v, lab v ∈ M.E) :
    ¬ ∃! σ : Finset V, σ ∈ K ∧ σ.card = d ∧ M.IsBase (lab '' σ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rintro ⟨σ, ⟨hσ, hc, hB⟩, hu⟩
  obtain ⟨τ, hτ, hne, hτc, hτB⟩ := TopComb.BorsukUlamForms.exists_ne_isBase_of_homeomorph_sphere
    h hM hlab hσ hc hB
  exact hne (hu τ ⟨hτ, hτc, hτB⟩)

/-- **Section 13, the theorem of Lovász for `d = 1`** (pp. 1862–1863): the manifold of dimension `0`
with one point, labeled by the element of the matroid of rank `1` on one element, has exactly one
face whose label is a basis. So `d ≥ 2` is needed for manifolds. -/
theorem section_13_lovasz_point :
    ∃ (K : AbstractSimplicialComplex Unit) (M : Matroid Unit),
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit) ∧ Nonempty (K.Realization ≃ₜ Unit) ∧
        M.Loopless ∧ M.eRank = 1 ∧ M.E = Set.univ ∧
          ∃! σ : Finset Unit, σ ∈ K ∧ σ.card = 1 ∧ M.IsBase (id '' (σ : Set Unit)) := by
  have hr : Subsingleton (⊤ : AbstractSimplicialComplex Unit).Realization := by
    refine ⟨fun x y => Subtype.ext (Finsupp.ext fun u => ?_)⟩
    have hx := AbstractSimplicialComplex.Realization.sum_eq_one _ x
    have hy := AbstractSimplicialComplex.Realization.sum_eq_one _ y
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_unique] at hx hy
    exact hx.trans hy.symm
  have e : (⊤ : AbstractSimplicialComplex Unit).Realization ≃ₜ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => AbstractSimplicialComplex.vertex _ ()
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have e' : Unit ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨⊤, .freeOn Set.univ, ⟨e'.isOpenEmbedding.singletonChartedSpace⟩, ⟨e⟩, ⟨?_⟩, ?_,
    rfl, ?_⟩
  · exact Set.eq_empty_of_forall_notMem fun u hu => Matroid.freeOn_not_isLoop _ u hu
  · simp
  · refine ⟨{()}, ⟨Finset.singleton_nonempty _, rfl, by simp [Set.eq_univ_iff_forall]⟩,
      fun σ hσ => ?_⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hσ.2.1
    rfl

end TopologicalMethods
