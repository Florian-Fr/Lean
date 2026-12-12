module

public import TopComb.Connectivity.Glue
public import TopComb.Connectivity.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Gluing connectivity along subcomplexes

Let `A` and `B` be precomplexes, with polyhedra `poly K A` and `poly K B` in the realization of an
abstract simplicial complex `K`. If both polyhedra are `m`-connected and the polyhedron of `A ⊓ B`
is `(m - 1)`-connected, then the polyhedron of `A ⊔ B` is `m`-connected
(`TopComb.isConnBelow_poly_sup`). This is Lemma 2.2 of arXiv:2005.05251, after A. Björner,
*Topological methods*, Handbook of Combinatorics (1995), Lemma 10.3.

The proof applies the gluing lemma for open covers (`TopComb.isConnBelow_of_isOpen_cover`) to the
open simplicial neighbourhoods `N(A)` and `N(B)` of TauCeti
(`AbstractSimplicialComplex.openSimplicialNeighborhood`): a point lies in `N(P)` when the set of
vertices of largest barycentric coordinate is a face of `P`. Hence `N(A) ∩ N(B) = N(A ⊓ B)`, and
`N(P)` deformation retracts onto the polyhedron of `P`. The deformation moves each point inside
the closed simplex of its support (after barycentric subdivision), so it preserves the polyhedron
of every precomplex `Q ≥ P`; thus `N(P) ∩ poly K Q` deformation retracts onto `poly K P`
(`TopComb.nbhdHomotopyEquiv`).

* `TopComb.isConnBelow_poly_sup`: binary gluing.
* `TopComb.isConnBelow_poly_chain`: iterated gluing `A₀ ⊔ A₁ ⊔ ⋯ ⊔ A_k`.
* `TopComb.isConnBelow_realization_of_sup`: the whole realization, when `K = A ⊔ B`.
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb

variable {ι : Type*} (K : AbstractSimplicialComplex ι)

/-- The open simplicial neighbourhoods of two precomplexes meet in that of their intersection:
the set of vertices of largest coordinate is determined by the point. -/
theorem openSimplicialNeighborhood_inter (A B : PreAbstractSimplicialComplex ι) :
    K.openSimplicialNeighborhood A ∩ K.openSimplicialNeighborhood B =
      K.openSimplicialNeighborhood (A ⊓ B) := by
  ext y
  simp only [Set.mem_inter_iff, mem_openSimplicialNeighborhood_iff]
  constructor
  · rintro ⟨⟨σ, hσ, hσc⟩, ⟨τ, hτ, hτc⟩⟩
    have : σ = τ := Finset.ext fun v => (hσc v).trans (hτc v).symm
    subst this
    exact ⟨σ, ⟨hσ, hτ⟩, hσc⟩
  · rintro ⟨σ, ⟨hσA, hσB⟩, hσc⟩
    exact ⟨⟨σ, hσA, hσc⟩, ⟨σ, hσB, hσc⟩⟩

/-- The open star deformation moves a point inside the closed simplex of its support. -/
theorem support_openStarDeformation_subset {κ : Type*} (L : AbstractSimplicialComplex κ)
    (s : Set κ) (t : unitInterval) (x : L.openStarRealizationSet s) :
    (L.openStarDeformation s (t, x) : L.Realization).1.support ⊆ x.1.1.support := by
  classical
  rw [openStarDeformation_apply_coe, openStarRetraction_apply_coe]
  refine Finsupp.support_add.trans (Finset.union_subset Finsupp.support_smul
    (Finsupp.support_smul.trans (Finsupp.support_smul.trans ?_)))
  rw [Finsupp.support_filter]
  exact Finset.filter_subset _ _

/-- The deformation of the open simplicial neighbourhood of `P` preserves the polyhedron of every
precomplex `Q`. -/
theorem openSimplicialNeighborhoodDeformation_mem_poly (P Q : PreAbstractSimplicialComplex ι)
    (t : unitInterval) (z : K.openSimplicialNeighborhood P) (hz : z.1 ∈ poly K Q) :
    (K.openSimplicialNeighborhoodDeformation P (t, z) : K.Realization) ∈ poly K Q := by
  classical
  set h := barycentricSubdivisionRealizationHomeomorph K
  have hx : h.symm z.1 ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).openStarRealizationSet {σ : Face K | σ.1 ∈ P} := by
    rw [← preimage_barycentricSubdivisionRealizationHomeomorph_openSimplicialNeighborhood]
    simp [h]
  have hz' : z = ⟨barycentricSubdivisionRealizationMap K (h.symm z.1),
      (barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff K P _).2 hx⟩ :=
    Subtype.ext ((h.apply_symm_apply z.1).symm.trans
      (barycentricSubdivisionRealizationHomeomorph_apply K _))
  rw [hz'] at hz ⊢
  rw [openSimplicialNeighborhoodDeformation_barycentricSubdivisionRealizationMap K P t
    ⟨h.symm z.1, hx⟩]
  rw [mem_poly, support_barycentricSubdivisionRealizationMap_mem_iff] at hz ⊢
  exact (Finset.coe_subset.2 (support_openStarDeformation_subset _ _ t _)).trans hz

/-- The retraction of `N(P) ∩ poly K Q` onto `poly K P`. -/
def nbhdRetract (P Q : PreAbstractSimplicialComplex ι) :
    C({y : poly K Q | y.1 ∈ K.openSimplicialNeighborhood P}, poly K P) :=
  ⟨fun w => K.openSimplicialNeighborhoodRetraction P ⟨w.1.1, w.2⟩,
    (K.openSimplicialNeighborhoodRetraction P).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩

/-- The inclusion of `poly K P` into `N(P) ∩ poly K Q`, for `P ≤ Q`. -/
def nbhdIncl {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    C(poly K P, {y : poly K Q | y.1 ∈ K.openSimplicialNeighborhood P}) :=
  ⟨fun y => ⟨⟨y.1, hPQ y.2⟩, K.setOf_support_mem_subset_openSimplicialNeighborhood P y.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- The deformation of `N(P) ∩ poly K Q` onto `poly K P`. -/
def nbhdDeformation {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    ContinuousMap.Homotopy (ContinuousMap.id _) ((nbhdIncl K hPQ).comp (nbhdRetract K P Q)) where
  toFun p := ⟨⟨(K.openSimplicialNeighborhoodDeformation P (p.1, ⟨p.2.1.1, p.2.2⟩) :
      K.Realization), openSimplicialNeighborhoodDeformation_mem_poly K P Q p.1 _ p.2.1.2⟩,
    (K.openSimplicialNeighborhoodDeformation P (p.1, ⟨p.2.1.1, p.2.2⟩)).2⟩
  continuous_toFun := by
    have hc : Continuous fun p : unitInterval ×
        {y : poly K Q | y.1 ∈ K.openSimplicialNeighborhood P} =>
        K.openSimplicialNeighborhoodDeformation P (p.1, ⟨p.2.1.1, p.2.2⟩) :=
      (K.openSimplicialNeighborhoodDeformation P).continuous.comp (continuous_fst.prodMk
        (((continuous_subtype_val.comp continuous_subtype_val).comp
          continuous_snd).subtype_mk _))
    exact ((continuous_subtype_val.comp hc).subtype_mk _).subtype_mk _
  map_zero_left w := by
    apply Subtype.ext; apply Subtype.ext
    simp
  map_one_left w := by
    apply Subtype.ext; apply Subtype.ext
    simp [nbhdIncl, nbhdRetract]
    rfl

/-- For `P ≤ Q`, the part of the open simplicial neighbourhood of `P` in the polyhedron of `Q`
deformation retracts onto the polyhedron of `P`. -/
def nbhdHomotopyEquiv {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    {y : poly K Q | y.1 ∈ K.openSimplicialNeighborhood P} ≃ₕ poly K P where
  toFun := nbhdRetract K P Q
  invFun := nbhdIncl K hPQ
  left_inv := ⟨(nbhdDeformation K hPQ).symm⟩
  right_inv := by
    have : (nbhdRetract K P Q).comp (nbhdIncl K hPQ) = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => K.openSimplicialNeighborhoodRetraction_inclusion P y
    rw [this]

/-- **Gluing lemma for polyhedra.** If the polyhedra of `A` and `B` are `m`-connected and the
polyhedron of `A ⊓ B` is `(m - 1)`-connected, the polyhedron of `A ⊔ B` is `m`-connected. This is
Lemma 2.2 of arXiv:2005.05251 (A. Björner, *Topological methods*, Lemma 10.3) for `n = m ≥ 0`. -/
theorem isConnBelow_poly_sup {ι : Type} (K : AbstractSimplicialComplex ι)
    {A B : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hA : IsConnBelow (m + 1) (poly K A)) (hB : IsConnBelow (m + 1) (poly K B))
    (hAB : IsConnBelow m (poly K (A ⊓ B))) :
    IsConnBelow (m + 1) (poly K (A ⊔ B)) := by
  set U : Set (poly K (A ⊔ B)) := {y | y.1 ∈ K.openSimplicialNeighborhood A}
  set V : Set (poly K (A ⊔ B)) := {y | y.1 ∈ K.openSimplicialNeighborhood B}
  have hUV : U ∩ V = {y | y.1 ∈ K.openSimplicialNeighborhood (A ⊓ B)} := by
    ext y
    exact Set.ext_iff.1 (openSimplicialNeighborhood_inter K A B) y.1
  refine isConnBelow_of_isOpen_cover
    ((K.isOpen_openSimplicialNeighborhood A).preimage continuous_subtype_val)
    ((K.isOpen_openSimplicialNeighborhood B).preimage continuous_subtype_val) ?_
    ((IsConnBelow.homotopyEquiv_iff (nbhdHomotopyEquiv K le_sup_left) _).2 hA)
    ((IsConnBelow.homotopyEquiv_iff (nbhdHomotopyEquiv K le_sup_right) _).2 hB)
    ((IsConnBelow.homotopyEquiv_iff ((Homeomorph.setCongr hUV).toHomotopyEquiv.trans
      (nbhdHomotopyEquiv K (inf_le_left.trans le_sup_left))) _).2 hAB)
  refine Set.eq_univ_of_forall fun y => ?_
  rcases y.2 with hy | hy
  · exact Or.inl (K.setOf_support_mem_subset_openSimplicialNeighborhood A hy)
  · exact Or.inr (K.setOf_support_mem_subset_openSimplicialNeighborhood B hy)

/-- Membership in a supremum of precomplexes. -/
theorem mem_iSup_iff {κ : Sort*} (A : κ → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ ⨆ i, A i ↔ ∃ i, σ ∈ A i := by
  change σ ∈ ⋃ P ∈ Set.range A, P.faces ↔ _
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩

/-- **Iterated gluing.** If `A₀, …, A_k` have `m`-connected polyhedra and each `A_{j+1}` meets
`A₀ ⊔ ⋯ ⊔ A_j` in an `(m - 1)`-connected polyhedron, then `A₀ ⊔ ⋯ ⊔ A_k` has `m`-connected
polyhedron. This is the form in which the proofs of Claims 5.2 and 5.7 of arXiv:2005.05251 apply
Lemma 2.2 there. -/
theorem isConnBelow_poly_chain {ι : Type} (K : AbstractSimplicialComplex ι) {k m : ℕ}
    (A : Fin (k + 1) → PreAbstractSimplicialComplex ι)
    (h0 : IsConnBelow (m + 1) (poly K (A 0)))
    (hA : ∀ j : Fin k, IsConnBelow (m + 1) (poly K (A j.succ)))
    (hI : ∀ j : Fin k,
      IsConnBelow m (poly K ((⨆ i ≤ j.castSucc, A i) ⊓ A j.succ))) :
    IsConnBelow (m + 1) (poly K (⨆ i, A i)) := by
  -- the partial unions `S j = ⨆ i ≤ j, A i`, indexed by natural numbers
  let S : ℕ → PreAbstractSimplicialComplex ι := fun j => ⨆ (i : Fin (k + 1)) (_ : i.1 ≤ j), A i
  have hmemS : ∀ j σ, σ ∈ S j ↔ ∃ i : Fin (k + 1), i.1 ≤ j ∧ σ ∈ A i := by
    intro j σ
    simp only [S, mem_iSup_iff, exists_prop]
  have hS : ∀ j, j ≤ k → IsConnBelow (m + 1) (poly K (S j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : S 0 = A 0 := by
        refine SetLike.ext fun σ => ?_
        rw [hmemS]
        refine ⟨fun ⟨i, hi, h⟩ => ?_, fun h => ⟨0, le_rfl, h⟩⟩
        obtain rfl : i = 0 := Fin.ext (by simpa using hi)
        exact h
      rw [this]
      exact h0
    | succ j ih =>
      intro hj
      have hsucc : S (j + 1) = S j ⊔ A (⟨j, by omega⟩ : Fin k).succ := by
        refine SetLike.ext fun σ => ?_
        change σ ∈ S (j + 1) ↔ σ ∈ S j ∨ σ ∈ A _
        rw [hmemS, hmemS]
        constructor
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_or_ge i.1 (j + 1) with hlt | hge
          · exact Or.inl ⟨i, by omega, h⟩
          · right
            have hi' : i = (⟨j, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
            rw [hi'] at h
            exact h
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, by omega, h⟩
          · exact ⟨_, by simp, h⟩
      have hI' : (⨆ i ≤ (⟨j, by omega⟩ : Fin k).castSucc, A i) = S j := by
        refine SetLike.ext fun σ => ?_
        rw [mem_iSup_iff, hmemS]
        simp only [mem_iSup_iff]
        constructor
        · rintro ⟨i, hi, h⟩
          exact ⟨i, by simpa [Fin.le_def] using hi, h⟩
        · rintro ⟨i, hi, h⟩
          exact ⟨i, by simpa [Fin.le_def] using hi, h⟩
      rw [hsucc]
      have := hI ⟨j, by omega⟩
      rw [hI'] at this
      exact isConnBelow_poly_sup K (ih (by omega)) (hA _) this
  have : (⨆ i, A i) = S k := by
    refine SetLike.ext fun σ => ?_
    rw [mem_iSup_iff, hmemS]
    exact ⟨fun ⟨i, h⟩ => ⟨i, by omega, h⟩, fun ⟨i, _, h⟩ => ⟨i, h⟩⟩
  rw [this]
  exact hS k le_rfl

/-- Gluing for the whole realization: if `K = A ⊔ B`, the polyhedra of `A` and `B` are
`m`-connected and that of `A ⊓ B` is `(m - 1)`-connected, then `|K|` is `m`-connected. -/
theorem isConnBelow_realization_of_sup {ι : Type} (K : AbstractSimplicialComplex ι)
    {A B : PreAbstractSimplicialComplex ι} (hK : K.toPreAbstractSimplicialComplex = A ⊔ B)
    {m : ℕ} (hA : IsConnBelow (m + 1) (poly K A)) (hB : IsConnBelow (m + 1) (poly K B))
    (hAB : IsConnBelow m (poly K (A ⊓ B))) : IsConnBelow (m + 1) K.Realization := by
  rw [← isConnBelow_poly_self_iff, hK]
  exact isConnBelow_poly_sup K hA hB hAB

end TopComb
