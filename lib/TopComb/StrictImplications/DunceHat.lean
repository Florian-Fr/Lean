module

public import TopComb.StrictImplications.MaskLinks
public import TopComb.StrictImplications.TwoDimensional
public import TopComb.Carriers.VertexCarrier
public import TauCeti.AlgebraicTopology.SimplicialComplex.DunceHat

/-!
# The dunce hat is homotopy Cohen–Macaulay but not constructible

The dunce hat, triangulated with eight vertices and seventeen triangles (`TauCeti.dunceHat`), is
contractible, and the links of its vertices are connected graphs. So it is homotopy Cohen–Macaulay
(`TopComb.StrictImplications.isHomotopyCohenMacaulay_dunceHat`). If a vertex is removed from the
link of one of the vertices `1, …, 7`, the remaining graph is still connected; only the link of the
vertex `0`, the image of the corners of the triangle, has cut vertices. By
`TopComb.StrictImplications.not_isConstructible_of_link_deletion` the dunce hat is not constructible
(`TopComb.StrictImplications.not_isConstructible_dunceHat`).

## References

* E. C. Zeeman, *On the dunce hat*, Topology 2 (1964), 341–358.
* A. Björner, *Topological methods*, Handbook of combinatorics, Vol. 2, Elsevier, 1995,
  1819–1872, (11.5), p. 1855.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopologicalSpace

namespace TopComb.StrictImplications

/-- The bit masks of the triangles of the dunce hat. -/
def dunceHatMasks : List ℕ :=
  [11, 19, 131, 21, 37, 69, 137, 97, 14, 38, 70, 50, 194, 28, 56, 104, 200]

theorem dunceHat_eq_ofMasks :
    dunceHat.toPreAbstractSimplicialComplex = ofMasks 8 dunceHatMasks := by
  have h₁ : ∀ t ∈ dunceHatTriangles, ∃ g ∈ dunceHatMasks, t = maskFace 8 g := by
    rw [dunceHatTriangles_def]
    decide +kernel
  have h₂ : ∀ g ∈ dunceHatMasks, ∃ t ∈ dunceHatTriangles, maskFace 8 g = t := by
    rw [dunceHatTriangles_def]
    decide +kernel
  refine SetLike.ext fun σ => ?_
  rw [mem_ofMasks]
  refine mem_dunceHat.trans
    (and_congr_right fun _ => ⟨fun ⟨t, ht, hσ⟩ => ?_, fun ⟨g, hg, hσ⟩ => ?_⟩)
  · obtain ⟨g, hg, e⟩ := h₁ t ht
    exact ⟨g, hg, e ▸ hσ⟩
  · obtain ⟨t, ht, e⟩ := h₂ g hg
    exact ⟨t, ht, e ▸ hσ⟩

theorem card_le_of_mem_dunceHat {σ : Finset (Fin 8)}
    (hσ : σ ∈ dunceHat.toPreAbstractSimplicialComplex) : σ.card ≤ 3 := by
  obtain ⟨-, t, ht, hσ⟩ := mem_dunceHat.1 hσ
  exact (card_le_card hσ).trans (card_of_mem_dunceHatTriangles ht).le

/-- The space of the dunce hat is contractible. -/
theorem contractibleSpace_poly_dunceHat :
    ContractibleSpace (Nerve.Poly dunceHat.toPreAbstractSimplicialComplex) :=
  Carriers.contractibleSpace_poly_self_iff.2 contractibleSpace_realization_dunceHat

/-- **The dunce hat is homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_dunceHat :
    IsHomotopyCohenMacaulay dunceHat.toPreAbstractSimplicialComplex := by
  have := contractibleSpace_poly_dunceHat
  refine isHomotopyCohenMacaulay_of_link_singleton (fun σ => card_le_of_mem_dunceHat)
    (isConnBelow_two_iff_simplyConnectedSpace.2 inferInstance) fun v _ => ?_
  have h₁ : ∀ v : Fin 8, checkConnected 8 (linkMasks dunceHatMasks v) = true := by decide +kernel
  have h₂ : ∀ v : Fin 8, ∃ g ∈ linkMasks dunceHatMasks v, ∃ a, a ∈ maskFace 8 g := by
    decide +kernel
  rw [dunceHat_eq_ofMasks, link_ofMasks]
  obtain ⟨g, hg, a, ha⟩ := h₂ v
  exact isConnBelow_one_poly ⟨a, mem_ofMasks.2 ⟨singleton_nonempty a, g, hg,
    singleton_subset_iff.2 ha⟩⟩ (reflTransGen_ofMasks (h₁ v))

/-- The reduced Euler characteristic of the dunce hat is zero. -/
theorem reducedEulerChar_dunceHat :
    dunceHat.toPreAbstractSimplicialComplex.reducedEulerChar = 0 := by
  have hfin := finite_faces_dunceHat
  have hT : hfin.toFinset = univ.filter fun σ : Finset (Fin 8) => σ.Nonempty ∧
      ∃ t ∈ dunceHatTriangles, σ ⊆ t := by
    ext σ
    rw [Set.Finite.mem_toFinset, mem_filter_univ]
    exact mem_dunceHat
  rw [reducedEulerChar_def, eulerChar_eq_sum_toFinset hfin, hT, sub_eq_zero, dunceHatTriangles_def]
  decide +kernel

/-- **The dunce hat is not constructible.** -/
theorem not_isConstructible_dunceHat (n : ℕ) :
    ¬ IsConstructible dunceHat.toPreAbstractSimplicialComplex n := by
  intro h
  have ht := mem_dunceHat_of_mem_dunceHatTriangles (t := {0, 1, 3}) (by
    rw [dunceHatTriangles_def]
    decide)
  obtain rfl : n = 3 := by
    obtain ⟨τ, hτ, hsub, hc⟩ := h.exists_card_eq _ ht
    have h₁ := card_le_of_mem_dunceHat hτ
    have h₂ : ({0, 1, 3} : Finset (Fin 8)).card = 3 := by decide
    have h₃ := card_le_card hsub
    omega
  refine not_isConstructible_of_link_deletion (fun V hV => ?_) reducedEulerChar_dunceHat
    0 (fun v hv w a b => ?_) h
  · -- a simplex has a free face
    have hV' : V ∈ dunceHat.toPreAbstractSimplicialComplex := by
      rw [hV]
      change ({0, 1, 3} : Finset (Fin 8)) ∈ dunceHat.toPreAbstractSimplicialComplex at ht
      rw [hV, mem_simplex] at ht
      exact mem_simplex.2 ⟨ht.1.mono ht.2, Subset.rfl⟩
    have h₁ : ∀ v : Fin 8, {v} ∈ dunceHat.toPreAbstractSimplicialComplex := fun v =>
      dunceHat.singleton_mem v
    have h₂ : V = univ := eq_univ_of_forall fun v => by
      have := h₁ v
      rw [hV, mem_simplex] at this
      exact singleton_subset_iff.1 this.2
    have h₃ := card_le_of_mem_dunceHat hV'
    rw [h₂] at h₃
    revert h₃
    decide
  · have h₁ : ∀ v : Fin 8, v ≠ 0 → ∀ w : Fin 8,
        checkConnected 8 (deletionMasks (linkMasks dunceHatMasks v) w) = true := by
      decide +kernel
    rw [dunceHat_eq_ofMasks, link_ofMasks, deletion_ofMasks]
    exact reflTransGen_ofMasks (h₁ v hv w) a b

end TopComb.StrictImplications
