module

public import TopComb.CohenMacaulay.TopHomology
public import TopComb.ConstructibleComplexes.Basic
public import TopComb.SubgroupComplexes.ConnectedComplexes

/-!
# Constructible complexes are wedges of spheres

* `TopComb.IsConstructible.nonempty_homotopyEquiv_sphereBouquet`: **a constructible complex `K` of
  dimension `d` is homotopy equivalent to a wedge of `|χ̃(K)|` spheres of dimension `d`**, and the
  reduced Euler characteristic `χ̃(K)` has the sign `(-1) ^ d`.

The theorem is deduced from the connectivity of `K`, `TopComb.IsConstructible.isConnBelow_poly`,
since a finite `(d - 1)`-connected complex of dimension `d` is a wedge of spheres
(`TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow`). For shellable complexes see also
`TopComb.nonempty_homotopyEquiv_sphereBouquet_of_isShellable`.
-/

@[expose] public section

open Finset TauCeti TauCeti.PreAbstractSimplicialComplex TopologicalSpace
  PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Constructible complexes are wedges of spheres.** Let `K` be a constructible complex of
dimension `d`. Then `(-1) ^ d χ̃(K) ≥ 0`, and `K` is homotopy equivalent to a wedge of `|χ̃(K)|`
spheres of dimension `d`. -/
theorem IsConstructible.nonempty_homotopyEquiv_sphereBouquet (hK : IsConstructible K (d + 1)) :
    (K.reducedEulerChar.natAbs : ℤ) = (-1) ^ d * K.reducedEulerChar ∧
      Nonempty (Nerve.Poly K ≃ₕ TopCat.sphereBouquet K.reducedEulerChar.natAbs d) := by
  classical
  have := ConstructibleComplexes.finite_vertices hK.finite_faces
  obtain ⟨κ, f, hf⟩ := ConstructibleComplexes.exists_vertex_embedding K
  let L := Nerve.comap f K
  have hL : L.map f = K := ConstructibleComplexes.map_comap f hf
  have hfinL : L.faces.Finite := by
    refine Set.Finite.of_finite_image (f := fun s => s.image f) ?_
      (image_injective f.injective).injOn
    rw [← PreAbstractSimplicialComplex.faces_map, hL]
    exact hK.finite_faces
  let j := Function.Embedding.subtype fun a : κ => ({a} : Finset κ) ∈ L
  let C := PreCx.toCx L
  have hC : C.toPreAbstractSimplicialComplex.map j = L := PreCx.toCx_map L
  have hχ : C.reducedEulerChar = K.reducedEulerChar := by
    rw [AbstractSimplicialComplex.reducedEulerChar_def,
      ← reducedEulerChar_map_of_injective j.injective, hC, ← hL,
      reducedEulerChar_map_of_injective f.injective]
  let e : C.Realization ≃ₜ Nerve.Poly K :=
    (PreCx.polyHomeomorph (⊤ : AbstractSimplicialComplex κ)
      (PreAbstractSimplicialComplex.le_top L)).trans
      ((Nerve.relabelHomeomorph L f).trans (Nerve.congrHomeomorph hL))
  have hfin : Finite (TauCeti.SetLike.Face C) := by
    have : Finite {a : κ // ({a} : Finset κ) ∈ L} := ConstructibleComplexes.finite_vertices hfinL
    exact Subtype.finite
  have hcard : ∀ σ ∈ C, σ.card ≤ d + 1 := fun σ hσ => by
    have h := hK.isPure.card_le (hL ▸ mem_map_iff.2 ⟨σ.map j, hσ, rfl⟩ : (σ.map j).image f ∈ K)
    rwa [card_image_of_injective _ f.injective, card_map] at h
  obtain ⟨h₁, ⟨h₂⟩⟩ := nonempty_homotopyEquiv_sphereBouquet_of_isConnBelow C hcard
    ((IsConnBelow.homeomorph_iff e d).2 hK.isConnBelow_poly)
  rw [hχ] at h₁ h₂
  exact ⟨h₁, ⟨e.symm.toHomotopyEquiv.trans h₂⟩⟩

end TopComb
