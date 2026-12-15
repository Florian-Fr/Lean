module

public import TopComb.Index.Subdivision

@[expose] public section

/-!
# The index of a free simplicial `ℤ₂`-complex is at most its dimension

A finite simplicial complex `K` (a TauCeti `AbstractSimplicialComplex` on a finite vertex type)
with a simplicial action of `ℤˣ` on the vertices acts on its realization through
`AbstractSimplicialComplex.realizationMulAction`. If this action is free on the realization:

* `Z2.neg_one_smul_not_mem_of_isFreeAction`: no face contains a vertex `v` together with
  `(-1) • v` (Exercise 2 of Section 5.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem*): such a
  face would contain the edge `{v, (-1) • v}` or the vertex `v`, whose barycenter is fixed;
* `Z2.ind_realization_le_of_isFreeAction`: `ind ‖K‖ ≤ dim K`, by
  `TopComb.indexLE_realizationMap_of_free`.

This is Proposition 5.3.2(v) of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext,
Springer, 2003), p. 96, for simplicial complexes.
-/

noncomputable section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

namespace TopComb.Z2

variable {V : Type*} (K : AbstractSimplicialComplex V) [MulAction ℤˣ V]
  [K.IsSimplicialAction ℤˣ]

/-- If `ℤˣ` acts freely on the realization, no face contains a vertex `v` and `(-1) • v`. -/
theorem neg_one_smul_not_mem_of_isFreeAction (hfree : IsFreeAction ℤˣ K.Realization)
    {σ : Finset V} (hσ : σ ∈ K) {v : V} (hv : v ∈ σ) : (-1 : ℤˣ) • v ∉ σ := by
  classical
  let _ := K.faceMulAction ℤˣ
  intro hw
  obtain ⟨τ, hτdef⟩ : ∃ τ : Finset V, τ = {v, (-1 : ℤˣ) • v} := ⟨_, rfl⟩
  have hmem (u : V) : u ∈ τ ↔ u = v ∨ u = (-1 : ℤˣ) • v := by simp [hτdef]
  have hτ : τ ∈ K := (K.isRelLowerSet_faces hσ).2 (by
    intro u hu
    rcases (hmem u).1 hu with rfl | rfl
    · exact hv
    · exact hw) ⟨v, (hmem v).2 (Or.inl rfl)⟩
  let F : Face K := ⟨τ, hτ⟩
  have hF : (-1 : ℤˣ) • F = F := by
    apply Subtype.ext
    rw [faceMulAction_smul_val]
    ext u
    rw [Finset.mem_map]
    change (∃ a ∈ τ, (-1 : ℤˣ) • a = u) ↔ u ∈ τ
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases (hmem a).1 ha with rfl | rfl
      · exact (hmem _).2 (Or.inr rfl)
      · exact (hmem _).2 (Or.inl (by simp [smul_smul]))
    · intro hu
      rcases (hmem u).1 hu with rfl | rfl
      · exact ⟨(-1 : ℤˣ) • u, (hmem _).2 (Or.inr rfl), by simp [smul_smul]⟩
      · exact ⟨v, (hmem _).2 (Or.inl rfl), rfl⟩
  let b : K.Realization := ⟨K.faceBarycenter F, K.faceBarycenter_mem_realization hτ⟩
  have hb : (-1 : ℤˣ) • b = b := by
    apply Subtype.ext
    rw [realizationMulAction_smul_val]
    change Finsupp.mapDomain _ (K.faceBarycenter F) = K.faceBarycenter F
    rw [← faceBarycenter_smul, hF]
  exact absurd (hfree hb) (by decide)

variable [Finite V]

/-- **The index of a free simplicial `ℤ₂`-complex is at most its dimension**: Proposition 5.3.2(v)
of J. Matoušek, *Using the Borsuk–Ulam Theorem*, for simplicial complexes, in sphere-map form. -/
theorem indexLE_realization_of_isFreeAction (hfree : IsFreeAction ℤˣ K.Realization) {n : ℕ}
    (hdim : K.dimension ≤ n) : IndexLE K.Realization n := by
  classical
  let := Fintype.ofFinite V
  let φ := K.smulSimplicialMap (-1 : ℤˣ)
  have hinv (v : V) : φ (φ v) = v := by simp [φ, smul_smul]
  have hcard (σ : Finset V) (hσ : σ ∈ K) : σ.card ≤ n + 1 := by
    have h := (dimension_le_iff.mp hdim) σ hσ
    have h' : σ.card - 1 ≤ n := by exact_mod_cast h
    omega
  have h := indexLE_realizationMap_of_free φ hinv
    (fun σ hσ v hv => neg_one_smul_not_mem_of_isFreeAction K hfree hσ hv) hcard
  have heq : (fun x : K.Realization => (-1 : ℤˣ) • x) = φ.realizationMap := by
    funext x
    apply Subtype.ext
    rw [realizationMulAction_smul_val, SimplicialMap.realizationMap_val]
    rfl
  change TopComb.IndexLE (fun x : K.Realization => (-1 : ℤˣ) • x) n
  rw [heq]
  exact h

/-- **The index of a free simplicial `ℤ₂`-complex is at most its dimension**: Proposition 5.3.2(v)
of J. Matoušek, *Using the Borsuk–Ulam Theorem*, for simplicial complexes. -/
theorem ind_realization_le_of_isFreeAction (hfree : IsFreeAction ℤˣ K.Realization) {n : ℕ}
    (hdim : K.dimension ≤ n) : ind K.Realization ≤ n :=
  ind_le_iff.mpr (indexLE_realization_of_isFreeAction K hfree hdim)

end TopComb.Z2
