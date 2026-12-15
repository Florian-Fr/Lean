module

public import RandomInvolution.Examples
public import TopComb.Embedding.HemiIcosahedron

@[expose] public section

/-!
# The examples of §1 as spaces

§1 of arXiv:2210.11316: "`Z(K₆ ∖ C₅)` is the minimal triangulation of `ℝP²`". The face family of
`Z(K₆ ∖ C₅)` is that of the six-vertex real projective plane `ℝP²₆` (`zfaces_k6MinusC5`); after
relabelling the vertices it is the complex `TopComb.Embedding.rp2Six` of the library, whose
realization is homeomorphic to `ℝP²` (`TopComb.Embedding.hemiIcosahedronHomeomorph`, the radial
projection of the boundary of a perturbed icosahedron).

* `zpointsRp2Homeomorph`: `|Z(K₆ ∖ C₅)| ≅ |rp2Six|`, by relabelling the vertices;
* `zpoints_k6MinusC5_homeomorph`: `|Z(K₆ ∖ C₅)|` is homeomorphic to `ℝP²`.
-/

noncomputable section

open Finset TopComb TopComb.Embedding

namespace RandomInvolution

/-- The relabelling of `Fin 6` that carries the facets `rp2Facets` onto `rp2SixFacets`. -/
def rp2Relabel : Equiv.Perm (Fin 6) :=
  ⟨![0, 1, 2, 4, 5, 3], ![0, 1, 2, 5, 3, 4], by decide, by decide⟩

theorem generated_rp2Facets_iff (s : Finset (Fin 6)) :
    s ∈ generated rp2Facets ↔ s.map rp2Relabel.toEmbedding ∈ rp2Six.faces := by
  simp only [generated, rp2Six, facetsComplex, Set.mem_ofPred_eq, facetFace]
  revert s
  decide

theorem supp_comp_symm (y : Fin 6 → ℝ) (π : Equiv.Perm (Fin 6)) :
    supp (fun j => y (π.symm j)) = (univ.filter fun i => y i ≠ 0).map π.toEmbedding := by
  ext j
  simp only [supp, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h; exact ⟨π.symm j, h, by simp⟩
  · rintro ⟨i, hi, rfl⟩; simpa using hi

theorem mem_rp2Six_space_iff (y : Fin 6 → ℝ) :
    y ∈ Zpoints k6MinusC5 ↔ (fun j => y (rp2Relabel.symm j)) ∈ rp2Six.space := by
  simp only [Zpoints, Set.mem_ofPred_eq, zfaces_k6MinusC5, Cx.space, Realization, simplex]
  rw [supp_comp_symm, ← generated_rp2Facets_iff,
    Equiv.sum_comp rp2Relabel.symm (fun i => y i)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun j => h1 _, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i => by simpa using h1 (rp2Relabel i), h2⟩, h3⟩

/-- `|Z(K₆ ∖ C₅)| ≅ |rp2Six|`, by relabelling the vertices. -/
def zpointsRp2Homeomorph : Zpoints k6MinusC5 ≃ₜ rp2Six.space where
  toFun y := ⟨fun j => y.1 (rp2Relabel.symm j), (mem_rp2Six_space_iff y.1).1 y.2⟩
  invFun z := ⟨fun i => z.1 (rp2Relabel i), (mem_rp2Six_space_iff _).2 (by simp)⟩
  left_inv y := by ext i; simp
  right_inv z := by ext j; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (rp2Relabel.symm j)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (rp2Relabel i)).comp continuous_subtype_val

/-- **§1, second example, as a space**: the realization `|Z(K₆ ∖ C₅)|` is homeomorphic to the real
projective plane. -/
theorem zpoints_k6MinusC5_homeomorph :
    Nonempty (Zpoints k6MinusC5 ≃ₜ TauCeti.RealProjectiveSpace 2) :=
  ⟨zpointsRp2Homeomorph.trans hemiIcosahedronHomeomorph⟩

end RandomInvolution
