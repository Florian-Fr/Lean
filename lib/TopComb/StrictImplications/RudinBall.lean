module

public import TopComb.StrictImplications.MaskCertificates

/-!
# Rudin's nonshellable triangulation of the 3-ball

M. E. Rudin gave a triangulation of a tetrahedron with 14 vertices and 41 tetrahedra that is not
shellable. All vertices lie on the boundary.

The proof that the complex is a ball: together with the cone over its boundary it is a closed
pseudomanifold with 65 facets, for which a shelling is given, so this is a combinatorial 3-sphere.
The cone has a shelling, too, and is a proper part of the sphere, so it is a ball. By Newman's
theorem the closure of the complement is a ball, and this is the complex of Rudin.

The proof that it is not shellable: for a tetrahedron `s` let `r` be the set of the vertices of `s`
that are opposite to a triangle in another tetrahedron. For each of the 41 tetrahedra the set
`s \ r` is empty or a face of the boundary with at most two vertices. So no tetrahedron can be the
last one of a shelling, by `TopComb.StrictImplications.not_isShellable_of_isCombinatorialBall`.

* `TopComb.StrictImplications.rudinTetrahedra`, `TopComb.StrictImplications.rudinBall`: the list of
  the tetrahedra and the complex.
* `TopComb.StrictImplications.isCombinatorialBall_rudinBall`,
  `TopComb.StrictImplications.nonempty_homeomorph_rudinBall`: the complex is a combinatorial ball,
  and its realization is homeomorphic to the unit ball in Euclidean 3-space.
* `TopComb.StrictImplications.not_isShellable_rudinBall`: it is not shellable.

## References

* M. E. Rudin, *An unshellable triangulation of a tetrahedron*, Bull. Amer. Math. Soc. 64 (1958),
  90–91.
* B. Benedetti, F. H. Lutz, *Knots in collapsible and non-collapsible balls*, arXiv:1303.2070 (the
  list of the tetrahedra).
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb.StrictImplications

/-- The 41 tetrahedra of Rudin's ball, with the vertices `1, …, 14`. The element `0` of `Fin 15` is
not a vertex; it serves as the apex of a cone over the boundary. -/
def rudinTetrahedra : Fin 41 → Finset (Fin 15) :=
  ![{1, 3, 7, 13}, {1, 3, 9, 13}, {1, 5, 7, 11}, {1, 5, 9, 11}, {1, 7, 11, 13}, {1, 9, 11, 13},
    {2, 4, 8, 14}, {2, 4, 10, 14}, {2, 6, 8, 12}, {2, 6, 10, 12}, {2, 8, 12, 14}, {2, 10, 12, 14},
    {3, 4, 7, 11}, {3, 4, 7, 12}, {3, 6, 10, 11}, {3, 6, 10, 14}, {3, 7, 12, 13}, {3, 7, 11, 14},
    {3, 9, 12, 13}, {3, 10, 11, 14}, {4, 5, 8, 12}, {4, 5, 8, 13}, {4, 7, 11, 12}, {4, 8, 11, 12},
    {4, 8, 13, 14}, {4, 10, 13, 14}, {5, 6, 9, 13}, {5, 6, 9, 14}, {5, 7, 11, 14}, {5, 8, 12, 13},
    {5, 9, 12, 13}, {5, 9, 11, 14}, {6, 8, 11, 12}, {6, 9, 13, 14}, {6, 10, 11, 12},
    {6, 10, 13, 14}, {7, 11, 12, 13}, {8, 12, 13, 14}, {9, 11, 13, 14}, {10, 11, 12, 14},
    {11, 12, 13, 14}]

/-- **Rudin's ball**, a triangulated 3-ball with 14 vertices and 41 tetrahedra. -/
def rudinBall : PreAbstractSimplicialComplex (Fin 15) := ofFacets rudinTetrahedra

/-- The bit masks of the tetrahedra of Rudin's ball. -/
def rudinMasks : List ℕ :=
   [8330, 8714, 2210, 2594, 10370, 10754, 16660, 17428, 4420, 5188, 20740, 21508, 2200, 4248, 3144,
   17480, 12424, 18568, 12808, 19464, 4400, 8496, 6288, 6416, 24848, 25616, 8800, 16992, 18592,
   12576, 12832, 18976, 6464, 25152, 7232, 25664, 14464, 28928, 27136, 23552, 30720]

/-- The bit masks of the 24 tetrahedra of the cone over the boundary of Rudin's ball with the apex
`0`, in the order of a shelling. -/
def rudinConeMasks : List ℕ :=
   [16521, 139, 16457, 2121, 2369, 325, 1093, 277, 163, 16545, 547, 4641, 16481, 1045, 9233, 9281,
   8289, 8241, 4145, 2321, 2073, 4121, 523, 4617]

/-- The bit masks of the 65 tetrahedra of Rudin's ball and of the cone over its boundary, in the
order of a shelling of this sphere. -/
def rudinSphereMasks : List ℕ :=
   [163, 139, 16521, 547, 4641, 2594, 10754, 16457, 17480, 4145, 4400, 523, 8714, 8330, 10370,
   4617, 4121, 12808, 12832, 12576, 8496, 8241, 16545, 12424, 14464, 4248, 6288, 6416, 2200, 18568,
   2073, 2121, 3144, 2321, 277, 2369, 325, 19464, 6464, 7232, 23552, 30720, 27136, 4420, 5188,
   21508, 20740, 1093, 1045, 17428, 9233, 9281, 8289, 8800, 16660, 28928, 24848, 25616, 25664,
   25152, 2210, 18592, 18976, 16992, 16481]

/-- Membership in Rudin's ball. -/
theorem mem_rudinBall {σ : Finset (Fin 15)} :
    σ ∈ rudinBall ↔ σ.Nonempty ∧ ∃ i, σ ⊆ rudinTetrahedra i := mem_ofFacets_iff

theorem rudinBall_eq_ofMasks : rudinBall = ofMasks 15 rudinMasks := by
  have h₁ : ∀ i, ∃ g ∈ rudinMasks, rudinTetrahedra i = maskFace 15 g := by decide +kernel
  have h₂ : ∀ g ∈ rudinMasks, ∃ i, maskFace 15 g = rudinTetrahedra i := by decide +kernel
  refine SetLike.ext fun σ => ?_
  rw [mem_rudinBall, mem_ofMasks]
  refine and_congr_right fun _ => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨g, hg, hσ⟩ => ?_⟩
  · obtain ⟨g, hg, e⟩ := h₁ i
    exact ⟨g, hg, e ▸ hi⟩
  · obtain ⟨i, e⟩ := h₂ g hg
    exact ⟨i, e ▸ hσ⟩

/-- **Rudin's complex is a combinatorial 3-ball.** -/
theorem isCombinatorialBall_rudinBall : IsCombinatorialBall rudinBall 3 := by
  rw [rudinBall_eq_ofMasks]
  exact isCombinatorialBall_ofMasks_of_complement (S := rudinSphereMasks) (B := rudinConeMasks)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The realization of Rudin's complex is homeomorphic to the closed unit ball in Euclidean
3-space. -/
theorem nonempty_homeomorph_rudinBall : Nonempty
    (Nerve.Poly rudinBall ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  CellShelling.nonempty_homeomorph_closedBall_of_isCombinatorialBall isCombinatorialBall_rudinBall

/-- **Rudin's ball is not shellable.** -/
theorem not_isShellable_rudinBall : ¬ rudinBall.IsShellable 3 := by
  have h := isCombinatorialBall_rudinBall
  rw [rudinBall_eq_ofMasks] at h ⊢
  exact not_isShellable_ofMasks h (by decide +kernel) (by decide +kernel) (by decide +kernel)

end TopComb.StrictImplications
