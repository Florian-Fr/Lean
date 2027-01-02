import SphericalRips.RipsSevenPerm

/-!
# Seven-point stressed supports: the kernel runs of the search

The searches of `RipsSevenCode` are evaluated by the kernel (`decide +kernel`, without
compiled code): from the three stars of `0` with links `1, 2, 3`, `1, …, 4` and `1, …, 5`
(`search_three`, `search_four`, `search_five`), from the triangle `{0, 1, 2}` through the star
phase (`starSearch_ok`), and for the relabelling of the triangles (`rootOK_eq`). With the
soundness results of `RipsSevenSound` and `RipsSevenPerm` this gives `concl_of_hyp`: every set
of triangles on `Fin 7` satisfying `Hyp` (a closed pseudomanifold with vertex degrees at most
five in which no vertex has the forbidden property) satisfies `Concl`: it is labelled as the
octahedron stacked on one face, with the zero triples of Table `tab:stackedoct`.
-/

namespace SphericalRips.SevenComb

theorem search_three : search 40 (star 3) (starX 3) = true := by decide +kernel

theorem search_four : search 40 (star 4) (starX 4) = true := by decide +kernel

theorem search_five : search 40 (star 5) (starX 5) = true := by decide +kernel

theorem starSearch_ok : starSearch 10 (2 ^ 7) 0 = true := by decide +kernel

theorem rootOK_eq : rootOK = true := by decide +kernel

theorem safe_stars : ∀ D, D = 3 ∨ D = 4 ∨ D = 5 → Safe (star D) (starX D) := by
  rintro D (rfl | rfl | rfl)
  · exact safe_search _ _ _ search_three
  · exact safe_search _ _ _ search_four
  · exact safe_search _ _ _ search_five

/-- **The combinatorial half of Proposition `prop:seven`** (the enumeration of the dual
triangulated spheres, done as a kernel-checked search): a set of triangles on `Fin 7` in which
every edge of a triangle lies in exactly two triangles, every vertex in at most five, and every
vertex `x` has a triangle avoiding `x` whose three neighbours avoid `x`, is the octahedron
stacked on a face, labelled as in Table `tab:stackedoct`. -/
theorem concl_of_hyp {τ : Finset (Fin 7) → Prop} (hH : Hyp τ) : Concl τ :=
  concl_of_rootOK (safe_starSearch safe_stars _ _ _ starSearch_ok) rootOK_eq hH

end SphericalRips.SevenComb
