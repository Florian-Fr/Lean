module

public import TopComb.StrictImplications.MaskChains

/-!
# An acyclic complex with ten vertices

The complex `TopComb.StrictImplications.acyclicComplex` has ten vertices, thirty-nine edges and
thirty triangles.

* `TopComb.StrictImplications.isAcyclicBelow_acyclicComplex`: all reduced integral homology groups
  vanish. The vertex `0` is joined to all other vertices, and the thirty edges that do not contain
  it correspond to the thirty triangles by a matrix with an integral inverse, which is given by
  `TopComb.StrictImplications.acyclicCertificate`.

The complex is not simply connected, and it is Cohen–Macaulay over the integers, see
`TopComb.StrictImplications.AcyclicFundamentalGroup`.

The triangulation was found by a computer search that starts with the 2-skeleton of the
dodecahedral space of Poincaré and reduces the number of the vertices.

## References

* H. Poincaré, *Cinquième complément à l'analysis situs*, Rend. Circ. Mat. Palermo 18 (1904),
  45–110.
* A. Björner, *Topological methods*, Handbook of combinatorics, Vol. 2, Elsevier, 1995,
  1819–1872, (11.1), p. 1853, and (11.5), p. 1855.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb.StrictImplications

/-! ### The complex -/

/-- The thirty triangles of the complex `acyclicComplex`. -/
def acyclicTriangles : Fin 30 → Finset (Fin 10) :=
  ![{0, 1, 7}, {0, 1, 8}, {0, 2, 8}, {0, 2, 9}, {0, 3, 6}, {0, 3, 9}, {0, 4, 6}, {0, 4, 7},
    {0, 5, 7}, {0, 5, 9}, {0, 6, 8}, {1, 3, 6}, {1, 3, 7}, {1, 6, 9}, {1, 8, 9}, {2, 3, 6},
    {2, 3, 7}, {2, 4, 6}, {2, 4, 8}, {2, 5, 6}, {2, 5, 8}, {2, 7, 9}, {3, 7, 8}, {3, 8, 9},
    {4, 7, 9}, {4, 8, 9}, {5, 6, 9}, {5, 7, 8}, {6, 7, 8}, {6, 7, 9}]

/-- The bit masks of the thirty triangles. -/
def acyclicMasks : List ℕ :=
  [131, 259, 261, 517, 73, 521, 81, 145, 161, 545, 321, 74, 138, 578, 770, 76, 140, 84, 276, 100,
   292, 644, 392, 776, 656, 784, 608, 416, 448, 704]

/-- A complex with ten vertices and thirty triangles that is acyclic over the integers, but not
simply connected. -/
def acyclicComplex : AbstractSimplicialComplex (Fin 10) :=
  AbstractSimplicialComplex.ofGenerators (Set.range acyclicTriangles) fun v => by
    have h : ∀ v, ∃ i, v ∈ acyclicTriangles i := by decide +kernel
    obtain ⟨i, hi⟩ := h v
    exact ⟨_, ⟨i, rfl⟩, hi⟩

/-- Membership in the complex. -/
theorem mem_acyclicComplex {σ : Finset (Fin 10)} :
    σ ∈ acyclicComplex ↔ σ.Nonempty ∧ ∃ i, σ ⊆ acyclicTriangles i := by
  simp [acyclicComplex]

theorem acyclicComplex_eq_ofMasks :
    acyclicComplex.toPreAbstractSimplicialComplex = ofMasks 10 acyclicMasks := by
  have h₁ : ∀ i, ∃ g ∈ acyclicMasks, acyclicTriangles i = maskFace 10 g := by decide +kernel
  have h₂ : ∀ g ∈ acyclicMasks, ∃ i, maskFace 10 g = acyclicTriangles i := by decide +kernel
  refine SetLike.ext fun σ => ?_
  rw [mem_ofMasks]
  refine mem_acyclicComplex.trans
    (and_congr_right fun _ => ⟨fun ⟨i, hσ⟩ => ?_, fun ⟨g, hg, hσ⟩ => ?_⟩)
  · obtain ⟨g, hg, e⟩ := h₁ i
    exact ⟨g, hg, e ▸ hσ⟩
  · obtain ⟨i, e⟩ := h₂ g hg
    exact ⟨i, e ▸ hσ⟩

theorem card_acyclicTriangles (i : Fin 30) : (acyclicTriangles i).card = 3 := by
  revert i
  decide +kernel

/-! ### The homology -/

/-- A contraction of the augmented chain complex of `acyclicComplex`: the empty face is mapped to
the vertex `0`, a vertex `v ≠ 0` to the edge `{0, v}`, and an edge `{v, w}` with `0 < v < w` to the
chain of triangles whose boundary is that of the triangle `{0, v, w}`. -/
def acyclicCertificate : List (ℕ × List (ℕ × ℤ)) :=
  [(0, [(1, 1)]),
   (2, [(3, 1)]),
   (4, [(5, 1)]),
   (8, [(9, 1)]),
   (16, [(17, 1)]),
   (32, [(33, 1)]),
   (64, [(65, 1)]),
   (128, [(129, 1)]),
   (256, [(257, 1)]),
   (512, [(513, 1)]),
   (10, [(131, 1), (261, 1), (517, -1), (73, -1), (161, -1), (545, 1), (321, -1), (138, 1),
      (76, 1), (140, -1), (100, -1), (292, 1), (644, -1), (608, 1), (416, 1), (448, -1),
      (704, 1)]),
   (66, [(131, 1), (261, 1), (517, -1), (161, -1), (545, 1), (321, -1), (74, -1), (138, 1),
      (76, 1), (140, -1), (100, -1), (292, 1), (644, -1), (608, 1), (416, 1), (448, -1),
      (704, 1)]),
   (130, [(131, 1)]),
   (258, [(259, 1)]),
   (514, [(259, 1), (81, -1), (145, 1), (161, -1), (545, 1), (321, -1), (770, -1), (84, 1),
      (276, -1), (100, -1), (292, 1), (656, -1), (784, 1), (608, 1), (416, 1), (448, -1),
      (704, 1)]),
   (12, [(131, 1), (259, -1), (261, 1), (521, -1), (161, -1), (545, 1), (74, -1), (138, 1),
      (578, -1), (770, 1), (76, 1), (100, -1), (292, 1), (392, -1), (776, -1), (608, 1),
      (416, 1)]),
   (20, [(131, 1), (259, -1), (261, 1), (73, 1), (521, -1), (81, -1), (161, -1), (545, 1),
      (74, -1), (138, 1), (578, -1), (770, 1), (84, 1), (100, -1), (292, 1), (392, -1), (776, -1),
      (608, 1), (416, 1)]),
   (36, [(517, 1), (73, 1), (521, -1), (81, -1), (145, 1), (161, -1), (76, -1), (140, 1), (84, 1),
      (276, -1), (292, 1), (644, 1), (392, -1), (776, -1), (656, -1), (784, 1), (416, 1)]),
   (68, [(131, 1), (259, -1), (261, 1), (73, 1), (521, -1), (161, -1), (545, 1), (74, -1),
      (138, 1), (578, -1), (770, 1), (100, -1), (292, 1), (392, -1), (776, -1), (608, 1),
      (416, 1)]),
   (132, [(131, 1), (259, -1), (517, 1), (73, 1), (521, -1), (321, 1), (74, -1), (138, 1),
      (578, -1), (770, 1), (644, 1), (392, -1), (776, -1), (448, 1), (704, -1)]),
   (260, [(261, 1)]),
   (516, [(517, 1)]),
   (72, [(73, 1)]),
   (136, [(261, -1), (517, 1), (73, 1), (161, 1), (545, -1), (321, 1), (76, -1), (140, 1),
      (100, 1), (292, -1), (644, 1), (608, -1), (416, -1), (448, 1), (704, -1)]),
   (264, [(521, 1), (81, 1), (145, -1), (161, 1), (545, -1), (321, 1), (84, -1), (276, 1),
      (100, 1), (292, -1), (776, 1), (656, 1), (784, -1), (608, -1), (416, -1), (448, 1),
      (704, -1)]),
   (520, [(521, 1)]),
   (80, [(81, 1)]),
   (144, [(145, 1)]),
   (272, [(131, -1), (259, 1), (73, -1), (521, 1), (81, 1), (161, 1), (545, -1), (74, 1),
      (138, -1), (578, 1), (770, -1), (84, -1), (276, 1), (100, 1), (292, -1), (392, 1), (776, 1),
      (608, -1), (416, -1)]),
   (528, [(131, -1), (259, 1), (73, -1), (521, 1), (145, 1), (321, -1), (74, 1), (138, -1),
      (578, 1), (770, -1), (392, 1), (776, 1), (656, -1), (448, -1), (704, 1)]),
   (96, [(131, 1), (259, -1), (261, 1), (517, -1), (81, 1), (145, -1), (545, 1), (74, -1),
      (138, 1), (578, -1), (770, 1), (76, 1), (140, -1), (84, -1), (276, 1), (644, -1), (656, 1),
      (784, -1), (608, 1)]),
   (160, [(161, 1)]),
   (288, [(261, 1), (517, -1), (73, -1), (521, 1), (81, 1), (145, -1), (161, 1), (76, 1),
      (140, -1), (84, -1), (276, 1), (644, -1), (392, 1), (776, 1), (656, 1), (784, -1),
      (416, -1)]),
   (544, [(545, 1)]),
   (192, [(261, -1), (517, 1), (73, 1), (521, -1), (81, -1), (145, 1), (321, 1), (76, -1),
      (140, 1), (84, 1), (276, -1), (644, 1), (392, -1), (776, -1), (656, -1), (784, 1),
      (448, 1)]),
   (320, [(321, 1)]),
   (576, [(131, -1), (259, 1), (261, -1), (517, 1), (81, -1), (145, 1), (74, 1), (138, -1),
      (578, 1), (770, -1), (76, -1), (140, 1), (84, 1), (276, -1), (644, 1), (656, -1), (784, 1)]),
   (384, [(261, 1), (517, -1), (73, -1), (521, 1), (81, 1), (145, -1), (76, 1), (140, -1),
      (84, -1), (276, 1), (644, -1), (392, 1), (776, 1), (656, 1), (784, -1)]),
   (640, [(131, -1), (259, 1), (73, -1), (521, 1), (321, -1), (74, 1), (138, -1), (578, 1),
      (770, -1), (392, 1), (776, 1), (448, -1), (704, 1)]),
   (768, [(81, -1), (145, 1), (161, -1), (545, 1), (321, -1), (84, 1), (276, -1), (100, -1),
      (292, 1), (656, -1), (784, 1), (608, 1), (416, 1), (448, -1), (704, 1)])]

theorem checkContraction_acyclicCertificate_zero :
    checkContraction 10 acyclicMasks acyclicCertificate 0 256 = true := by decide +kernel

theorem checkContraction_acyclicCertificate_one :
    checkContraction 10 acyclicMasks acyclicCertificate 256 256 = true := by decide +kernel

theorem checkContraction_acyclicCertificate_two :
    checkContraction 10 acyclicMasks acyclicCertificate 512 256 = true := by decide +kernel

theorem checkContraction_acyclicCertificate_three :
    checkContraction 10 acyclicMasks acyclicCertificate 768 256 = true := by decide +kernel

/-- **The complex is acyclic**: all reduced integral homology groups vanish. -/
theorem isAcyclicBelow_acyclicComplex (m : ℕ) :
    IsAcyclicBelow ℤ acyclicComplex.toPreAbstractSimplicialComplex m := by
  rw [acyclicComplex_eq_ofMasks]
  refine isAcyclicBelow_ofMasks (cert := acyclicCertificate) (fun m hm => ?_) m
  refine checkContractionAt_of_forall (k := 256) (by decide) ?_
  have hm' : m / 256 < 4 := Nat.div_lt_of_lt_mul (by simpa using hm)
  generalize m / 256 = q at hm'
  interval_cases q
  exacts [checkContraction_acyclicCertificate_zero, checkContraction_acyclicCertificate_one,
    checkContraction_acyclicCertificate_two, checkContraction_acyclicCertificate_three]

end TopComb.StrictImplications
