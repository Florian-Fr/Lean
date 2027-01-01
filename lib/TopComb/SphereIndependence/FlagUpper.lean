module

public import TopComb.SphereIndependence.Links
public import TopComb.SphereIndependence.Upper

/-!
# Flag spheres in dimensions three and four

Goodman's triangle bound and the upper bound on subcomplex face counts control
the number of edges outside an independent set. Together with the lower bounds
from vertex links this gives Theorem 4.7 of arXiv:2608.05568.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.NearlyNeighborly TopComb.FaceNumbers

namespace TopComb.SphereIndependence

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {I : Finset ι} {d : ℕ}

omit [DecidableEq ι] in
/-- **Goodman's triangle bound**, Lemma 4.5 of arXiv:2608.05568, for any
finite flag complex. -/
theorem flag_triangle_bound (hK : K.faces.Finite) (hf : K.IsFlag) :
    4 * K.faceCount 1 ^ 2 ≤
      K.faceCount 0 * (K.faceCount 0 * K.faceCount 1 + 3 * K.faceCount 2) := by
  rcases Nat.eq_zero_or_pos (K.faceCount 0) with h0 | h0
  · rw [faceCount_eq_zero_of_le hK (j := 1) (by omega)]
    simp
  have h := goodmanBound_le_missingFaceCount hK (k := 2) (by decide)
  rw [missingFaceCount_eq_zero_of_isFlag hf le_rfl] at h
  norm_num at h
  have hp : (0 : ℚ) < K.faceCount 0 := by exact_mod_cast h0
  field_simp at h
  exact_mod_cast (show (4 : ℚ) * K.faceCount 1 ^ 2 ≤
    K.faceCount 0 * ((K.faceCount 0 : ℚ) * K.faceCount 1 + 3 * K.faceCount 2) by linarith)

omit [DecidableEq ι] in
private theorem edges_of_triangles (hK : K.faces.Finite) (hf : K.IsFlag)
    (ht : K.faceCount 2 ≤ d * K.faceCount 1) :
    4 * K.faceCount 1 ≤ (K.faceCount 0 + 3 * d) * K.faceCount 0 := by
  have hg := flag_triangle_bound hK hf
  rcases Nat.eq_zero_or_pos (K.faceCount 1) with he | he
  · simp [he]
  apply Nat.le_of_mul_le_mul_right _ he
  calc
    _ = 4 * K.faceCount 1 ^ 2 := by rw [pow_two, mul_assoc]
    _ ≤ _ := hg
    _ ≤ K.faceCount 0 * (K.faceCount 0 * K.faceCount 1 + 3 * (d * K.faceCount 1)) := by
      gcongr
    _ = _ := by ring

/-- **Edges after deletion**, the case `d = 4` of Lemma 4.6 of arXiv:2608.05568. -/
theorem Independent.edges_outside_four (hi : Independent K I) (hs : Triangulates K 4)
    (hf : K.IsFlag) :
    4 * (outside K I).faceCount 1 ≤
      ((outside K I).faceCount 0 + 6) * (outside K I).faceCount 0 :=
  edges_of_triangles (finite_outside hs.1 I) (flag_outside hf I)
    (hi.triangles_four (isEulerianSphere_of_homeomorph_sphere hs.1 hs.2.some)
      (isPure_of_homeomorph_sphere hs.1 hs.2.some) hf)

/-- **Edges after deletion**, the case `d = 5` of Lemma 4.6 of arXiv:2608.05568.
Here the deletion can be arbitrary. -/
theorem edges_outside_five (hs : Triangulates K 5) (hf : K.IsFlag) (I : Finset ι) :
    4 * (outside K I).faceCount 1 ≤
      ((outside K I).faceCount 0 + 12) * (outside K I).faceCount 0 := by
  apply edges_of_triangles (d := 4) (finite_outside hs.1 I) (flag_outside hf I)
  have ht := SubcomplexBounds.augFaceCount_succ_le_of_homeomorph_sphere hs.1
    hs.2.some (outside_le K I) (e := 2) (by decide)
  rwa [augFaceCount_succ, augFaceCount_succ, Nat.add_sub_cancel] at ht

/-- **Flag upper bound in sphere dimension three**, Theorem 4.7 of arXiv:2608.05568.
This form keeps the constant `7` and the term `49` under the square root. -/
theorem Independent.flag_upper_four (hi : Independent K I)
    (hs : Triangulates K 4) (hf : K.IsFlag) :
    12 * K.faceCount 0 + 49 ≤ (K.faceCount 0 - #I + 7) ^ 2 := by
  have hlo := hi.edges_four (isEulerianSphere_of_homeomorph_sphere hs.1 hs.2.some)
    (isPure_of_homeomorph_sphere hs.1 hs.2.some) hf
  have hhi := hi.edges_outside_four hs hf
  rw [← hi.vertex_count hs.1, Nat.add_sub_cancel]
  nlinarith [hi.vertex_count hs.1]

/-- **Flag upper bound in sphere dimension four**, Theorem 4.7 of arXiv:2608.05568. -/
theorem Independent.flag_upper_five (hi : Independent K I)
    (hs : Triangulates K 5) (hf : K.IsFlag) :
    12 * K.faceCount 0 + 12 ≤ (K.faceCount 0 - #I + 6) ^ 2 := by
  have hlo := hi.edges_five (isEulerianSphere_of_homeomorph_sphere hs.1 hs.2.some)
    (isPure_of_homeomorph_sphere hs.1 hs.2.some) hf
  have hhi := edges_outside_five hs hf I
  rw [← hi.vertex_count hs.1, Nat.add_sub_cancel]
  nlinarith [hi.vertex_count hs.1]

end TopComb.SphereIndependence
