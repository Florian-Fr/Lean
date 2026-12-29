module

public import TopComb.Hom.CliqueHomology
public import TopComb.Rips.CechSphere

/-!
# Homology of the Čech complexes of finite subsets of spheres

Let `X` be a finite subset of the sphere `Sⁿ` with the geodesic metric, and `P_X(δ)` the packing
number (`TopComb.Rips.openPackingNumber X δ`), the largest number of points of `X` with pairwise
distances greater than `δ`. It is the clique number of the Borsuk graph `Bor(X; δ)`, the subgraph of
`Bor(Sⁿ; δ)` induced on `X`.

* `TopComb.Rips.exists_nontrivial_homology_borsuk`: if `P_X(δ) ≥ 2`, the reduced homology modulo two
  of the neighbourhood complex of `Bor(X; δ)` does not vanish in some degree `d ≥ P_X(δ) - 2`.
* `TopComb.Rips.exists_nontrivial_homology_cech_of_neg_mem`: for `X = -X` this is the Čech complex
  of the metric space `X`, the nerve of the balls `B(x; π - δ) ∩ X` for `x ∈ X`
  (`TopComb.Rips.neighborhoodPre_induce_geoBorsukGraph`).
* `TopComb.Rips.exists_nontrivial_homology_int_cech_of_neg_mem`: with integral coefficients some
  degree `d ≥ P_X(δ) - 3`, and `d ≥ P_X(δ) - 2` if the integral homology is torsion-free.
* `TopComb.Rips.exists_contractibleSpace_ambient_cechComplex`: for the nerve of the balls
  `B(x; π - δ)` of the whole sphere with centers `x ∈ X` there is no such bound: for `n ≥ 1` and
  `0 < δ < π / 2` there is a set `X` of two points with `P_X(δ) = 2` for which it is contractible.

A set of points of `X` lies in the open ball of radius `π - δ` around `z` if and only if all of its
points have distance more than `δ` from `-z`. The neighbourhood complex of `Bor(X; δ)` has the sets
for which `-z` can be chosen in `X` as its faces.

## References

* H. Adams, E. Jauhari, S. Mallick, *Homotopy connectivity of Čech complexes of spheres*,
  arXiv:2502.00122, Section 7.
-/

@[expose] public section

noncomputable section

open Set Metric AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti

namespace TopComb.Rips

open Nerve Examples

variable {n : ℕ}

/-- The Čech complex of a subset `X` of the sphere: the nerve of the open balls `B(x; r) ∩ X` of the
metric space `X`. -/
abbrev intrinsicCech (X : Set (GeoSphere n)) (r : ℝ) (hr : 0 < r) : AbstractSimplicialComplex X :=
  AbstractSimplicialComplex.nerve (fun x : X => ball x r) fun _ => nonempty_ball.2 hr

/-- For a subset `X = -X` of the sphere, the neighbourhood complex of the Borsuk graph `Bor(X; δ)`
is the Čech complex of the metric space `X` at the scale `π - δ`. -/
theorem neighborhoodPre_induce_geoBorsukGraph {X : Set (GeoSphere n)} (hX : ∀ x ∈ X, -x ∈ X) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδπ : δ < Real.pi) :
    neighborhoodPre ((geoBorsukGraph n δ hδ).induce X) =
      (intrinsicCech X (Real.pi - δ) (sub_pos.2 hδπ)).toPreAbstractSimplicialComplex := by
  ext σ
  refine and_congr_right fun _ => ⟨fun ⟨w, hw⟩ => ⟨⟨-w, hX _ w.2⟩, mem_iInter₂.2 fun x hx => ?_⟩,
    fun ⟨z, hz⟩ => ⟨⟨-z, hX _ z.2⟩, fun x hx => ?_⟩⟩
  · have h : δ < dist (x : GeoSphere n) w := hw x hx
    change dist (-w : GeoSphere n) x < _
    rw [GeoSphere.dist_neg_left, dist_comm]
    linarith
  · have h : dist (z : GeoSphere n) x < Real.pi - δ := mem_iInter₂.1 hz x hx
    change δ < dist (x : GeoSphere n) (-z)
    rw [GeoSphere.dist_neg_right, dist_comm]
    linarith

/-- The packing number `P_X(δ)`: the largest number of points of `X` with pairwise distances greater
than `δ`. -/
def openPackingNumber (X : Finset (GeoSphere n)) (δ : ℝ) : ℕ :=
  sSup {m | ∃ P ⊆ X, P.card = m ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < dist x y}

theorem exists_card_eq_openPackingNumber (X : Finset (GeoSphere n)) (δ : ℝ) :
    ∃ P ⊆ X, P.card = openPackingNumber X δ ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < dist x y :=
  Nat.sSup_mem (s := {m | ∃ P ⊆ X, P.card = m ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < dist x y})
    ⟨0, ∅, Finset.empty_subset _, rfl, by simp⟩ ⟨X.card, by
      rintro _ ⟨P, hP, rfl, -⟩
      exact Finset.card_le_card hP⟩

theorem card_le_openPackingNumber {X P : Finset (GeoSphere n)} {δ : ℝ} (hP : P ⊆ X)
    (h : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < dist x y) : P.card ≤ openPackingNumber X δ :=
  le_csSup ⟨X.card, by
    rintro _ ⟨P, hP, rfl, -⟩
    exact Finset.card_le_card hP⟩ ⟨P, hP, rfl, h⟩

/-- The largest packing is a clique of the Borsuk graph. -/
theorem exists_isNClique_openPackingNumber (X : Finset (GeoSphere n)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ s, ((geoBorsukGraph n δ hδ).induce (X : Set (GeoSphere n))).IsNClique
      (openPackingNumber X δ) s := by
  classical
  obtain ⟨P, hPX, hc, hP⟩ := exists_card_eq_openPackingNumber X δ
  refine ⟨P.subtype (· ∈ (X : Set (GeoSphere n))), fun x hx y hy hxy => ?_, ?_⟩
  · exact hP x (Finset.mem_subtype.1 hx) y (Finset.mem_subtype.1 hy) fun h => hxy (Subtype.ext h)
  · rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => Finset.mem_coe.2 (hPX hx), hc]

/-- For a finite subset `X` of the sphere with `P_X(δ) ≥ 2`, the reduced homology modulo two of the
neighbourhood complex of the Borsuk graph `Bor(X; δ)` does not vanish in some degree
`d ≥ P_X(δ) - 2`. -/
theorem exists_nontrivial_homology_borsuk (X : Finset (GeoSphere n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h2 : 2 ≤ openPackingNumber X δ) :
    ∃ d, openPackingNumber X δ ≤ d + 2 ∧ Nontrivial (simplicialRedHom (ZMod 2)
      (neighborhoodPre ((geoBorsukGraph n δ hδ).induce (X : Set (GeoSphere n)))) d) := by
  obtain ⟨s, hs⟩ := exists_isNClique_openPackingNumber X hδ
  exact exists_nontrivial_simplicialRedHom_neighborhoodPre h2 hs

/-- **The homology of Čech complexes and packings.** For a finite subset `X = -X` of the sphere with
`P_X(δ) ≥ 2`, `0 < δ < π`, the reduced homology modulo two of the Čech complex of `X` at the scale
`π - δ` does not vanish in some degree `d ≥ P_X(δ) - 2`. -/
theorem exists_nontrivial_homology_cech_of_neg_mem {X : Finset (GeoSphere n)}
    (hX : ∀ x ∈ X, -x ∈ X) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (h2 : 2 ≤ openPackingNumber X δ) :
    ∃ d, openPackingNumber X δ ≤ d + 2 ∧ Nontrivial (simplicialRedHom (ZMod 2)
      (intrinsicCech (X : Set (GeoSphere n)) (Real.pi - δ)
        (sub_pos.2 hδπ)).toPreAbstractSimplicialComplex d) := by
  have h := exists_nontrivial_homology_borsuk X hδ.le h2
  rwa [neighborhoodPre_induce_geoBorsukGraph (X := (X : Set (GeoSphere n))) hX hδ.le hδπ] at h

/-- **The integral homology of Čech complexes and packings.** For a finite subset `X = -X` of the
sphere with `P_X(δ) ≥ 2`, `0 < δ < π`, the integral reduced homology of the Čech complex of `X` at
the scale `π - δ` does not vanish in some degree `d ≥ P_X(δ) - 3`; if this homology is torsion-free,
it does not vanish in some degree `d ≥ P_X(δ) - 2`. -/
theorem exists_nontrivial_homology_int_cech_of_neg_mem {X : Finset (GeoSphere n)}
    (hX : ∀ x ∈ X, -x ∈ X) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (h2 : 2 ≤ openPackingNumber X δ) :
    (∃ d, openPackingNumber X δ ≤ d + 3 ∧ Nontrivial (simplicialRedHom ℤ
      (intrinsicCech (X : Set (GeoSphere n)) (Real.pi - δ)
        (sub_pos.2 hδπ)).toPreAbstractSimplicialComplex d)) ∧
      ((∀ d, IsAddTorsionFree (simplicialRedHom ℤ (intrinsicCech (X : Set (GeoSphere n))
        (Real.pi - δ) (sub_pos.2 hδπ)).toPreAbstractSimplicialComplex d)) →
        ∃ d, openPackingNumber X δ ≤ d + 2 ∧ Nontrivial (simplicialRedHom ℤ
          (intrinsicCech (X : Set (GeoSphere n)) (Real.pi - δ)
            (sub_pos.2 hδπ)).toPreAbstractSimplicialComplex d)) := by
  obtain ⟨s, hs⟩ := exists_isNClique_openPackingNumber X hδ.le
  have h := exists_nontrivial_simplicialRedHom_int_neighborhoodPre h2 hs
  rwa [neighborhoodPre_induce_geoBorsukGraph (X := (X : Set (GeoSphere n))) hX hδ.le hδπ] at h

/-- Two points of the sphere `Sⁿ`, `n ≥ 1`, at distance `π / 2`. -/
theorem exists_dist_eq_pi_div_two (hn : 1 ≤ n) :
    ∃ x y : GeoSphere n, dist x y = Real.pi / 2 := by
  let e (i : Fin (n + 1)) : Sphere n := ⟨EuclideanSpace.single i 1, by simp⟩
  refine ⟨GeoSphere.ofSphere (e 0), GeoSphere.ofSphere (e ⟨1, by omega⟩), ?_⟩
  rw [GeoSphere.dist_eq_theta]
  refine (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 ?_
  change inner ℝ (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    (EuclideanSpace.single (⟨1, by omega⟩ : Fin (n + 1)) (1 : ℝ)) = 0
  simp [Fin.ext_iff]

/-- **Balls of the whole sphere.** For `n ≥ 1` and `0 < δ < π / 2` there is a set `X` of two points
of the sphere with packing number `P_X(δ) = 2` such that the nerve of the open balls `B(x; π - δ)`
of `Sⁿ` with centers `x ∈ X` is contractible. So the reduced homology of this nerve vanishes in all
degrees, and the bound of `TopComb.Rips.exists_nontrivial_homology_cech_of_neg_mem` does not extend
to it. -/
theorem exists_contractibleSpace_ambient_cechComplex (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi / 2) :
    ∃ X : Finset (GeoSphere n), openPackingNumber X δ = 2 ∧ ContractibleSpace
      (cechComplex (X : Set (GeoSphere n)) (Real.pi - δ)
        (by linarith [Real.pi_pos])).Realization := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_pi_div_two hn
  have hne : x ≠ y := by
    rintro rfl
    rw [dist_self] at hxy
    linarith [Real.pi_pos]
  have hpi := Real.pi_pos
  refine ⟨{x, y}, le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨P, hP, hc, -⟩ := exists_card_eq_openPackingNumber {x, y} δ
    rw [← hc]
    exact (Finset.card_le_card hP).trans Finset.card_le_two
  · rw [← Finset.card_pair hne]
    refine card_le_openPackingNumber subset_rfl fun a ha b hb hab => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · linarith
    · rw [dist_comm]
      linarith
    · exact absurd rfl hab
  · -- all sets of centers are faces, since `x` lies in both balls
    have hK : (cechComplex (({x, y} : Finset (GeoSphere n)) : Set (GeoSphere n)) (Real.pi - δ)
        (by linarith)).toPreAbstractSimplicialComplex = simplexOn univ := by
      ext σ
      refine and_congr_right fun _ => ⟨fun _ => subset_univ _, fun _ => ⟨x, fun a _ => ?_⟩⟩
      have ha : (a : GeoSphere n) = x ∨ (a : GeoSphere n) = y := by simpa using a.2
      rcases ha with h | h
      · rw [h, dist_self]
        linarith
      · rw [h, hxy]
        linarith
    have hc := contractibleSpace_poly_simplexOn
      (V := (({x, y} : Finset (GeoSphere n)) : Set (GeoSphere n))) (S := univ)
      ⟨⟨x, by simp⟩, mem_univ _⟩
    rw [← hK] at hc
    exact (realizationHomeomorph _).toHomotopyEquiv.contractibleSpace_iff.2 hc

end TopComb.Rips
