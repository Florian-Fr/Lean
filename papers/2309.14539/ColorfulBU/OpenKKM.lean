module

public import ColorfulBU.FaceMaps
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Open KKM covers

Multiplying distance-to-complement weights by simplex coordinates gives a face-preserving
partition of unity. The Radon–KKM alternative and the maximum theorem for simplex maps then
give Theorem 4.2 and Corollary 4.5 of arXiv:2309.14539.
-/

noncomputable section

open Set Metric
open scoped BigOperators

namespace ColorfulBU

/-- An open KKM cover of the simplex: every face is covered by its own labels. -/
structure IsOpenKKMCover {d : ℕ} (A : Fin (d + 1) → Set (SimplexPoint d)) : Prop where
  isOpen : ∀ i, IsOpen (A i)
  face_cover : ∀ J x, x ∈ simplexFace J → ∃ j ∈ J, x ∈ A j

private def openWeight {X : Type*} [PseudoMetricSpace X] (A : Set X) (x : X) : ℝ := by
  classical
  exact if Aᶜ.Nonempty then infDist x Aᶜ else 1

private theorem continuous_openWeight {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    Continuous (openWeight A) := by
  unfold openWeight
  split_ifs
  · exact continuous_infDist_pt _
  · exact continuous_const

private theorem openWeight_nonneg {X : Type*} [PseudoMetricSpace X] (A : Set X) (x : X) :
    0 ≤ openWeight A x := by
  unfold openWeight
  split_ifs
  · exact infDist_nonneg
  · norm_num

private theorem openWeight_pos_iff {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : IsOpen A) (x : X) : 0 < openWeight A x ↔ x ∈ A := by
  unfold openWeight
  split_ifs with hne
  · rw [← hA.isClosed_compl.notMem_iff_infDist_pos hne]
    simp
  · have hx : x ∈ A := by
      by_contra hx
      exact hne ⟨x, hx⟩
    simp [hx]

private def kkmWeight {d : ℕ} (A : Fin (d + 1) → Set (SimplexPoint d))
    (x : SimplexPoint d) (j : Fin (d + 1)) : ℝ := x.val j * openWeight (A j) x

private theorem kkmWeight_nonneg {d : ℕ} (A : Fin (d + 1) → Set (SimplexPoint d))
    (x : SimplexPoint d) (j : Fin (d + 1)) : 0 ≤ kkmWeight A x j :=
  mul_nonneg (x.property.1 j) (openWeight_nonneg _ _)

private theorem kkmWeight_continuous {d : ℕ}
    (A : Fin (d + 1) → Set (SimplexPoint d)) (j : Fin (d + 1)) :
    Continuous (fun x => kkmWeight A x j) :=
  ((continuous_apply j).comp continuous_subtype_val).mul (continuous_openWeight _)

private theorem kkmWeight_sum_pos {d : ℕ}
    {A : Fin (d + 1) → Set (SimplexPoint d)} (hA : IsOpenKKMCover A)
    (x : SimplexPoint d) : 0 < ∑ j, kkmWeight A x j := by
  classical
  let J : Finset (Fin (d + 1)) := Finset.univ.filter (fun j => 0 < x.val j)
  have hx : x ∈ simplexFace J := by
    intro j hj
    have hj' : x.val j ≤ 0 := by simpa [J] using hj
    exact le_antisymm hj' (x.property.1 j)
  obtain ⟨j, hj, hAj⟩ := hA.face_cover J x hx
  have hpos : 0 < kkmWeight A x j :=
    mul_pos (Finset.mem_filter.mp hj).2 ((openWeight_pos_iff (hA.isOpen j) x).mpr hAj)
  exact Finset.sum_pos' (fun i _ => kkmWeight_nonneg A x i)
    ⟨j, Finset.mem_univ _, hpos⟩

/-- The coordinate-weighted distance partition of unity of an open KKM cover. -/
private def kkmPartition {d : ℕ} (A : Fin (d + 1) → Set (SimplexPoint d))
    (hA : IsOpenKKMCover A) : C(SimplexPoint d, SimplexPoint d) := by
  classical
  refine ⟨fun x => ⟨fun j => kkmWeight A x j / ∑ i, kkmWeight A x i, ?_⟩, ?_⟩
  · refine ⟨fun j => div_nonneg (kkmWeight_nonneg A x j) (kkmWeight_sum_pos hA x).le, ?_⟩
    rw [← Finset.sum_div, div_self (kkmWeight_sum_pos hA x).ne']
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (kkmWeight_continuous A j).div
      (continuous_finsetSum _ fun i _ => kkmWeight_continuous A i)
      (fun x => (kkmWeight_sum_pos hA x).ne')

private theorem kkmPartition_facePreserving {d : ℕ}
    (A : Fin (d + 1) → Set (SimplexPoint d)) (hA : IsOpenKKMCover A) :
    FacePreserving (kkmPartition A hA) := by
  intro J x hx j hj
  change kkmWeight A x j / _ = 0
  simp [kkmWeight, hx j hj]

private theorem kkmPartition_subordinate {d : ℕ}
    (A : Fin (d + 1) → Set (SimplexPoint d)) (hA : IsOpenKKMCover A)
    (x : SimplexPoint d) (j : Fin (d + 1))
    (hj : 0 < (kkmPartition A hA x).val j) : x ∈ A j := by
  change 0 < kkmWeight A x j / _ at hj
  have hw := (div_pos_iff_of_pos_right (kkmWeight_sum_pos hA x)).mp hj
  change 0 < x.val j * openWeight (A j) x at hw
  have hp : 0 < openWeight (A j) x := by
    rcases mul_pos_iff.mp hw with h | h
    · exact h.2
    · exact (not_lt_of_ge (x.property.1 j) h.1).elim
  exact (openWeight_pos_iff (hA.isOpen j) x).mp hp

/-- Theorem 4.2 of arXiv:2309.14539 (Knaster–Kuratowski–Mazurkiewicz), for open covers. -/
theorem theorem_4_2 {d : ℕ} (A : Fin (d + 1) → Set (SimplexPoint d))
    (hA : IsOpenKKMCover A) : ∃ x, ∀ i, x ∈ A i := by
  classical
  have hcov (x : SimplexPoint d) : ∃ i, x ∈ A i := by
    obtain ⟨i, _, hi⟩ := hA.face_cover Finset.univ x (by intro j hj; simp at hj)
    exact ⟨i, hi⟩
  rcases theorem_4_3 A hA.isOpen hcov (kkmPartition A hA)
      (kkmPartition_subordinate A hA) with hradon | hcommon
  · exact ((kkmPartition_facePreserving A hA).not_hasRadonPartition hradon).elim
  · exact hcommon

/-- Corollary 4.5 of arXiv:2309.14539 (Gale): open KKM covers admit a common point
with a permutation of cover labels. -/
theorem corollary_4_5 {d : ℕ}
    (A : Fin (d + 1) → Fin (d + 1) → Set (SimplexPoint d))
    (hA : ∀ i, IsOpenKKMCover (A i)) :
    ∃ x, ∃ π : Equiv.Perm (Fin (d + 1)), ∀ i, x ∈ A i (π i) := by
  let α (i : Fin (d + 1)) := kkmPartition (A i) (hA i)
  obtain ⟨x, π, hπ⟩ := theorem_4_4 α (fun i => kkmPartition_facePreserving (A i) (hA i))
  refine ⟨x, π, fun i => kkmPartition_subordinate (A i) (hA i) x (π i) ?_⟩
  by_contra hn
  have hzero : ∀ j, (α i x).val j ≤ 0 := fun j => (hπ i j).trans (le_of_not_gt hn)
  have hs := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hzero j)
  rw [(α i x).property.2] at hs
  norm_num at hs

end ColorfulBU
