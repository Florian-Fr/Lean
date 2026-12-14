module

public import TopComb.Nerve.Gluing
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Finite strict Vietoris–Rips complexes

The finite Rips complexes of Definition 1.1 of arXiv:1602.04131 are precomplexes on
the ambient metric space. Their faces are nonempty subsets whose distinct points have
distance strictly below the scale. This agrees with the diameter convention at positive scales.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex
open TopComb

namespace EuclideanRips

variable {E : Type*} [PseudoMetricSpace E]

/-- Definition 1.1 of arXiv:1602.04131, at scale `r`. -/
def Rips (X : Finset E) (r : ℝ) : PreAbstractSimplicialComplex E where
  faces := {s | s.Nonempty ∧ s ⊆ X ∧ (s : Set E).Pairwise (fun x y => dist x y < r)}
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨hs.1, fun t hts ht => ⟨ht, hts.trans hs.2.1, hs.2.2.mono hts⟩⟩

@[simp] theorem mem_Rips {X s : Finset E} {r : ℝ} :
    s ∈ Rips X r ↔ s.Nonempty ∧ s ⊆ X ∧
      (s : Set E).Pairwise (fun x y => dist x y < r) := Iff.rfl

/-- The pairwise-distance description, including pairs of equal points, at positive scale. -/
theorem mem_Rips_iff {X s : Finset E} {r : ℝ} (hr : 0 < r) :
    s ∈ Rips X r ↔ s.Nonempty ∧ s ⊆ X ∧
      ∀ x ∈ s, ∀ y ∈ s, dist x y < r := by
  rw [mem_Rips]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h x hx y hy
    by_cases hxy : x = y
    · simpa [hxy] using hr
    · exact h hx hy hxy
  · intro h x hx y hy _
    exact h x hx y hy

@[simp] theorem singleton_mem_Rips {X : Finset E} {r : ℝ} {x : E} :
    ({x} : Finset E) ∈ Rips X r ↔ x ∈ X := by
  simp [mem_Rips]

/-- Every finite-point Rips complex has finitely many faces. -/
theorem finite_faces_Rips (X : Finset E) (r : ℝ) : (Rips X r).faces.Finite := by
  classical
  exact X.powerset.finite_toSet.subset fun s hs => Finset.mem_powerset.2 hs.2.1

theorem Rips_mono {X Y : Finset E} (hXY : X ⊆ Y) (r : ℝ) : Rips X r ≤ Rips Y r := by
  intro s hs
  exact ⟨hs.1, hs.2.1.trans hXY, hs.2.2⟩

@[simp] theorem Rips_inter (X Y : Finset E) (r : ℝ) [DecidableEq E] :
    Rips (X ∩ Y) r = Rips X r ⊓ Rips Y r := by
  apply SetLike.ext
  intro s
  simp only [mem_Rips, Finset.subset_inter_iff, mem_inf]
  tauto

/-- Deleting a point deletes its vertex from the Rips complex. -/
theorem deletion_Rips [DecidableEq E] (X : Finset E) (r : ℝ) (v : E) :
    deletion (Rips X r) {v} = Rips (X.erase v) r := by
  apply SetLike.ext
  intro s
  simp only [mem_deletion, mem_Rips, Finset.subset_erase, Finset.singleton_subset_iff]
  tauto

/-- A point adjacent to all points of `X` is an apex of the Rips complex. -/
theorem isCone_Rips [DecidableEq E] {X : Finset E} {r : ℝ} {v : E}
    (hv : v ∈ X) (h : ∀ x ∈ X, x ≠ v → dist x v < r) : IsCone (Rips X r) v where
  apex_mem := singleton_mem_Rips.2 hv
  insert_mem s hs := by
    refine ⟨Finset.insert_nonempty _ _, Finset.insert_subset hv hs.2.1, ?_⟩
    intro x hx y hy hxy
    rcases (show x = v ∨ x ∈ s from Finset.mem_insert.1 hx) with hxv | hxs
    · subst x
      rw [dist_comm]
      have hyX : y ∈ X := (Finset.insert_subset hv hs.2.1) hy
      exact h y hyX (Ne.symm hxy)
    · rcases (show y = v ∨ y ∈ s from Finset.mem_insert.1 hy) with hyv | hys
      · subst y
        exact h x (hs.2.1 hxs) hxy
      · exact hs.2.2 hxs hys hxy

/-- A finite Rips complex with an apex has contractible polyhedron. -/
theorem contractible_Rips_of_apex [DecidableEq E] {X : Finset E} {r : ℝ} {v : E}
    (hv : v ∈ X) (h : ∀ x ∈ X, x ≠ v → dist x v < r) :
    ContractibleSpace (Nerve.Poly (Rips X r)) :=
  Nerve.contractibleSpace_poly_top_of_isCone (isCone_Rips hv h)

end EuclideanRips
