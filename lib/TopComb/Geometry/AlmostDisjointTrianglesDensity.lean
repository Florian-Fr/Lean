module

public import TopComb.Geometry.AlmostDisjointTrianglesAngles
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.Lemmas

/-!
# General position for finitely many points in three dimensions

Perturb the points one at a time. Each point must avoid the affine spans of
at most three points already placed. A finite intersection of the open dense
complements of these spans meets every nonempty open set.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb.AlmostDisjointTriangles

/-- A finite configuration in three-space is in general position if each of its
subsets of at most four points is affinely independent. -/
def GeneralPosition (S : Finset Point) : Prop :=
  ∀ T : Finset Point, T ⊆ S → T.card ≤ 4 → AffineIndepOn ℝ id (T : Set Point)

/-- General position also gives affine independence for subsets expressed as sets. -/
theorem GeneralPosition.affineIndependent {S : Finset Point} (h : GeneralPosition S)
    {T : Set Point} (ht : T ⊆ (S : Set Point)) (hc : T.ncard ≤ 4) :
    AffineIndependent ℝ ((↑) : T → Point) := by
  have hf := S.finite_toSet.subset ht
  rw [Set.ncard_eq_toFinset_card T hf] at hc
  have hs : hf.toFinset ⊆ S := fun _ hx => ht (hf.mem_toFinset.mp hx)
  have hi := h hf.toFinset hs hc
  rw [hf.coe_toFinset] at hi
  exact hi.affineIndependent

private theorem dense_avoid (S : Finset Point) (g : Point → Point) :
    Dense (⋂ T ∈ (↑(S.powerset.filter (fun T => T.card ≤ 3)) : Set (Finset Point)),
      (affineSpan ℝ (g '' (T : Set Point)) : Set Point)ᶜ) := by
  apply dense_biInter_of_isOpen
  · exact fun _ _ => (AffineSubspace.isClosed_of_finiteDimensional _).isOpen_compl
  · exact (Finset.finite_toSet _).countable
  intro T hT
  have hcard := (Finset.mem_filter.mp hT).2
  have hne : affineSpan ℝ (g '' (T : Set Point)) ≠ ⊤ := by
    apply affineSpan_image_ne_top_of_encard_le_finrank
    simpa [Point, finrank_euclideanSpace] using hcard
  rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
  intro h
  apply hne
  have he := isOpen_interior.affineSpan_eq_top h
  have hl := affineSpan_mono ℝ (interior_subset (s :=
    (affineSpan ℝ (g '' (T : Set Point)) : Set Point)))
  rw [he, AffineSubspace.affineSpan_coe] at hl
  exact top_unique hl

/-- Maps whose restriction to each small subset of S is affinely independent
are dense for the topology of pointwise convergence. -/
theorem dense_affineIndepOn (S : Finset Point) :
    Dense {g : Point → Point | ∀ T : Finset Point, T ⊆ S → T.card ≤ 4 →
      AffineIndepOn ℝ g (T : Set Point)} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [dense_iff_inter_open]
    rintro U - ⟨g, hg⟩
    refine ⟨g, hg, ?_⟩
    intro T ht _
    simp [Finset.subset_empty.mp ht]
  | @insert x S hx ih =>
    rw [dense_iff_inter_open]
    intro U hU hu
    obtain ⟨g, hg, hgp⟩ := ih.inter_open_nonempty U hU hu
    have hcont : Continuous (fun z => Function.update g x z) :=
      (continuous_update (A := fun _ : Point => Point) x).comp
        ((continuous_const (y := g)).prodMk continuous_id)
    obtain ⟨z, hz, hzu⟩ := (dense_avoid S g).exists_mem_open (hU.preimage hcont)
      ⟨g x, by simpa using hg⟩
    refine ⟨Function.update g x z, hzu, ?_⟩
    intro T ht hc
    have hs := Finset.subset_insert_iff.mp ht
    have he : EqOn g (Function.update g x z) (↑(T.erase x) : Set Point) :=
      fun _ hy => (Function.update_of_ne (Finset.mem_erase.mp hy).1 _ _).symm
    have h := (hgp _ hs (Finset.card_erase_le.trans hc)).congr he
    by_cases hm : x ∈ T
    · have h3 : (T.erase x).card ≤ 3 := by
        rw [Finset.card_erase_of_mem hm]
        omega
      have havoid : z ∉ affineSpan ℝ (g '' (↑(T.erase x) : Set Point)) :=
        mem_iInter₂.mp hz (T.erase x)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, h3⟩)
      have hins := h.insert (x := x) (by
        rw [Function.update_self, ← Set.image_congr he]
        exact havoid)
      rwa [← Finset.coe_insert, Finset.insert_erase hm] at hins
    · rwa [Finset.erase_eq_of_notMem hm] at h

/-- A pointwise open condition holding at the identity persists for some
injective perturbation of S into general position. -/
theorem exists_generalPosition (S : Finset Point) {P : (Point → Point) → Prop}
    (h : ∀ᶠ g in 𝓝 (id : Point → Point), P g) :
    ∃ (g : Point → Point) (S' : Finset Point), P g ∧ InjOn g (S : Set Point) ∧
      S'.card = S.card ∧
      (∀ x ∈ S, g x ∈ S') ∧ GeneralPosition S' := by
  classical
  obtain ⟨U, hu, ho, hi⟩ := mem_nhds_iff.mp h
  obtain ⟨g, hgp, hg⟩ := (dense_affineIndepOn S).exists_mem_open ho ⟨id, hi⟩
  have hinj : InjOn g (S : Set Point) := by
    intro x hx y hy he
    have hxy : ({x, y} : Finset Point) ⊆ S := by
      intro y' hy'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl
      · exact hx
      · exact hy
    have hp := hgp _ hxy (Finset.card_le_two.trans (by decide))
    exact hp.injOn (by simp) (by simp) he
  refine ⟨g, S.image g, hu hg, hinj, Finset.card_image_of_injOn hinj,
    fun _ hx => Finset.mem_image_of_mem g hx, ?_⟩
  intro T hT hc
  obtain ⟨R, hrs, rfl⟩ := Finset.subset_image_iff.mp hT
  rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hrs))] at hc
  rw [Finset.coe_image]
  exact (hgp R hrs hc).id_image

end TopComb.AlmostDisjointTriangles
