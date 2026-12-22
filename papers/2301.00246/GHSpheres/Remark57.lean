module

public import GHSpheres.Main
public import TopComb.Rips.Critical.CriticalScale
public import GHSpheres.KatzCluster
public import GHSpheres.KatzCentroid
public import GHSpheres.KatzGlue
public import GHSpheres.KatzPacking

@[expose] public section

/-!
# Remark 5.7 of arXiv:2301.00246

A zero of the barycentric projection has a canonical partition of its support
into four classes. The four partial sums give a nondegenerate frame. The odd
map of frames to four-space is invariant under relabeling, so local choices
of representatives give a single continuous map on the zero set.
-/

noncomputable section
namespace GHSpheres

open TopComb TopComb.Rips Finset
open scoped RealInnerProductSpace

namespace Katz

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {A : Finset E} {v w : Fin 4 → E}

/-- Label all points by the unique close representative in the marked tetrahedron. -/
theorem Marked.labels (hv : Marked A v) (h : Small A) :
    ∃ c : E → Fin 4, ∀ y ∈ A, ∀ i, c y = i ↔ Close (v i) y := by
  classical
  have aux (y : E) (hy : y ∈ A) : ∃ i, Close (v i) y := by
    obtain ⟨a, ⟨ha, hc⟩, -⟩ := close_unique pack h hv.2 y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    exact ⟨i, hc⟩
  choose! c hc using aux
  refine ⟨c, fun y hy i => ⟨fun he => he ▸ hc y hy, fun hi => ?_⟩⟩
  apply hv.1
  exact (close_unique pack h hv.2 y hy).unique
    ⟨mem_image_of_mem v (mem_univ _), hc y hy⟩ ⟨mem_image_of_mem v (mem_univ _), hi⟩

/-- Any two markings in the same face differ by a permutation of the classes. -/
theorem Marked.align (hv : Marked A v) (hw : Marked A w) (h : Small A) :
    ∃ e : Equiv.Perm (Fin 4), ∀ i, Close (v (e i)) (w i) := by
  obtain ⟨c, hc⟩ := hv.labels h
  have he (i : Fin 4) := (hc (w i) (hw.mem i) (c (w i))).mp rfl
  have hi : Function.Injective (c ∘ w) := by
    intro i j hij
    change c (w i) = c (w j) at hij
    have hj := he j
    rw [← hij] at hj
    apply hw.1
    exact hw.2.eq_of_close h (mem_image_of_mem w (mem_univ i))
      (mem_image_of_mem w (mem_univ j))
      (close_trans pack h hv.2 _ _ _ (hw.mem i) (hv.mem _) (hw.mem j) (he i).symm hj)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi), he⟩

variable {r : ℝ} (hr : r < Real.pi) (h0 : 0 ≤ r) (x : fiber hr h0)

theorem parts_independent (h : Small (supp hr h0 x)) (hv : Marked (supp hr h0 x) v) :
    AffineIndependent ℝ (fun i => part hr h0 (v i) x) := by
  obtain ⟨c, hc⟩ := hv.labels h
  obtain ⟨m, hm, hs, he⟩ := weights hr h0 x
  have eq : (fun i => part hr h0 (v i) x) =
      fun i => ∑ y ∈ supp hr h0 x, if c y = i then m y • y else 0 := by
    funext i
    rw [he]
    apply sum_congr rfl
    intro y hy
    exact if_congr (hc y hy i).symm rfl rfl
  rw [eq]
  refine centroid_independent ?_ h.unit h.half hm hs ⟨v 0, hv.mem 0⟩
  intro T ht hcard hz i
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := close_unique pack h ⟨ht, hcard, hz⟩ (v i) (hv.mem i)
  exact ⟨a, ha, (hc a (ht ha) i).mpr ha'.symm⟩

theorem parts_align (h : Small (supp hr h0 x)) (hv : Marked (supp hr h0 x) v)
    (hw : Marked (supp hr h0 x) w) :
    ∃ e : Equiv.Perm (Fin 4), ∀ i, part hr h0 (v (e i)) x = part hr h0 (w i) x := by
  obtain ⟨e, he⟩ := hv.align hw h
  obtain ⟨m, -, -, hm⟩ := weights hr h0 x
  refine ⟨e, fun i => ?_⟩
  rw [hm, hm]
  apply sum_congr rfl
  intro y hy
  exact if_congr ⟨close_trans pack h hv.2 _ _ _ (hw.mem i) (hv.mem _) hy (he i).symm,
    close_trans pack h hv.2 _ _ _ (hv.mem _) (hw.mem i) hy (he i)⟩ rfl rfl

/-- No odd map from the seven-sphere exists below the five-line threshold. -/
theorem no_coindex (hr' : r < Real.arccos (-cutoff)) :
    ¬ CoindexGE (action (whole 2) hr h0) 7 := by
  have h (y : fiber hr h0) : Small (supp hr h0 y) :=
    ⟨supp_unit hr h0 y, supp_dot hr h0 y hr'⟩
  exact no_coindex_of_charts hr h0 hr'
    (fun y _ => parts_independent hr h0 y (h y)) (fun y _ _ => parts_align hr h0 y (h y))

end Katz

/-- **Remark 5.7 of arXiv:2301.00246.** The critical scale for odd maps from
the seven-sphere to the Vietoris–Rips complex of the two-sphere is at least
the supplementary angle to the five-line packing angle. -/
theorem remark_5_7 : Real.arccos (-1 / Real.sqrt 5) ≤ cnk 2 7 := by
  rw [neg_div]
  apply le_cnk (Real.arccos_le_pi _)
  exact fun _ h0 hr hc => le_of_not_gt fun h => Katz.no_coindex hr h0 h hc

/-- The Gromov–Hausdorff lower bound from Remark 5.7 and the Main Theorem. -/
theorem remark_5_7_ghDist {k : ℕ} (hk : 7 ≤ k) :
    Real.arccos (-1 / Real.sqrt 5) ≤ 2 * GromovHausdorff.ghDist (GeoSphere 2) (GeoSphere k) :=
  remark_5_7.trans ((cnk_mono_degree 2 hk).trans (cnk_le_two_ghDist 2 k))

end GHSpheres
