module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import Mathlib.Analysis.Convex.KreinMilman
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.Analysis.Convex.Extreme
public import TopComb.PLMfd.LinearSimplicial
public import TopComb.Polytope.BoundaryComplex
public import TopComb.Polytope.PolyhedralComplex

/-!
# Simplicial subdivisions of polyhedral complexes

Let `Γ` be a geometric polyhedral complex, and let a point `c P` of every cell `P` be chosen such
that `c P = c Q` for all cells `P ⊆ Q` with `c Q ∈ P`. The simplices whose vertices are the points
`c P` for the cells `P` in a chain of cells, where `c Q ∉ P` for `P ⊂ Q` in the chain, form a
simplicial subdivision of `Γ`. Two choices are important.

* If `c P` is a point in the relative interior of `P`, then all chains of cells are used, and the
  subdivision is a geometric realization of the order complex of the face poset of `Γ`.
* If `c P` is the least vertex of `P` for a linear order of the vertices, then the subdivision has
  no new vertices. It is the *pulling triangulation* for this order.

## Main declarations

* `TopComb.GeometricPolyhedralComplex.IsSubdivision`: subdivisions of polyhedral complexes.
* `TopComb.GeometricPolyhedralComplex.ofSimplicialComplex`: a geometric simplicial complex as a
  polyhedral complex.
* `TopComb.GeometricPolyhedralComplex.pulledSubdivision`: the subdivision for a choice of points;
  `space_pulledSubdivision`, `isSubdivision_pulledSubdivision`, and
  `eq_biUnion_pulledSubdivision` for the single cells.
* `TopComb.GeometricPolyhedralComplex.mem_pulledSubdivision_iff_orderComplex`: the subdivision by
  the order complex of the face poset.
* `TopComb.GeometricPolyhedralComplex.exists_isSubdivision_vertices_eq`: **every polyhedral complex
  has a simplicial subdivision without new vertices.**

The complexes may be infinite.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 12.2.
* J. De Loera, J. Rambau, F. Santos, *Triangulations. Structures for algorithms and applications*,
  Springer, 2010, for pulling triangulations.
-/

@[expose] public section

open Set Topology

namespace TopComb.GeometricPolyhedralComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Subdivisions -/

/-- The polyhedral complex `Γ₁` is a **subdivision** of `Γ₂` if the two complexes have the same
underlying space and every cell of `Γ₁` is contained in a cell of `Γ₂`. -/
def IsSubdivision (Γ₁ Γ₂ : GeometricPolyhedralComplex E) : Prop :=
  ⋃₀ Γ₁.cells = ⋃₀ Γ₂.cells ∧ ∀ P ∈ Γ₁.cells, ∃ Q ∈ Γ₂.cells, P ⊆ Q

theorem IsSubdivision.refl (Γ : GeometricPolyhedralComplex E) : IsSubdivision Γ Γ :=
  ⟨rfl, fun P hP => ⟨P, hP, Subset.rfl⟩⟩

theorem IsSubdivision.trans {Γ₁ Γ₂ Γ₃ : GeometricPolyhedralComplex E} (h : IsSubdivision Γ₁ Γ₂)
    (h' : IsSubdivision Γ₂ Γ₃) : IsSubdivision Γ₁ Γ₃ := by
  refine ⟨h.1.trans h'.1, fun P hP => ?_⟩
  obtain ⟨Q, hQ, hPQ⟩ := h.2 P hP
  obtain ⟨R, hR, hQR⟩ := h'.2 Q hQ
  exact ⟨R, hR, hPQ.trans hQR⟩

/-- A geometric simplicial complex, as a polyhedral complex. -/
def ofSimplicialComplex [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) :
    GeometricPolyhedralComplex E where
  cells := simplices K
  nonempty := by
    rintro _ ⟨s, hs, rfl⟩
    exact (K.nonempty_of_mem_faces hs).to_set.convexHull
  isPolytope := by
    rintro _ ⟨s, -, rfl⟩
    exact ⟨s, rfl⟩
  mem_of_isFace := by
    classical
    rintro _ F ⟨s, hs, rfl⟩ hF hne
    have h := hF.eq_convexHull_extremePoints ⟨s, rfl⟩
    have h1 : (convexHull ℝ (s : Set E)).extremePoints ℝ ∩ F ⊆ s :=
      inter_subset_left.trans extremePoints_convexHull_subset
    obtain ⟨t, ht⟩ := (s.finite_toSet.subset h1).exists_finset_coe
    rw [← ht] at h h1
    rw [h] at hne ⊢
    exact ⟨t, K.down_closed hs (by exact_mod_cast h1)
      (by exact_mod_cast convexHull_nonempty_iff.1 hne), rfl⟩
  isFace_inter := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [K.convexHull_inter_convexHull hs ht]
    exact Polytope.isExposed_convexHull_subset (K.indep hs) inter_subset_left

@[simp]
theorem cells_ofSimplicialComplex [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) :
    (ofSimplicialComplex K).cells = simplices K := rfl

variable {Γ : GeometricPolyhedralComplex E} {c : Set E → E} {P Q : Set E}

/-- A cell that is contained in another cell is a face of it. -/
theorem isFace_of_subset (hP : P ∈ Γ.cells) (hQ : Q ∈ Γ.cells) (h : P ⊆ Q) : Convex.IsFace Q P := by
  have := Γ.isFace_inter hQ hP
  rwa [inter_eq_right.2 h] at this

/-- The intersection of two cells is a cell, if it is not empty. -/
theorem inter_mem (hP : P ∈ Γ.cells) (hQ : Q ∈ Γ.cells) (h : (P ∩ Q).Nonempty) :
    P ∩ Q ∈ Γ.cells :=
  Γ.mem_of_isFace hP (Γ.isFace_inter hP hQ) h

theorem convex_of_mem (hP : P ∈ Γ.cells) : Convex ℝ P := (Γ.isPolytope hP).convex

/-- The smallest face of `P` that contains `x` lies in every cell that contains `x`. -/
theorem minimalFace_subset_of_mem {x : E} (hP : P ∈ Γ.cells) (hx : x ∈ P) (hQ : Q ∈ Γ.cells)
    (hxQ : x ∈ Q) : Convex.minimalFace P x ⊆ Q :=
  (Convex.minimalFace_subset (Γ.isFace_inter hP hQ) ⟨hx, hxQ⟩).trans inter_subset_right

theorem minimalFace_mem {x : E} (hP : P ∈ Γ.cells) (hx : x ∈ P) :
    Convex.minimalFace P x ∈ Γ.cells :=
  Γ.mem_of_isFace hP (Convex.isFace_minimalFace (Γ.isPolytope hP) hx)
    (Convex.minimalFace_nonempty _ _)

/-! ### Choices of points and chains of cells -/

variable (Γ c) in
/-- A choice of a point `c P` in every cell `P`, such that the point of `Q` is also the point of all
faces of `Q` that contain it. -/
structure IsPointChoice : Prop where
  mem : ∀ P ∈ Γ.cells, c P ∈ P
  eq_of_mem : ∀ P ∈ Γ.cells, ∀ Q ∈ Γ.cells, P ⊆ Q → c Q ∈ P → c P = c Q

variable (Γ c) in
/-- A finite chain of cells such that the point of a cell in the chain does not lie in the smaller
cells of the chain. -/
def IsPulledChain (d : Finset (Set E)) : Prop :=
  (∀ P ∈ d, P ∈ Γ.cells) ∧ ∀ P ∈ d, ∀ Q ∈ d, P ≠ Q → P ⊆ Q ∧ c Q ∉ P ∨ Q ⊆ P ∧ c P ∉ Q

theorem IsPulledChain.mono {d d' : Finset (Set E)} (h : IsPulledChain Γ c d) (hd : d' ⊆ d) :
    IsPulledChain Γ c d' :=
  ⟨fun P hP => h.1 P (hd hP), fun P hP Q hQ => h.2 P (hd hP) Q (hd hQ)⟩

theorem IsPulledChain.exists_top {d : Finset (Set E)} (h : IsPulledChain Γ c d)
    (hd : d.Nonempty) : ∃ T ∈ d, ∀ P ∈ d, P ⊆ T := by
  obtain ⟨T, hT, hmax⟩ := d.exists_maximal hd
  refine ⟨T, hT, fun P hP => ?_⟩
  by_cases hPT : P = T
  · exact hPT.subset
  · rcases h.2 P hP T hT hPT with h1 | h1
    · exact h1.1
    · exact hmax hP h1.1

theorem IsPulledChain.injOn (hc : IsPointChoice Γ c) {d : Finset (Set E)}
    (h : IsPulledChain Γ c d) : InjOn c d := by
  intro P hP Q hQ hPQ
  by_contra hne
  rcases h.2 P hP Q hQ hne with h1 | h1
  · exact h1.2 (hPQ ▸ hc.mem P (h.1 P hP))
  · exact h1.2 (hPQ ▸ hc.mem Q (h.1 Q hQ))

theorem IsPulledChain.insert_top [DecidableEq (Set E)] {d : Finset (Set E)}
    (h : IsPulledChain Γ c d)
    (hP : P ∈ Γ.cells) (hd : ∀ Q ∈ d, Q ⊆ P ∧ c P ∉ Q) : IsPulledChain Γ c (insert P d) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ R hR hne => ?_⟩
  · rcases Finset.mem_insert.1 hQ with rfl | hQ
    exacts [hP, h.1 Q hQ]
  · rcases Finset.mem_insert.1 hQ with rfl | hQ' <;> rcases Finset.mem_insert.1 hR with rfl | hR'
    · exact absurd rfl hne
    · exact .inr (hd R hR')
    · exact .inl (hd Q hQ')
    · exact h.2 Q hQ' R hR' hne

/-- The convex hull of the points of a chain lies in every cell that contains the cells of the
chain. -/
theorem IsPulledChain.convexHull_subset (hc : IsPointChoice Γ c) {d : Finset (Set E)}
    (h : IsPulledChain Γ c d) (hP : P ∈ Γ.cells) (hd : ∀ Q ∈ d, Q ⊆ P) :
    convexHull ℝ (c '' d) ⊆ P := by
  refine convexHull_min ?_ (convex_of_mem hP)
  rintro _ ⟨Q, hQ, rfl⟩
  exact hd Q hQ (hc.mem Q (h.1 Q hQ))

/-- A point of a polytope that lies in the affine span of a face lies in the face. -/
theorem mem_of_mem_affineSpan {F : Set E} (hF : Convex.IsFace P F) (hne : F.Nonempty) {x : E}
    (hx : x ∈ P) (hxF : x ∈ affineSpan ℝ F) : x ∈ F := by
  obtain ⟨l, rfl⟩ := hF hne
  obtain ⟨y, hy, hymax⟩ := hne
  have h1 : affineSpan ℝ {x ∈ P | ∀ y ∈ P, l y ≤ l x} ≤
      (AffineSubspace.mk' (l y) (⊥ : Submodule ℝ ℝ)).comap l.toLinearMap.toAffineMap := by
    refine affineSpan_le.2 fun z hz => ?_
    simp only [AffineSubspace.coe_comap, mem_preimage, SetLike.mem_coe,
      AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_bot, sub_eq_zero]
    exact le_antisymm (hymax z hz.1) (hz.2 y hy)
  have h2 := h1 hxF
  simp only [AffineSubspace.mem_comap, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_bot,
    sub_eq_zero] at h2
  have h3 : l x = l y := h2
  exact ⟨hx, fun z hz => h3 ▸ hymax z hz⟩

/-- The points of a chain are affinely independent. -/
theorem IsPulledChain.affineIndepOn (hc : IsPointChoice Γ c) {d : Finset (Set E)}
    (h : IsPulledChain Γ c d) : AffineIndepOn ℝ c (d : Set (Set E)) := by
  classical
  induction hn : d.card generalizing d with
  | zero =>
    rw [Finset.card_eq_zero.1 hn, Finset.coe_empty]
    exact affineIndepOn_empty ℝ c
  | succ n ih =>
    have hd : d.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨T, hT, htop⟩ := h.exists_top hd
    have h' := h.mono (d.erase_subset T)
    have h1 := ih h' (by rw [Finset.card_erase_of_mem hT, hn, Nat.add_sub_cancel])
    rw [← Finset.insert_erase hT, Finset.coe_insert]
    refine h1.insert fun hspan => ?_
    rcases (d.erase T).eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.coe_empty, image_empty, AffineSubspace.span_empty] at hspan
      exact hspan
    obtain ⟨S, hS, hStop⟩ := h'.exists_top h0
    have hSd := Finset.mem_of_mem_erase hS
    have hne := Finset.ne_of_mem_erase hS
    have h2 : c T ∈ affineSpan ℝ S := by
      refine affineSpan_mono ℝ ?_ hspan
      exact (subset_convexHull ℝ _).trans (h'.convexHull_subset hc (h.1 S hSd) hStop)
    have h3 := mem_of_mem_affineSpan (isFace_of_subset (h.1 S hSd) (h.1 T hT) (htop S hSd))
      (Γ.nonempty (h.1 S hSd)) (hc.mem T (h.1 T hT)) h2
    rcases h.2 S hSd T hT hne with h4 | h4
    · exact h4.2 h3
    · exact hne ((htop S hSd).antisymm h4.1)

/-! ### The simplices cover the cells -/

variable [FiniteDimensional ℝ E]

/-- A point of a polytope `P` lies on a segment from a given point `p` to a point of `P` whose
smallest face does not contain `p`. -/
theorem exists_mem_segment_minimalFace (hP : Convex.IsPolytope P) {p x : E}
    (hx : x ∈ P) (hne : x ≠ p) :
    ∃ y ∈ P, x ∈ segment ℝ p y ∧ p ∉ Convex.minimalFace P y := by
  have hcont : Continuous fun t : ℝ => p + t • (x - p) := by fun_prop
  have hsub : x - p ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨R, hR⟩ := hP.isCompact.isBounded.exists_norm_le
  have hbdd : BddAbove {t : ℝ | p + t • (x - p) ∈ P} := by
    refine ⟨(R + ‖p‖) / ‖x - p‖, fun t ht => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 hsub)]
    have h1 : t • (x - p) = (p + t • (x - p)) - p := by abel
    calc t * ‖x - p‖ ≤ |t| * ‖x - p‖ := by gcongr; exact le_abs_self t
      _ = ‖t • (x - p)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖p + t • (x - p)‖ + ‖p‖ := by
        conv_lhs => rw [h1]
        exact norm_sub_le (p + t • (x - p)) p
      _ ≤ R + ‖p‖ := by gcongr; exact hR _ ht
  have h1 : (1 : ℝ) ∈ {t : ℝ | p + t • (x - p) ∈ P} := by simpa using hx
  have hclosed : IsClosed {t : ℝ | p + t • (x - p) ∈ P} := hP.isCompact.isClosed.preimage hcont
  set s := sSup {t : ℝ | p + t • (x - p) ∈ P} with hs
  have hsP : p + s • (x - p) ∈ P := hclosed.csSup_mem ⟨1, h1⟩ hbdd
  have hs1 : 1 ≤ s := le_csSup hbdd h1
  have hs0 : 0 < s := one_pos.trans_le hs1
  refine ⟨_, hsP, ?_, fun hmem => ?_⟩
  · rw [segment_eq_image']
    refine ⟨s⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ hs1⟩, ?_⟩
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
    abel
  · have h2 := eventually_add_smul_sub_mem
      (Convex.mem_intrinsicInterior_minimalFace hP hsP) hmem
    obtain ⟨ε, hε, hε0⟩ := (h2.and self_mem_nhdsWithin).exists
    have hε0 : 0 < ε := hε0
    have h3 : p + (s + ε * s) • (x - p) ∈ P := by
      have := Convex.minimalFace_subset_self hsP hε
      convert this using 1
      module
    have := le_csSup hbdd h3
    nlinarith [mul_pos hε0 hs0]

/-- Every point of a cell lies in the simplex of a chain of faces of this cell. -/
theorem exists_isPulledChain_mem (hc : IsPointChoice Γ c) (hP : P ∈ Γ.cells) {x : E}
    (hx : x ∈ P) : ∃ d : Finset (Set E), IsPulledChain Γ c d ∧ d.Nonempty ∧ (∀ Q ∈ d, Q ⊆ P) ∧
      x ∈ convexHull ℝ (c '' d) := by
  classical
  induction hn : Convex.affineDim P using Nat.strong_induction_on generalizing P x with
  | _ n ih =>
    have hcP := hc.mem P hP
    by_cases hxc : x = c P
    · refine ⟨{P}, ⟨by simpa using hP, ?_⟩, by simp, by simp, by simp [hxc]⟩
      intro A hA B hB hAB
      rw [Finset.mem_singleton] at hA hB
      exact absurd (hA.trans hB.symm) hAB
    obtain ⟨y, hy, hxy, hcy⟩ := exists_mem_segment_minimalFace (Γ.isPolytope hP) hx hxc
    have hF := Convex.isFace_minimalFace (Γ.isPolytope hP) hy
    have hFne : Convex.minimalFace P y ≠ P := fun h => hcy (h.symm.subset hcP)
    obtain ⟨d, hd, hdne, hdF, hyd⟩ := ih _ (hn ▸ Convex.affineDim_lt_of_isFace_ne
      (convex_of_mem hP) hF (Convex.minimalFace_nonempty _ _) hFne)
      (P := Convex.minimalFace P y) (minimalFace_mem hP hy) (Convex.mem_minimalFace P y) rfl
    refine ⟨insert P d, hd.insert_top hP fun Q hQ => ⟨(hdF Q hQ).trans hF.subset,
      fun h => hcy (hdF Q hQ h)⟩, Finset.insert_nonempty _ _, fun Q hQ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hQ with rfl | hQ
      exacts [Subset.rfl, (hdF Q hQ).trans hF.subset]
    · have hPd : c P ∈ c '' (insert P d : Finset (Set E)) := mem_image_of_mem c (by simp)
      refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hPd)
        (convexHull_mono (image_mono ?_) hyd) hxy
      simp

/-! ### Two simplices meet in a common face -/

omit [FiniteDimensional ℝ E] in
/-- A point in the simplex of a chain lies in the simplex of a chain whose largest cell is the
smallest cell that contains the point, and whose points are among those of the first chain. -/
theorem IsPulledChain.exists_restrict (hc : IsPointChoice Γ c) {d : Finset (Set E)}
    (h : IsPulledChain Γ c d) {x : E} (hx : x ∈ convexHull ℝ (c '' d)) {H : Set E}
    (hH : H ∈ Γ.cells) (hxH : x ∈ H) (hmin : ∀ Q ∈ Γ.cells, x ∈ Q → H ⊆ Q) :
    ∃ d₁ : Finset (Set E), IsPulledChain Γ c d₁ ∧ c '' d₁ ⊆ c '' d ∧ H ∈ d₁ ∧
      (∀ Q ∈ d₁, Q ⊆ H) ∧ x ∈ convexHull ℝ (c '' d₁) := by
  classical
  have hdne : d.Nonempty := by
    rw [← Finset.coe_nonempty, ← image_nonempty (f := c)]
    exact convexHull_nonempty_iff.1 ⟨x, hx⟩
  obtain ⟨T, hT, htop⟩ := h.exists_top hdne
  have hTc := h.1 T hT
  have hsub := h.convexHull_subset hc hTc htop
  have hHT := isFace_of_subset hH hTc (hmin T hTc (hsub hx))
  have hx1 := hHT.isExtreme.convexHull_inter_subset hsub ⟨hx, hxH⟩
  set d₀ := d.filter fun F => c F ∈ H with hd₀
  have hcell : ∀ F ∈ d₀, F ∩ H ∈ Γ.cells ∧ c (F ∩ H) = c F := by
    intro F hF
    obtain ⟨hFd, hFH⟩ := Finset.mem_filter.1 hF
    have h1 := inter_mem (h.1 F hFd) hH ⟨c F, hc.mem F (h.1 F hFd), hFH⟩
    exact ⟨h1, hc.eq_of_mem _ h1 F (h.1 F hFd) inter_subset_left
      ⟨hc.mem F (h.1 F hFd), hFH⟩⟩
  have himage : c '' (d₀.image (· ∩ H) : Finset (Set E)) = c '' d ∩ H := by
    ext z
    simp only [Finset.coe_image, image_image, mem_image, mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨F, hF, rfl⟩
      rw [(hcell F hF).2]
      obtain ⟨hFd, hFH⟩ := Finset.mem_filter.1 hF
      exact ⟨⟨F, hFd, rfl⟩, hFH⟩
    · rintro ⟨⟨F, hF, rfl⟩, hz⟩
      have hF' : F ∈ d₀ := Finset.mem_filter.2 ⟨hF, hz⟩
      exact ⟨F, hF', (hcell F hF').2⟩
  have hchain : IsPulledChain Γ c (d₀.image (· ∩ H)) := by
    refine ⟨fun Q hQ => ?_, fun Q hQ R hR hne => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hQ
      exact (hcell F hF).1
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hR
      rw [(hcell F hF).2, (hcell G hG).2]
      rcases h.2 F (Finset.mem_filter.1 hF).1 G (Finset.mem_filter.1 hG).1
        (fun e => hne (by rw [e])) with h1 | h1
      · exact .inl ⟨inter_subset_inter_left _ h1.1, fun h2 => h1.2 h2.1⟩
      · exact .inr ⟨inter_subset_inter_left _ h1.1, fun h2 => h1.2 h2.1⟩
  have hle : ∀ Q ∈ d₀.image (· ∩ H), Q ⊆ H := by
    intro Q hQ
    obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 hQ
    exact inter_subset_right
  rw [← himage] at hx1
  refine ⟨_, hchain, himage.trans_subset inter_subset_left, ?_, hle, hx1⟩
  have hne : (d₀.image (· ∩ H)).Nonempty := by
    rw [← Finset.coe_nonempty, ← image_nonempty (f := c)]
    exact convexHull_nonempty_iff.1 ⟨x, hx1⟩
  obtain ⟨S, hS, hStop⟩ := hchain.exists_top hne
  have hxS := hchain.convexHull_subset hc (hchain.1 S hS) hStop hx1
  exact (hmin S (hchain.1 S hS) hxS).antisymm (hle S hS) ▸ hS

omit [FiniteDimensional ℝ E] in
/-- The point in which a ray from `p` leaves a polytope is determined by the property that it lies
in a face without `p`. -/
theorem eq_of_mem_segment_of_isFace {p x y y' : E} {F F' : Set E} (hF : Convex.IsFace P F)
    (hF' : Convex.IsFace P F') (hp : p ∈ P) (hpF : p ∉ F) (hpF' : p ∉ F') (hy : y ∈ F)
    (hy' : y' ∈ F') (hxp : x ≠ p) (hx : x ∈ segment ℝ p y) (hx' : x ∈ segment ℝ p y') :
    y = y' := by
  have key : ∀ {y y' : E} {F : Set E} {s t : ℝ}, Convex.IsFace P F → p ∉ F → y ∈ F → y' ∈ P →
      0 < s → s < t → s • (y' - p) = t • (y - p) → False := by
    intro y y' F s t hF hpF hy hy' hs hst h
    refine hpF (hF.isExtreme.left_mem_of_mem_openSegment hp hy' hy ?_)
    rw [openSegment_eq_image']
    have ht : 0 < t := hs.trans hst
    refine ⟨s / t, ⟨by positivity, (div_lt_one ht).2 hst⟩, ?_⟩
    have h1 : (s / t) • (y' - p) = y - p := by
      rw [div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    simp only [h1]
    abel
  rw [segment_eq_image'] at hx hx'
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, htx⟩ := hx'
  simp only at hsx htx
  have hs0 : 0 < s := hs.1.lt_of_ne fun h => hxp (by rw [← hsx, ← h]; simp)
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => hxp (by rw [← htx, ← h]; simp)
  have h : s • (y - p) = t • (y' - p) := add_left_cancel (hsx.trans htx.symm)
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact (key hF' hpF' hy' (hF.subset hy) hs0 hst h).elim
  · exact sub_left_injective (smul_right_injective E hs0.ne' h)
  · exact (key hF hpF hy (hF'.subset hy') ht0 hst h.symm).elim

/-- The simplices of two chains meet in the simplex of the common vertices. -/
theorem IsPulledChain.mem_convexHull_inter (hc : IsPointChoice Γ c) {d d' : Finset (Set E)}
    (h : IsPulledChain Γ c d) (h' : IsPulledChain Γ c d') {x : E}
    (hx : x ∈ convexHull ℝ (c '' d)) (hx' : x ∈ convexHull ℝ (c '' d')) :
    x ∈ convexHull ℝ (c '' d ∩ c '' d') := by
  classical
  obtain ⟨H, hH, hxH, hmin⟩ : ∃ H ∈ Γ.cells, x ∈ H ∧ ∀ Q ∈ Γ.cells, x ∈ Q → H ⊆ Q := by
    have hdne : d.Nonempty := by
      rw [← Finset.coe_nonempty, ← image_nonempty (f := c)]
      exact convexHull_nonempty_iff.1 ⟨x, hx⟩
    obtain ⟨T, hT, htop⟩ := h.exists_top hdne
    have hxT := h.convexHull_subset hc (h.1 T hT) htop hx
    exact ⟨_, minimalFace_mem (h.1 T hT) hxT, Convex.mem_minimalFace T x,
      fun Q hQ hxQ => minimalFace_subset_of_mem (h.1 T hT) hxT hQ hxQ⟩
  induction hn : Convex.affineDim H using Nat.strong_induction_on generalizing H d d' x with
  | _ n ih =>
    obtain ⟨d₁, hd₁, hsub, hHd, hle, hx₁⟩ := h.exists_restrict hc hx hH hxH hmin
    obtain ⟨d₁', hd₁', hsub', hHd', hle', hx₁'⟩ := h'.exists_restrict hc hx' hH hxH hmin
    refine convexHull_mono (inter_subset_inter hsub hsub') ?_
    have hcH : c H ∈ c '' d₁ ∩ c '' d₁' := ⟨⟨H, hHd, rfl⟩, ⟨H, hHd', rfl⟩⟩
    by_cases hxc : x = c H
    · exact subset_convexHull ℝ _ (hxc ▸ hcH)
    -- the point in which the ray from `c H` through `x` leaves the cell
    have key : ∀ {e : Finset (Set E)}, IsPulledChain Γ c e → H ∈ e → (∀ Q ∈ e, Q ⊆ H) →
        x ∈ convexHull ℝ (c '' e) → ∃ y ∈ convexHull ℝ (c '' (e.erase H : Finset (Set E))),
          x ∈ segment ℝ (c H) y ∧ ∃ F ∈ Γ.cells, F ⊆ H ∧ c H ∉ F ∧ y ∈ F := by
      intro e he hHe hle hxe
      have h1 : c '' e = insert (c H) (c '' (e.erase H : Finset (Set E))) := by
        rw [← image_insert_eq, ← Finset.coe_insert, Finset.insert_erase hHe]
      rcases (e.erase H).eq_empty_or_nonempty with h0 | h0
      · rw [h1, h0] at hxe
        exact absurd (by simpa using hxe) hxc
      rw [h1, convexHull_insert (Finset.coe_nonempty.2 h0 |>.image c), convexJoin_singleton_left]
        at hxe
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxe
      have he' := he.mono (e.erase_subset H)
      obtain ⟨F, hF, hFtop⟩ := he'.exists_top h0
      have hFe := Finset.mem_of_mem_erase hF
      refine ⟨y, hy, hxy, F, he.1 F hFe, hle F hFe, fun hmem => ?_,
        he'.convexHull_subset hc (he.1 F hFe) hFtop hy⟩
      rcases he.2 F hFe H hHe (Finset.ne_of_mem_erase hF) with h2 | h2
      · exact h2.2 hmem
      · exact Finset.ne_of_mem_erase hF ((hle F hFe).antisymm h2.1)
    obtain ⟨y, hy, hxy, F, hF, hFH, hcF, hyF⟩ := key hd₁ hHd hle hx₁
    obtain ⟨y', hy', hxy', F', hF', hFH', hcF', hyF'⟩ := key hd₁' hHd' hle' hx₁'
    have hFf := isFace_of_subset hF hH hFH
    obtain rfl := eq_of_mem_segment_of_isFace hFf (isFace_of_subset hF' hH hFH')
      (hc.mem H hH) hcF hcF' hyF hyF' hxc hxy hxy'
    have hyH := hFH hyF
    have hdim : Convex.affineDim (Convex.minimalFace H y) < n := by
      refine hn ▸ Convex.affineDim_lt_of_isFace_ne (convex_of_mem hH)
        (Convex.isFace_minimalFace (Γ.isPolytope hH) hyH) (Convex.minimalFace_nonempty _ _)
        fun h1 => hcF ?_
      exact Convex.minimalFace_subset hFf hyF (h1.symm ▸ hc.mem H hH)
    have h2 := ih _ hdim (hd₁.mono (d₁.erase_subset H)) (hd₁'.mono (d₁'.erase_subset H)) hy hy'
      _ (minimalFace_mem hH hyH) (Convex.mem_minimalFace H y)
      (fun Q hQ hyQ => minimalFace_subset_of_mem hH hyH hQ hyQ) rfl
    refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hcH)
      (convexHull_mono (inter_subset_inter (image_mono ?_) (image_mono ?_)) h2) hxy <;>
    exact_mod_cast Finset.erase_subset _ _

/-! ### The subdivision -/

section PulledSubdivision

variable [DecidableEq E]

variable (Γ c) in
/-- **The subdivision of a polyhedral complex for a choice of points.** Its simplices are spanned by
the points of the cells in a chain of cells, where the point of a cell in the chain does not lie in
the smaller cells of the chain. -/
def pulledSubdivision (hc : IsPointChoice Γ c) : Geometry.SimplicialComplex ℝ E where
  faces := {s | ∃ d : Finset (Set E), IsPulledChain Γ c d ∧ d.Nonempty ∧ d.image c = s}
  isRelLowerSet_faces := by
    rintro _ ⟨d, hd, hdne, rfl⟩
    refine ⟨hdne.image c, fun t ht hne => ?_⟩
    obtain ⟨d', hd', rfl⟩ := Finset.subset_image_iff.1 ht
    exact ⟨d', hd.mono (by exact_mod_cast hd'), Finset.image_nonempty.1 hne, rfl⟩
  indep := by
    rintro _ ⟨d, hd, -, rfl⟩
    have h := (hd.affineIndepOn hc).id_image
    rw [← Finset.coe_image] at h
    exact h
  inter_subset_convexHull := by
    rintro _ _ ⟨d, hd, -, rfl⟩ ⟨d', hd', -, rfl⟩ x ⟨hx, hx'⟩
    rw [Finset.coe_image] at hx hx' ⊢
    rw [Finset.coe_image]
    exact hd.mem_convexHull_inter hc hd' hx hx'

variable (hc : IsPointChoice Γ c)

theorem mem_pulledSubdivision_iff {s : Finset E} : s ∈ (pulledSubdivision Γ c hc).faces ↔
    ∃ d : Finset (Set E), IsPulledChain Γ c d ∧ d.Nonempty ∧ d.image c = s := Iff.rfl

/-- Every simplex of the subdivision lies in a cell. -/
theorem exists_convexHull_subset {s : Finset E} (hs : s ∈ (pulledSubdivision Γ c hc).faces) :
    ∃ P ∈ Γ.cells, convexHull ℝ (s : Set E) ⊆ P := by
  obtain ⟨d, hd, hdne, rfl⟩ := hs
  obtain ⟨T, hT, htop⟩ := hd.exists_top hdne
  refine ⟨T, hd.1 T hT, ?_⟩
  rw [Finset.coe_image]
  exact hd.convexHull_subset hc (hd.1 T hT) htop

/-- Every cell is the union of the simplices of the subdivision that it contains. -/
theorem eq_biUnion_pulledSubdivision (hP : P ∈ Γ.cells) :
    P = ⋃ s ∈ {s ∈ (pulledSubdivision Γ c hc).faces | convexHull ℝ (s : Set E) ⊆ P},
      convexHull ℝ (s : Set E) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun s hs => hs.2)
  obtain ⟨d, hd, hdne, hdP, hxd⟩ := exists_isPulledChain_mem hc hP hx
  refine mem_iUnion₂.2 ⟨d.image c, ⟨⟨d, hd, hdne, rfl⟩, ?_⟩, by rwa [Finset.coe_image]⟩
  rw [Finset.coe_image]
  exact hd.convexHull_subset hc hP hdP

/-- The subdivision has the same underlying space. -/
theorem space_pulledSubdivision : (pulledSubdivision Γ c hc).space = ⋃₀ Γ.cells := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨P, hP, hsP⟩ := exists_convexHull_subset hc hs
    exact ⟨P, hP, hsP hx⟩
  · rintro ⟨P, hP, hx⟩
    rw [eq_biUnion_pulledSubdivision hc hP] at hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨s, hs.1, hx⟩

/-- The simplicial complex is a subdivision of the polyhedral complex. -/
theorem isSubdivision_pulledSubdivision :
    IsSubdivision (ofSimplicialComplex (pulledSubdivision Γ c hc)) Γ := by
  refine ⟨by rw [cells_ofSimplicialComplex, sUnion_simplices, space_pulledSubdivision], ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact exists_convexHull_subset hc hs

/-- The vertices of the subdivision are the chosen points. -/
theorem vertices_pulledSubdivision : (pulledSubdivision Γ c hc).vertices = c '' Γ.cells := by
  ext x
  rw [Geometry.SimplicialComplex.mem_vertices, mem_pulledSubdivision_iff]
  constructor
  · rintro ⟨d, hd, ⟨P, hP⟩, h⟩
    exact ⟨P, hd.1 P hP, Finset.mem_singleton.1 (h ▸ Finset.mem_image_of_mem c hP)⟩
  · rintro ⟨P, hP, rfl⟩
    refine ⟨{P}, ⟨by simpa using hP, fun A hA B hB hAB => ?_⟩, by simp, by simp⟩
    rw [Finset.mem_singleton] at hA hB
    exact absurd (hA.trans hB.symm) hAB

/-- The subdivision is finite if the polyhedral complex is finite. -/
theorem finite_pulledSubdivision (hfin : Γ.cells.Finite) :
    (pulledSubdivision Γ c hc).faces.Finite := by
  refine ((hfin.toFinset.powerset.image fun d => d.image c).finite_toSet).subset ?_
  rintro _ ⟨d, hd, -, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨d, Finset.mem_powerset.2 fun P hP => hfin.mem_toFinset.2 (hd.1 P hP), rfl⟩

end PulledSubdivision

/-! ### Interior points: the order complex of the face poset -/

/-- Points in the relative interiors of the cells. -/
theorem isPointChoice_of_mem_intrinsicInterior
    (hc : ∀ P ∈ Γ.cells, c P ∈ intrinsicInterior ℝ P) : IsPointChoice Γ c := by
  refine ⟨fun P hP => intrinsicInterior_subset (hc P hP), fun P hP Q hQ hPQ h => ?_⟩
  rw [(mem_intrinsicInterior_iff (Γ.isPolytope hQ) (hPQ h)).1 (hc Q hQ) P
    (isFace_of_subset hP hQ hPQ) h]

theorem isPulledChain_iff_of_mem_intrinsicInterior
    (hc : ∀ P ∈ Γ.cells, c P ∈ intrinsicInterior ℝ P) {d : Finset (Set E)} :
    IsPulledChain Γ c d ↔ (∀ P ∈ d, P ∈ Γ.cells) ∧ IsChain (· ⊆ ·) (d : Set (Set E)) := by
  refine and_congr_right fun hd => ⟨fun h P hP Q hQ hne => ?_, fun h P hP Q hQ hne => ?_⟩
  · exact (h P hP Q hQ hne).imp And.left And.left
  · have key : ∀ P ∈ d, ∀ Q ∈ d, P ≠ Q → P ⊆ Q → c Q ∉ P := fun P hP Q hQ hne hPQ h =>
      hne ((mem_intrinsicInterior_iff (Γ.isPolytope (hd Q hQ)) (hPQ h)).1 (hc Q (hd Q hQ)) P
        (isFace_of_subset (hd P hP) (hd Q hQ) hPQ) h)
    exact (h hP hQ hne).imp (fun h1 => ⟨h1, key P hP Q hQ hne h1⟩)
      fun h1 => ⟨h1, key Q hQ P hP hne.symm h1⟩

/-- Different cells have different interior points. -/
theorem injOn_of_mem_intrinsicInterior (hc : ∀ P ∈ Γ.cells, c P ∈ intrinsicInterior ℝ P) :
    InjOn c Γ.cells := by
  have key : ∀ P ∈ Γ.cells, ∀ Q ∈ Γ.cells, c P = c Q → P ⊆ Q := by
    intro P hP Q hQ h
    have h1 : c P ∈ P := intrinsicInterior_subset (hc P hP)
    have h2 : c P ∈ Q := h ▸ intrinsicInterior_subset (hc Q hQ)
    exact inter_eq_left.1 ((mem_intrinsicInterior_iff (Γ.isPolytope hP) h1).1 (hc P hP) _
      (Γ.isFace_inter hP hQ) ⟨h1, h2⟩)
  exact fun P hP Q hQ h => (key P hP Q hQ h).antisymm (key Q hQ P hP h.symm)

open TauCeti.AbstractSimplicialComplex in
/-- **Subdivision by the order complex of the face poset.** If `c P` is a point in the relative
interior of `P` for every cell `P`, then the simplices of the subdivision are spanned by the points
`c P` for the cells `P` in the faces of the order complex of the poset of the cells. -/
theorem mem_pulledSubdivision_iff_orderComplex [DecidableEq E]
    (hc : ∀ P ∈ Γ.cells, c P ∈ intrinsicInterior ℝ P) {s : Finset E} :
    s ∈ (pulledSubdivision Γ c (isPointChoice_of_mem_intrinsicInterior hc)).faces ↔
      ∃ σ ∈ orderComplex Γ.cells, σ.image (fun P : Γ.cells => c P) = s := by
  classical
  rw [mem_pulledSubdivision_iff]
  constructor
  · rintro ⟨d, hd, hdne, rfl⟩
    rw [isPulledChain_iff_of_mem_intrinsicInterior hc] at hd
    refine ⟨d.subtype (· ∈ Γ.cells), mem_orderComplex_iff.2 ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨P, hP⟩ := hdne
      exact ⟨⟨P, hd.1 P hP⟩, Finset.mem_subtype.2 hP⟩
    · intro P hP Q hQ hne
      exact hd.2 (Finset.mem_subtype.1 hP) (Finset.mem_subtype.1 hQ) fun h => hne (Subtype.ext h)
    · ext x
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
      exact ⟨fun ⟨P, _, hP, h⟩ => ⟨P, hP, h⟩, fun ⟨P, hP, h⟩ => ⟨P, hd.1 P hP, hP, h⟩⟩
  · rintro ⟨σ, hσ', rfl⟩
    obtain ⟨hσ, hchain⟩ := mem_orderComplex_iff.1 hσ'
    refine ⟨σ.image Subtype.val, ?_, hσ.image _, by rw [Finset.image_image]; rfl⟩
    rw [isPulledChain_iff_of_mem_intrinsicInterior hc]
    refine ⟨fun P hP => ?_, ?_⟩
    · obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hP
      exact Q.2
    · intro P hP Q hQ hne
      rw [Finset.mem_coe, Finset.mem_image] at hP hQ
      obtain ⟨P, hP, rfl⟩ := hP
      obtain ⟨Q, hQ, rfl⟩ := hQ
      exact hchain hP hQ fun h => hne (congrArg Subtype.val h)

/-! ### Triangulations without new vertices -/

variable (Γ) in
/-- The vertices of a polyhedral complex are the vertices of its cells. -/
def vertices : Set E := ⋃ P ∈ Γ.cells, P.extremePoints ℝ

omit [FiniteDimensional ℝ E] in
/-- The least vertices of the cells for a linear order. -/
theorem exists_isPointChoice_least [LinearOrder E] : ∃ c : Set E → E, IsPointChoice Γ c ∧
    ∀ P ∈ Γ.cells, IsLeast (P.extremePoints ℝ) (c P) := by
  classical
  have h : ∀ P ∈ Γ.cells, ∃ x, IsLeast (P.extremePoints ℝ) x := fun P hP =>
    (Γ.isPolytope hP).extremePoints_finite.exists_minimal
      ((Γ.isPolytope hP).isCompact.extremePoints_nonempty (Γ.nonempty hP)) |>.imp
      fun x hx => ⟨hx.1, fun y hy => (le_total x y).elim id fun h => hx.2 hy h⟩
  choose! c hc using h
  refine ⟨c, ⟨fun P hP => extremePoints_subset (hc P hP).1, fun P hP Q hQ hPQ h => ?_⟩, hc⟩
  have hF := isFace_of_subset hP hQ hPQ
  have h1 : P.extremePoints ℝ = Q.extremePoints ℝ ∩ P := by rw [← hF.extremePoints_eq]
  refine (hc P hP).unique ⟨?_, fun y hy => (hc Q hQ).2 ?_⟩
  · rw [h1]
    exact ⟨(hc Q hQ).1, h⟩
  · exact (h1.subset hy).1

/-- **Every polyhedral complex has a simplicial subdivision without new vertices.** The vertices of
the simplicial complex `K` are exactly the vertices of `Γ`. Every cell of `Γ` is a union of
simplices of `K`. -/
theorem exists_isSubdivision_vertices_eq (Γ : GeometricPolyhedralComplex E) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsSubdivision (ofSimplicialComplex K) Γ ∧
      K.vertices = Γ.vertices ∧ (Γ.cells.Finite → K.faces.Finite) ∧
      ∀ P ∈ Γ.cells, P = ⋃ s ∈ {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ P},
        convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨_⟩ : Nonempty (LinearOrder E) := ⟨linearOrderOfSTO WellOrderingRel⟩
  obtain ⟨c, hc, hmin⟩ := exists_isPointChoice_least (Γ := Γ)
  refine ⟨pulledSubdivision Γ c hc, isSubdivision_pulledSubdivision hc, ?_,
    finite_pulledSubdivision hc, fun P hP => eq_biUnion_pulledSubdivision hc hP⟩
  rw [vertices_pulledSubdivision]
  ext x
  rw [vertices, mem_iUnion₂]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP, (hmin P hP).1⟩
  · rintro ⟨P, hP, hx⟩
    have h1 : {x} ∈ Γ.cells := by
      have h2 := minimalFace_mem hP (extremePoints_subset hx)
      rwa [(Convex.minimalFace_eq_singleton_iff (Γ.isPolytope hP) (extremePoints_subset hx)).2 hx]
        at h2
    exact ⟨{x}, h1, hc.mem _ h1⟩

end TopComb.GeometricPolyhedralComplex
