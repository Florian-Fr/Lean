module

public import TopComb.Polytopes.LineShellings
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Line shellings with prescribed properties

Close to every direction `c` there are directions in general position with respect to the facets of
a polytope, and the line shelling of such a direction orders the facets by decreasing values at
`c`. This gives shellings of the boundary complex of a polytope that begin and
end with prescribed facets.

* `TopComb.Polytopes.exists_isLineShelling`: every direction is close to a direction with a line
  shelling, and the order refines the one of the given direction.
* `TopComb.Polytopes.exists_isLineShelling_append`: the facets whose values at `c` exceed a bound
  come first.
* `TopComb.Polytopes.exists_isLineShelling_beyond`: the facets whose inequality is violated in a
  given point come first.
* `TopComb.Polytopes.exists_isLineShelling_face_first`: the facets that contain a given nonempty
  face come first.
* `TopComb.Polytopes.exists_isLineShelling_faces`: **the facets that contain a face `G` come first
  and those that contain a face `G'` come last**, if no facet contains both.
* `TopComb.Polytopes.exists_isLineShelling_first_last`: a prescribed first facet and a prescribed
  last facet (G. M. Ziegler, *Lectures on Polytopes*, Corollary 8.13).

All results have a version with `IsShelling` in place of `IsLineShelling`.

## References

* H. Bruggesser, P. Mani, *Shellable decompositions of cells and spheres*, Math. Scand. 29 (1971),
  197–205.
* G. M. Ziegler, *Lectures on Polytopes*, Section 8.2.
-/

@[expose] public section

open Set Convex TopComb.CellShelling Filter Topology

namespace TopComb.Polytopes

/-- A list in which no element with the property `p` stands after one without it consists of the
elements with `p` followed by the others. -/
theorem _root_.List.exists_append_of_pairwise {α : Type*} {p : α → Prop} {l : List α}
    (h : l.Pairwise fun a b => p b → p a) :
    ∃ u v, l = u ++ v ∧ (∀ a ∈ u, p a) ∧ ∀ a ∈ v, ¬p a := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases ha : p a
    · obtain ⟨u, v, rfl, hu, hv⟩ := ih h2
      exact ⟨a :: u, v, rfl, by simpa [ha] using hu, hv⟩
    · refine ⟨[], a :: l, rfl, by simp, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [ha, fun hpb => ha (h1 b hb hpb)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {x₀ c : E}

/-- A choice of normalized functionals for all facets. -/
theorem exists_forall_isNormalizedAt (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P) :
    ∃ h : FaceLattice P → StrongDual ℝ E, ∀ H, H ⋖ ⊤ → IsNormalizedAt P x₀ H.1 (h H) := by
  have hex : ∀ F : FaceLattice P, ∃ f, F ⋖ ⊤ → IsNormalizedAt P x₀ F.1 f := fun F => by
    by_cases hF : F ⋖ ⊤
    · obtain ⟨f, hf⟩ := exists_isNormalizedAt hP hx₀ hF
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (hF h).elim⟩
  choose h hh using hex
  exact ⟨h, hh⟩

/-- **Line shellings in general position.** Let `x₀` be a relative interior point of the polytope
`P` and `c` a direction of its affine hull. Every neighbourhood of `c` contains a direction with a
line shelling in which the values at `c` of the normalized functionals of the facets are weakly
decreasing. -/
theorem exists_isLineShelling (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    (hc : c ∈ (affineSpan ℝ P).direction) {U : Set E} (hU : U ∈ 𝓝 c) :
    ∃ c' ∈ U, c' ∈ (affineSpan ℝ P).direction ∧ ∃ l, IsLineShelling P x₀ c' l ∧
      l.Pairwise fun F G => ∀ f g : StrongDual ℝ E,
        IsNormalizedAt P x₀ F.1 f → IsNormalizedAt P x₀ G.1 g → g c ≤ f c := by
  classical
  have := Fact.mk hP
  have hxa : x₀ ∈ affineSpan ℝ P := subset_affineSpan ℝ P (intrinsicInterior_subset hx₀)
  obtain ⟨h, hh⟩ := exists_forall_isNormalizedAt hP hx₀
  -- a direction in which the functionals of different facets have different values
  obtain ⟨d, hd, hdne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (affineSpan ℝ P).direction
    (ι := {p : FaceLattice P × FaceLattice P // p.1 ⋖ ⊤ ∧ p.2 ⋖ ⊤ ∧ p.1 ≠ p.2})
    (f := fun p => (h p.1.1 - h p.1.2).toLinearMap) (by
      rintro ⟨⟨F, G⟩, hF, hG, hne⟩
      by_contra! hcon
      refine hne (Subtype.ext ?_)
      rw [(hh F hF).2, (hh G hG).2]
      ext x
      refine and_congr_right fun hx => ?_
      have h1 : h F (x - x₀) - h G (x - x₀) = 0 :=
        hcon _ (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hx) hxa)
      rw [sub_eq_zero.1 h1])
  -- for small `s > 0` the values at `c + s • d` are different and refine those at `c`
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ F G : FaceLattice P, F ⋖ ⊤ → G ⋖ ⊤ → F ≠ G →
      h F (c + s • d) ≠ h G (c + s • d) ∧ (h G c < h F c → h G (c + s • d) < h F (c + s • d)) := by
    refine eventually_all.2 fun F => eventually_all.2 fun G => ?_
    by_cases hFG : F ⋖ ⊤ ∧ G ⋖ ⊤ ∧ F ≠ G
    swap
    · exact Eventually.of_forall fun s h1 h2 h3 => (hFG ⟨h1, h2, h3⟩).elim
    have hd0 : h F d - h G d ≠ 0 := hdne ⟨(F, G), hFG⟩
    have hF : ContinuousAt (fun s : ℝ => h F (c + s • d)) 0 := by fun_prop
    have hG : ContinuousAt (fun s : ℝ => h G (c + s • d)) 0 := by fun_prop
    rcases lt_trichotomy (h G c) (h F c) with h1 | h1 | h1
    · filter_upwards [(hG.eventually_lt hF (by simpa using h1)).filter_mono nhdsWithin_le_nhds]
        with s hs _ _ _
      exact ⟨hs.ne', fun _ => hs⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs _ _ _
      refine ⟨fun h2 => ?_, fun h2 => (h2.ne h1).elim⟩
      rw [map_add, map_add, map_smul, map_smul, h1, add_right_inj, smul_eq_mul, smul_eq_mul] at h2
      exact hd0 (sub_eq_zero.2 (mul_left_cancel₀ (ne_of_gt hs) h2))
    · filter_upwards [(hF.eventually_lt hG (by simpa using h1)).filter_mono nhdsWithin_le_nhds]
        with s hs _ _ _
      exact ⟨hs.ne, fun h2 => (h2.not_gt h1).elim⟩
  have hcont : Tendsto (fun s : ℝ => c + s • d) (𝓝 0) (𝓝 c) := by
    have h1 : Continuous fun s : ℝ => c + s • d := by fun_prop
    exact h1.tendsto' 0 c (by simp)
  obtain ⟨s, hs, hsU⟩ := (hev.and ((hcont.eventually hU).filter_mono nhdsWithin_le_nhds)).exists
  have hc' : c + s • d ∈ (affineSpan ℝ P).direction := add_mem hc (Submodule.smul_mem _ s hd)
  refine ⟨c + s • d, hsU, hc', ?_⟩
  -- sort the facets
  have hfin : {F : FaceLattice P | F ⋖ ⊤}.Finite := toFinite _
  let le : FaceLattice P → FaceLattice P → Bool := fun F G =>
    decide (h G (c + s • d) ≤ h F (c + s • d))
  let l := hfin.toFinset.toList.mergeSort le
  have hperm : l.Perm hfin.toFinset.toList := List.mergeSort_perm _ _
  have hnd : l.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hmem : ∀ F, F ∈ l ↔ F ⋖ ⊤ := fun F => by
    rw [hperm.mem_iff, Finset.mem_toList, Finite.mem_toFinset, mem_ofPred_eq]
  have hsort : l.Pairwise fun F G => le F G := List.pairwise_mergeSort
    (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at *; exact hbc.trans hab)
    (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  have hlt : l.Pairwise fun F G => F ⋖ ⊤ ∧ G ⋖ ⊤ ∧ F ≠ G ∧
      h G (c + s • d) < h F (c + s • d) := by
    refine (hsort.and hnd).imp_of_mem fun {F G} hF hG hFG => ?_
    have h1 : h G (c + s • d) ≤ h F (c + s • d) := by simpa [le] using hFG.1
    have hF' := (hmem F).1 hF
    have hG' := (hmem G).1 hG
    exact ⟨hF', hG', hFG.2, h1.lt_of_ne (hs F G hF' hG' hFG.2).1.symm⟩
  refine ⟨l, ⟨hnd, hmem, hlt.imp ?_⟩, hlt.imp ?_⟩
  · rintro F G ⟨hF, hG, -, h1⟩ f g hf hg
    rwa [hf.apply_eq hP hxa hF (hh F hF) hc', hg.apply_eq hP hxa hG (hh G hG) hc']
  · rintro F G ⟨hF, hG, hne, h1⟩ f g hf hg
    rw [hf.apply_eq hP hxa hF (hh F hF) hc, hg.apply_eq hP hxa hG (hh G hG) hc]
    exact not_lt.1 fun h2 => h1.not_gt ((hs G F hG hF hne.symm).2 h2)

/-- **The facets with large values first.** Close to `c` there is a direction with a line shelling
that begins with the facets whose normalized functionals have a value greater than `t` at `c`. -/
theorem exists_isLineShelling_append (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    (hc : c ∈ (affineSpan ℝ P).direction) {U : Set E} (hU : U ∈ 𝓝 c) (t : ℝ) :
    ∃ c' ∈ U, c' ∈ (affineSpan ℝ P).direction ∧ ∃ u v, IsLineShelling P x₀ c' (u ++ v) ∧
      ∀ F, F ∈ u ↔ F ⋖ ⊤ ∧ ∃ f, IsNormalizedAt P x₀ F.1 f ∧ t < f c := by
  obtain ⟨c', hcU, hc', l, hl, hord⟩ := exists_isLineShelling hP hx₀ hc hU
  obtain ⟨u, v, rfl, hu, hv⟩ := List.exists_append_of_pairwise
    (p := fun F : FaceLattice P => ∃ f, IsNormalizedAt P x₀ F.1 f ∧ t < f c)
    (hord.imp_of_mem fun {F G} hF _ hFG ⟨g, hg, hgt⟩ => by
      obtain ⟨f, hf⟩ := exists_isNormalizedAt hP hx₀ ((hl.2.1 F).1 hF)
      exact ⟨f, hf, hgt.trans_le (hFG f g hf hg)⟩)
  refine ⟨c', hcU, hc', u, v, hl, fun F => ⟨fun hF => ⟨(hl.2.1 F).1 (by simp [hF]), hu F hF⟩, ?_⟩⟩
  rintro ⟨hF, hf⟩
  exact (List.mem_append.1 ((hl.2.1 F).2 hF)).resolve_right fun h => hv F h hf

/-- **The visible facets first.** For a point `q` of the affine hull of `P` there is a line shelling
that begins with the facets whose inequalities are violated by `q`. The line passes through the
given relative interior point `x₀`, and its direction is arbitrarily close to `q - x₀`. -/
theorem exists_isLineShelling_beyond (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    {q : E} (hq : q ∈ affineSpan ℝ P) {U : Set E} (hU : U ∈ 𝓝 (q - x₀)) :
    ∃ c' ∈ U, c' ∈ (affineSpan ℝ P).direction ∧ ∃ u v, IsLineShelling P x₀ c' (u ++ v) ∧
      ∀ F, F ∈ u ↔ F ⋖ ⊤ ∧ ∃ f, IsNormalizedAt P x₀ F.1 f ∧ 1 < f (q - x₀) :=
  exists_isLineShelling_append hP hx₀ (AffineSubspace.vsub_mem_direction hq
    (subset_affineSpan ℝ P (intrinsicInterior_subset hx₀))) hU 1

/-- The facets with a positive value at `c` first: these are the facets that are visible from the
point at infinity in the direction `c`. -/
theorem exists_isShelling_direction (hP : IsPolytope P) (hc : c ∈ (affineSpan ℝ P).direction) :
    ∃ u v : List (FaceLattice P), IsShelling (Iio ⊤) (u ++ v) ∧ ∀ F, F ∈ u ↔ F ⋖ ⊤ ∧
      ∃ (f : StrongDual ℝ E) (b : ℝ), (∀ x ∈ P, f x ≤ b) ∧ F.1 = {x ∈ P | f x = b} ∧ 0 < f c := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · have hc0 : c = 0 := by simpa using hc
    obtain ⟨l, hl⟩ := isShellable_boundary_polytope hP
    refine ⟨[], l, hl, fun F => iff_of_false List.not_mem_nil ?_⟩
    rintro ⟨-, f, b, -, -, h⟩
    simp [hc0] at h
  obtain ⟨x₀, hx₀⟩ := hne.intrinsicInterior hP.convex
  have hxa := subset_affineSpan ℝ P (intrinsicInterior_subset hx₀)
  obtain ⟨c', -, hc', u, v, hl, hu⟩ := exists_isLineShelling_append hP hx₀ hc univ_mem 0
  refine ⟨u, v, hl.isShelling hP hx₀ hc', fun F => (hu F).trans (and_congr_right fun hF => ?_)⟩
  constructor
  · rintro ⟨f, hf, h0⟩
    refine ⟨f, f x₀ + 1, fun x hx => ?_, ?_, h0⟩
    · have := hf.1 x hx
      rw [map_sub] at this
      linarith
    · rw [hf.2]
      ext x
      rw [mem_ofPred_eq, map_sub, sub_eq_iff_eq_add']
      rfl
  · rintro ⟨f, b, hle, heq, h0⟩
    have hlt : f x₀ < b := (hle x₀ (intrinsicInterior_subset hx₀)).lt_of_ne fun h => by
      have h1 := forall_eq_of_mem_intrinsicInterior hP (isFace_self P) hx₀ hle h
      exact hF.ne (Subtype.ext (heq.trans (Subset.antisymm (fun x hx => hx.1)
        fun x hx => ⟨hx, h1 x hx⟩)))
    have hpos := sub_pos.2 hlt
    refine ⟨(b - f x₀)⁻¹ • f, ⟨fun x hx => ?_, ?_⟩, ?_⟩
    · change (b - f x₀)⁻¹ * f (x - x₀) ≤ 1
      rw [inv_mul_le_iff₀ hpos, map_sub, mul_one]
      linarith [hle x hx]
    · rw [heq]
      ext x
      refine and_congr_right fun _ => ?_
      change _ ↔ (b - f x₀)⁻¹ * f (x - x₀) = 1
      rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', map_sub, mul_one]
      exact ⟨fun h => by rw [h], fun h => by linarith⟩
    · exact mul_pos (inv_pos.2 hpos) h0

/-! ### Prescribed faces -/

omit [FiniteDimensional ℝ E] in
theorem IsNormalizedAt.apply_eq_one_iff {F : Set E}
    {f : StrongDual ℝ E} (hf : IsNormalizedAt P x₀ F f) {x : E} (hx : x ∈ P) :
    f (x - x₀) = 1 ↔ x ∈ F := by
  rw [hf.2]
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

/-- A facet contains a relative interior point of a face if and only if it contains the face. -/
theorem mem_iff_le_of_mem_intrinsicInterior (hP : IsPolytope P) {F G : FaceLattice P} {y : E}
    (hy : y ∈ intrinsicInterior ℝ G.1) : y ∈ F.1 ↔ G ≤ F := by
  refine ⟨fun h => ?_, fun h => h (intrinsicInterior_subset hy)⟩
  obtain ⟨l, b, hl, hF⟩ := exists_functional_of_isFace F.2 ⟨y, h⟩
  have h1 := forall_eq_of_mem_intrinsicInterior hP G.2 hy hl (hF.le h).2
  exact fun x hx => hF.ge ⟨G.2.subset hx, h1 x hx⟩

/-- **The star of a face first.** For a nonempty face `G` of `P` there is a line shelling through
any given relative interior point of `P` that begins with the facets that contain `G`. The direction
is arbitrarily close to `y - x₀` for a given relative interior point `y` of `G`. -/
theorem exists_isLineShelling_face_first (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    {G : FaceLattice P} {y : E} (hy : y ∈ intrinsicInterior ℝ G.1) {U : Set E}
    (hU : U ∈ 𝓝 (y - x₀)) :
    ∃ c' ∈ U, c' ∈ (affineSpan ℝ P).direction ∧ ∃ u v, IsLineShelling P x₀ c' (u ++ v) ∧
      ∀ F, F ∈ u ↔ F ⋖ ⊤ ∧ G ≤ F := by
  have hyP := G.2.subset (intrinsicInterior_subset hy)
  obtain ⟨c', hcU, hc', l, hl, hord⟩ := exists_isLineShelling hP hx₀
    (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hyP)
      (subset_affineSpan ℝ P (intrinsicInterior_subset hx₀))) hU
  obtain ⟨u, v, rfl, hu, hv⟩ := List.exists_append_of_pairwise (p := fun F => G ≤ F)
    (hord.imp_of_mem fun {F F'} hF hF' hFF hGF => by
      obtain ⟨f, hf⟩ := exists_isNormalizedAt hP hx₀ ((hl.2.1 F).1 hF)
      obtain ⟨g, hg⟩ := exists_isNormalizedAt hP hx₀ ((hl.2.1 F').1 hF')
      rw [← mem_iff_le_of_mem_intrinsicInterior hP hy] at hGF ⊢
      rw [← hf.apply_eq_one_iff hyP]
      exact (hf.1 y hyP).antisymm (((hg.apply_eq_one_iff hyP).2 hGF).ge.trans (hFF f g hf hg)))
  refine ⟨c', hcU, hc', u, v, hl, fun F => ⟨fun hF => ⟨(hl.2.1 F).1 (by simp [hF]), hu F hF⟩, ?_⟩⟩
  rintro ⟨hF, hf⟩
  exact (List.mem_append.1 ((hl.2.1 F).2 hF)).resolve_right fun h => hv F h hf

/-- If no facet contains the two nonempty faces `G` and `G'`, then the midpoint of relative interior
points of `G` and `G'` is a relative interior point of `P`. -/
theorem midpoint_mem_intrinsicInterior (hP : IsPolytope P) {G G' : FaceLattice P}
    (hGG : ∀ F, F ⋖ ⊤ → G ≤ F → ¬ G' ≤ F) {y y' : E} (hy : y ∈ intrinsicInterior ℝ G.1)
    (hy' : y' ∈ intrinsicInterior ℝ G'.1) : midpoint ℝ y y' ∈ intrinsicInterior ℝ P := by
  have := Fact.mk hP
  have hyP := G.2.subset (intrinsicInterior_subset hy)
  have hyP' := G'.2.subset (intrinsicInterior_subset hy')
  have hm : midpoint ℝ y y' ∈ P := hP.convex.midpoint_mem hyP hyP'
  have htfae := (tfae_mem_intrinsicInterior hP hm rfl).out 2 1
  refine htfae.1 fun F hF hmF => ?_
  by_contra hne
  obtain ⟨H, hFH, hH⟩ := exists_le_covBy_of_finite (y := (⟨F, hF⟩ : FaceLattice P)) (x := ⊤)
    (lt_top_iff_ne_top.2 fun h => hne (congrArg Subtype.val h))
  have hmH : midpoint ℝ y y' ∈ H.1 := hFH hmF
  obtain ⟨l, b, hl, hHl⟩ := exists_functional_of_isFace H.2 ⟨_, hmH⟩
  have h1 := (hHl.le hmH).2
  have h2 : l (midpoint ℝ y y') = (l y + l y') / 2 := by
    rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
    ring
  rw [h2] at h1
  have h3 := hl y hyP
  have h4 := hl y' hyP'
  exact hGG H hH ((mem_iff_le_of_mem_intrinsicInterior hP hy).1 (hHl.ge ⟨hyP, by linarith⟩))
    ((mem_iff_le_of_mem_intrinsicInterior hP hy').1 (hHl.ge ⟨hyP', by linarith⟩))

/-- **Prescribed beginning and end.** Let `G` and `G'` be nonempty faces of the polytope `P` such
that no facet contains both, and let `y` and `y'` be relative interior points of them. Then there is
a line shelling that begins with the facets that contain `G` and ends with the facets that contain
`G'`. The line passes through the midpoint of `y` and `y'`, and its direction is arbitrarily close
to `y - y'`. -/
theorem exists_isLineShelling_faces (hP : IsPolytope P) {G G' : FaceLattice P}
    (hGG : ∀ F, F ⋖ ⊤ → G ≤ F → ¬ G' ≤ F) {y y' : E} (hy : y ∈ intrinsicInterior ℝ G.1)
    (hy' : y' ∈ intrinsicInterior ℝ G'.1) {U : Set E} (hU : U ∈ 𝓝 (y - midpoint ℝ y y')) :
    ∃ c' ∈ U, c' ∈ (affineSpan ℝ P).direction ∧ ∃ u m v,
      IsLineShelling P (midpoint ℝ y y') c' (u ++ m ++ v) ∧
      (∀ F, F ∈ u ↔ F ⋖ ⊤ ∧ G ≤ F) ∧ ∀ F, F ∈ v ↔ F ⋖ ⊤ ∧ G' ≤ F := by
  have hx₀ := midpoint_mem_intrinsicInterior hP hGG hy hy'
  have hyP := G.2.subset (intrinsicInterior_subset hy)
  have hyP' := G'.2.subset (intrinsicInterior_subset hy')
  have hyy : y - midpoint ℝ y y' = -(y' - midpoint ℝ y y') := by
    rw [neg_sub, left_sub_midpoint, midpoint_sub_right]
  obtain ⟨c', hcU, hc', l, hl, hord⟩ := exists_isLineShelling hP hx₀
    (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hyP)
      (subset_affineSpan ℝ P (intrinsicInterior_subset hx₀))) hU
  have hex : ∀ F ∈ l, ∃ f, IsNormalizedAt P (midpoint ℝ y y') F.1 f := fun F hF =>
    exists_isNormalizedAt hP hx₀ ((hl.2.1 F).1 hF)
  -- the facets that contain `G'` are at the end
  obtain ⟨w, v, rfl, hw, hv⟩ := List.exists_append_of_pairwise (p := fun F => ¬ G' ≤ F)
    (hord.imp_of_mem fun {F F'} hF hF' hFF hGF hGF' => hGF (by
      obtain ⟨f, hf⟩ := hex F hF
      obtain ⟨g, hg⟩ := hex F' hF'
      rw [← mem_iff_le_of_mem_intrinsicInterior hP hy'] at hGF' ⊢
      rw [← hg.apply_eq_one_iff hyP']
      have h1 : g (y - midpoint ℝ y y') ≤ f (y - midpoint ℝ y y') := hFF f g hf hg
      rw [hyy, map_neg, map_neg, (hf.apply_eq_one_iff hyP').2 hGF'] at h1
      exact (hg.1 y' hyP').antisymm (by linarith)))
  -- the facets that contain `G` are at the beginning
  obtain ⟨u, m, rfl, hu, hm⟩ := List.exists_append_of_pairwise (p := fun F => G ≤ F)
    ((List.pairwise_append.1 hord).1.imp_of_mem fun {F F'} hF hF' hFF hGF => by
      obtain ⟨f, hf⟩ := hex F (List.mem_append_left _ hF)
      obtain ⟨g, hg⟩ := hex F' (List.mem_append_left _ hF')
      rw [← mem_iff_le_of_mem_intrinsicInterior hP hy] at hGF ⊢
      rw [← hf.apply_eq_one_iff hyP]
      exact (hf.1 y hyP).antisymm (((hg.apply_eq_one_iff hyP).2 hGF).ge.trans (hFF f g hf hg)))
  refine ⟨c', hcU, hc', u, m, v, hl,
    fun F => ⟨fun hF => ⟨(hl.2.1 F).1 (by simp [hF]), hu F hF⟩, ?_⟩,
    fun F => ⟨fun hF => ⟨(hl.2.1 F).1 (by simp [hF]), not_not.1 (hv F hF)⟩, ?_⟩⟩
  · rintro ⟨hF, hGF⟩
    rcases List.mem_append.1 ((hl.2.1 F).2 hF) with h | h
    · exact (List.mem_append.1 h).resolve_right fun h' => hm F h' hGF
    · exact (hGG F hF hGF (not_not.1 (hv F h))).elim
  · rintro ⟨hF, hGF⟩
    exact (List.mem_append.1 ((hl.2.1 F).2 hF)).resolve_left fun h => hw F h hGF

/-- **Prescribed first and last facet** (G. M. Ziegler, *Lectures on Polytopes*, Corollary 8.13).
For two different facets `F` and `F'` of a polytope of dimension at least one there is a line
shelling that begins with `F` and ends with `F'`. -/
theorem exists_isLineShelling_first_last (hP : IsPolytope P) {F F' : FaceLattice P} (hF : F ⋖ ⊤)
    (hF' : F' ⋖ ⊤) (hne : F ≠ F') :
    ∃ x₀ ∈ intrinsicInterior ℝ P, ∃ c ∈ (affineSpan ℝ P).direction, ∃ m,
      IsLineShelling P x₀ c (F :: m ++ [F']) := by
  have hPne : P.Nonempty := by
    by_contra hE
    exact hF.ne (Subtype.ext (F.2.subset.antisymm fun x hx => (hE ⟨x, hx⟩).elim))
  -- the empty face is a coatom only for a point, which has no other coatom
  have hnonempty : ∀ {H H' : FaceLattice P}, H ⋖ ⊤ → H' ⋖ ⊤ → H ≠ H' → H.1.Nonempty := by
    intro H H' hH hH' hHH
    by_contra hE
    have h1 : H ≤ H' := fun x hx => (hE ⟨x, hx⟩).elim
    exact hHH ((hH.eq_or_eq h1 hH'.le).resolve_right hH'.ne).symm
  have huniq : ∀ {H H' : FaceLattice P}, H ⋖ ⊤ → H' ⋖ ⊤ → H ≤ H' → H' = H := fun hH hH' h =>
    (hH.eq_or_eq h hH'.le).resolve_right hH'.ne
  obtain ⟨y, hy⟩ := (hnonempty hF hF' hne).intrinsicInterior (F.2.convex hP.convex)
  obtain ⟨y', hy'⟩ := (hnonempty hF' hF hne.symm).intrinsicInterior (F'.2.convex hP.convex)
  have hGG : ∀ H, H ⋖ ⊤ → F ≤ H → ¬ F' ≤ H := fun H hH h h' =>
    hne ((huniq hF hH h).symm.trans (huniq hF' hH h'))
  obtain ⟨c, -, hc, u, m, v, hl, hu, hv⟩ := exists_isLineShelling_faces hP hGG hy hy' univ_mem
  have hsing : ∀ {w : List (FaceLattice P)} {H}, w.Nodup → H ⋖ ⊤ →
      (∀ K, K ∈ w ↔ K ⋖ ⊤ ∧ H ≤ K) → w = [H] := fun {w H} hw hH h =>
    List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hw (List.nodup_singleton H)).2 fun K => by
      rw [h, List.mem_singleton]
      exact ⟨fun h' => huniq hH h'.1 h'.2, by rintro rfl; exact ⟨hH, le_rfl⟩⟩)
  have h1 := List.nodup_append.1 hl.1
  rw [hsing (List.nodup_append.1 h1.1).1 hF hu, hsing h1.2.1 hF' hv] at hl
  exact ⟨_, midpoint_mem_intrinsicInterior hP hGG hy hy', c, hc, m, hl⟩

/-! ### The corresponding shellings -/

/-- For two different facets of a polytope there is a shelling of the boundary complex that begins
with the first and ends with the second. -/
theorem exists_isShelling_first_last (hP : IsPolytope P) {F F' : FaceLattice P} (hF : F ⋖ ⊤)
    (hF' : F' ⋖ ⊤) (hne : F ≠ F') :
    ∃ m : List (FaceLattice P), IsShelling (Iio ⊤) (F :: m ++ [F']) := by
  obtain ⟨x₀, hx₀, c, hc, m, h⟩ := exists_isLineShelling_first_last hP hF hF' hne
  exact ⟨m, h.isShelling hP hx₀ hc⟩

/-- For nonempty faces `G` and `G'` that are not contained in a common facet, the boundary complex
has a shelling that begins with the facets that contain `G` and ends with those that contain
`G'`. -/
theorem exists_isShelling_faces (hP : IsPolytope P) {G G' : FaceLattice P} (hG : G.1.Nonempty)
    (hG' : G'.1.Nonempty) (hGG : ∀ F, F ⋖ ⊤ → G ≤ F → ¬ G' ≤ F) :
    ∃ u m v : List (FaceLattice P), IsShelling (Iio ⊤) (u ++ m ++ v) ∧
      (∀ F, F ∈ u ↔ F ⋖ ⊤ ∧ G ≤ F) ∧ ∀ F, F ∈ v ↔ F ⋖ ⊤ ∧ G' ≤ F := by
  obtain ⟨y, hy⟩ := hG.intrinsicInterior (G.2.convex hP.convex)
  obtain ⟨y', hy'⟩ := hG'.intrinsicInterior (G'.2.convex hP.convex)
  obtain ⟨c, -, hc, u, m, v, hl, hu, hv⟩ := exists_isLineShelling_faces hP hGG hy hy' univ_mem
  exact ⟨u, m, v, hl.isShelling hP (midpoint_mem_intrinsicInterior hP hGG hy hy') hc, hu, hv⟩

/-- For every face `G` of a polytope the boundary complex has a shelling that begins with the facets
that contain `G`. -/
theorem exists_isShelling_face_first (hP : IsPolytope P) (G : FaceLattice P) :
    ∃ u v : List (FaceLattice P), IsShelling (Iio ⊤) (u ++ v) ∧ ∀ F, F ∈ u ↔ F ⋖ ⊤ ∧ G ≤ F := by
  rcases G.1.eq_empty_or_nonempty with hE | hG
  · obtain ⟨l, hl⟩ := isShellable_boundary_polytope hP
    refine ⟨l, [], by rwa [List.append_nil], fun F => ?_⟩
    refine hl.mem_iff_covBy.trans (and_iff_left fun x hx => ?_).symm
    rw [hE] at hx
    exact hx.elim
  · obtain ⟨y, hy⟩ := hG.intrinsicInterior (G.2.convex hP.convex)
    obtain ⟨x₀, hx₀⟩ := (hG.mono G.2.subset).intrinsicInterior hP.convex
    obtain ⟨c, -, hc, u, v, hl, hu⟩ := exists_isLineShelling_face_first hP hx₀ hy univ_mem
    exact ⟨u, v, hl.isShelling hP hx₀ hc, hu⟩

/-- For every face `G` of a polytope the boundary complex has a shelling that ends with the facets
that contain `G`. -/
theorem exists_isShelling_face_last (hP : IsPolytope P) (G : FaceLattice P) :
    ∃ u v : List (FaceLattice P), IsShelling (Iio ⊤) (u ++ v) ∧ ∀ F, F ∈ v ↔ F ⋖ ⊤ ∧ G ≤ F := by
  have := Fact.mk hP
  obtain ⟨u, v, h, hu⟩ := exists_isShelling_face_first hP G
  refine ⟨v.reverse, u.reverse, ?_, fun F => List.mem_reverse.trans (hu F)⟩
  rw [← List.reverse_append]
  exact h.reverse (isEulerianRank_faceRank hP)

end TopComb.Polytopes
