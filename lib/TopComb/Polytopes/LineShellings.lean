module

public import TopComb.Polytopes.PartialShellings
public import TopComb.Polytopes.NormalizedFunctionals

/-!
# Line shellings of polytopes

Let `x₀` be a relative interior point of a polytope `P`. For every facet `F` there is a functional
`f` with `f (x - x₀) ≤ 1` on `P` and equality exactly on `F`; the functionals of the facets are the
vertices of the polar polytope with respect to `x₀`. A line through `x₀` in the direction `c` meets
the affine hull of `F` in the point `x₀ + (f c)⁻¹ • c`. A point that starts in `x₀` and moves in the
direction `c`, passes through infinity and comes back from the other side therefore meets the
hyperplanes of the facets in the order of decreasing values `f c`: first the facets with `f c > 0`,
then at infinity a facet with `f c = 0` and then those with `f c < 0`.

* `TopComb.Polytopes.IsLineShelling P x₀ c l`: the list `l` contains all facets of `P`, ordered by
  strictly decreasing values `f c`.
* `TopComb.Polytopes.IsLineShelling.isShelling`: **line shellings are shellings** (H. Bruggesser and
  P. Mani, 1971), for polytopes of any dimension in a space of any finite dimension, and also for
  lines that are parallel to a facet.
* `TopComb.Polytopes.IsLineShelling.reverse`: the line in the opposite direction gives the list in
  the reversed order.

The existence of line shellings with prescribed properties is in
`TopComb.Polytopes.LineShellingExistence`.

## Implementation notes

In the face lattice the facets are the elements `F ⋖ ⊤`. For a polytope that consists of one point
this is the empty face.

## References

* H. Bruggesser, P. Mani, *Shellable decompositions of cells and spheres*, Math. Scand. 29 (1971),
  197–205.
* G. M. Ziegler, *Lectures on Polytopes*, Section 8.2.
-/

@[expose] public section

open Set Convex TopComb.CellShelling Filter Topology

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x₀ c x y : E}

/-- **Line shellings.** The list `l` contains every facet of `P` exactly once, and the facets are
ordered by strictly decreasing values `f c`, where `f` is the normalized functional of a facet with
respect to `x₀`. This is the order in which a point that moves along the line `x₀ + t • c`, from
`t = 0` through infinity back to `t = 0`, meets the affine hulls of the facets. -/
def IsLineShelling (P : Set E) (x₀ c : E) (l : List (FaceLattice P)) : Prop :=
  l.Nodup ∧ (∀ F, F ∈ l ↔ F ⋖ ⊤) ∧ l.Pairwise fun F G => ∀ f g : StrongDual ℝ E,
    IsNormalizedAt P x₀ F.1 f → IsNormalizedAt P x₀ G.1 g → g c < f c

/-- The line in the opposite direction gives the reversed order. -/
theorem IsLineShelling.reverse {l : List (FaceLattice P)} (h : IsLineShelling P x₀ c l) :
    IsLineShelling P x₀ (-c) l.reverse := by
  refine ⟨List.nodup_reverse.2 h.1, fun F => List.mem_reverse.trans (h.2.1 F),
    List.pairwise_reverse.2 (h.2.2.imp fun {F G} hFG g f hg hf => ?_)⟩
  have := hFG f g hf hg
  simpa using this

theorem isLineShelling_neg_reverse_iff {l : List (FaceLattice P)} :
    IsLineShelling P x₀ (-c) l.reverse ↔ IsLineShelling P x₀ c l :=
  ⟨fun h => by simpa using h.reverse, IsLineShelling.reverse⟩

variable [FiniteDimensional ℝ E]

/-! ### The cone over a facet -/

/-- **A facet is described by its ridges.** Let `F` be a facet of `P` and `q` a point of its affine
hull. If `q` satisfies the inequality of a facet `H G ≠ F` of `P` with `G ≤ H G` for every facet `G`
of `F`, then `q` lies in `F`. -/
private theorem mem_of_ridges (hP : IsPolytope P) {F : FaceLattice P} (hF : F ⋖ ⊤)
    (hFne : F.1.Nonempty) (hq : x ∈ affineSpan ℝ F.1) (h : ∀ G, G ⋖ F → ∃ (H : FaceLattice P)
      (f : StrongDual ℝ E), H ⋖ ⊤ ∧ H ≠ F ∧ G ≤ H ∧ IsNormalizedAt P x₀ H.1 f ∧ f (x - x₀) ≤ 1) :
    x ∈ F.1 := by
  have hFP := hP.of_isFace F.2
  have hc := isCompactPolyhedron_iff_nonempty_and_isPolytope.2 ⟨hFne, hFP⟩
  have hex : ∀ G : {G // IsFacet F.1 G}, ∃ f : StrongDual ℝ E, (∀ y ∈ F.1, f (y - x₀) ≤ 1) ∧
      G.1 = {y ∈ F.1 | f (y - x₀) = 1} ∧ f (x - x₀) ≤ 1 := by
    rintro ⟨G, hG⟩
    have hGF : (⟨G, F.2.trans hP hG.1⟩ : FaceLattice P) ⋖ F := by
      refine (covBy_iff_faceRank hP).2 ⟨hG.1.subset, ?_⟩
      rw [faceRank_of_nonempty hFne, faceRank_of_nonempty hG.2.1]
      have := hG.2.2.2
      omega
    obtain ⟨H, f, hH, hHF, hGH, hf, hfx⟩ := h _ hGF
    refine ⟨f, fun y hy => hf.1 y (F.2.subset hy), Subset.antisymm (fun y hy => ?_) ?_, hfx⟩
    · exact ⟨hG.1.subset hy, (hf.2.le (hGH hy)).2⟩
    · -- the intersection of `F` and `H` is `G`
      have := Fact.mk hP
      have h1 : F ⊓ H < F := inf_le_left.lt_of_ne fun h1 =>
        hHF ((hF.eq_or_eq (inf_eq_left.1 h1) hH.le).resolve_right hH.ne)
      have h2 := (hGF.eq_or_eq (le_inf hGF.le hGH) h1.le).resolve_right h1.ne
      have h3 : G = F.1 ∩ H.1 := (congrArg Subtype.val h2).symm
      rintro y ⟨hy, hy1⟩
      exact h3.ge ⟨hy, hf.2.ge ⟨F.2.subset hy, hy1⟩⟩
  choose f hle heq hfx using hex
  rw [eq_setOf_facet_inequalities hc.isConvexPolyhedron (h := fun G => shiftedFunctional x₀ (f G))
    (fun G y hy => by rw [shiftedFunctional_apply]; linarith [hle G y hy])
    (fun G => (heq G).trans (by ext y; simp [shiftedFunctional_apply, sub_eq_zero]))]
  exact ⟨hq, fun G => by rw [shiftedFunctional_apply]; linarith [hfx G]⟩

/-- **The cone over a facet.** Let `f` be the normalized functional of a facet `F` and let `v` be a
direction. If `h v ≤ f v` for the normalized functionals `h` of the facets that meet `F` in a facet
of `F`, then `h v ≤ f v` for all facets of `P`. -/
private theorem le_of_ridges (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    {h : FaceLattice P → StrongDual ℝ E} (hh : ∀ H, H ⋖ ⊤ → IsNormalizedAt P x₀ H.1 (h H))
    {F : FaceLattice P} (hF : F ⋖ ⊤) (hFne : F.1.Nonempty) {v : E}
    (hv : v ∈ (affineSpan ℝ P).direction)
    (hr : ∀ G, G ⋖ F → ∀ H, H ⋖ ⊤ → H ≠ F → G ≤ H → h H v ≤ h F v) {H : FaceLattice P}
    (hH : H ⋖ ⊤) : h H v ≤ h F v := by
  have := Fact.mk hP
  have hne : P.Nonempty := ⟨x₀, intrinsicInterior_subset hx₀⟩
  have hxa : x₀ ∈ affineSpan ℝ P := subset_affineSpan ℝ P (intrinsicInterior_subset hx₀)
  have hFf : IsFacet P F.1 := ((isCoatom_iff hP hne).1 (covBy_top_iff.1 hF)).resolve_right
    fun h' => hFne.ne_empty h'.2
  -- every facet of `F` lies in another facet of `P`
  have hother : ∀ G, G ⋖ F → ∃ H, H ⋖ ⊤ ∧ H ≠ F ∧ G ≤ H := fun G hG =>
    let ⟨H, h1, h2, h3⟩ := (isEulerianRank_faceRank hP).exists_covBy_ne hG hF
    ⟨H, h1, h3, h2.le⟩
  -- points of the affine hull of `F`
  have hmem : ∀ w ∈ (affineSpan ℝ P).direction, h F w = 1 →
      (∀ G, G ⋖ F → ∀ H, H ⋖ ⊤ → H ≠ F → G ≤ H → h H w ≤ 1) → x₀ + w ∈ F.1 := by
    intro w hw hFw hw'
    refine mem_of_ridges (x₀ := x₀) hP hF hFne ?_ fun G hG => ?_
    · have := ((hh F hF).add_smul_mem_affineSpan_iff hFf hxa hw inferInstance (t := 1)).2
        (by rw [one_mul, hFw])
      rwa [one_smul] at this
    · obtain ⟨H, h1, h2, h3⟩ := hother G hG
      exact ⟨H, h H, h1, h2, h3, hh H h1, by simpa using hw' G hG H h1 h2 h3⟩
  obtain ⟨y, hy⟩ := hFne.intrinsicInterior (F.2.convex hP.convex)
  have hyF := intrinsicInterior_subset hy
  have hy1 : h F (y - x₀) = 1 := ((hh F hF).2.le hyF).2
  have hyV : y - x₀ ∈ (affineSpan ℝ P).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P (F.2.subset hyF)) hxa
  -- a direction with `h F v = 0` in the cone is zero
  have hzero : ∀ w ∈ (affineSpan ℝ P).direction, h F w = 0 →
      (∀ G, G ⋖ F → ∀ H, H ⋖ ⊤ → H ≠ F → G ≤ H → h H w ≤ 0) → w = 0 := by
    intro w hw hFw hw'
    have hall : ∀ s : ℝ, 0 ≤ s → y + s • w ∈ F.1 := fun s hs => by
      have h1 := hmem (y - x₀ + s • w) (add_mem hyV (Submodule.smul_mem _ s hw))
        (by rw [map_add, map_smul, hy1, hFw]; simp) fun G hG H hH hHF hGH => by
          have h2 := (hh H hH).1 y (F.2.subset hyF)
          have h3 := mul_nonpos_of_nonneg_of_nonpos hs (hw' G hG H hH hHF hGH)
          rw [map_add, map_smul, smul_eq_mul]
          linarith
      rwa [← add_assoc, add_sub_cancel] at h1
    obtain ⟨R, hR⟩ := (hP.of_isFace F.2).isCompact.isBounded.exists_norm_le
    by_contra h0
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 h0
    have hR0 : 0 ≤ R := (norm_nonneg y).trans (hR y hyF)
    have h1 := hR _ (hall ((2 * R + 1) / ‖w‖) (by positivity))
    have h2 : ‖((2 * R + 1) / ‖w‖) • w‖ = 2 * R + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']
    have h3 := norm_sub_le (y + ((2 * R + 1) / ‖w‖) • w) y
    rw [add_sub_cancel_left, h2] at h3
    linarith [hR y hyF]
  rcases lt_trichotomy (h F v) 0 with hneg | h0 | hpos
  · -- the sum of `y - x₀` and a multiple of `v` is zero
    exfalso
    have hs : 0 < -(h F v)⁻¹ := neg_pos.2 (inv_lt_zero.2 hneg)
    have h1 := hzero (y - x₀ + (-(h F v)⁻¹) • v) (add_mem hyV (Submodule.smul_mem _ _ hv))
      (by rw [map_add, map_smul, hy1, smul_eq_mul, neg_mul, inv_mul_cancel₀ hneg.ne]; ring)
      fun G hG H hH hHF hGH => by
        have h2 := (hh H hH).1 y (F.2.subset hyF)
        have h3 := mul_le_mul_of_nonneg_left (hr G hG H hH hHF hGH) hs.le
        rw [neg_mul, neg_mul, inv_mul_cancel₀ hneg.ne] at h3
        rw [map_add, map_smul, smul_eq_mul, neg_mul]
        linarith
    -- a facet of `F` and another facet of `P` that contains it
    obtain ⟨G, -, hG⟩ := exists_le_covBy_of_finite (y := (⊥ : FaceLattice P)) (x := F)
      (bot_lt_iff_ne_bot.2 (FaceLattice.ne_bot_iff.2 hFne))
    obtain ⟨H, hH, hHF, hGH⟩ := hother G hG
    have h2 := (hh H hH).lt_one_of_mem_intrinsicInterior hP hF hH hHF hy
    have h3 := mul_le_mul_of_nonneg_left (hr G hG H hH hHF hGH) hs.le
    rw [neg_mul, neg_mul, inv_mul_cancel₀ hneg.ne] at h3
    have h4 := congrArg (h H) h1
    rw [map_add, map_smul, smul_eq_mul, neg_mul, map_zero] at h4
    linarith
  · rw [hzero v hv h0 fun G hG H hH hHF hGH => h0 ▸ hr G hG H hH hHF hGH, map_zero, map_zero]
  · have h1 := hmem ((h F v)⁻¹ • v) (Submodule.smul_mem _ _ hv)
      (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']) fun G hG H hH hHF hGH => by
        rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hpos, mul_one]
        exact hr G hG H hH hHF hGH
    have h2 := (hh H hH).1 _ (F.2.subset h1)
    rwa [add_sub_cancel_left, map_smul, smul_eq_mul, inv_mul_le_iff₀ hpos, mul_one] at h2

/-- **The ridge condition of line shellings.** Let `w` be a face of the facet `F` that lies in a
facet `H` with a larger value at `c`. Then there is a facet `G` of `F` that contains `w` and lies in
such a facet. -/
private theorem exists_ridge (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    {h : FaceLattice P → StrongDual ℝ E} (hh : ∀ H, H ⋖ ⊤ → IsNormalizedAt P x₀ H.1 (h H))
    (hc : c ∈ (affineSpan ℝ P).direction) {F H w : FaceLattice P} (hF : F ⋖ ⊤) (hH : H ⋖ ⊤)
    (hFne : F.1.Nonempty) (hwF : w ≤ F) (hwH : w ≤ H) (hlt : h F c < h H c) :
    ∃ G, G ⋖ F ∧ w ≤ G ∧ ∃ H', H' ⋖ ⊤ ∧ G ≤ H' ∧ h F c < h H' c := by
  have := Fact.mk hP
  by_contra! hno
  have hxa : x₀ ∈ affineSpan ℝ P := subset_affineSpan ℝ P (intrinsicInterior_subset hx₀)
  -- a vector at which exactly the facets that contain `w` have the value of `F`
  obtain ⟨v, hv, hv1, hv2⟩ : ∃ v ∈ (affineSpan ℝ P).direction,
      (∀ H, H ⋖ ⊤ → w ≤ H → h H v = h F v) ∧ ∀ H, H ⋖ ⊤ → ¬ w ≤ H → h H v < h F v := by
    rcases w.1.eq_empty_or_nonempty with hw | hw
    · refine ⟨0, zero_mem _, by simp, fun H _ hwH' => (hwH' ?_).elim⟩
      intro x hx
      rw [hw] at hx
      exact hx.elim
    · obtain ⟨y, hy⟩ := hw.intrinsicInterior (w.2.convex hP.convex)
      have hyw := intrinsicInterior_subset hy
      have hyP := w.2.subset hyw
      have hyF : h F (y - x₀) = 1 := ((hh F hF).2.le (hwF hyw)).2
      refine ⟨y - x₀, AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hyP) hxa,
        fun H hH hwH => ?_, fun H hH hwH => ?_⟩
      · rw [hyF]
        exact ((hh H hH).2.le (hwH hyw)).2
      · rw [hyF]
        refine ((hh H hH).1 y hyP).lt_of_ne fun h1 => hwH fun x hx => ?_
        have h2 := forall_eq_of_mem_intrinsicInterior hP w.2 hy (l := h H) (c := h H x₀ + 1)
          (fun x hx => by
            have := (hh H hH).1 x hx
            rw [map_sub] at this
            linarith) (by rw [map_sub] at h1; linarith)
        rw [(hh H hH).2]
        refine ⟨w.2.subset hx, ?_⟩
        rw [map_sub, h2 x hx]
        ring
  -- a small multiple of `c` added to `v`
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ H, H ⋖ ⊤ → ¬ w ≤ H → h H (v + s • c) < h F (v + s • c) := by
    refine eventually_all.2 fun H => ?_
    by_cases hH' : H ⋖ ⊤ ∧ ¬ w ≤ H
    · have h1 : ContinuousAt (fun s : ℝ => h H (v + s • c)) 0 := by fun_prop
      have h2 : ContinuousAt (fun s : ℝ => h F (v + s • c)) 0 := by fun_prop
      exact (h1.eventually_lt h2 (by simpa using hv2 H hH'.1 hH'.2)).mono fun s hs _ _ => hs
    · exact Eventually.of_forall fun s h1 h2 => (hH' ⟨h1, h2⟩).elim
  obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hs0' : (0 : ℝ) < s := hs0
  have h1 := le_of_ridges hP hx₀ hh hF hFne (v := v + s • c)
    (add_mem hv (Submodule.smul_mem _ s hc)) (fun G hG H' hH' hHF' hGH' => ?_) hH
  · rw [map_add, map_add, hv1 H hH hwH, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    have := mul_lt_mul_of_pos_left hlt hs0'
    linarith
  · by_cases hwH' : w ≤ H'
    · by_cases hwG : w ≤ G
      · have h2 := mul_le_mul_of_nonneg_left (hno G hG hwG H' hH' hGH') hs0'.le
        rw [map_add, map_add, hv1 H' hH' hwH', map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linarith
      · -- `F ⊓ H'` is a facet of `F` that contains `w` and `G`
        exfalso
        have h2 : F ⊓ H' < F := inf_le_left.lt_of_ne fun h2 =>
          hHF' ((hF.eq_or_eq (inf_eq_left.1 h2) hH'.le).resolve_right hH'.ne)
        exact hwG ((le_inf hwF hwH').trans
          ((hG.eq_or_eq (le_inf hG.le hGH') h2.le).resolve_right h2.ne).le)
    · exact (hs H' hH' hwH').le

/-! ### Shellings of the boundary of a facet -/

/-- The shelling of the boundary of a face `F` of `P` that begins with the facets of `F` that are
visible from a point `q` of the affine hull of `F`. -/
theorem exists_isShelling_Iio_visible (hP : IsPolytope P) (F : FaceLattice P) {q : E}
    (hq : q ∈ affineSpan ℝ F.1) : ∃ m₁ m₂ : List (FaceLattice P), IsShelling (Iio F) (m₁ ++ m₂) ∧
      ∀ G, G ∈ m₁ ↔ G ⋖ F ∧
        ∃ f : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.1, f x ≤ 0) ∧ (∀ x ∈ G.1, f x = 0) ∧ 0 < f q := by
  obtain ⟨m₁, m₂, hm, h⟩ := exists_isShelling_visible (hP.of_isFace F.2) hq
  let φ : FaceLattice F.1 ↪o FaceLattice P :=
    (iicFaceOrderIso hP F).symm.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ Iic F))
  have himg : φ '' Iio ⊤ = Iio F := by
    ext G
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact φ.lt_iff_lt.2 hG
    · intro hG
      exact ⟨⟨G.1, isFace_of_subset G.2 F.2 (le_of_lt hG)⟩, φ.lt_iff_lt.1 hG, rfl⟩
  have h2 := hm.map_of_image φ (IsLowerSet.Iio _) himg (IsLowerSet.Iio _)
  refine ⟨m₁.map φ, m₂.map φ, by rwa [List.map_append] at h2, fun G => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨G, hG, rfl⟩
    refine ⟨h2.mem_iff_covBy.1 (List.mem_map_of_mem (List.mem_append_left _ hG)), ?_⟩
    exact ((h G).1 hG).2
  · rintro ⟨hG, hf⟩
    have hG' := h2.mem_iff_covBy.2 hG
    rw [List.mem_map] at hG'
    obtain ⟨G, hGm, rfl⟩ := hG'
    exact ⟨G, (h G).2 ⟨hm.mem_iff_covBy.1 hGm, hf⟩, rfl⟩

/-- A facet `G` of a facet `F` that is visible from a point `q` of the affine hull of `F` lies in no
other facet `H` of `P` whose inequality is satisfied by `q`. -/
private theorem one_lt_of_visible (hP : IsPolytope P) {F G H : FaceLattice P} (hF : F ⋖ ⊤)
    (hG : G ⋖ F) (hH : H ⋖ ⊤) (hHF : H ≠ F) (hGH : G ≤ H) {q : E} (hq : q ∈ affineSpan ℝ F.1)
    {h : StrongDual ℝ E} (hh : IsNormalizedAt P x₀ H.1 h)
    (hv : ∃ f : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.1, f x ≤ 0) ∧ (∀ x ∈ G.1, f x = 0) ∧ 0 < f q) :
    1 < h (q - x₀) := by
  have := Fact.mk hP
  obtain ⟨f, hf, hfG, hfq⟩ := hv
  let f' : E →ᴬ[ℝ] ℝ := ⟨f, f.continuous_of_finiteDimensional⟩
  have hFne : F.1.Nonempty := (affineSpan_nonempty ℝ).1 ⟨q, hq⟩
  -- the functional `f` is not zero on `F`
  obtain ⟨p, hp, hfp⟩ : ∃ p ∈ F.1, f p ≠ 0 := by
    by_contra! h0
    have := AffineMap.eqOn_affineSpan (s := F.1) (f := f) (g := 0) (fun x hx => h0 x hx) hq
    exact hfq.ne' this
  have hFP := hP.of_isFace F.2
  have hGF : IsFace F.1 G.1 := isFace_of_subset G.2 F.2 hG.le
  have hG0 : G.1.Nonempty := by
    by_contra hE
    have hr := faceRank_covBy hP hG
    rw [not_nonempty_iff_eq_empty.1 hE, faceRank_empty, zero_add, faceRank_of_nonempty hFne,
      Nat.add_eq_right, affineDim_eq_zero_iff_subsingleton] at hr
    rw [hr.eq_singleton_of_mem hp, AffineSubspace.mem_affineSpan_singleton] at hq
    exact (hf p hp).not_gt (hq ▸ hfq)
  have hGfacet : IsFacet F.1 G.1 := by
    refine ⟨hGF, hG0, fun h' => hG.ne (Subtype.ext h'), ?_⟩
    have hr := faceRank_covBy hP hG
    rw [faceRank_of_nonempty hG0, faceRank_of_nonempty hFne] at hr
    omega
  have hK : IsFace F.1 {x ∈ F.1 | f' x = 0} := isFace_setOf_eq_zero f' hf
  have hG1 : G.1 = {x ∈ F.1 | f' x = 0} :=
    hGfacet.eq_of_subset hFP hK (fun h' => hfp (h'.ge hp).2) fun x hx => ⟨hG.le hx, hfG x hx⟩
  have hG2 : G.1 = {x ∈ F.1 | shiftedFunctional x₀ h x = 0} := by
    have h1 : F ⊓ H < F := inf_le_left.lt_of_ne fun h1 =>
      hHF ((hF.eq_or_eq (inf_eq_left.1 h1) hH.le).resolve_right hH.ne)
    have h2 := (hG.eq_or_eq (le_inf hG.le hGH) h1.le).resolve_right h1.ne
    have h3 : G.1 = F.1 ∩ H.1 := (congrArg Subtype.val h2).symm
    rw [h3]
    ext x
    refine and_congr_right fun hx => ?_
    rw [shiftedFunctional_apply, sub_eq_zero]
    exact ⟨fun h' => (hh.2.le h').2, fun h' => hh.2.ge ⟨F.2.subset hx, h'⟩⟩
  obtain ⟨t, ht, h1⟩ := eq_smul_of_isFacet hGfacet (h := shiftedFunctional x₀ h) (h' := f')
    (fun x hx => by rw [shiftedFunctional_apply]; linarith [hh.1 x (F.2.subset hx)]) hf hG2 hG1
  have h2 : f q = t * (h (q - x₀) - 1) := by rw [← shiftedFunctional_apply]; exact h1 q hq
  rw [h2] at hfq
  linarith [(mul_pos_iff_of_pos_left ht).1 hfq]

/-- **The shelling of the boundary of a facet in a line shelling.** If the value at `c` of the
normalized functional of the facet `F` is different from the values of the other facets, then the
boundary of `F` has a shelling that begins with the facets of `F` that lie in facets of `P` with a
larger value. -/
private theorem exists_isShelling_Iio_facet (hP : IsPolytope P)
    (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    {h : FaceLattice P → StrongDual ℝ E} (hh : ∀ H, H ⋖ ⊤ → IsNormalizedAt P x₀ H.1 (h H))
    (hc : c ∈ (affineSpan ℝ P).direction) {F : FaceLattice P} (hF : F ⋖ ⊤) (hFne : F.1.Nonempty)
    (hne : ∀ H, H ⋖ ⊤ → H ≠ F → h H c ≠ h F c) :
    ∃ m₁ m₂ : List (FaceLattice P), IsShelling (Iio F) (m₁ ++ m₂) ∧
      (∀ G ∈ m₁, ∀ H, H ⋖ ⊤ → H ≠ F → G ≤ H → h F c < h H c) ∧
      ∀ G ∈ m₂, ∀ H, H ⋖ ⊤ → H ≠ F → G ≤ H → h H c < h F c := by
  have := Fact.mk hP
  have hxa : x₀ ∈ affineSpan ℝ P := subset_affineSpan ℝ P (intrinsicInterior_subset hx₀)
  have hneP : P.Nonempty := ⟨x₀, intrinsicInterior_subset hx₀⟩
  have hFf : IsFacet P F.1 := ((isCoatom_iff hP hneP).1 (covBy_top_iff.1 hF)).resolve_right
    fun h' => hFne.ne_empty h'.2
  -- the visible facets from a point `q`
  have key : ∀ q ∈ affineSpan ℝ F.1, ∃ m₁ m₂ : List (FaceLattice P),
      IsShelling (Iio F) (m₁ ++ m₂) ∧
      (∀ G ∈ m₁, ∀ H, H ⋖ ⊤ → H ≠ F → G ≤ H → 1 < h H (q - x₀)) ∧
      ∀ G ∈ m₂, ∀ H, H ⋖ ⊤ → H ≠ F → G ≤ H → h H (q - x₀) ≤ 1 := by
    intro q hq
    obtain ⟨m₁, m₂, hm, hv⟩ := exists_isShelling_Iio_visible hP F hq
    refine ⟨m₁, m₂, hm, fun G hG H hH hHF hGH => ?_, fun G hG H hH hHF hGH => ?_⟩
    · obtain ⟨h1, h2⟩ := (hv G).1 hG
      exact one_lt_of_visible hP hF h1 hH hHF hGH hq (hh H hH) h2
    · by_contra! h1
      have hG' : G ∈ m₁ := by
        refine (hv G).2 ⟨hm.mem_iff_covBy.1 (List.mem_append_right _ hG),
          (shiftedFunctional x₀ (h H)).toAffineMap, fun x hx => ?_, fun x hx => ?_, ?_⟩
        · change shiftedFunctional x₀ (h H) x ≤ 0
          rw [shiftedFunctional_apply]
          linarith [(hh H hH).1 x (F.2.subset hx)]
        · change shiftedFunctional x₀ (h H) x = 0
          rw [shiftedFunctional_apply, ((hh H hH).2.le (hGH hx)).2, sub_self]
        · change 0 < shiftedFunctional x₀ (h H) q
          rw [shiftedFunctional_apply]
          linarith
      exact (List.nodup_append.1 hm.nodup).2.2 G hG' G hG rfl
  -- the point of the line in the affine hull of `F`
  have hpt : h F c ≠ 0 → x₀ + (h F c)⁻¹ • c ∈ affineSpan ℝ F.1 := fun h0 =>
    ((hh F hF).add_smul_mem_affineSpan_iff hFf hxa hc inferInstance).2 (inv_mul_cancel₀ h0)
  rcases lt_trichotomy (h F c) 0 with hneg | h0 | hpos
  · obtain ⟨m₁, m₂, hm, h1, h2⟩ := key _ (hpt hneg.ne)
    refine ⟨m₂.reverse, m₁.reverse, ?_, fun G hG H hH hHF hGH => ?_, fun G hG H hH hHF hGH => ?_⟩
    · rw [← List.reverse_append]
      exact hm.reverse (isEulerianRank_faceRank hP)
    · have h3 := h2 G (List.mem_reverse.1 hG) H hH hHF hGH
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h3
      have h4 := mul_le_mul_of_nonpos_left h3 hneg.le
      rw [mul_inv_cancel_left₀ hneg.ne, mul_one] at h4
      exact h4.lt_of_ne (hne H hH hHF).symm
    · have h3 := h1 G (List.mem_reverse.1 hG) H hH hHF hGH
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h3
      have h4 := mul_lt_mul_of_neg_left h3 hneg
      rwa [mul_inv_cancel_left₀ hneg.ne, mul_one] at h4
  · -- the line is parallel to `F`; a point far away
    obtain ⟨y, hy⟩ := hFne
    have hev : ∀ᶠ s : ℝ in atTop, ∀ H, 0 < h H c → 1 < h H (y + s • c - x₀) := by
      refine eventually_all.2 fun H => ?_
      by_cases hH : 0 < h H c
      · filter_upwards [eventually_gt_atTop ((1 - h H (y - x₀)) / h H c)] with s hs _
        rw [div_lt_iff₀ hH] at hs
        rw [show y + s • c - x₀ = y - x₀ + s • c by abel, map_add, map_smul, smul_eq_mul]
        linarith
      · exact Eventually.of_forall fun s h => (hH h).elim
    obtain ⟨s, hs, hs0⟩ := (hev.and (eventually_gt_atTop 0)).exists
    have hq : y + s • c ∈ affineSpan ℝ F.1 := by
      have hyV : y - x₀ ∈ (affineSpan ℝ P).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P (F.2.subset hy)) hxa
      have h1 := ((hh F hF).add_smul_mem_affineSpan_iff hFf hxa
        (add_mem hyV (Submodule.smul_mem _ s hc)) inferInstance (t := 1)).2 (by
          rw [map_add, map_smul, h0, ((hh F hF).2.le hy).2]
          simp)
      rwa [one_smul, ← add_assoc, add_sub_cancel] at h1
    obtain ⟨m₁, m₂, hm, h1, h2⟩ := key _ hq
    refine ⟨m₁, m₂, hm, fun G hG H hH hHF hGH => ?_, fun G hG H hH hHF hGH => ?_⟩
    · have h3 := h1 G hG H hH hHF hGH
      rw [show y + s • c - x₀ = y - x₀ + s • c by abel, map_add, map_smul, smul_eq_mul] at h3
      have h4 := (hh H hH).1 y (F.2.subset hy)
      rw [h0]
      exact (mul_pos_iff_of_pos_left hs0).1 (by linarith)
    · have h3 := h2 G hG H hH hHF hGH
      refine (hne H hH hHF).lt_of_le (not_lt.1 fun h4 => ?_)
      exact h3.not_gt (hs H (h0 ▸ h4))
  · obtain ⟨m₁, m₂, hm, h1, h2⟩ := key _ (hpt hpos.ne')
    refine ⟨m₁, m₂, hm, fun G hG H hH hHF hGH => ?_, fun G hG H hH hHF hGH => ?_⟩
    · have h3 := h1 G hG H hH hHF hGH
      rwa [add_sub_cancel_left, map_smul, smul_eq_mul, lt_inv_mul_iff₀ hpos, mul_one] at h3
    · have h3 := h2 G hG H hH hHF hGH
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, inv_mul_le_iff₀ hpos, mul_one] at h3
      exact h3.lt_of_ne (hne H hH hHF)

/-- **Line shellings are shellings** (H. Bruggesser and P. Mani, 1971). Let `x₀` be a relative
interior point of the polytope `P` and `c` a direction of its affine hull. If the facets of `P` are
listed in the order in which the line through `x₀` in the direction `c` meets their affine hulls,
where infinity may be one of the points, and if these points are different, then the list is a
shelling of the boundary complex. -/
theorem IsLineShelling.isShelling (hP : IsPolytope P) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    (hc : c ∈ (affineSpan ℝ P).direction) {l : List (FaceLattice P)}
    (hl : IsLineShelling P x₀ c l) : IsShelling (Iio (⊤ : FaceLattice P)) l := by
  classical
  have := Fact.mk hP
  obtain ⟨hnd, hmem, hord⟩ := hl
  have hex : ∀ F : FaceLattice P, ∃ f, F ⋖ ⊤ → IsNormalizedAt P x₀ F.1 f := fun F => by
    by_cases hF : F ⋖ ⊤
    · obtain ⟨f, hf⟩ := exists_isNormalizedAt hP hx₀ hF
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (hF h).elim⟩
  choose h hh using hex
  -- the predecessors and the successors of a facet
  have hpre : ∀ u F v, l = u ++ F :: v → (∀ H ∈ u, h F c < h H c) ∧ ∀ H ∈ v, h H c < h F c := by
    rintro u F v rfl
    have hF := (hmem F).1 (by simp)
    have h1 := List.pairwise_append.1 hord
    exact ⟨fun H hH => h1.2.2 H hH F List.mem_cons_self _ _ (hh H ((hmem H).1 (by simp [hH])))
        (hh F hF),
      fun H hH => (List.pairwise_cons.1 h1.2.1).1 H hH _ _ (hh F hF)
        (hh H ((hmem H).1 (by simp [hH])))⟩
  have hsplit : ∀ u F v, l = u ++ F :: v → ∀ H, H ⋖ ⊤ → H ≠ F → H ∈ u ∨ H ∈ v := by
    rintro u F v rfl H hH hHF
    have := (hmem H).2 hH
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h1 | h1 | h1
    exacts [Or.inl h1, (hHF h1).elim, Or.inr h1]
  -- the shellings of the boundaries of the facets
  have hnext : ∀ F, ∃ n : List (FaceLattice P), F ⋖ ⊤ → IsShelling (Iio F) n ∧
      ∀ u v, l = u ++ F :: v → ∃ m₁ m₂, n = m₁ ++ m₂ ∧
        Iio F ∩ {G | ∃ H ∈ u, G ≤ H} = {G | ∃ H ∈ m₁, G ≤ H} := by
    intro F
    by_cases hF : F ⋖ ⊤
    swap
    · exact ⟨[], fun h => (hF h).elim⟩
    rcases F.1.eq_empty_or_nonempty with hE | hFne
    · have hbot : F = ⊥ := Subtype.ext hE
      refine ⟨[], fun _ => ⟨?_, fun u v _ => ⟨[], [], rfl, ?_⟩⟩⟩
      · have hF0 : ∀ a : FaceLattice P, ¬ Maximal (· ∈ Iio F) a := fun a ha => by
          have := ha.1
          rw [hbot, mem_Iio] at this
          exact not_lt_bot this
        exact .intro (fun _ => []) List.nodup_nil (fun a => iff_of_false List.not_mem_nil (hF0 a))
          (fun a ha => (hF0 a ha).elim) (by simp)
      · rw [hbot]
        simp
    · obtain ⟨u, v, he⟩ := List.append_of_mem ((hmem F).2 hF)
      obtain ⟨hu, hv⟩ := hpre u F v he
      obtain ⟨m₁, m₂, hm, hm₁, hm₂⟩ := exists_isShelling_Iio_facet hP hx₀ hh hc hF hFne
        fun H hH hHF => (hsplit u F v he H hH hHF).elim (fun h => (hu H h).ne')
          fun h => (hv H h).ne
      refine ⟨m₁ ++ m₂, fun _ => ⟨hm, fun u' v' he' => ⟨m₁, m₂, rfl, ?_⟩⟩⟩
      obtain rfl : u' = u := by
        have hnd' := List.nodup_append.1 (he' ▸ hnd)
        exact ((List.append_cons_inj_of_notMem (fun h => hnd'.2.2 F h F (by simp) rfl)
          (List.nodup_cons.1 hnd'.2.1).1).1 (he'.symm.trans he)).1
      ext w
      constructor
      · rintro ⟨hwF, H, hH, hwH⟩
        have hHt := (hmem H).1 (by rw [he]; exact List.mem_append_left _ hH)
        obtain ⟨G, hG, hwG, H', hH', hGH', hlt⟩ := exists_ridge hP hx₀ hh hc hF hHt hFne
          (le_of_lt hwF) hwH (hu H hH)
        refine ⟨G, (List.mem_append.1 (hm.mem_iff_covBy.2 hG)).resolve_right fun hG₂ => ?_, hwG⟩
        have hH'F : H' ≠ F := by
          rintro rfl
          exact hlt.ne rfl
        exact (hm₂ G hG₂ H' hH' hH'F hGH').not_gt hlt
      · rintro ⟨G, hG, hwG⟩
        have hGF := hm.mem_iff_covBy.1 (List.mem_append_left _ hG)
        obtain ⟨H, hH, hGH, hHF⟩ := (isEulerianRank_faceRank hP).exists_covBy_ne hGF hF
        refine ⟨hwG.trans_lt hGF.lt, H, ?_, hwG.trans hGH.le⟩
        exact (hsplit u' F v he H hH hHF).resolve_right fun h =>
          (hv H h).not_gt (hm₁ G hG H hH hHF hGH.le)
  choose next hn using hnext
  exact .intro next hnd (fun F => (hmem F).trans maximal_mem_Iio_iff.symm)
    (fun F hF => (hn F (maximal_mem_Iio_iff.1 hF)).1)
    fun u F v he => (hn F ((hmem F).1 (by simp [he]))).2 u v he

end TopComb.Polytopes
