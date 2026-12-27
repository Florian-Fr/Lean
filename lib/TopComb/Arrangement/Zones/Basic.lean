module

public import Mathlib.Analysis.Convex.Segment
public import TopComb.Arrangement.FaceCounts.LowestVertices
public import TopComb.Arrangement.FaceCounts.Perturbation

/-!
# The zone of a set in an arrangement

Let `f i` be finitely many affine forms on a vector space over an ordered field. The zone of a set
`G` consists of the faces of the arrangement that can see `G`: some point of the face and some point
of `G` are the ends of an open segment that meets none of the hyperplanes. A second description is
more convenient for counting. The cells that meet `G` and all their faces belong to the zone. If `G`
is a hyperplane that is in general position with the arrangement, then these are all the faces of
the zone. If `G` is an arbitrary hyperplane, then every face of its zone belongs to a cell that
meets one of two hyperplanes parallel to `G`, on the two sides and close to `G`.

## Main definitions

* `AffineArrangement.zone f G`: the faces that can see a point of `G`.
* `AffineArrangement.cellsMeeting f G`: the cells that have a point in common with `G`.
* `AffineArrangement.facesOfCellsMeeting f G`: the faces of these cells.

## Main results

* `AffineArrangement.mem_zone_iff_of_mem_faceSet`: it does not matter which point of the face is
  chosen; `AffineArrangement.mem_zone_iff_signs`: the description by signs.
* `AffineArrangement.facesOfCellsMeeting_subset_zone` and
  `AffineArrangement.exists_pos_zone_subset`: the comparison of the two notions for hyperplanes.
* `AffineArrangement.IsGeneralPosition.mem_facesOfCellsMeeting_iff`,
  `AffineArrangement.IsGeneralPosition.zone_eq`: the description for a hyperplane in general
  position.
* `AffineArrangement.cellsMeeting_eq_regions_restrict`: the cells that meet a hyperplane are the
  cells of the induced arrangement in this hyperplane.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.4.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι K V W : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {f : ι → V →ᵃ[K] K} {g : V →ᵃ[K] K} {G G' : Set V}
  {σ τ : ι → SignType} {x y : V}

/-! ### The three sets of faces -/

/-- **The zone of a set `G`** in an arrangement: the faces with a point `x` such that for some point
`y` of `G` the open segment between `x` and `y` meets none of the hyperplanes. -/
def zone (f : ι → V →ᵃ[K] K) (G : Set V) : Set (ι → SignType) :=
  {σ ∈ faces f | ∃ x ∈ faceSet f σ, ∃ y ∈ G, ∀ z ∈ openSegment K x y, ∀ i, f i z ≠ 0}

/-- The cells of an arrangement that have a point in common with the set `G`. -/
def cellsMeeting (f : ι → V →ᵃ[K] K) (G : Set V) : Set (ι → SignType) :=
  {τ ∈ regions f | (faceSet f τ ∩ G).Nonempty}

/-- The faces of all dimensions of the cells that have a point in common with the set `G`. -/
def facesOfCellsMeeting (f : ι → V →ᵃ[K] K) (G : Set V) : Set (ι → SignType) :=
  {σ ∈ faces f | ∃ τ ∈ cellsMeeting f G, σ ≤ₛ τ}

theorem mem_cellsMeeting_iff :
    τ ∈ cellsMeeting f G ↔ (∀ i, τ i ≠ 0) ∧ ∃ y ∈ G, signVector f y = τ := by
  constructor
  · rintro ⟨h, y, hy, hG⟩
    exact ⟨(mem_regions_iff.1 h).2, y, hG, hy⟩
  · rintro ⟨h, y, hG, hy⟩
    exact ⟨mem_regions_iff.2 ⟨⟨y, hy⟩, h⟩, y, hy, hG⟩

theorem mem_facesOfCellsMeeting_iff : σ ∈ facesOfCellsMeeting f G ↔ σ ∈ faces f ∧
    ∃ y ∈ G, ∀ i, f i y ≠ 0 ∧ (σ i ≠ 0 → SignType.sign (f i y) = σ i) := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨τ, hτ, h⟩
    obtain ⟨h0, y, hy, rfl⟩ := mem_cellsMeeting_iff.1 hτ
    exact ⟨y, hy, fun i => ⟨fun h1 => h0 i (signVector_eq_zero_iff.2 h1), fun h1 => (h i h1).symm⟩⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨signVector f y, mem_cellsMeeting_iff.2
      ⟨fun i h1 => (h i).1 (signVector_eq_zero_iff.1 h1), y, hy, rfl⟩,
        fun i h1 => ((h i).2 h1).symm⟩

theorem cellsMeeting_mono (h : G ⊆ G') : cellsMeeting f G ⊆ cellsMeeting f G' :=
  fun _ hτ => ⟨hτ.1, hτ.2.mono (Set.inter_subset_inter_right _ h)⟩

theorem facesOfCellsMeeting_mono (h : G ⊆ G') :
    facesOfCellsMeeting f G ⊆ facesOfCellsMeeting f G' :=
  fun _ ⟨hσ, τ, hτ, h1⟩ => ⟨hσ, τ, cellsMeeting_mono h hτ, h1⟩

theorem facesOfCellsMeeting_union :
    facesOfCellsMeeting f (G ∪ G') = facesOfCellsMeeting f G ∪ facesOfCellsMeeting f G' := by
  ext σ
  simp only [Set.mem_union, mem_facesOfCellsMeeting_iff, or_and_right, exists_or, and_or_left]

theorem zone_mono (h : G ⊆ G') : zone f G ⊆ zone f G' :=
  fun _ ⟨hσ, x, hx, y, hy, h1⟩ => ⟨hσ, x, hx, y, h hy, h1⟩

/-- The faces of a face of a cell that meets `G` are faces of this cell. -/
theorem mem_facesOfCellsMeeting_of_conforms (hσ : σ ∈ faces f) (h : σ ≤ₛ τ)
    (hτ : τ ∈ facesOfCellsMeeting f G) : σ ∈ facesOfCellsMeeting f G := by
  obtain ⟨-, ρ, hρ, h1⟩ := hτ
  exact ⟨hσ, ρ, hρ, h.trans h1⟩

theorem cellsMeeting_subset : cellsMeeting f G ⊆ facesOfCellsMeeting f G :=
  fun τ hτ => ⟨regions_subset_faces hτ.1, τ, hτ, SignVector.Conforms.refl τ⟩

/-! ### Visibility and signs -/

section OrderedField

variable [IsStrictOrderedRing K]

/-- An affine function has no zero in the open segment between two points if and only if its values
at the ends are not both zero and not of opposite sign. -/
theorem forall_openSegment_ne_zero_iff : (∀ z ∈ openSegment K x y, g z ≠ 0) ↔
    (g x ≠ 0 ∨ g y ≠ 0) ∧ (g x ≠ 0 → g y ≠ 0 → SignType.sign (g y) = SignType.sign (g x)) := by
  have key : ∀ a b : K, a + b = 1 → g (a • x + b • y) = a * g x + b * g y := fun a b h => by
    have h1 : a • x + b • y = x + b • (y - x) := by
      rw [← eq_sub_iff_add_eq] at h
      rw [h, sub_smul, one_smul, smul_sub]
      abel
    rw [h1, map_add_smul, linear_sub]
    linear_combination - g x * h
  constructor
  · intro h
    have h1 := h _ ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    rw [key _ _ (by norm_num)] at h1
    refine ⟨?_, fun hx hy => ?_⟩
    · by_contra! h2
      rw [h2.1, h2.2] at h1
      simp at h1
    · by_contra h2
      have h3 : 0 < |g x| + |g y| := add_pos (abs_pos.2 hx) (abs_pos.2 hy)
      refine h _ ⟨|g y| / (|g x| + |g y|), |g x| / (|g x| + |g y|),
        div_pos (abs_pos.2 hy) h3, div_pos (abs_pos.2 hx) h3, by field_simp; ring, rfl⟩ ?_
      rw [key _ _ (by field_simp; ring)]
      rcases lt_or_gt_of_ne hx with h4 | h4 <;> rcases lt_or_gt_of_ne hy with h5 | h5
      · exact absurd (by rw [sign_neg h4, sign_neg h5]) h2
      · rw [abs_of_neg h4, abs_of_pos h5]
        ring
      · rw [abs_of_pos h4, abs_of_neg h5]
        ring
      · exact absurd (by rw [sign_pos h4, sign_pos h5]) h2
  · rintro ⟨h1, h2⟩ z ⟨a, b, ha, hb, hab, rfl⟩ h0
    rw [key a b hab] at h0
    by_cases hx : g x = 0
    · rw [hx, mul_zero, zero_add] at h0
      exact (h1.resolve_left (not_not.2 hx)) ((mul_eq_zero.1 h0).resolve_left hb.ne')
    · by_cases hy : g y = 0
      · rw [hy, mul_zero, add_zero] at h0
        exact hx ((mul_eq_zero.1 h0).resolve_left ha.ne')
      · have h3 := h2 hx hy
        rcases lt_or_gt_of_ne hx with h4 | h4
        · rw [sign_neg h4, sign_eq_neg_one_iff] at h3
          linarith [mul_neg_of_pos_of_neg ha h4, mul_neg_of_pos_of_neg hb h3]
        · rw [sign_pos h4, sign_eq_one_iff] at h3
          linarith [mul_pos ha h4, mul_pos hb h3]

/-- A point `x` of the face `σ` sees the point `y` if and only if the signs of `y` satisfy the
following condition, which does not depend on `x`. -/
theorem forall_openSegment_iff_signs (hx : x ∈ faceSet f σ) :
    (∀ z ∈ openSegment K x y, ∀ i, f i z ≠ 0) ↔
      ∀ i, (σ i ≠ 0 ∨ f i y ≠ 0) ∧ (σ i ≠ 0 → f i y ≠ 0 → SignType.sign (f i y) = σ i) := by
  subst hx
  have h1 : ∀ i, (∀ z ∈ openSegment K x y, f i z ≠ 0) ↔ (signVector f x i ≠ 0 ∨ f i y ≠ 0) ∧
      (signVector f x i ≠ 0 → f i y ≠ 0 → SignType.sign (f i y) = signVector f x i) := fun i => by
    rw [forall_openSegment_ne_zero_iff, ne_eq (signVector f x i), signVector_eq_zero_iff]
    rfl
  exact ⟨fun h i => (h1 i).1 fun z hz => h z hz i, fun h z hz i => (h1 i).2 (h i) z hz⟩

/-- **The zone in terms of signs.** -/
theorem mem_zone_iff_signs : σ ∈ zone f G ↔ σ ∈ faces f ∧ ∃ y ∈ G,
    ∀ i, (σ i ≠ 0 ∨ f i y ≠ 0) ∧ (σ i ≠ 0 → f i y ≠ 0 → SignType.sign (f i y) = σ i) := by
  refine and_congr_right fun hσ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨y, hy, (forall_openSegment_iff_signs hx).1 h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨x, hx⟩ := hσ
    exact ⟨x, hx, y, hy, (forall_openSegment_iff_signs hx).2 h⟩

/-- **It does not matter which point of a face is chosen**: if one point of a face can see `G`, then
all points of the face can see `G`. -/
theorem mem_zone_iff_of_mem_faceSet (hx : x ∈ faceSet f σ) :
    σ ∈ zone f G ↔ ∃ y ∈ G, ∀ z ∈ openSegment K x y, ∀ i, f i z ≠ 0 := by
  rw [mem_zone_iff_signs]
  simp only [forall_openSegment_iff_signs hx]
  exact and_iff_right ⟨x, hx⟩

/-- The faces of the cells that meet `G` belong to the zone of `G`. -/
theorem facesOfCellsMeeting_subset_zone : facesOfCellsMeeting f G ⊆ zone f G := by
  intro σ hσ
  rw [mem_facesOfCellsMeeting_iff] at hσ
  obtain ⟨h1, y, hy, h2⟩ := hσ
  exact mem_zone_iff_signs.2 ⟨h1, y, hy, fun i => ⟨Or.inr (h2 i).1, fun h _ => (h2 i).2 h⟩⟩

private theorem sign_half_add {a b : K} (h : a ≠ 0 ∨ b ≠ 0)
    (h' : a ≠ 0 → b ≠ 0 → SignType.sign b = SignType.sign a) : (a + b) / 2 ≠ 0 ∧
      (a ≠ 0 → SignType.sign ((a + b) / 2) = SignType.sign a) ∧
      (b ≠ 0 → SignType.sign ((a + b) / 2) = SignType.sign b) := by
  have h2 : (0 : K) < 2⁻¹ := by norm_num
  have h3 : SignType.sign ((a + b) / 2) = SignType.sign (a + b) := by
    rw [div_eq_mul_inv, sign_mul, sign_pos h2, mul_one]
  rw [← sign_ne_zero, h3, sign_ne_zero]
  by_cases ha : a = 0
  · subst ha
    simpa using h
  · by_cases hb : b = 0
    · subst hb
      simpa using ha
    · have h4 := h' ha hb
      have h5 : SignType.sign (a + b) = SignType.sign a := by
        rcases lt_or_gt_of_ne ha with h6 | h6
        · rw [sign_neg h6, sign_eq_neg_one_iff] at h4
          rw [sign_neg h6, sign_neg (add_neg h6 h4)]
        · rw [sign_pos h6, sign_eq_one_iff] at h4
          rw [sign_pos h6, sign_pos (add_pos h6 h4)]
      exact ⟨fun h6 => ha (by rwa [h6, sign_zero, eq_comm, sign_eq_zero_iff] at h5),
        fun _ => h5, fun _ => h5.trans h4.symm⟩

variable [Fintype ι]

/-- If the face `σ` sees the point `y`, then `σ` is a face of a cell `τ` such that all points of the
half-open segment from some point `p` of `τ` to `y` lie in `τ`. Here `p` can be chosen outside of
the hyperplane of a form `g` that is not constant. -/
private theorem exists_cell_of_sees (hg : g.linear ≠ 0)
    (hσ : σ ∈ faces f) (h : ∀ i, (σ i ≠ 0 ∨ f i y ≠ 0) ∧
      (σ i ≠ 0 → f i y ≠ 0 → SignType.sign (f i y) = σ i)) :
    ∃ p, signVector f p ∈ regions f ∧ σ ≤ₛ signVector f p ∧ g p ≠ g y ∧
      ∀ s : K, 0 < s → s ≤ 1 → signVector f (y + s • (p - y)) = signVector f p := by
  obtain ⟨x, hx⟩ := hσ
  obtain ⟨v, hv⟩ : ∃ v, g.linear v ≠ 0 := by
    by_contra! h1
    exact hg (LinearMap.ext h1)
  set m : V := y + (2 : K)⁻¹ • (x - y) with hm
  have hmv : ∀ i, f i m = (f i x + f i y) / 2 := fun i => by
    rw [hm, map_add_smul, linear_sub]
    ring
  -- the midpoint lies on none of the hyperplanes, and has the signs of `σ` and `y`
  have h1 : ∀ i, f i m ≠ 0 ∧ (f i x ≠ 0 → SignType.sign (f i m) = SignType.sign (f i x)) ∧
      (f i y ≠ 0 → SignType.sign (f i m) = SignType.sign (f i y)) := fun i => by
    have h2 := h i
    rw [← hx, ne_eq (signVector f x i), signVector_eq_zero_iff] at h2
    rw [hmv]
    exact sign_half_add h2.1 h2.2
  obtain ⟨ε, hε, h2⟩ := exists_pos_signsOn (f := f) (s := Finset.univ) (x := m)
    (fun i _ => (h1 i).1) v
  have h3 : ∀ c, |c| ≤ ε → signVector f (m + c • v) = signVector f m := fun c hc => by
    have := h2 c hc
    rwa [signsOn_univ, signsOn_univ] at this
  obtain ⟨p, hp, hgp⟩ : ∃ p, signVector f p = signVector f m ∧ g p ≠ g y := by
    by_cases h4 : g m = g y
    · refine ⟨m + ε • v, h3 ε (abs_of_pos hε).le, ?_⟩
      rw [map_add_smul, h4]
      simp [hε.ne', hv]
    · exact ⟨m, rfl, h4⟩
  have hp0 : ∀ i, signVector f p i ≠ 0 := fun i => by
    rw [hp]
    exact fun h5 => (h1 i).1 (signVector_eq_zero_iff.1 h5)
  refine ⟨p, mem_regions_iff.2 ⟨⟨p, rfl⟩, hp0⟩, fun i hi => ?_, hgp, fun s hs hs' => ?_⟩
  · rw [hp, ← hx]
    refine ((h1 i).2.1 fun h5 => hi ?_).symm
    rw [← hx]
    exact signVector_eq_zero_iff.2 h5
  · refine add_smul_sub_mem_faceSet (σ := signVector f p) rfl ?_ hs hs'
    rw [mem_closedFace_iff]
    intro i hi
    rw [hp]
    exact ((h1 i).2.2 hi).symm

/-- **The zone of an arbitrary hyperplane** `g = 0`, which may belong to the arrangement: for all
sufficiently small numbers `c > 0`, every face of the zone is a face of a cell that meets one of the
parallel hyperplanes `g = c` and `g = -c`. -/
theorem exists_pos_zone_subset (f : ι → V →ᵃ[K] K) (hg : g.linear ≠ 0) :
    ∃ δ > (0 : K), ∀ c, 0 < c → c ≤ δ → zone f (hyperplane g) ⊆
      facesOfCellsMeeting f (hyperplane (g - AffineMap.const K V c)) ∪
        facesOfCellsMeeting f (hyperplane (g + AffineMap.const K V c)) := by
  classical
  have key : ∀ σ : zone f (hyperplane g), ∃ p y, g y = 0 ∧ signVector f p ∈ regions f ∧
      σ.1 ≤ₛ signVector f p ∧ g p ≠ 0 ∧
        ∀ s : K, 0 < s → s ≤ 1 → signVector f (y + s • (p - y)) = signVector f p := by
    rintro ⟨σ, hσ⟩
    obtain ⟨h1, y, hy, h2⟩ := mem_zone_iff_signs.1 hσ
    obtain ⟨p, h3, h4, h5, h6⟩ := exists_cell_of_sees hg h1 h2
    have hy : g y = 0 := mem_hyperplane.1 hy
    exact ⟨p, y, hy, h3, h4, hy ▸ h5, h6⟩
  choose p y hy h1 h2 h3 h4 using key
  have : Fintype (zone f (hyperplane g : Set V)) := Fintype.ofFinite _
  obtain ⟨δ, hδ, h5⟩ : ∃ δ > (0 : K), ∀ σ, δ ≤ |g (p σ)| := by
    rcases isEmpty_or_nonempty (zone f (hyperplane g : Set V)) with h | h
    · exact ⟨1, one_pos, fun σ => (h.false σ).elim⟩
    · obtain ⟨σ, hσ⟩ := Finite.exists_min fun σ => |g (p σ)|
      exact ⟨_, abs_pos.2 (h3 σ), hσ⟩
  refine ⟨δ, hδ, fun c hc hcδ σ hσ => ?_⟩
  have h6 := hcδ.trans (h5 ⟨σ, hσ⟩)
  -- the point of the segment with the value `ε`
  have h7 : ∀ ε : K, 0 < ε / g (p ⟨σ, hσ⟩) → |ε| = c → σ ∈
      facesOfCellsMeeting f (hyperplane (g - AffineMap.const K V ε)) := fun ε h8 h9 => by
    refine ⟨hσ.1, _, ⟨h1 ⟨σ, hσ⟩, y ⟨σ, hσ⟩ + (ε / g (p ⟨σ, hσ⟩)) • (p ⟨σ, hσ⟩ - y ⟨σ, hσ⟩),
      h4 ⟨σ, hσ⟩ _ h8 ?_, ?_⟩, h2 ⟨σ, hσ⟩⟩
    · rw [← abs_of_pos h8, abs_div, h9]
      exact div_le_one_of_le₀ h6 (abs_nonneg _)
    · rw [SetLike.mem_coe, mem_hyperplane, sub_apply, map_add_smul, linear_sub, hy, sub_zero,
        zero_add, div_mul_cancel₀ _ (h3 _)]
      simp
  rcases lt_or_gt_of_ne (h3 ⟨σ, hσ⟩) with h | h
  · right
    have := h7 (-c) (div_pos_of_neg_of_neg (by linarith) h) (by rw [abs_neg, abs_of_pos hc])
    convert this using 3
    ext x
    simp
  · left
    exact h7 c (div_pos hc h) (abs_of_pos hc)

end OrderedField

/-! ### Hyperplanes in general position -/

namespace IsGeneralPosition

variable [IsStrictOrderedRing K] [Fintype ι] {F : Option ι → V →ᵃ[K] K}

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem comp_some (hF : IsGeneralPosition F) : IsGeneralPosition fun i => F (some i) :=
  hF.comp_injective (Option.some_injective ι)

/-- **The faces of the cells that meet a hyperplane in general position**: a face `σ` belongs to a
cell that meets the hyperplane if and only if the hyperplane contains a point which is on the same
side as `σ` of all hyperplanes that do not contain `σ`. -/
theorem mem_facesOfCellsMeeting_iff (hF : IsGeneralPosition F) :
    σ ∈ facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none)) ↔
      σ ∈ faces (fun i => F (some i)) ∧ ∃ y, F none y = 0 ∧
        ∀ i, σ i ≠ 0 → SignType.sign (F (some i) y) = σ i := by
  classical
  rw [AffineArrangement.mem_facesOfCellsMeeting_iff]
  refine and_congr_right fun _ => ⟨fun ⟨y, hy, h⟩ => ⟨y, mem_hyperplane.1 hy, fun i => (h i).2⟩, ?_⟩
  rintro ⟨y, hy, h⟩
  have hy' : y ∈ flat F ⊤ {none} := mem_flat.2 ⟨AffineSubspace.mem_top K V y, by simpa using hy⟩
  obtain ⟨z, hz, h1⟩ := exists_mem_forall_ne_zero (f := F) hy' (Finset.univ.erase none)
    fun i hi => hF.not_flat_le hy' (by simpa using hi)
  have h2 : F none z = 0 := (mem_flat.1 hz).2 none (Finset.mem_singleton_self _)
  refine ⟨z, mem_hyperplane.2 h2, fun i => ⟨(h1 (some i) (by simp)).1, fun hi => ?_⟩⟩
  rw [← h i hi]
  refine (h1 (some i) (by simp)).2 fun h0 => hi ?_
  rw [← h i hi, h0, sign_zero]

/-- **The zone of a hyperplane in general position** consists of the faces of the cells that meet
the hyperplane. -/
theorem zone_eq [FiniteDimensional K V] (hF : IsGeneralPosition F) :
    zone (fun i => F (some i)) (hyperplane (F none)) =
      facesOfCellsMeeting (fun i => F (some i)) (hyperplane (F none)) := by
  classical
  refine Set.Subset.antisymm (fun σ hσ => ?_) facesOfCellsMeeting_subset_zone
  obtain ⟨h1, y, hy, h2⟩ := mem_zone_iff_signs.1 hσ
  have hy : F none y = 0 := mem_hyperplane.1 hy
  refine hF.mem_facesOfCellsMeeting_iff.2 ⟨h1, ?_⟩
  -- move `y` in the hyperplane into the cell
  obtain ⟨v, hv⟩ := exists_forall_linear_eq (hF.linearIndepOn
    (hF.card_le (mem_flat_zeroIndices (f := F) (x := y))))
    fun j => j.elim 0 fun i => ((σ i : SignType) : K)
  obtain ⟨ε, hε, h3⟩ := exists_pos_signsOn (f := fun i => F (some i))
    (s := Finset.univ.filter fun i => F (some i) y ≠ 0) (x := y)
    (fun i hi => (Finset.mem_filter.1 hi).2) v
  refine ⟨y + ε • v, ?_, fun i hi => ?_⟩
  · rw [map_add_smul, hy, hv none (mem_zeroIndices.2 hy)]
    simp
  · by_cases h0 : F (some i) y = 0
    · rw [map_add_smul, h0, hv (some i) (mem_zeroIndices.2 h0), zero_add, sign_mul,
        sign_pos hε, one_mul]
      change SignType.sign ((σ i : SignType) : K) = σ i
      generalize σ i = s
      cases s <;> simp
    · rw [signsOn_eq_iff.1 (h3 ε (abs_of_pos hε).le) i (by simpa using h0)]
      exact (h2 i).2 hi h0

end IsGeneralPosition

/-! ### Cells -/

/-- **The cells that meet a hyperplane** or another affine subspace, given as the image of an affine
map `φ`, are the cells of the arrangement that is induced on the subspace. -/
theorem cellsMeeting_eq_regions_restrict (φ : W →ᵃ[K] V) :
    cellsMeeting f (Set.range φ) = regions (restrict f φ) := by
  ext τ
  rw [mem_cellsMeeting_iff, mem_regions_iff, and_comm]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, rfl⟩, h⟩
    exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    exact ⟨φ w, ⟨w, rfl⟩, h⟩

end TopComb.AffineArrangement
