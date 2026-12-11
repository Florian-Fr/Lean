module

public import TopComb.Unknot.SimplicialStep
public import TopComb.PLMfd.Polyhedron
public import TopComb.PLMfd.Derived
public import Mathlib.Analysis.Convex.Join

@[expose] public section

/-!
# Lemma CYL: cylinderwise simplicial collapse

Let `π : E → F` be affine with fibres the lines `x + ℝu`, and let `π` map every face of a finite
complex `J` onto a face of a complex `J₀`. Suppose every fibre of `|J|` is a segment and the **top**
of `|J|` in direction `u` (`TopComb.Cyl.topSet`: the points with nothing of `|J|` strictly above) is
closed. Then `J` collapses simplicially (free-pair deletions, `TopComb.CollapsesTo`) onto the
subcomplex of the faces lying in the top, and that subcomplex triangulates the top
(`TopComb.Cyl.collapsesTo_topSet`).

The closedness of the top (continuity of the top function) is needed: `|J| = [0,1]×0 ∪ 0×[0,1]`
with `u = e₂` has segment fibres, but its top consists of two vertices and the tree `J` does not
collapse onto them.

## Proof

A pointwise version of Zeeman's "cylinderwise, in decreasing order of dimension". Induction on
the number of faces. If some face is not in the top:
* choose a face `ωs` whose open simplex has a non-top point `z` and whose image `ωs.image π` is
  as large as possible;
* let `q` be the bottom of the fibre through `z` and `σ` the face whose open simplex contains `q`.
  Every coface of `σ` has the same image as `σ`, since a larger image would put its open simplex,
  hence by closedness `q`, in the top;
* so every proper coface is `insert w σ` with `w` strictly above a vertex of `σ`
  (`TopComb.Cyl.coface_eq_insert`), and any two coincide (`TopComb.Cyl.eq_of_insert`). There is one,
  since the fibre continues above `q`. This gives a free pair `(σ, insert w σ)`;
* deleting it removes a lower part of the fibres (`TopComb.Cyl.not_mem_delC_sub_smul`), so the
  fibres stay segments and the top is unchanged (`TopComb.Cyl.topSet_eq_of_below`).

`lib/TopComb/PLMfd/LinearSimplicial.lean` (S2) supplies `J` and `J₀` from any triangulation.
-/

noncomputable section

open Set Geometry Filter Topology

namespace TopComb.Cyl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The top of `X` in direction `u`: the points of `X` with nothing of `X` strictly above. -/
def topSet (X : Set E) (u : E) : Set E := {x | x ∈ X ∧ ∀ t : ℝ, 0 < t → x + t • u ∉ X}

/-- The geometric deletion of `σ`: the faces of `K` not containing `σ`. -/
def delC (K : SimplicialComplex ℝ E) (σ : Finset E) : SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ¬σ ⊆ s}
  isRelLowerSet_faces := fun _ hs =>
    ⟨K.nonempty_of_mem_faces hs.1, fun _ hts htne =>
      ⟨K.down_closed hs.1 hts htne, fun h => hs.2 (h.trans hts)⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

theorem toPre_delC (K : SimplicialComplex ℝ E) (σ : Finset E) :
    (delC K σ).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.deletion σ := by
  ext ω
  change _ ↔ ω ∈ K.toPreAbstractSimplicialComplex.deletion σ
  rw [PreAbstractSimplicialComplex.mem_deletion]
  rfl

theorem isClosed_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) : IsClosed K.space :=
  hK.isClosed_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ).isClosed

theorem isCompact_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) : IsCompact K.space :=
  hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem add_smul_mem_segment (x u : E) {L s : ℝ} (hL : 0 < L) (hs0 : 0 ≤ s) (hsL : s ≤ L) :
    x + s • u ∈ segment ℝ x (x + L • u) := by
  refine ⟨1 - s / L, s / L, by rw [sub_nonneg, div_le_one hL]; exact hsL, div_nonneg hs0 hL.le,
    by ring, ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ s hL.ne', ← add_assoc, ← add_smul, sub_add_cancel,
    one_smul]

/-- The bottom of a fibre. -/
theorem exists_bottom {X : Set E} (hX : IsCompact X) {u : E} (hu : u ≠ 0) {z : E} (hz : z ∈ X) :
    ∃ t₀ : ℝ, t₀ ≤ 0 ∧ z + t₀ • u ∈ X ∧ ∀ ε : ℝ, 0 < ε → z + t₀ • u - ε • u ∉ X := by
  set A := (fun t : ℝ => z + t • u) ⁻¹' X with hA
  have hAc : IsClosed A := hX.isClosed.preimage (by fun_prop)
  obtain ⟨R, hR⟩ := hX.isBounded.subset_closedBall 0
  have hbdd : BddBelow A := by
    refine ⟨-((R + ‖z‖) / ‖u‖), fun t ht => ?_⟩
    have h1 : ‖z + t • u‖ ≤ R := by simpa using hR ht
    have h2 : |t| * ‖u‖ ≤ R + ‖z‖ := by
      have : t • u = (z + t • u) - z := by abel
      rw [← Real.norm_eq_abs, ← norm_smul, this]
      exact (norm_sub_le _ _).trans (by linarith)
    have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    rw [neg_le, le_div_iff₀ hu']
    nlinarith [neg_abs_le t, abs_nonneg t]
  have h0 : (0 : ℝ) ∈ A := by simpa [hA] using hz
  refine ⟨sInf A, csInf_le hbdd h0, hAc.csInf_mem (s := A) ⟨0, h0⟩ hbdd, fun ε hε hmem => ?_⟩
  have : sInf A - ε ∈ A := by
    change z + (sInf A - ε) • u ∈ X
    rwa [sub_smul, ← add_sub_assoc]
  linarith [csInf_le hbdd this]

/-- Near a point `m`, a ray `m + δ d` that stays in `|K|` stays in one face through `m`. -/
theorem exists_face_near {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {m d : E}
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), m + δ • d ∈ K.space) :
    ∃ ω ∈ K.faces, m ∈ convexHull ℝ (ω : Set E) ∧
      ∃ δ : ℝ, 0 < δ ∧ m + δ • d ∈ convexHull ℝ (ω : Set E) := by
  set S := {ω | ω ∈ K.faces ∧ m ∉ convexHull ℝ (ω : Set E)}
  set Z := ⋃ ω ∈ S, convexHull ℝ (ω : Set E)
  have hS : S ⊆ K.faces := fun _ h => h.1
  have hZ : IsClosed Z := (hK.subset hS).isClosed_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ).isClosed
  have hmZ : m ∉ Z := by
    simp only [Z, mem_iUnion, not_exists]
    exact fun ω hω hm => hω.2 hm
  have hT : Tendsto (fun δ : ℝ => m + δ • d) (𝓝[>] 0) (𝓝 m) := by
    have : Tendsto (fun δ : ℝ => m + δ • d) (𝓝 0) (𝓝 (m + (0 : ℝ) • d)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδX, hδZ⟩, hδ⟩ :=
    ((h.and (hT.eventually (hZ.isOpen_compl.mem_nhds hmZ))).and self_mem_nhdsWithin).exists
  obtain ⟨ω, hω, hδω⟩ := SimplicialComplex.mem_space_iff.1 hδX
  refine ⟨ω, hω, ?_, δ, hδ, hδω⟩
  by_contra hm
  exact hδZ (mem_biUnion ⟨hω, hm⟩ hδω)

/-- A closed set containing the open simplex contains the simplex. -/
theorem convexHull_subset_of_intrinsicInterior_subset {K : SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) {T : Set E} (hT : IsClosed T)
    (h : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ T) :
    convexHull ℝ (s : Set E) ⊆ T := by
  intro y hy
  have hc := centroid_mem_intrinsicInterior hs
  have hseg := Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    (convex_convexHull ℝ (s : Set E)) hc (subset_intrinsicClosure hy)
  exact closure_minimal (hseg.trans h) hT
    (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))


section Local

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {σ : Finset E} {q u : E}

omit [DecidableEq E] in
/-- No segment of `conv σ` is parallel to `u` when `q ∈ ri σ` is a bottom point. -/
theorem not_vert (hσ : σ ∈ K.faces) (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)))
    (hbot : ∀ ε : ℝ, 0 < ε → q - ε • u ∉ K.space) {x : E}
    (hx : x ∈ convexHull ℝ (σ : Set E)) {δ : ℝ} (hδ : δ ≠ 0) :
    x + δ • u ∉ convexHull ℝ (σ : Set E) := by
  intro hxδ
  have hdir : u ∈ (affineSpan ℝ (convexHull ℝ (σ : Set E))).direction := by
    have h1 := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hxδ)
      (subset_affineSpan ℝ _ hx)
    rw [vsub_eq_sub, add_sub_cancel_left] at h1
    simpa [smul_smul, inv_mul_cancel₀ hδ] using Submodule.smul_mem _ δ⁻¹ h1
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hq hdir
  obtain ⟨ε, hε, hεneg⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  refine hbot (-ε) (neg_pos.2 hεneg) (K.convexHull_subset_space hσ ?_)
  simpa [neg_smul, sub_neg_eq_add] using hε

/-- From `q ∈ ri σ` one can move a little in the direction `w - v`, `v ∈ σ`, inside
`conv (insert w σ)`. -/
theorem exists_add_smul_sub_mem (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)))
    {v w : E} (hv : v ∈ σ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      q + ε • (w - v) ∈ convexHull ℝ ((insert w σ : Finset E) : Set E) := by
  have hvσ : v ∈ convexHull ℝ (σ : Set E) := subset_convexHull ℝ _ (Finset.mem_coe.2 hv)
  have hdir : q - v ∈ (affineSpan ℝ (convexHull ℝ (σ : Set E))).direction := by
    simpa using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (intrinsicInterior_subset hq)) (subset_affineSpan ℝ _ hvσ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hq hdir)
  refine ⟨min (1 / 2) (δ / 4), by positivity, fun ε hε hεle => ?_⟩
  have hε1 : ε ≤ 1 / 2 := hεle.trans (min_le_left _ _)
  have hε2 : ε ≤ δ / 4 := hεle.trans (min_le_right _ _)
  have h1ε : 0 < 1 - ε := by linarith
  set η := ε / (1 - ε) with hη
  have hηε : (1 - ε) * η = ε := by rw [hη]; field_simp
  have hηd : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hε.le h1ε.le),
      div_lt_iff₀ h1ε]
    nlinarith
  have hp := hball hηd
  have hsub : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ ((insert w σ : Finset E) : Set E) :=
    convexHull_mono (by rw [Finset.coe_insert]; exact subset_insert _ _)
  have hw : w ∈ convexHull ℝ ((insert w σ : Finset E) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have key : q + ε • (w - v) = (1 - ε) • (q + η • (q - v)) + ε • w := by
    rw [smul_add, smul_smul, hηε]
    module
  rw [key]
  exact convex_convexHull ℝ _ (hsub hp) hw h1ε.le hε.le (by ring)

/-- A point of `conv (insert w σ)` lies on a segment from `w` to `conv σ`. -/
theorem exists_of_mem_convexHull_insert (hσ : σ.Nonempty) {w m : E}
    (hm : m ∈ convexHull ℝ ((insert w σ : Finset E) : Set E)) :
    ∃ y ∈ convexHull ℝ (σ : Set E), ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ m = (1 - b) • y + b • w := by
  rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hσ)] at hm
  obtain ⟨a, ha, y, hy, α, β, hα, hβ, hαβ, rfl⟩ := mem_convexJoin.1 hm
  rw [mem_singleton_iff] at ha
  subst ha
  refine ⟨y, hy, α, hα, by linarith, ?_⟩
  rw [show 1 - α = β by linarith, add_comm]

/-- Two cofaces `insert wᵢ σ` with `wᵢ` above a vertex of `σ` coincide. -/
theorem eq_of_insert (hσ : σ ∈ K.faces) (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)))
    (hbot : ∀ ε : ℝ, 0 < ε → q - ε • u ∉ K.space) {v₁ v₂ w₁ w₂ : E} {t₁ t₂ : ℝ}
    (hv₁ : v₁ ∈ σ) (hv₂ : v₂ ∈ σ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hw₁ : w₁ = v₁ + t₁ • u)
    (hw₂ : w₂ = v₂ + t₂ • u) (hτ₁ : insert w₁ σ ∈ K.faces)
    (hτ₂ : insert w₂ σ ∈ K.faces) : w₁ = w₂ := by
  by_contra hne
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_add_smul_sub_mem (w := w₁) hq hv₁
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_add_smul_sub_mem (w := w₂) hq hv₂
  set s := min (ε₁ * t₁) (ε₂ * t₂) with hs
  have hs0 : 0 < s := lt_min (mul_pos hε₁ ht₁) (mul_pos hε₂ ht₂)
  have key : ∀ {v w : E} {t ε₀ : ℝ}, 0 < t → w = v + t • u → s ≤ ε₀ * t →
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → q + ε • (w - v) ∈ convexHull ℝ ((insert w σ : Finset E) : Set E)) →
      q + s • u ∈ convexHull ℝ ((insert w σ : Finset E) : Set E) := by
    intro v w t ε₀ ht hw hst h
    have := h (s / t) (div_pos hs0 ht) ((div_le_iff₀ ht).2 hst)
    have e : q + (s / t) • (w - v) = q + s • u := by
      rw [hw, add_sub_cancel_left, smul_smul, div_mul_cancel₀ s ht.ne']
    rwa [e] at this
  have hm₁ := key ht₁ hw₁ (min_le_left _ _) h₁
  have hm₂ := key ht₂ hw₂ (min_le_right _ _) h₂
  have hmσ : q + s • u ∈ convexHull ℝ (σ : Set E) := by
    refine convexHull_mono ?_ (K.inter_subset_convexHull hτ₁ hτ₂ ⟨hm₁, hm₂⟩)
    intro x ⟨hx₁, hx₂⟩
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx₁ hx₂
    rcases hx₁ with rfl | hx₁
    · rcases hx₂ with h | hx₂
      · exact absurd h hne
      · exact hx₂
    · exact hx₁
  exact not_vert hσ hq hbot (intrinsicInterior_subset hq) hs0.ne' hmσ

omit [DecidableEq E] in
/-- An affine map sends the open simplex of `s` into the open simplex of `s.image π` when the
latter is a face of a complex. -/
theorem image_mem_intrinsicInterior [DecidableEq F] {K₀ : SimplicialComplex ℝ F}
    (π : E →ᵃ[ℝ] F) {s : Finset E} (hs : s.image π ∈ K₀.faces) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    π x ∈ intrinsicInterior ℝ (convexHull ℝ ((s.image π : Finset F) : Set F)) := by
  have hxc : π x ∈ convexHull ℝ ((s.image π : Finset F) : Set F) := by
    rw [Finset.coe_image, ← π.image_convexHull]
    exact mem_image_of_mem _ (intrinsicInterior_subset hx)
  obtain ⟨γ, hγ, hγβ, hxγ⟩ := K₀.exists_mem_faces_subset_mem_intrinsicInterior hs hxc
  suffices h : γ = s.image π by rwa [← h]
  by_contra hne
  obtain ⟨b, hbβ, hbγ⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hγβ hne)
  obtain ⟨f, -, hfi, hfj⟩ := (K₀.indep hs).exists_continuousAffineMap_apply_affineCombination
  set i : {y // y ∈ s.image π} := ⟨b, hbβ⟩
  have hfv : ∀ y ∈ s.image π, y ≠ b → f i y = 0 := fun y hy hyb =>
    hfj i ⟨y, hy⟩ fun h => hyb (congrArg Subtype.val h).symm
  have hfb : f i b = 1 := hfi i
  set g : E →ᵃ[ℝ] ℝ := (f i).toAffineMap.comp π with hg
  have hg0 : ∀ y ∈ convexHull ℝ (s : Set E), 0 ≤ g y := by
    refine fun y hy => convexHull_min (t := {y | 0 ≤ g y}) ?_
      ((convex_Ici (0 : ℝ)).affine_preimage g) hy
    intro y hy
    change 0 ≤ f i (π y)
    by_cases h : π y = b
    · rw [h, hfb]; exact zero_le_one
    · rw [hfv _ (Finset.mem_image_of_mem π hy) h]
  have hgx : g x = 0 := by
    change f i (π x) = 0
    have : convexHull ℝ (γ : Set F) ⊆ {y | f i y = 0} :=
      convexHull_min (fun y hy => hfv y (hγβ hy) fun h => hbγ (h ▸ hy))
        ((convex_singleton (0 : ℝ)).affine_preimage (f i).toAffineMap)
    exact this (intrinsicInterior_subset hxγ)
  obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 hbβ
  have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg0 hx hgx
    (subset_convexHull ℝ _ (Finset.mem_coe.2 hy))
  have h1 : g y = 1 := by change f i (π y) = 1; rw [hyb, hfb]
  linarith

/-- **The cofaces of a bottom open simplex.** If every coface of `σ` has the same image as `σ`,
then every proper coface is `insert w σ` with `w` strictly above a vertex of `σ`. -/
theorem coface_eq_insert [DecidableEq F] {π : E →ᵃ[ℝ] F} (hσ : σ ∈ K.faces)
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)))
    (hbot : ∀ ε : ℝ, 0 < ε → q - ε • u ∉ K.space)
    (hker : ∀ x y, π x = π y → ∃ t : ℝ, y = x + t • u)
    (himg : ∀ ω ∈ K.faces, σ ⊆ ω → ω.image π = σ.image π) {ω : Finset E} (hω : ω ∈ K.faces)
    (hσω : σ ⊆ ω) (hne : ω ≠ σ) :
    ∃ w v : E, ∃ t : ℝ, w ∉ σ ∧ v ∈ σ ∧ 0 < t ∧ w = v + t • u ∧ ω = insert w σ := by
  have hτ : ∀ x ∈ ω, insert x σ ∈ K.faces := fun x hx =>
    K.down_closed hω (Finset.insert_subset hx hσω) (Finset.insert_nonempty _ _)
  have above : ∀ w ∈ ω, w ∉ σ → ∃ v ∈ σ, ∃ t : ℝ, 0 < t ∧ w = v + t • u := by
    intro w hw hwσ
    have : π w ∈ σ.image π := himg ω hω hσω ▸ Finset.mem_image_of_mem π hw
    obtain ⟨v, hv, hvw⟩ := Finset.mem_image.1 this
    obtain ⟨t, ht⟩ := hker v w hvw
    refine ⟨v, hv, t, lt_of_not_ge fun ht0 => ?_, ht⟩
    rcases ht0.lt_or_eq with ht0 | rfl
    · obtain ⟨ε, hε, h⟩ := exists_add_smul_sub_mem (w := w) hq hv
      have hm := K.convexHull_subset_space (hτ w hw) (h ε hε le_rfl)
      rw [ht, add_sub_cancel_left, smul_smul] at hm
      exact hbot (-(ε * t)) (by nlinarith) (by rwa [neg_smul, sub_neg_eq_add])
    · exact hwσ (by rw [ht, zero_smul, add_zero]; exact hv)
  obtain ⟨w, hw, hwσ⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hσω (Ne.symm hne))
  obtain ⟨v, hv, t, ht, hwv⟩ := above w hw hwσ
  refine ⟨w, v, t, hwσ, hv, ht, hwv,
    Finset.Subset.antisymm (fun x hx => ?_) (Finset.insert_subset hw hσω)⟩
  by_cases hxσ : x ∈ σ
  · exact Finset.mem_insert_of_mem hxσ
  · obtain ⟨v', hv', t', ht', hxv⟩ := above x hx hxσ
    rw [eq_of_insert hσ hq hbot hv' hv ht' ht hxv hwv (hτ x hx) (hτ w hw)]
    exact Finset.mem_insert_self _ _

/-! ### Deleting the free pair -/

omit [DecidableEq E] in
theorem space_delC_subset (K : SimplicialComplex ℝ E) (σ : Finset E) :
    (delC K σ).space ⊆ K.space := fun _ hx => by
  obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact SimplicialComplex.mem_space_iff.2 ⟨ρ, hρ.1, hxρ⟩

omit [DecidableEq E] in
/-- An open simplex of a face containing `σ` is deleted. -/
theorem not_mem_space_delC {s : Finset E} (hs : s ∈ K.faces) (hσs : σ ⊆ s) {m : E}
    (hm : m ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) : m ∉ (delC K σ).space := by
  intro hmd
  obtain ⟨ρ, ⟨hρ, hσρ⟩, hmρ⟩ := SimplicialComplex.mem_space_iff.1 hmd
  obtain ⟨ρ', hρ', hρ'ρ, hmρ'⟩ := K.exists_mem_faces_subset_mem_intrinsicInterior hρ hmρ
  obtain rfl := K.eq_of_mem_intrinsicInterior hs hρ' hm hmρ'
  exact hσρ (hσs.trans hρ'ρ)

omit [DecidableEq E] in
/-- A deleted point lies in the open simplex of `σ` or of `τ`. -/
theorem mem_ri_of_removed {τ : Finset E}
    (hfree : K.toPreAbstractSimplicialComplex.IsFreePair σ τ) {m : E} (hm : m ∈ K.space)
    (hmd : m ∉ (delC K σ).space) :
    m ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) ∨
      m ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set E)) := by
  obtain ⟨ρ, ⟨hρ, hmρ⟩, -⟩ := K.existsUnique_mem_intrinsicInterior hm
  by_cases hσρ : σ ⊆ ρ
  · rcases hfree.eq_lower_or_eq_upper hρ hσρ with rfl | rfl
    · exact Or.inl hmρ
    · exact Or.inr hmρ
  · exact absurd (SimplicialComplex.mem_space_iff.2 ⟨ρ, (show ρ ∈ (delC K σ).faces from ⟨hρ, hσρ⟩),
      intrinsicInterior_subset hmρ⟩) hmd

section Pair

variable {v w : E} {t : ℝ} (hσ : σ ∈ K.faces) (hτ : insert w σ ∈ K.faces) (hwσ : w ∉ σ)
  (hv : v ∈ σ) (ht : 0 < t) (hwv : w = v + t • u)

include hσ hτ hwσ hv ht hwv in
/-- A point of the open simplex of `τ = insert w σ` is a point of the open simplex of `σ`
moved up. -/
theorem exists_decomp (hu : u ≠ 0) {m : E}
    (hm : m ∈ intrinsicInterior ℝ (convexHull ℝ ((insert w σ : Finset E) : Set E))) :
    ∃ m₀ ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)), ∃ r : ℝ, 0 < r ∧ m = m₀ + r • u := by
  obtain ⟨y, hy, b, hb0, hb1, hmy⟩ :=
    exists_of_mem_convexHull_insert (K.nonempty_of_mem_faces hσ) (intrinsicInterior_subset hm)
  have hcar : ∀ {s : Finset E}, s ∈ K.faces → m ∈ convexHull ℝ (s : Set E) →
      insert w σ ⊆ s := by
    intro s hs hms
    obtain ⟨ρ', hρ', hρ's, hmρ'⟩ := K.exists_mem_faces_subset_mem_intrinsicInterior hs hms
    rw [K.eq_of_mem_intrinsicInterior hτ hρ' hm hmρ']
    exact hρ's
  obtain ⟨ρ, hρ, hρσ, hyρ⟩ := K.exists_mem_faces_subset_mem_intrinsicInterior hσ hy
  have hρeq : ρ = σ := by
    refine Finset.Subset.antisymm hρσ fun x hx => ?_
    have hwρ : insert w ρ ∈ K.faces :=
      K.down_closed hτ (Finset.insert_subset_insert w hρσ) (Finset.insert_nonempty _ _)
    have hmw : m ∈ convexHull ℝ ((insert w ρ : Finset E) : Set E) := by
      rw [hmy]
      refine convex_convexHull ℝ _ (convexHull_mono ?_ (intrinsicInterior_subset hyρ))
        (subset_convexHull ℝ _ (by simp)) (by linarith) hb0 (by ring)
      rw [Finset.coe_insert]
      exact subset_insert _ _
    rcases Finset.mem_insert.1 (hcar hwρ hmw (Finset.mem_insert_of_mem hx)) with rfl | h
    · exact absurd hx hwσ
    · exact h
  subst hρeq
  have hb0' : 0 < b := by
    rcases hb0.lt_or_eq with h | rfl
    · exact h
    · exfalso
      refine hwσ (hcar hσ ?_ (Finset.mem_insert_self w ρ))
      rw [hmy, zero_smul, add_zero, sub_zero, one_smul]
      exact hy
  have hb1' : b < 1 := by
    rcases hb1.lt_or_eq with h | rfl
    · exact h
    · exfalso
      have hw1 : ({w} : Finset E) ∈ K.faces :=
        K.down_closed hτ (by simp) (Finset.singleton_nonempty w)
      have h1 := hcar hw1 (by
        rw [hmy, sub_self, zero_smul, zero_add, one_smul, Finset.coe_singleton,
          convexHull_singleton]
        exact mem_singleton _) (Finset.mem_insert_of_mem hv)
      rw [Finset.mem_singleton] at h1
      rw [h1] at hwv
      have h2 : t • u = 0 := by
        have := congrArg (· - w) hwv
        simpa using this.symm
      rcases smul_eq_zero.1 h2 with h | h
      · exact ht.ne' h
      · exact hu h
  refine ⟨(1 - b) • y + b • v, ?_, b * t, mul_pos hb0' ht, ?_⟩
  · exact Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (convex_convexHull ℝ _) hyρ
      (subset_intrinsicClosure (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)))
      ⟨1 - b, b, by linarith, hb0', by ring, rfl⟩
  · rw [hmy, hwv]
    module

include hσ hτ hwσ hv ht hwv in
/-- **Below a deleted point nothing survives.** -/
theorem not_mem_delC_sub_smul (hu : u ≠ 0)
    (hfree : K.toPreAbstractSimplicialComplex.IsFreePair σ (insert w σ))
    (hbot : ∀ m ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)), ∀ δ : ℝ, 0 < δ →
      m - δ • u ∉ K.space)
    {m : E} (hm : m ∈ K.space) (hmd : m ∉ (delC K σ).space) {s : ℝ} (hs : 0 ≤ s) :
    m - s • u ∉ (delC K σ).space := by
  intro hp
  have hpK := space_delC_subset K σ hp
  rcases hs.lt_or_eq with hs | rfl
  swap
  · rw [zero_smul, sub_zero] at hp
    exact hmd hp
  rcases mem_ri_of_removed hfree hm hmd with hmσ | hmτ
  · exact hbot m hmσ s hs hpK
  obtain ⟨m₀, hm₀, r, hr, rfl⟩ := exists_decomp hσ hτ hwσ hv ht hwv hu hmτ
  have hστ : convexHull ℝ (σ : Set E) ⊆ convexHull ℝ ((insert w σ : Finset E) : Set E) :=
    convexHull_mono (by rw [Finset.coe_insert]; exact subset_insert _ _)
  rcases lt_trichotomy s r with hsr | rfl | hsr
  · refine not_mem_space_delC hτ (Finset.subset_insert w σ) ?_ hp
    have hr' : (1 - s / r) * r = r - s := by field_simp
    refine Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (convex_convexHull ℝ _) hmτ (subset_intrinsicClosure (hστ (intrinsicInterior_subset hm₀)))
      ⟨1 - s / r, s / r, by rw [sub_pos, div_lt_one hr]; exact hsr, div_pos hs hr, by ring, ?_⟩
    rw [smul_add, smul_smul, hr', sub_smul]
    module
  · refine not_mem_space_delC hσ subset_rfl ?_ hp
    rwa [add_sub_cancel_right]
  · refine hbot m₀ hm₀ (s - r) (by linarith) ?_
    convert hpK using 1
    module

include hτ hv ht hwv in
/-- A deleted point has points of `|K|` strictly above it. -/
theorem exists_up_of_removed (hfree : K.toPreAbstractSimplicialComplex.IsFreePair σ (insert w σ))
    {m : E} (hm : m ∈ K.space) (hmd : m ∉ (delC K σ).space) :
    ∃ δ : ℝ, 0 < δ ∧ m + δ • u ∈ K.space := by
  have e : w - v = t • u := by rw [hwv, add_sub_cancel_left]
  rcases mem_ri_of_removed hfree hm hmd with hmσ | hmτ
  · obtain ⟨ε, hε, h⟩ := exists_add_smul_sub_mem (w := w) hmσ hv
    refine ⟨ε * t, mul_pos hε ht, K.convexHull_subset_space hτ ?_⟩
    have := h ε hε le_rfl
    rwa [e, smul_smul] at this
  · have hdir : u ∈ (affineSpan ℝ (convexHull ℝ ((insert w σ : Finset E) : Set E))).direction := by
      have h1 := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (subset_convexHull ℝ _ (by simp :
          w ∈ ((insert w σ : Finset E) : Set E))))
        (subset_affineSpan ℝ _ (subset_convexHull ℝ _ (by simp [hv] :
          v ∈ ((insert w σ : Finset E) : Set E))))
      rw [vsub_eq_sub, e] at h1
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using Submodule.smul_mem _ t⁻¹ h1
    obtain ⟨δ, hδ, hδpos⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hmτ
      hdir).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨δ, hδpos, K.convexHull_subset_space hτ hδ⟩

end Pair

end Local

/-! ### Removing a lower part of the fibres -/

section Sets

variable {X Y : Set E} {u : E}

/-- If `Y ⊆ X` and nothing of `Y` lies below a point of `X \ Y`, convex fibres of `X` give convex
fibres of `Y`. -/
theorem segment_subset_of_below {π : E →ᵃ[ℝ] F} (hYX : Y ⊆ X)
    (hfib : ∀ x ∈ X, ∀ y ∈ X, π x = π y → segment ℝ x y ⊆ X)
    (hker : ∀ x y, π x = π y → ∃ t : ℝ, y = x + t • u)
    (hbelow : ∀ m ∈ X, m ∉ Y → ∀ s : ℝ, 0 ≤ s → m - s • u ∉ Y) :
    ∀ x ∈ Y, ∀ y ∈ Y, π x = π y → segment ℝ x y ⊆ Y := by
  intro x hx y hy hxy p hp
  have hpX := hfib x (hYX hx) y (hYX hy) hxy hp
  by_contra hpY
  obtain ⟨c, rfl⟩ := hker x y hxy
  rw [segment_eq_image'] at hp
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hp
  simp only [add_sub_cancel_left, smul_smul] at hpX hpY
  rcases le_or_gt 0 (θ * c) with hc | hc
  · refine hbelow _ hpX hpY (θ * c) hc ?_
    rwa [add_sub_cancel_right]
  · have hc' : c < 0 := by
      by_contra h
      push Not at h
      nlinarith
    refine hbelow _ hpX hpY ((1 - θ) * (-c)) (mul_nonneg (by linarith) (by linarith)) ?_
    convert hy using 1
    module

/-- Removing a lower part of the fibres does not change the top. -/
theorem topSet_eq_of_below (hYX : Y ⊆ X)
    (hbelow : ∀ m ∈ X, m ∉ Y → ∀ s : ℝ, 0 ≤ s → m - s • u ∉ Y)
    (hup : ∀ m ∈ X, m ∉ Y → ∃ δ : ℝ, 0 < δ ∧ m + δ • u ∈ X) :
    topSet Y u = topSet X u := by
  ext x
  constructor
  · rintro ⟨hxY, hx⟩
    refine ⟨hYX hxY, fun s hs hxs => ?_⟩
    by_cases h : x + s • u ∈ Y
    · exact hx s hs h
    · exact hbelow _ hxs h s hs.le (by rwa [add_sub_cancel_right])
  · rintro ⟨hxX, hx⟩
    have hxY : x ∈ Y := by
      by_contra h
      obtain ⟨δ, hδ, hδX⟩ := hup x hxX h
      exact hx δ hδ hδX
    exact ⟨hxY, fun s hs h => hx s hs (hYX h)⟩

end Sets

/-! ### Lemma CYL -/

/-- **Lemma CYL.** Let `π` map the finite complex `J` simplicially into `J₀`, with fibres the lines
`x + ℝu`. If every fibre of `|J|` is a segment and the top of `|J|` in direction `u` is closed (the
top function is continuous), then `J` collapses simplicially onto the subcomplex of the faces lying
in the top, and that subcomplex triangulates the top. -/
theorem collapsesTo_topSet [DecidableEq F]
    {J : SimplicialComplex ℝ E} {J₀ : SimplicialComplex ℝ F} (hJ : J.faces.Finite)
    (π : E →ᵃ[ℝ] F) (hπ : ∀ s ∈ J.faces, s.image π ∈ J₀.faces)
    {u : E} (hu : u ≠ 0) (hπu : ∀ x (t : ℝ), π (x + t • u) = π x)
    (hker : ∀ x y, π x = π y → ∃ t : ℝ, y = x + t • u)
    (hfib : ∀ x ∈ J.space, ∀ y ∈ J.space, π x = π y → segment ℝ x y ⊆ J.space)
    (htop : IsClosed (topSet J.space u)) :
    CollapsesTo J (subcomplexIn J (topSet J.space u)) ∧
      (subcomplexIn J (topSet J.space u)).space = topSet J.space u := by
  classical
  induction hn : J.faces.ncard using Nat.strong_induction_on generalizing J with
  | _ n ih =>
  set T := topSet J.space u with hT
  have hTX : T ⊆ J.space := fun x hx => hx.1
  by_cases hall : ∀ s ∈ J.faces, convexHull ℝ (s : Set E) ⊆ T
  · have heq : subcomplexIn J T = J := by
      ext s
      exact ⟨fun h => h.1, fun h => ⟨h, hall s h⟩⟩
    rw [heq]
    refine ⟨CollapsesTo.refl J, Subset.antisymm (fun x hx => ?_) hTX⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact hall s hs hxs
  push Not at hall
  -- A non-top face whose image is as large as possible.
  set S := {s | s ∈ J.faces ∧ ∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)), z ∉ T}
  have hSne : S.Nonempty := by
    obtain ⟨s, hs, hsT⟩ := hall
    refine ⟨s, hs, ?_⟩
    by_contra h
    push Not at h
    exact hsT (convexHull_subset_of_intrinsicInterior_subset hs htop h)
  obtain ⟨ωs, ⟨hωs, z, hz, hzT⟩, hmax⟩ :=
    S.exists_max_image (fun s => (s.image π).card) (hJ.subset fun _ h => h.1) hSne
  have hzX : z ∈ J.space := J.convexHull_subset_space hωs (intrinsicInterior_subset hz)
  obtain ⟨t₁, ht₁, ht₁X⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ z + t₁ • u ∈ J.space := by
    by_contra h
    push Not at h
    exact hzT ⟨hzX, h⟩
  -- The bottom `q` of the fibre through `z`, and its open simplex `σ`.
  obtain ⟨t₀, ht₀, hqX, hbot⟩ := exists_bottom (isCompact_space hJ) hu hzX
  set q := z + t₀ • u with hq
  have hqL : q + (t₁ - t₀) • u = z + t₁ • u := by rw [hq]; module
  have hqT : q ∉ T := fun h => h.2 (t₁ - t₀) (by linarith) (hqL ▸ ht₁X)
  obtain ⟨σ, ⟨hσ, hqσ⟩, -⟩ := J.existsUnique_mem_intrinsicInterior hqX
  have himgσ : σ.image π = ωs.image π :=
    J₀.eq_of_mem_intrinsicInterior (hπ σ hσ) (hπ ωs hωs)
      (image_mem_intrinsicInterior π (hπ σ hσ) hqσ)
      (hπu z t₀ ▸ image_mem_intrinsicInterior π (hπ ωs hωs) hz)
  have himg : ∀ ω ∈ J.faces, σ ⊆ ω → ω.image π = σ.image π := by
    intro ω hω hσω
    by_contra hne
    have hlt : (σ.image π).card < (ω.image π).card :=
      Finset.card_lt_card (lt_of_le_of_ne (Finset.image_subset_image hσω) (Ne.symm hne))
    have hωS : ω ∉ S := fun h => by
      have := hmax ω h
      rw [← himgσ] at this
      omega
    have hri : intrinsicInterior ℝ (convexHull ℝ (ω : Set E)) ⊆ T := fun y hy => by
      by_contra hyT
      exact hωS ⟨hω, y, hy, hyT⟩
    exact hqT (convexHull_subset_of_intrinsicInterior_subset hω htop hri
      (convexHull_mono (Finset.coe_subset.2 hσω) (intrinsicInterior_subset hqσ)))
  have hcar : ∀ {ω : Finset E} {m : E}, ω ∈ J.faces →
      m ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) →
      m ∈ convexHull ℝ (ω : Set E) → σ ⊆ ω := by
    intro ω m hω hm hmω
    obtain ⟨ρ, hρ, hρω, hmρ⟩ := J.exists_mem_faces_subset_mem_intrinsicInterior hω hmω
    rw [J.eq_of_mem_intrinsicInterior hσ hρ hm hmρ]
    exact hρω
  -- Nothing of `|J|` lies below the open simplex of `σ`.
  have hbotall : ∀ m ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)), ∀ δ : ℝ, 0 < δ →
      m - δ • u ∉ J.space := by
    intro m hm δ hδ hmδ
    have hmX : m ∈ J.space := J.convexHull_subset_space hσ (intrinsicInterior_subset hm)
    have hev : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), m + δ' • (-u) ∈ J.space := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
      refine hfib m hmX (m - δ • u) hmδ ?_ ?_
      · rw [sub_eq_add_neg, ← neg_smul, hπu]
      · have := add_smul_mem_segment m (-u) hδ hδ'.1.le hδ'.2.le
        rwa [smul_neg, ← sub_eq_add_neg] at this
    obtain ⟨ω, hω, hmω, δ'', hδ'', hω''⟩ := exists_face_near hJ hev
    have hσω := hcar hω hm hmω
    have hne : ω ≠ σ := by
      rintro rfl
      refine not_vert hσ hqσ hbot (intrinsicInterior_subset hm) (neg_ne_zero.2 hδ''.ne') ?_
      rwa [neg_smul, ← smul_neg]
    obtain ⟨w, v, t, hwσ, hv, ht, hwv, rfl⟩ := coface_eq_insert hσ hqσ hbot hker himg hω hσω hne
    obtain ⟨y, hy, b, hb0, hb1, hy'⟩ :=
      exists_of_mem_convexHull_insert (J.nonempty_of_mem_faces hσ) hω''
    have h1 : (1 - b) • y + b • v ∈ convexHull ℝ (σ : Set E) :=
      convex_convexHull ℝ _ hy (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)) (by linarith) hb0
        (by ring)
    have h2 : (1 - b) • y + b • v + (δ'' + b * t) • u = m := by
      have e : m = m + δ'' • (-u) + δ'' • u := by module
      rw [e, hy', hwv]
      module
    exact not_vert hσ hqσ hbot h1 (by positivity) (h2 ▸ intrinsicInterior_subset hm)
  -- The proper coface `τ` of `σ`.
  have hev2 : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), q + δ' • u ∈ J.space := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < t₁ - t₀ by linarith)] with δ' hδ'
    refine hfib q hqX (q + (t₁ - t₀) • u) (hqL ▸ ht₁X) (hπu q _).symm ?_
    exact add_smul_mem_segment q u (by linarith) hδ'.1.le hδ'.2.le
  obtain ⟨ω₀, hω₀, hqω₀, δ₀, hδ₀, hω₀'⟩ := exists_face_near hJ hev2
  have hne₀ : ω₀ ≠ σ := by
    rintro rfl
    exact not_vert hσ hqσ hbot (intrinsicInterior_subset hqσ) hδ₀.ne' hω₀'
  obtain ⟨w, v, t, hwσ, hv, ht, hwv, rfl⟩ :=
    coface_eq_insert hσ hqσ hbot hker himg hω₀ (hcar hω₀ hqσ hqω₀) hne₀
  have hfree : J.toPreAbstractSimplicialComplex.IsFreePair σ (insert w σ) := by
    refine ⟨hσ, hω₀, Finset.ssubset_insert hwσ, fun ω hω hσω => ?_⟩
    by_cases hωσ : ω = σ
    · exact Or.inl hωσ
    · obtain ⟨w', v', t', -, hv', ht', hw'v', rfl⟩ :=
        coface_eq_insert hσ hqσ hbot hker himg hω hσω hωσ
      exact Or.inr (by rw [eq_of_insert hσ hqσ hbot hv' hv ht' ht hw'v' hwv hω hω₀])
  -- The deletion.
  set J' := delC J σ with hJ'
  have hbelow : ∀ m ∈ J.space, m ∉ J'.space → ∀ s : ℝ, 0 ≤ s → m - s • u ∉ J'.space :=
    fun m hm hmd s hs => not_mem_delC_sub_smul hσ hω₀ hwσ hv ht hwv hu hfree hbotall hm hmd hs
  have hup : ∀ m ∈ J.space, m ∉ J'.space → ∃ δ : ℝ, 0 < δ ∧ m + δ • u ∈ J.space :=
    fun m hm hmd => exists_up_of_removed hω₀ hv ht hwv hfree hm hmd
  have hTeq : topSet J'.space u = T := topSet_eq_of_below (space_delC_subset J σ) hbelow hup
  have hfaces : J'.faces ⊆ J.faces := fun _ h => h.1
  have hlt : J'.faces.ncard < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨hfaces, fun h => ?_⟩ hJ
    exact (h hσ).2 subset_rfl
  obtain ⟨hcol, hsp⟩ := ih _ hlt (hJ.subset hfaces) (fun s hs => hπ s hs.1)
    (segment_subset_of_below (space_delC_subset J σ) hfib hker hbelow) (hTeq ▸ htop) rfl
  rw [hTeq] at hcol hsp
  have hsub : subcomplexIn J' T = subcomplexIn J T := by
    ext s
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hσs => hqT ?_⟩, h.2⟩⟩
    exact h.2 (convexHull_mono (Finset.coe_subset.2 hσs) (intrinsicInterior_subset hqσ))
  rw [hsub] at hcol hsp
  exact ⟨PreAbstractSimplicialComplex.CollapsesTo.head
    (PreAbstractSimplicialComplex.ElementaryCollapsesTo.of_isFreePair hfree (toPre_delC J σ))
    hcol, hsp⟩

end TopComb.Cyl
