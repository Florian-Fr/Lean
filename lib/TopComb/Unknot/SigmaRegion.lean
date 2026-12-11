module

public import TopComb.Unknot.CylCollapse

@[expose] public section

/-!
# The region under the blisters: segment fibres and a closed top (steps S3–S4 of Lemma 23)

In a top simplex `Σ = v * D` of the cone, with "up" direction `u`, the blisters `Z i ⊆ Σ` hang from
the top of `Σ`. The region collapsed in steps S3–S4 is `R = cl(Σ \ ⋃ Z i)`. Lemma CYL needs two
facts about `R`:
* every `u`-fibre of `R` is a segment (`TopComb.Stage.add_smul_mem_region`);
* the set of topmost points of `R` is closed (`TopComb.Stage.isClosed_topSet_region`).

Both follow from three properties, stated abstractly here:
* `UpClosed (Z i) Σ u` (clause (H) of `BlisterStmt`): from a point of a blister, the upward segment
  stays in the blister as long as it stays in `Σ`;
* `UInterior (Z i) u V` (clause (F) of `BlisterStmt`) and `UInterior Σ u V`: a point strictly inside
  a `u`-segment of the set is an interior point relative to the direction `V` of `aff Σ`.

The key lemma (`TopComb.Stage.not_mem_region`): above the lowest point of a non-degenerate blister
fibre, a point has a whole `Σ`-neighbourhood inside the blister, so it is not in `R`.
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb

namespace Stage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point strictly inside a `u`-segment of `S` is interior to `S` relative to the directions
`V`. -/
def UInterior (S : Set E) (u : E) (V : Submodule ℝ E) : Prop :=
  ∀ p ∈ S, ∀ t : ℝ, 0 < t → p + t • u ∈ S → ∀ s ∈ Ioo (0 : ℝ) t,
    ∃ ε > (0 : ℝ), ∀ w ∈ V, ‖w‖ < ε → p + s • u + w ∈ S

/-- From a point of `Z`, the upward segment stays in `Z` while it stays in `S`. -/
def UpClosed (Z S : Set E) (u : E) : Prop :=
  ∀ p ∈ Z, ∀ t : ℝ, 0 ≤ t → p + t • u ∈ S → p + t • u ∈ Z

/-- The region under the blisters. -/
def region {ι : Type*} (S : Set E) (Z : ι → Set E) : Set E :=
  closure (S \ ⋃ i, Z i)

section Region

variable {ι : Type*} {S : Set E} {Z : ι → Set E} {u : E} {V : Submodule ℝ E}

omit [NormedSpace ℝ E] in
theorem region_subset (hS : IsClosed S) : region S Z ⊆ S :=
  closure_minimal sdiff_subset hS

/-- **Above the bottom of a blister fibre, the region is absent.** -/
theorem not_mem_region (hV : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ V) {i : ι} (hZS : Z i ⊆ S)
    (hint : UInterior (Z i) u V) (hup : UpClosed (Z i) S u) {p : E} (hp : p ∈ Z i) {t : ℝ}
    (ht : 0 < t) (hpt : p + t • u ∈ Z i) {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    p + s • u ∉ region S Z := by
  obtain ⟨ε, hε, hball⟩ := hint p hp t ht hpt (s / 2) ⟨by positivity, by linarith⟩
  have huV : u ∈ V := by
    have h := hV p (hZS hp) _ (hZS hpt)
    rw [add_sub_cancel_left] at h
    have := V.smul_mem t⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  rw [region, mem_closure_iff_nhds]
  push Not
  refine ⟨ball (p + s • u) ε, ball_mem_nhds _ hε, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  rintro q ⟨hqb, hqS, hqZ⟩
  apply hqZ
  refine mem_iUnion.2 ⟨i, ?_⟩
  have hw : q - (p + s • u) ∈ V := by
    rw [show q - (p + s • u) = (q - p) - s • u by abel]
    exact V.sub_mem (hV p (hZS hp) q hqS) (V.smul_mem s huV)
  have hnorm : ‖q - (p + s • u)‖ < ε := by rw [← dist_eq_norm]; exact hqb
  have hm := hball _ hw hnorm
  have : q = (p + (s / 2) • u + (q - (p + s • u))) + (s / 2) • u := by
    rw [show s • u = (s / 2) • u + (s / 2) • u by rw [← add_smul]; ring_nf]; abel
  rw [this]
  refine hup _ hm _ (by positivity) ?_
  rw [← this]; exact hqS

/-- **Fibres of the region are segments.** -/
theorem add_smul_mem_region (hSc : Convex ℝ S) (hV : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ V)
    (hS : IsClosed S) (hZS : ∀ i, Z i ⊆ S) (hint : ∀ i, UInterior (Z i) u V)
    (hup : ∀ i, UpClosed (Z i) S u) {x : E} (hx : x ∈ region S Z) {t : ℝ} (ht : 0 ≤ t)
    (hy : x + t • u ∈ region S Z) {s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    x + s • u ∈ region S Z := by
  by_contra hz
  have hs0' : 0 < s := lt_of_le_of_ne hs0 (by rintro rfl; simp at hz; exact hz hx)
  have hst' : s < t := lt_of_le_of_ne hst (by rintro rfl; exact hz hy)
  have hxS := region_subset hS hx
  have hyS := region_subset hS hy
  have hzS : x + s • u ∈ S := by
    have := hSc.add_smul_sub_mem hxS hyS (t := s / t) ⟨by positivity, by
      rw [div_le_one (by linarith)]; exact hst⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (by linarith : t ≠ 0)] at this
  have hzZ : x + s • u ∈ ⋃ i, Z i := by
    by_contra h'
    exact hz (subset_closure ⟨hzS, h'⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hzZ
  have hyeq : x + t • u = (x + s • u) + (t - s) • u := by rw [sub_smul]; abel
  have hyZ : x + t • u ∈ Z i := by
    rw [hyeq]; exact hup i _ hi _ (by linarith) (hyeq ▸ hyS)
  refine not_mem_region hV (hZS i) (hint i) (hup i) hi (t := t - s) (by linarith) (hyeq ▸ hyZ)
    (s := t - s) (by linarith) le_rfl ?_
  rw [← hyeq]; exact hy

/-- **The topmost points of the region form a closed set.** -/
theorem isClosed_topSet_region [Finite ι] (hSc : Convex ℝ S) (hS : IsClosed S)
    (hV : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ V) (hSint : UInterior S u V) (hZc : ∀ i, IsClosed (Z i))
    (hZS : ∀ i, Z i ⊆ S) (hint : ∀ i, UInterior (Z i) u V) (hup : ∀ i, UpClosed (Z i) S u) :
    IsClosed (Cyl.topSet (region S Z) u) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  have hpR : p ∈ region S Z := by
    have : closure (Cyl.topSet (region S Z) u) ⊆ region S Z :=
      closure_minimal (fun x hx => hx.1) isClosed_closure
    exact this hp
  refine ⟨hpR, fun t ht hpt => ?_⟩
  have hpS := region_subset hS hpR
  have hptS := region_subset hS hpt
  obtain ⟨ε₁, hε₁, hb₁⟩ := hSint p hpS t ht hptS (t / 2) ⟨by positivity, by linarith⟩
  obtain ⟨ε₂, hε₂, hb₂⟩ := hSint p hpS t ht hptS (3 * t / 4) ⟨by positivity, by linarith⟩
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have h34 : ∀ q : E, q + (t / 2) • u + (t / 4) • u = q + (3 * t / 4) • u := fun q => by
    rw [add_assoc, ← add_smul]; ring_nf
  -- near `p`, topmost points have `p' + (t/2) u` in a blister, and then `p' + (3t/4) u` too
  set W : ι → Set E := fun i => {p' | p' + (t / 2) • u ∈ Z i ∧ p' + (3 * t / 4) • u ∈ Z i}
  have hWc : ∀ i, IsClosed (W i) := fun i =>
    ((hZc i).preimage (continuous_id.add continuous_const)).inter
      ((hZc i).preimage (continuous_id.add continuous_const))
  have hsub : Cyl.topSet (region S Z) u ∩ ball p ε ⊆ ⋃ i, W i := by
    rintro p' ⟨hp'T, hp'b⟩
    have hp'S := region_subset hS hp'T.1
    have hw : p' - p ∈ V := hV p hpS p' hp'S
    have hq : p' + (t / 2) • u ∈ S := by
      have := hb₁ _ hw (by rw [← dist_eq_norm]; exact lt_of_lt_of_le hp'b (min_le_left _ _))
      rwa [show p + (t / 2) • u + (p' - p) = p' + (t / 2) • u by abel] at this
    have hqR : p' + (t / 2) • u ∉ region S Z := hp'T.2 _ (by positivity)
    have hqZ : p' + (t / 2) • u ∈ ⋃ i, Z i := by
      by_contra h'; exact hqR (subset_closure ⟨hq, h'⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hqZ
    refine mem_iUnion.2 ⟨i, hi, ?_⟩
    have hq' : p' + (3 * t / 4) • u ∈ S := by
      have := hb₂ _ hw (by rw [← dist_eq_norm]; exact lt_of_lt_of_le hp'b (min_le_right _ _))
      rwa [show p + (3 * t / 4) • u + (p' - p) = p' + (3 * t / 4) • u by abel] at this
    rw [← h34] at hq' ⊢
    exact hup i _ hi _ (by positivity) hq'
  -- `p` is a limit of such points, so `p` itself is one
  have hpcl : p ∈ closure (Cyl.topSet (region S Z) u ∩ ball p ε) := by
    rw [mem_closure_iff_nhds] at hp ⊢
    intro N hN
    obtain ⟨y, hyN, hyT⟩ := hp (N ∩ ball p ε) (inter_mem hN (ball_mem_nhds p hε))
    exact ⟨y, hyN.1, hyT, hyN.2⟩
  have hpW : p ∈ ⋃ i, W i :=
    closure_minimal hsub (isClosed_iUnion_of_finite hWc) hpcl
  obtain ⟨i, hi1, hi2⟩ := mem_iUnion.1 hpW
  have hin := add_smul_mem_region hSc hV hS hZS hint hup hpR ht.le hpt (s := 3 * t / 4)
    (by positivity) (by linarith)
  refine not_mem_region hV (hZS i) (hint i) (hup i) hi1 (t := t / 4) (by positivity)
    (by rw [h34]; exact hi2) (s := t / 4) (by positivity) le_rfl ?_
  rw [h34]; exact hin

end Region

/-! ### The region is a union of faces, and its non-top points lie only in its faces -/

section Faces

variable [FiniteDimensional ℝ E] {ι κ : Type*} {S : Set E} {Z : ι → Set E} {Δ : κ → Set E} {u : E}
  {V : Submodule ℝ E}

/-- A simplex of a complex lies in the closure of its open simplex. -/
theorem convexHull_subset_closure_intrinsicInterior {Q : Geometry.SimplicialComplex ℝ E}
    {q : Finset E} (hq : q ∈ Q.faces) :
    convexHull ℝ (q : Set E) ⊆ closure (intrinsicInterior ℝ (convexHull ℝ (q : Set E))) := by
  obtain ⟨c, hc⟩ := nonempty_intrinsicInterior_of_mem_faces hq
  intro y hy
  have hseg := (convex_convexHull ℝ (q : Set E)).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hc (subset_intrinsicClosure hy)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ c y))

/-- **The region is a union of faces** of a complex adapted to `S` and to the pieces `Δ` of the
blisters (`⋃ Δ = ⋃ Z`). -/
theorem space_subcomplexIn_region {Q : Geometry.SimplicialComplex ℝ E}
    (hQ : Q.faces.Finite) (hSQ : S ⊆ Q.space) (hΔZ : (⋃ k, Δ k) = ⋃ i, Z i)
    (hadS : ∀ q ∈ Q.faces, (intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ S).Nonempty →
      convexHull ℝ (q : Set E) ⊆ S)
    (hadΔ : ∀ q ∈ Q.faces, ∀ k, (intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ Δ k).Nonempty →
      convexHull ℝ (q : Set E) ⊆ Δ k) :
    (subcomplexIn Q (region S Z)).space = region S Z := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨q, hq, hxq⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact hq.2 hxq
  -- the union of the faces inside the region is closed and contains `S \ Z`
  set F : Set E := ⋃ q ∈ {q | q ∈ Q.faces ∧ convexHull ℝ (q : Set E) ⊆ region S Z},
    convexHull ℝ (q : Set E)
  have hFc : IsClosed F := Set.Finite.isClosed_biUnion (hQ.subset fun q h => h.1)
    fun q _ => (q.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hsub : S \ ⋃ i, Z i ⊆ F := by
    rintro y ⟨hyS, hyZ⟩
    obtain ⟨q, ⟨hq, hyq⟩, -⟩ := Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior
      (hSQ hyS)
    have hqS := hadS q hq ⟨y, hyq, hyS⟩
    have hmiss : ∀ k, intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ Δ k = ∅ := by
      intro k
      by_contra hne
      have := hadΔ q hq k (nonempty_iff_ne_empty.2 hne)
      exact hyZ (hΔZ ▸ mem_iUnion.2 ⟨k, this (intrinsicInterior_subset hyq)⟩)
    have hri : intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ⊆ S \ ⋃ i, Z i := by
      intro z hz
      refine ⟨hqS (intrinsicInterior_subset hz), fun hzZ => ?_⟩
      rw [← hΔZ] at hzZ
      obtain ⟨k, hk⟩ := mem_iUnion.1 hzZ
      exact (eq_empty_iff_forall_notMem.1 (hmiss k)) z ⟨hz, hk⟩
    have hqR : convexHull ℝ (q : Set E) ⊆ region S Z :=
      (convexHull_subset_closure_intrinsicInterior hq).trans (closure_mono hri)
    exact mem_biUnion ⟨hq, hqR⟩ (intrinsicInterior_subset hyq)
  intro x hx
  obtain ⟨q, ⟨hq, hqR⟩, hxq⟩ := mem_iUnion₂.1 (closure_minimal hsub hFc hx)
  exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨q, ⟨hq, hqR⟩, hxq⟩

/-- **Freeness of the removed points**: a non-topmost point of the region lies only in faces
inside the region, provided faces through it lie in `S` (`hloc`, from the cone structure). -/
theorem subset_region_of_not_top (hS : IsClosed S)
    (hV : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ V) (hZS : ∀ i, Z i ⊆ S) (hint : ∀ i, UInterior (Z i) u V)
    (hup : ∀ i, UpClosed (Z i) S u) {Q : Geometry.SimplicialComplex ℝ E}
    (hΔZ : ∀ k, ∃ i, Δ k ⊆ Z i) (hZΔ : (⋃ i, Z i) ⊆ ⋃ k, Δ k)
    (hadΔ : ∀ q ∈ Q.faces, ∀ k, (intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ Δ k).Nonempty →
      convexHull ℝ (q : Set E) ⊆ Δ k)
    (hloc : ∀ x ∈ region S Z, x ∉ Cyl.topSet (region S Z) u → ∀ q ∈ Q.faces,
      x ∈ convexHull ℝ (q : Set E) → convexHull ℝ (q : Set E) ⊆ S)
    {x : E} (hx : x ∈ region S Z) (hxT : x ∉ Cyl.topSet (region S Z) u) {q : Finset E}
    (hq : q ∈ Q.faces) (hxq : x ∈ convexHull ℝ (q : Set E)) :
    convexHull ℝ (q : Set E) ⊆ region S Z := by
  have hqS := hloc x hx hxT q hq hxq
  obtain ⟨t, ht, hxt⟩ : ∃ t : ℝ, 0 < t ∧ x + t • u ∈ region S Z := by
    by_contra h
    push Not at h
    exact hxT ⟨hx, fun t ht h' => h t ht h'⟩
  by_cases hmeet : ∃ k, (intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ Δ k).Nonempty
  · exfalso
    obtain ⟨k, hk⟩ := hmeet
    obtain ⟨i, hki⟩ := hΔZ k
    have hxZ : x ∈ Z i := hki (hadΔ q hq k hk hxq)
    have hxtZ := hup i x hxZ t ht.le (region_subset hS hxt)
    exact not_mem_region hV (hZS i) (hint i) (hup i) hxZ ht hxtZ ht le_rfl hxt
  · have hmeet' : ∀ k, intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ Δ k = ∅ := fun k =>
      not_nonempty_iff_eq_empty.1 fun h => hmeet ⟨k, h⟩
    have hri : intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ⊆ S \ ⋃ i, Z i := by
      intro z hz
      refine ⟨hqS (intrinsicInterior_subset hz), fun hzZ => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hZΔ hzZ)
      exact (eq_empty_iff_forall_notMem.1 (hmeet' k)) z ⟨hz, hk⟩
    exact (convexHull_subset_closure_intrinsicInterior hq).trans (closure_mono hri)

end Faces

end Stage

end TopComb
