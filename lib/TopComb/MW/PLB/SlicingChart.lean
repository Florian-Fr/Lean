module

public import TopComb.MW.PLB.SlicingCE

@[expose] public section

/-!
# The slice chart over an open simplex

The slicing lemma, as a PL fibre homeomorphism.

**Main theorem** (`TopComb.MW.L4.Slicing.exists_sliceChart`). Suppose:
* `p : V → U` is affine and simplicial from a finite complex `K` to a complex `L`;
* `Δ ∈ L`;
* `D` is a finite complex whose space lies in the open simplex of `Δ`;
* the level `b` also lies there.

Then there is a PL homeomorphism `H : (|K| ∩ p⁻¹ b) × |D| → |K| ∩ p⁻¹ |D|` with `p ∘ H = pr₂`. It
carries `(|A| ∩ p⁻¹ b) × |D|` onto `|A| ∩ p⁻¹ |D|` for every subcomplex `A ≤ K`.

**Proof.** Both sides are cell families indexed by the pairs `(σ, F)`, where `σ ∈ K` has its open
simplex over `ri Δ` and `F ∈ D`:
* the target cells are `σ ∩ p⁻¹ F`;
* the product cells are `(σ ∩ p⁻¹ b) × F`.

The relative interiors are `ri σ ∩ p⁻¹ (ri F)` and `(ri σ ∩ p⁻¹ b) × ri F` (the lemma
`TopComb.intrinsicInterior_inter_preimage` and `intrinsicInterior_prod_eq`). This gives disjointness,
carriers, and the fact that both families are ordered like the pairs.

The prescribed points lie over the centroids of the `F`. Lemma CE (`TopComb.MW.L4.Slicing.ceMap`) then
gives `H`, with `p ∘ H = pr₂` from CE (ii).
-/

noncomputable section

open Set Geometry

namespace TopComb.MW.L4.Slicing

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] in
/-- The intrinsic interior of a product (`Mathlib`'s `intrinsicInterior_prod_eq`, as a membership
statement). -/
theorem mem_intrinsicInterior_prod {A : Set V} {B : Set U} {q : V × U} :
    q ∈ intrinsicInterior ℝ (A ×ˢ B) ↔
      q.1 ∈ intrinsicInterior ℝ A ∧ q.2 ∈ intrinsicInterior ℝ B := by
  rw [intrinsicInterior_prod_eq]
  rfl

/-- **The slice chart.** Let `p : V → U` be affine and simplicial from a finite complex `K` to a
complex `L`, let `Δ ∈ L`, and let `D` be a finite complex in `U` whose space lies in the open
simplex of `Δ`, with `b` also there. Then there is a PL homeomorphism
`H : (|K| ∩ p⁻¹ b) × |D| → |K| ∩ p⁻¹ |D|` over `|D|` carrying `(|A| ∩ p⁻¹ b) × |D|` onto
`|A| ∩ p⁻¹ |D|` for every subcomplex `A ≤ K`. -/
theorem exists_sliceChart [DecidableEq U] (p : V →ᵃ[ℝ] U) {K : SimplicialComplex ℝ V}
    (hK : K.faces.Finite) {L : SimplicialComplex ℝ U} (hKL : ∀ σ ∈ K.faces, σ.image p ∈ L.faces)
    {Δ : Finset U}
    (hΔ : Δ ∈ L.faces) {D : SimplicialComplex ℝ U} (hD : D.faces.Finite)
    (hDΔ : D.space ⊆ intrinsicInterior ℝ (convexHull ℝ (Δ : Set U)))
    {b : U} (hb : b ∈ intrinsicInterior ℝ (convexHull ℝ (Δ : Set U))) :
    ∃ (H : V × U → V) (H' : V → V × U),
      TauCeti.IsPiecewiseAffineOn H ((K.space ∩ p ⁻¹' {b}) ×ˢ D.space) ∧
      TauCeti.IsPiecewiseAffineOn H' (K.space ∩ p ⁻¹' D.space) ∧
      MapsTo H ((K.space ∩ p ⁻¹' {b}) ×ˢ D.space) (K.space ∩ p ⁻¹' D.space) ∧
      MapsTo H' (K.space ∩ p ⁻¹' D.space) ((K.space ∩ p ⁻¹' {b}) ×ˢ D.space) ∧
      LeftInvOn H' H ((K.space ∩ p ⁻¹' {b}) ×ˢ D.space) ∧
      LeftInvOn H H' (K.space ∩ p ⁻¹' D.space) ∧
      (∀ z ∈ (K.space ∩ p ⁻¹' {b}) ×ˢ D.space, p (H z) = z.2) ∧
      ∀ A : SimplicialComplex ℝ V, A ≤ K → ∀ z ∈ (K.space ∩ p ⁻¹' {b}) ×ˢ D.space,
        (H z ∈ A.space ↔ z.1 ∈ A.space) := by
  classical
  have hpc : Continuous p := p.continuous_of_finiteDimensional
  set rΔ := intrinsicInterior ℝ (convexHull ℝ (Δ : Set U)) with hrΔ
  -- a simplex of `K` whose open simplex meets `p⁻¹ (ri Δ)` maps onto a superset of `Δ`
  have hcov : ∀ σ ∈ K.faces, (∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set V)), p z ∈ rΔ) →
      convexHull ℝ (Δ : Set U) ⊆ p '' convexHull ℝ (σ : Set V) := by
    rintro σ hσ ⟨z, hz, hpz⟩
    have himg : p '' convexHull ℝ (σ : Set V) = convexHull ℝ ((σ.image p : Finset U) : Set U) := by
      rw [p.image_convexHull, Finset.coe_image]
    rw [himg]
    refine convexHull_mono (Finset.coe_subset.2 ?_)
    exact subset_of_mem_intrinsicInterior (hKL σ hσ) hΔ hpz
      (himg ▸ mem_image_of_mem p (intrinsicInterior_subset hz))
  -- and every level in `ri Δ` is hit by its open simplex
  have hwit : ∀ σ ∈ K.faces, (∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set V)), p z ∈ rΔ) →
      ∀ y ∈ rΔ, ∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set V)), p z = y := by
    intro σ hσ hv y hy
    obtain ⟨z, hz, hpz⟩ := exists_mem_intrinsicInterior_inter_preimage_eq p (convex_convexHull ℝ _)
      (convex_convexHull ℝ _) (hcov σ hσ hv) hv hy
    exact ⟨z, ((intrinsicInterior_inter_preimage p (convex_convexHull ℝ _)
      (convex_convexHull ℝ _) hv).1 hz).1, hpz⟩
  -- the index set: pairs `(σ, F)` with `σ` over `ri Δ` and `F ∈ D`
  let S : Set (Finset V × Finset U) := {q | q.1 ∈ K.faces ∧ q.2 ∈ D.faces ∧
    ∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (q.1 : Set V)), p z ∈ rΔ}
  have : Finite S := ((hK.prod hD).subset fun q (hq : q ∈ S) => ⟨hq.1, hq.2.1⟩).to_subtype
  have := Fintype.ofFinite S
  have hFΔ : ∀ F ∈ D.faces, intrinsicInterior ℝ (convexHull ℝ (F : Set U)) ⊆ rΔ := fun F hF =>
    (intrinsicInterior_subset.trans (Geometry.SimplicialComplex.convexHull_subset_space hF)).trans
      hDΔ
  have hFcen : ∀ F ∈ D.faces, (F.centroid ℝ id) ∈ intrinsicInterior ℝ (convexHull ℝ (F : Set U)) :=
    fun F hF => centroid_mem_intrinsicInterior hF
  -- the target cells `σ ∩ p⁻¹ F` and the product cells `(σ ∩ p⁻¹ b) × F`
  let Pt : S → Set V := fun i => convexHull ℝ (i.1.1 : Set V) ∩ p ⁻¹' convexHull ℝ (i.1.2 : Set U)
  let Pp : S → Set (V × U) := fun i =>
    (convexHull ℝ (i.1.1 : Set V) ∩ p ⁻¹' {b}) ×ˢ convexHull ℝ (i.1.2 : Set U)
  have hwitF : ∀ i : S, ∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.1 : Set V)),
      p z ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.2 : Set U)) := fun i => by
    obtain ⟨z, hz, hpz⟩ := hwit _ i.2.1 i.2.2.2 _ (hFΔ _ i.2.2.1 (hFcen _ i.2.2.1))
    exact ⟨z, hz, hpz ▸ hFcen _ i.2.2.1⟩
  have hwitb : ∀ i : S, ∃ z ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.1 : Set V)), p z = b :=
    fun i => hwit _ i.2.1 i.2.2.2 _ hb
  have hriT : ∀ (i : S) x, x ∈ intrinsicInterior ℝ (Pt i) ↔
      x ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.1 : Set V)) ∧
        p x ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.2 : Set U)) := fun i x =>
    intrinsicInterior_inter_preimage p (convex_convexHull ℝ _) (convex_convexHull ℝ _) (hwitF i)
  have hriB : ∀ (i : S) x, x ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.1 : Set V) ∩ p ⁻¹' {b}) ↔
      x ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.1 : Set V)) ∧ p x = b := fun i x => by
    obtain ⟨z, hz, hpz⟩ := hwitb i
    rw [intrinsicInterior_inter_preimage p (convex_convexHull ℝ _) (convex_singleton b)
      ⟨z, hz, by rw [intrinsicInterior_singleton, hpz]; rfl⟩, intrinsicInterior_singleton]
    rfl
  have hriP : ∀ (i : S) q, q ∈ intrinsicInterior ℝ (Pp i) ↔
      (q.1 ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.1 : Set V)) ∧ p q.1 = b) ∧
        q.2 ∈ intrinsicInterior ℝ (convexHull ℝ (i.1.2 : Set U)) := fun i q => by
    rw [mem_intrinsicInterior_prod, hriB]
  -- prescribed points over the centroids of the faces of `D`
  have hct : ∀ i : S, ∃ x ∈ intrinsicInterior ℝ (Pt i), p x = (i.1.2 : Finset U).centroid ℝ id :=
    fun i => exists_mem_intrinsicInterior_inter_preimage_eq p (convex_convexHull ℝ _)
      (convex_convexHull ℝ _)
      ((Geometry.SimplicialComplex.convexHull_subset_space i.2.2.1).trans
        (hDΔ.trans (intrinsicInterior_subset.trans (hcov _ i.2.1 i.2.2.2))))
      (hwitF i) (hFcen _ i.2.2.1)
  choose ct hct hctp using hct
  choose zb hzb hzbp using hwitb
  let cp : S → V × U := fun i => (zb i, (i.1.2 : Finset U).centroid ℝ id)
  have hcp : ∀ i, cp i ∈ intrinsicInterior ℝ (Pp i) := fun i =>
    (hriP i _).2 ⟨⟨hzb i, hzbp i⟩, hFcen _ i.2.2.1⟩
  -- the two cell families
  have hPt : IsCellFamily Pt ct := by
    refine ⟨fun i => (i.1.1.finite_toSet.isCompact_convexHull ℝ).inter_right
      ((i.1.2.finite_toSet.isClosed_convexHull ℝ).preimage hpc), fun i =>
      (convex_convexHull ℝ _).inter ((convex_convexHull ℝ _).affine_preimage p), hct,
      fun i j hij => ?_, fun i x hx => ?_⟩
    · refine disjoint_left.2 fun x hxi hxj => hij ?_
      rw [hriT] at hxi hxj
      exact Subtype.ext (Prod.ext
        (SimplicialComplex.eq_of_mem_intrinsicInterior i.2.1 j.2.1 hxi.1 hxj.1)
        (SimplicialComplex.eq_of_mem_intrinsicInterior i.2.2.1 j.2.2.1 hxi.2 hxj.2))
    · obtain ⟨σ', hσ', hσ'σ, hxσ'⟩ :=
        SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior i.2.1 hx.1
      obtain ⟨F', hF', hF'F, hxF'⟩ :=
        SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior i.2.2.1 hx.2
      exact ⟨⟨(σ', F'), hσ', hF', x, hxσ', hFΔ _ hF' hxF'⟩, (hriT _ x).2 ⟨hxσ', hxF'⟩,
        inter_subset_inter (convexHull_mono (Finset.coe_subset.2 hσ'σ))
          (preimage_mono (convexHull_mono (Finset.coe_subset.2 hF'F)))⟩
  have hPp : IsCellFamily Pp cp := by
    refine ⟨fun i => ((i.1.1.finite_toSet.isCompact_convexHull ℝ).inter_right
      ((isClosed_singleton (x := b)).preimage hpc)).prod
        (i.1.2.finite_toSet.isCompact_convexHull ℝ), fun i =>
      ((convex_convexHull ℝ _).inter ((convex_singleton b).affine_preimage p)).prod
        (convex_convexHull ℝ _), hcp, fun i j hij => ?_, fun i q hq => ?_⟩
    · refine disjoint_left.2 fun q hqi hqj => hij ?_
      rw [hriP] at hqi hqj
      exact Subtype.ext (Prod.ext
        (SimplicialComplex.eq_of_mem_intrinsicInterior i.2.1 j.2.1 hqi.1.1 hqj.1.1)
        (SimplicialComplex.eq_of_mem_intrinsicInterior i.2.2.1 j.2.2.1 hqi.2 hqj.2))
    · obtain ⟨⟨hq1, hq1b⟩, hq2⟩ := hq
      obtain ⟨σ', hσ', hσ'σ, hxσ'⟩ :=
        SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior i.2.1 hq1
      obtain ⟨F', hF', hF'F, hxF'⟩ :=
        SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior i.2.2.1 hq2
      have hpb : p q.1 = b := hq1b
      exact ⟨⟨(σ', F'), hσ', hF', q.1, hxσ', hpb ▸ hb⟩, (hriP _ q).2 ⟨⟨hxσ', hpb⟩, hxF'⟩,
        prod_mono (inter_subset_inter_left _ (convexHull_mono (Finset.coe_subset.2 hσ'σ)))
          (convexHull_mono (Finset.coe_subset.2 hF'F))⟩
  -- both families are ordered like the pairs `(σ, F)`
  have hordT : ∀ i j : S, Pt i ⊆ Pt j ↔ i.1.1 ⊆ j.1.1 ∧ i.1.2 ⊆ j.1.2 := fun i j => by
    refine ⟨fun h => ?_, fun h => inter_subset_inter (convexHull_mono (Finset.coe_subset.2 h.1))
      (preimage_mono (convexHull_mono (Finset.coe_subset.2 h.2)))⟩
    have h1 := (hriT i _).1 (hct i)
    have h2 := h (intrinsicInterior_subset (hct i))
    exact ⟨subset_of_mem_intrinsicInterior j.2.1 i.2.1 h1.1 h2.1,
      subset_of_mem_intrinsicInterior j.2.2.1 i.2.2.1 h1.2 h2.2⟩
  have hordP : ∀ i j : S, Pp i ⊆ Pp j ↔ i.1.1 ⊆ j.1.1 ∧ i.1.2 ⊆ j.1.2 := fun i j => by
    refine ⟨fun h => ?_, fun h => prod_mono (inter_subset_inter_left _
      (convexHull_mono (Finset.coe_subset.2 h.1))) (convexHull_mono (Finset.coe_subset.2 h.2))⟩
    have h1 := (hriP i _).1 (hcp i)
    have h2 := h (intrinsicInterior_subset (hcp i))
    exact ⟨subset_of_mem_intrinsicInterior j.2.1 i.2.1 h1.1.1 h2.1.1,
      subset_of_mem_intrinsicInterior j.2.2.1 i.2.2.1 h1.2 h2.2⟩
  have hord : ∀ i j, Pp i ⊆ Pp j ↔ Pt i ⊆ Pt j := fun i j => (hordP i j).trans (hordT i j).symm
  -- the unions
  have hUT : ⋃ i, Pt i = K.space ∩ p ⁻¹' D.space := by
    refine Subset.antisymm (iUnion_subset fun i x hx =>
      ⟨SimplicialComplex.convexHull_subset_space i.2.1 hx.1,
        SimplicialComplex.convexHull_subset_space i.2.2.1 hx.2⟩) ?_
    rintro x ⟨hxK, hxD⟩
    obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxK
    obtain ⟨F, ⟨hF, hxF⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior
      (show p x ∈ D.space from hxD)
    exact mem_iUnion.2 ⟨⟨(σ, F), hσ, hF, x, hxσ, hFΔ _ hF hxF⟩, intrinsicInterior_subset hxσ,
      show p x ∈ _ from intrinsicInterior_subset hxF⟩
  have hUP : ⋃ i, Pp i = (K.space ∩ p ⁻¹' {b}) ×ˢ D.space := by
    refine Subset.antisymm (iUnion_subset fun i q hq =>
      ⟨⟨SimplicialComplex.convexHull_subset_space i.2.1 hq.1.1, hq.1.2⟩,
        SimplicialComplex.convexHull_subset_space i.2.2.1 hq.2⟩) ?_
    rintro q ⟨⟨hqK, hqb⟩, hqD⟩
    have hpb : p q.1 = b := hqb
    obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hqK
    obtain ⟨F, ⟨hF, hxF⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hqD
    exact mem_iUnion.2 ⟨⟨(σ, F), hσ, hF, q.1, hxσ, hpb ▸ hb⟩,
      ⟨intrinsicInterior_subset hxσ, hqb⟩, intrinsicInterior_subset hxF⟩
  -- the CE maps
  refine ⟨ceMap Pp cp ct, ceMap Pt ct cp, hUP ▸ isPiecewiseAffineOn_ceMap hPp,
    hUT ▸ isPiecewiseAffineOn_ceMap hPt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [← hUP] at hz
    rw [← hUT]
    exact ceMap_mem_iUnion hPp hPt hord hz
  · intro z hz
    rw [← hUT] at hz
    rw [← hUP]
    exact ceMap_mem_iUnion hPt hPp (fun i j => (hord i j).symm) hz
  · intro z hz
    rw [← hUP] at hz
    exact ceMap_ceMap hPp hPt hord hz
  · intro z hz
    rw [← hUT] at hz
    exact ceMap_ceMap hPt hPp (fun i j => (hord i j).symm) hz
  · intro z hz
    rw [← hUP] at hz
    exact affine_ceMap hPp (LinearMap.snd ℝ V U).toAffineMap p (fun i => hctp i) hz
  · intro A hAK z hz
    have hz' := hz
    rw [← hUP] at hz'
    have hAT : ∀ y ∈ K.space ∩ p ⁻¹' D.space, y ∈ A.space ↔
        ∃ i : S, i.1.1 ∈ A.faces ∧ y ∈ Pt i := by
      rintro y ⟨-, hyD⟩
      constructor
      · intro hyA
        obtain ⟨a, ha, hya⟩ := SimplicialComplex.mem_space_iff.1 hyA
        obtain ⟨t, ht, -, hyt⟩ :=
          SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior ha hya
        obtain ⟨F, ⟨hF, hyF⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior
          (show p y ∈ D.space from hyD)
        exact ⟨⟨(t, F), hAK ht, hF, y, hyt, hFΔ _ hF hyF⟩, ht, intrinsicInterior_subset hyt,
          show p y ∈ _ from intrinsicInterior_subset hyF⟩
      · rintro ⟨i, hiA, hy⟩
        exact SimplicialComplex.convexHull_subset_space hiA hy.1
    have hAP : ∀ q ∈ (K.space ∩ p ⁻¹' {b}) ×ˢ D.space, q.1 ∈ A.space ↔
        ∃ i : S, i.1.1 ∈ A.faces ∧ q ∈ Pp i := by
      rintro q ⟨⟨-, hqb⟩, hqD⟩
      have hpb : p q.1 = b := hqb
      constructor
      · intro hqA
        obtain ⟨a, ha, hqa⟩ := SimplicialComplex.mem_space_iff.1 hqA
        obtain ⟨t, ht, -, hqt⟩ :=
          SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior ha hqa
        obtain ⟨F, ⟨hF, hqF⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hqD
        exact ⟨⟨(t, F), hAK ht, hF, q.1, hqt, hpb ▸ hb⟩, ht,
          ⟨intrinsicInterior_subset hqt, hqb⟩, intrinsicInterior_subset hqF⟩
      · rintro ⟨i, hiA, hq⟩
        exact SimplicialComplex.convexHull_subset_space hiA hq.1.1
    have hHz : ceMap Pp cp ct z ∈ K.space ∩ p ⁻¹' D.space := by
      rw [← hUT]; exact ceMap_mem_iUnion hPp hPt hord hz'
    rw [hAT _ hHz, hAP _ hz]
    exact exists_congr fun i => and_congr_right fun _ => ceMap_mem_iff hPp hPt hord hz' i

end TopComb.MW.L4.Slicing
