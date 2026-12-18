module

public import TopComb.Cech.OrientationSubspace
public import TopComb.Cech.StrongExcision
public import TopComb.Cech.DiskProduct

@[expose] public section

/-!
# Orientations of products with `ℝᵐ`

For a locally compact Hausdorff space `X` and an open set `U ⊆ X`, the groups
`Ȟⁱ(X⁺, X⁺ − U; M)` and `Ȟⁱ⁺¹((X × ℝ)⁺, (X × ℝ)⁺ − U × ℝ; M)` are isomorphic, compatibly with
the extensions to `∞`. The isomorphism is the suspension of the segment
(`Cech.segSuspensionEquiv`, `X⁺ × [-1, 1]` relative to `X⁺ × {±1} ∪ (X⁺ − U) × [-1, 1]`)
followed by the map of the collapse `X⁺ × [-1, 1] → (X × ℝ)⁺` (`Cech.suspCollapse`), which
identifies `X × (-1, 1)` with `X × ℝ` and sends the rest to `∞`; it is a relative homeomorphism
of compact pairs (`Cech.bijective_cohomologyMap_of_relHomeomorph`).

* `Cech.suspMap`: `Ȟⁱ⁺¹((X × ℝ)⁺, B; M) ≅ Ȟⁱ(X⁺, C; M)` for closed `C ∋ ∞` and the
  corresponding `B`, natural in the restrictions (`Cech.suspMap_restrictMap`);
* `Cech.injective_toInftyMap_prod_iff`: `Ȟⁱ⁺¹((X × ℝ)⁺, (X × ℝ)⁺ − U × ℝ) → Ȟⁱ⁺¹((X × ℝ)⁺, ∞)`
  is injective if and only if `Ȟⁱ(X⁺, X⁺ − U) → Ȟⁱ(X⁺, ∞)` is;
* `Cech.isOrientable_prod_iff`: for a Hausdorff, second countable space `X` that is locally
  Euclidean of dimension `n`, `X × ℝᵐ` is `R`-orientable (in dimension `n + m`) if and only if
  `X` is `R`-orientable (Bredon, *Introduction to Compact Transformation Groups*, p. 186, the
  proof of Proposition IV.3.11).
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

/-! ### The open segment -/

section Segment

/-- **`ℝ` as the open segment** `(-1, 1) ⊆ [-1, 1]`: `s ↦ s / √(1 + s²)`. -/
def segEmbed (s : ℝ) : Seg :=
  ⟨Homeomorph.unitBall s, by
    have h := mem_ball_zero_iff.1 (Homeomorph.unitBall s).2
    rw [Real.norm_eq_abs] at h
    exact abs_le.1 h.le⟩

theorem abs_segEmbed_lt (s : ℝ) : |(segEmbed s : ℝ)| < 1 := by
  have h := mem_ball_zero_iff.1 (Homeomorph.unitBall s).2
  rwa [Real.norm_eq_abs] at h

theorem abs_le_one_of_seg (t : Seg) : |(t : ℝ)| ≤ 1 :=
  abs_le.2 t.2

theorem mem_range_segEmbed {t : Seg} : t ∈ range segEmbed ↔ |(t : ℝ)| < 1 := by
  refine ⟨fun ⟨s, hs⟩ => hs ▸ abs_segEmbed_lt s, fun ht => ?_⟩
  have hb : (t : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by
    rwa [mem_ball_zero_iff, Real.norm_eq_abs]
  refine ⟨Homeomorph.unitBall.symm ⟨t, hb⟩, Subtype.ext ?_⟩
  change ((Homeomorph.unitBall (Homeomorph.unitBall.symm ⟨(t : ℝ), hb⟩) : ℝ)) = t
  rw [Homeomorph.apply_symm_apply]

theorem isOpenEmbedding_segEmbed : IsOpenEmbedding segEmbed := by
  have hsub : Metric.ball (0 : ℝ) 1 ⊆ Icc (-1) 1 := fun t ht => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    exact abs_le.1 ht.le
  have hi : IsOpenEmbedding (inclusion hsub) :=
    ⟨IsEmbedding.inclusion hsub, by
      rw [range_inclusion]
      exact Metric.isOpen_ball.preimage continuous_subtype_val⟩
  exact hi.comp (Homeomorph.unitBall (E := ℝ)).isOpenEmbedding

end Segment

/-! ### The collapse `X⁺ × [-1, 1] → (X × ℝ)⁺` -/

section Collapse

variable (X : Type u) [TopologicalSpace X]

/-- **`X × ℝ` inside `X⁺ × [-1, 1]`**: `(x, s) ↦ (x, s / √(1 + s²))`. -/
def suspEmbed : X × ℝ → OnePoint X × Seg :=
  Prod.map (↑) segEmbed

theorem isOpenEmbedding_suspEmbed : IsOpenEmbedding (suspEmbed X) :=
  OnePoint.isOpenEmbedding_coe.prodMap isOpenEmbedding_segEmbed

variable {X}

omit [TopologicalSpace X] in
theorem mem_range_suspEmbed {z : OnePoint X × Seg} :
    z ∈ range (suspEmbed X) ↔ z.1 ≠ ∞ ∧ |(z.2 : ℝ)| < 1 := by
  rw [suspEmbed, range_prodMap, mem_prod, ← mem_range_segEmbed, OnePoint.ne_infty_iff_exists]
  rfl

open scoped Classical in
/-- **The collapse `X⁺ × [-1, 1] → (X × ℝ)⁺`**: the identification of `X × (-1, 1)` with
`X × ℝ` (`Cech.suspEmbed`), and `∞` on `X⁺ × {±1} ∪ {∞} × [-1, 1]`. -/
def suspCollapse (z : OnePoint X × Seg) : OnePoint (X × ℝ) :=
  if h : ∃ y, suspEmbed X y = z then (h.choose : OnePoint (X × ℝ)) else ∞

theorem suspCollapse_suspEmbed (y : X × ℝ) : suspCollapse (suspEmbed X y) = y := by
  have h : ∃ y', suspEmbed X y' = suspEmbed X y := ⟨y, rfl⟩
  simp only [suspCollapse, h, ↓reduceDIte]
  rw [(isOpenEmbedding_suspEmbed X).injective h.choose_spec]

omit [TopologicalSpace X] in
theorem suspCollapse_of_notMem {z : OnePoint X × Seg} (hz : z ∉ range (suspEmbed X)) :
    suspCollapse z = ∞ := by
  simp only [suspCollapse, show ¬∃ y, suspEmbed X y = z from hz, ↓reduceDIte]

theorem preimage_suspCollapse_image_coe (S : Set (X × ℝ)) :
    suspCollapse ⁻¹' ((↑) '' S : Set (OnePoint (X × ℝ))) = suspEmbed X '' S := by
  ext z
  by_cases hz : z ∈ range (suspEmbed X)
  · obtain ⟨y, rfl⟩ := hz
    simp only [mem_preimage, suspCollapse_suspEmbed, mem_image, OnePoint.coe_eq_coe,
      exists_eq_right, (isOpenEmbedding_suspEmbed X).injective.eq_iff]
  · rw [mem_preimage, suspCollapse_of_notMem hz]
    exact ⟨fun ⟨_, _, h⟩ => absurd h (OnePoint.coe_ne_infty _),
      fun ⟨y, _, hy⟩ => absurd ⟨y, hy⟩ hz⟩

variable [LocallyCompactSpace X] [T2Space X]

theorem continuous_suspCollapse : Continuous (suspCollapse (X := X)) := by
  refine continuous_def.2 fun V hV => ?_
  by_cases h : (∞ : OnePoint (X × ℝ)) ∈ V
  · obtain ⟨hKc, hKk⟩ := (OnePoint.isOpen_iff_of_mem h).1 hV
    set K : Set (X × ℝ) := ((↑) ⁻¹' V)ᶜ
    have e : V = ((↑) '' K : Set (OnePoint (X × ℝ)))ᶜ := by
      ext z
      induction z using OnePoint.rec with
      | infty => simpa using h
      | coe y => simp [K]
    rw [e, preimage_compl, preimage_suspCollapse_image_coe]
    exact ((hKk.image (isOpenEmbedding_suspEmbed X).continuous).isClosed).isOpen_compl
  · have hU := (OnePoint.isOpen_iff_of_notMem h).1 hV
    have e : V = ((↑) '' ((↑) ⁻¹' V : Set (X × ℝ)) : Set (OnePoint (X × ℝ))) := by
      ext z
      induction z using OnePoint.rec with
      | infty => simpa using h
      | coe y => simp
    rw [e, preimage_suspCollapse_image_coe]
    exact (isOpenEmbedding_suspEmbed X).isOpenMap _ hU

omit [LocallyCompactSpace X] [T2Space X] in
theorem surjective_suspCollapse : Function.Surjective (suspCollapse (X := X)) := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
    refine ⟨(∞, segEmbed 0), suspCollapse_of_notMem fun h => ?_⟩
    exact (mem_range_suspEmbed.1 h).1 rfl
  | coe y => exact ⟨suspEmbed X y, suspCollapse_suspEmbed y⟩

omit [LocallyCompactSpace X] [T2Space X] in
/-- **The relative sets of the collapse**: for `C ⊆ X⁺` and `B ⊆ (X × ℝ)⁺` containing `∞` with
`(x, s) ∈ B ↔ x ∈ C`, the preimage of `B` is `X⁺ × {±1} ∪ C × [-1, 1]`. -/
theorem preimage_suspCollapse_eq_segRel {C : Set (OnePoint X)} (hC : ∞ ∈ C)
    {B : Set (OnePoint (X × ℝ))} (hB : ∞ ∈ B)
    (hBC : ∀ y : X × ℝ, (y : OnePoint (X × ℝ)) ∈ B ↔ (y.1 : OnePoint X) ∈ C) :
    suspCollapse ⁻¹' B = segRel C := by
  ext z
  by_cases hz : z ∈ range (suspEmbed X)
  · obtain ⟨y, rfl⟩ := hz
    rw [mem_preimage, suspCollapse_suspEmbed, hBC, segRel]
    simp only [mem_union, mem_ofPred_eq, mem_preimage]
    exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' (abs_segEmbed_lt y.2).ne) id⟩
  · rw [mem_preimage, suspCollapse_of_notMem hz]
    refine ⟨fun _ => ?_, fun _ => hB⟩
    rw [mem_range_suspEmbed, not_and_or, not_not, not_lt] at hz
    rcases hz with hz | hz
    · exact Or.inr (show z.1 ∈ C from hz ▸ hC)
    · exact Or.inl (le_antisymm (abs_le_one_of_seg z.2) hz)

omit [LocallyCompactSpace X] [T2Space X] in
theorem injOn_suspCollapse {C : Set (OnePoint X)} (hC : ∞ ∈ C) :
    InjOn (suspCollapse (X := X)) (segRel C)ᶜ := by
  have hsub : (segRel C)ᶜ ⊆ range (suspEmbed X) := fun z hz => by
    simp only [segRel, mem_compl_iff, mem_union, mem_ofPred_eq, mem_preimage, not_or] at hz
    refine mem_range_suspEmbed.2 ⟨fun h => hz.2 (h ▸ hC), ?_⟩
    exact lt_of_le_of_ne (abs_le_one_of_seg z.2) hz.1
  rintro z₁ hz₁ z₂ hz₂ h
  obtain ⟨y₁, rfl⟩ := hsub hz₁
  obtain ⟨y₂, rfl⟩ := hsub hz₂
  rw [suspCollapse_suspEmbed, suspCollapse_suspEmbed] at h
  rw [OnePoint.coe_injective h]

/-! ### The suspension isomorphism -/

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

theorem bijective_cohomologyMap_suspCollapse {C : Set (OnePoint X)} (hC : ∞ ∈ C)
    {B : Set (OnePoint (X × ℝ))} (hB : suspCollapse ⁻¹' B = segRel C) :
    Function.Bijective (cohomologyMap .rel M i continuous_suspCollapse (punit_equivariant _)
      hB.ge).hom :=
  bijective_cohomologyMap_of_relHomeomorph M i continuous_suspCollapse surjective_suspCollapse hB
    (injOn_suspCollapse hC)

/-- **The suspension isomorphism of the one-point compactification**:
`Ȟⁱ⁺¹((X × ℝ)⁺, B; M) ≅ Ȟⁱ(X⁺, C; M)` for a closed set `C ∋ ∞` of `X⁺` and `B ⊆ (X × ℝ)⁺` with
preimage `X⁺ × {±1} ∪ C × [-1, 1]` under the collapse `X⁺ × [-1, 1] → (X × ℝ)⁺`: the map of the
collapse followed by the inverse of the suspension isomorphism of the segment. -/
def suspMap {C : Set (OnePoint X)} (hCc : IsClosed C) (hC : ∞ ∈ C)
    {B : Set (OnePoint (X × ℝ))} (hB : suspCollapse ⁻¹' B = segRel C) :
    cohomology PUnit.{1} (OnePoint (X × ℝ)) B M (i + 1) ≃ₗ[R]
      cohomology PUnit.{1} (OnePoint X) C M i :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyMap_suspCollapse M (i + 1) hC hB)).trans
    (segSuspensionEquiv hCc M i).symm

/-- **The suspension isomorphism commutes with the restrictions.** -/
theorem suspMap_restrictMap {C C' : Set (OnePoint X)} (hCc : IsClosed C) (hC : ∞ ∈ C)
    (hCc' : IsClosed C') (hC' : ∞ ∈ C') (hCC' : C ⊆ C') {B B' : Set (OnePoint (X × ℝ))}
    (hB : suspCollapse ⁻¹' B = segRel C) (hB' : suspCollapse ⁻¹' B' = segRel C') (hBB' : B ⊆ B')
    (b : cohomology PUnit.{1} (OnePoint (X × ℝ)) B' M (i + 1)) :
    suspMap M i hCc hC hB ((restrictMap M (i + 1) hBB').hom b) =
      (restrictMap M i hCC').hom (suspMap M i hCc' hC' hB' b) := by
  apply (segSuspensionEquiv hCc M i).injective
  have hnat := segSuspensionEquiv_naturality hCc hCc' M continuous_id hCC' i
    (suspMap M i hCc' hC' hB' b)
  have hid : ∀ {S T : Set (OnePoint X)} (h : S ⊆ T),
      cohomologyMap .rel M i continuous_id (fun _ _ => rfl) h = restrictMap M i h := fun h =>
    cohomologyMap_id_eq_cohomologyMapOfSubset M i h h
  have hid' : ∀ {S T : Set (OnePoint X × Seg)} (h : S ⊆ T) (h' : S ⊆ Prod.map id id ⁻¹' T),
      cohomologyMap .rel M (i + 1) (continuous_id.prodMap continuous_id) (fun _ _ => rfl) h' =
        restrictMap M (i + 1) h := fun h h' =>
    cohomologyMap_id_eq_cohomologyMapOfSubset M (i + 1) h h'
  rw [hid] at hnat
  rw [hnat, hid' (segRel_subset (f := id) hCC')]
  simp only [suspMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.ofBijective_apply]
  rw [cohomologyMap_restrictMap_apply M (i + 1) continuous_suspCollapse hBB' hB.ge
      (hB.ge.trans (preimage_mono hBB')),
    restrictMap_cohomologyMap_apply M (i + 1) continuous_suspCollapse
      (segRel_subset (f := id) hCC') hB'.ge (hB.ge.trans (preimage_mono hBB'))]

end Collapse

/-! ### Cells of products -/

section Cells

/-- **`ℝⁿ × ℝᵐ ≅ ℝⁿ⁺ᵐ`.** -/
def euclideanProdHomeomorph (n m : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin (n + m)) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.prodCongr
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph).trans
    ((Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
      (Homeomorph.piCongrLeft (Y := fun _ => ℝ) finSumFinEquiv)).trans
      (EuclideanSpace.equiv (Fin (n + m)) ℝ).toHomeomorph.symm)

/-- **`ℝ ≅ ℝ¹`.** -/
def realHomeomorphEuclidean : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- **Products of cells**: for an open `n`-cell `U` of `X`, `U × ℝᵐ` is an open `(n + m)`-cell
of `X × ℝᵐ`. -/
theorem IsOpenCell.prod {U : Set X} (hU : IsOpenCell n U) (m : ℕ) :
    IsOpenCell (n + m) (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨e⟩ := hU.2
  exact ⟨hU.isOpen.prod isOpen_univ, ⟨(Homeomorph.Set.prod U univ).trans
    ((e.prodCongr (Homeomorph.Set.univ _)).trans (euclideanProdHomeomorph n m))⟩⟩

/-- **Products of cells with `ℝ`**: for an open `n`-cell `U` of `X`, `U × ℝ` is an open
`(n + 1)`-cell of `X × ℝ`. -/
theorem IsOpenCell.prod_real {U : Set X} (hU : IsOpenCell n U) :
    IsOpenCell (n + 1) (U ×ˢ (univ : Set ℝ)) := by
  obtain ⟨e⟩ := hU.2
  exact ⟨hU.isOpen.prod isOpen_univ, ⟨(Homeomorph.Set.prod U univ).trans
    ((e.prodCongr ((Homeomorph.Set.univ ℝ).trans realHomeomorphEuclidean)).trans
      (euclideanProdHomeomorph n 1))⟩⟩

/-- **Products of locally Euclidean spaces with `ℝᵐ`**: if `X` is locally Euclidean of dimension
`n`, then `X × ℝᵐ` is locally Euclidean of dimension `n + m`. -/
theorem IsLocallyEuclidean.prod (hX : IsLocallyEuclidean n X) (m : ℕ) :
    IsLocallyEuclidean (n + m) (X × EuclideanSpace ℝ (Fin m)) := fun p => by
  obtain ⟨U, hU, hx⟩ := hX p.1
  exact ⟨_, hU.prod m, ⟨hx, mem_univ _⟩⟩

/-- **Products of locally Euclidean spaces with `ℝ`.** -/
theorem IsLocallyEuclidean.prod_real (hX : IsLocallyEuclidean n X) :
    IsLocallyEuclidean (n + 1) (X × ℝ) := fun p => by
  obtain ⟨U, hU, hx⟩ := hX p.1
  exact ⟨_, hU.prod_real, ⟨hx, mem_univ _⟩⟩

/-- **Locally Euclidean spaces are locally connected.** -/
theorem IsLocallyEuclidean.locallyConnectedSpace (hX : IsLocallyEuclidean n X) :
    LocallyConnectedSpace X :=
  locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x W hW => by
    obtain ⟨U, _, hU, hxU, -, hUL, hLW⟩ := hX.exists_isOpenCell_subset hW
    exact ⟨U, hUL.trans hLW, hU.isOpen, hxU, hU.isConnected⟩

end Cells

/-! ### Orientations of products -/

section Orientation

variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

omit [LocallyCompactSpace X] [T2Space X] in
theorem preimage_suspCollapse_onePointCompl (U : Set X) :
    suspCollapse ⁻¹' onePointCompl (U ×ˢ (univ : Set ℝ)) = segRel (onePointCompl U) :=
  preimage_suspCollapse_eq_segRel (infty_mem_onePointCompl U) (infty_mem_onePointCompl _)
    fun y => by simp only [coe_mem_onePointCompl, mem_prod, mem_univ, and_true]

omit [LocallyCompactSpace X] [T2Space X] in
theorem preimage_suspCollapse_infty :
    suspCollapse ⁻¹' ({∞} : Set (OnePoint (X × ℝ))) = segRel ({∞} : Set (OnePoint X)) :=
  preimage_suspCollapse_eq_segRel rfl rfl fun y => by
    simp only [mem_singleton_iff, OnePoint.coe_ne_infty]

/-- **The suspension isomorphism for an open set**:
`Ȟⁱ⁺¹((X × ℝ)⁺, (X × ℝ)⁺ − U × ℝ; M) ≅ Ȟⁱ(X⁺, X⁺ − U; M)`. -/
def suspCompactMap {U : Set X} (hU : IsOpen U) :
    compactCohomology (X × ℝ) (U ×ˢ (univ : Set ℝ)) M (i + 1) ≃ₗ[R] compactCohomology X U M i :=
  suspMap M i (isClosed_onePointCompl hU) (infty_mem_onePointCompl U)
    (preimage_suspCollapse_onePointCompl U)

/-- **The suspension isomorphism at `∞`**: `Ȟⁱ⁺¹((X × ℝ)⁺, ∞; M) ≅ Ȟⁱ(X⁺, ∞; M)`. -/
def suspInftyMap :
    cohomology PUnit.{1} (OnePoint (X × ℝ)) {∞} M (i + 1) ≃ₗ[R]
      cohomology PUnit.{1} (OnePoint X) {∞} M i :=
  suspMap M i isClosed_singleton rfl preimage_suspCollapse_infty

/-- **The suspension isomorphisms commute with the extensions to `∞`.** -/
theorem suspInftyMap_toInftyMap {U : Set X} (hU : IsOpen U)
    (b : compactCohomology (X × ℝ) (U ×ˢ (univ : Set ℝ)) M (i + 1)) :
    suspInftyMap M i ((toInftyMap M (i + 1) (U ×ˢ (univ : Set ℝ))).hom b) =
      (toInftyMap M i U).hom (suspCompactMap M i hU b) :=
  suspMap_restrictMap M i isClosed_singleton rfl (isClosed_onePointCompl hU)
    (infty_mem_onePointCompl U) (singleton_infty_subset_onePointCompl U) _ _ _ b

/-- **Injectivity of the extensions for products with `ℝ`**: for an open set `U` of a locally
compact Hausdorff space `X`, `Ȟⁱ⁺¹((X × ℝ)⁺, (X × ℝ)⁺ − U × ℝ; M) → Ȟⁱ⁺¹((X × ℝ)⁺, ∞; M)` is
injective if and only if `Ȟⁱ(X⁺, X⁺ − U; M) → Ȟⁱ(X⁺, ∞; M)` is. -/
theorem injective_toInftyMap_prod_iff {U : Set X} (hU : IsOpen U) :
    Function.Injective (toInftyMap M (i + 1) (U ×ˢ (univ : Set ℝ))).hom ↔
      Function.Injective (toInftyMap M i U).hom := by
  have e : ⇑(suspInftyMap M i) ∘ (toInftyMap M (i + 1) (U ×ˢ (univ : Set ℝ))).hom =
      (toInftyMap M i U).hom ∘ suspCompactMap M i hU :=
    funext (suspInftyMap_toInftyMap M i hU)
  constructor
  · intro h a b hab
    have h' : Function.Injective ((toInftyMap M i U).hom ∘ suspCompactMap M i hU) :=
      e ▸ (suspInftyMap M i).injective.comp h
    obtain ⟨a, rfl⟩ := (suspCompactMap M i hU).surjective a
    obtain ⟨b, rfl⟩ := (suspCompactMap M i hU).surjective b
    exact congrArg _ (h' hab)
  · intro h
    have h' : Function.Injective
        (⇑(suspInftyMap M i) ∘ (toInftyMap M (i + 1) (U ×ˢ (univ : Set ℝ))).hom) :=
      e ▸ h.comp (suspCompactMap M i hU).injective
    exact h'.of_comp

omit [LocallyCompactSpace X] in
/-- **Orientations of products with `ℝ`, connected case.** -/
theorem isOrientable_prod_real_iff_of_preconnected [SecondCountableTopology X]
    [PreconnectedSpace X] {n : ℕ} (hX : IsLocallyEuclidean n X) (x : X) :
    IsOrientable R (n + 1) (X × ℝ) ↔ IsOrientable R n X := by
  have := hX.locallyCompactSpace
  obtain ⟨U, hU, -⟩ := hX x
  have hinj := injective_toInftyMap_prod_iff (Smith.fieldCoeff.{v, u} R) n hU.isOpen
  constructor
  · intro h
    exact isOrientable_of_injective_toInftyMap hX hU
      (hinj.1 (h.injective_toInftyMap hX.prod_real hU.prod_real))
  · intro h
    exact isOrientable_of_injective_toInftyMap hX.prod_real hU.prod_real
      (hinj.2 (h.injective_toInftyMap hX hU))

omit [LocallyCompactSpace X] [T2Space X] in
/-- The component of `(x, t)` in `X × ℝ` is the component of `x` times `ℝ`. -/
def connectedComponentProdRealHomeomorph (p : X × ℝ) :
    connectedComponent p ≃ₜ connectedComponent p.1 × ℝ :=
  (Homeomorph.setCongr (by
      rw [connectedComponent_prod, PreconnectedSpace.connectedComponent_eq_univ p.2])).trans
    ((Homeomorph.Set.prod _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ ℝ)))

omit [LocallyCompactSpace X] in
/-- **Orientations of products with `ℝ`** (Bredon, p. 186): for a Hausdorff, second countable
space `X` that is locally Euclidean of dimension `n`, `X × ℝ` is `R`-orientable in dimension
`n + 1` if and only if `X` is `R`-orientable. Through the suspension isomorphisms
(`Cech.injective_toInftyMap_prod_iff`), on each component. -/
theorem isOrientable_prod_real_iff [SecondCountableTopology X] {n : ℕ}
    (hX : IsLocallyEuclidean n X) : IsOrientable R (n + 1) (X × ℝ) ↔ IsOrientable R n X := by
  have := hX.locallyCompactSpace
  have := hX.locallyConnectedSpace
  have := hX.prod_real.locallyConnectedSpace
  have hC : ∀ x : X, IsOrientable R (n + 1) (connectedComponent x × ℝ) ↔
      IsOrientable R n (connectedComponent x) := fun x => by
    have : PreconnectedSpace (connectedComponent x) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponent
    exact isOrientable_prod_real_iff_of_preconnected (hX.subtype isOpen_connectedComponent)
      ⟨x, mem_connectedComponent⟩
  rw [isOrientable_iff_connectedComponent, isOrientable_iff_connectedComponent]
  constructor
  · intro h x
    exact (hC x).1 ((h (x, 0)).of_homeomorph (connectedComponentProdRealHomeomorph (x, 0)).symm)
  · intro h p
    exact ((hC p.1).2 (h p.1)).of_homeomorph (connectedComponentProdRealHomeomorph p)

/-- **`X × ℝᵐ⁺¹ ≅ (X × ℝᵐ) × ℝ`.** -/
def prodEuclideanSuccHomeomorph (X : Type*) [TopologicalSpace X] (m : ℕ) :
    X × EuclideanSpace ℝ (Fin (m + 1)) ≃ₜ (X × EuclideanSpace ℝ (Fin m)) × ℝ :=
  ((Homeomorph.refl X).prodCongr ((euclideanProdHomeomorph m 1).symm.trans
    ((Homeomorph.refl _).prodCongr realHomeomorphEuclidean.symm))).trans
    (Homeomorph.prodAssoc _ _ _).symm

omit [LocallyCompactSpace X] in
/-- **Orientations of products with `ℝᵐ`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 186, the proof of Proposition IV.3.11): for a Hausdorff, second countable space `X`
that is locally Euclidean of dimension `n`, `X × ℝᵐ` is `R`-orientable in dimension `n + m` if
and only if `X` is `R`-orientable. -/
theorem isOrientable_prod_iff [SecondCountableTopology X] {n : ℕ} (hX : IsLocallyEuclidean n X)
    (m : ℕ) : IsOrientable R (n + m) (X × EuclideanSpace ℝ (Fin m)) ↔ IsOrientable R n X := by
  induction m with
  | zero =>
    have e : X × EuclideanSpace ℝ (Fin 0) ≃ₜ X :=
      Homeomorph.prodUnique X (EuclideanSpace ℝ (Fin 0))
    exact ⟨fun h => h.of_homeomorph e.symm, fun h => h.of_homeomorph e⟩
  | succ m ih =>
    have e := prodEuclideanSuccHomeomorph X m
    rw [← ih, ← isOrientable_prod_real_iff (hX.prod m)]
    exact ⟨fun h => h.of_homeomorph e.symm, fun h => h.of_homeomorph e⟩

end Orientation

end TopComb.Cech
