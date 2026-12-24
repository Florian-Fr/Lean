module

public import TopComb.EquivariantRetracts.Quotients

/-!
# Unions of `G`-ENRs

Let `G` be a compact Lie group and `M` a `G`-ENR.

* `TopComb.IsGENR.exists_map_near`: an equivariant map from a closed invariant subset of `M` to an
  invariant subspace of `M` which is a `G`-ENR extends to a neighbourhood.
* `TopComb.IsGENR.union`: if `A` and `B` are closed invariant subspaces of `M` such that `A`, `B`
  and `A ∩ B` are `G`-ENRs, then `A ∪ B` is a `G`-ENR.

The proof follows the one for spaces without group action (A. Dold, *Lectures on Algebraic
Topology*, Section IV.8): `M` is the union of two closed invariant sets which contain `A` and `B`
and whose intersection meets `A ∪ B` in `A ∩ B`, and the retractions are constructed on the two
sets separately.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type*}
  [TopologicalSpace M] [MulAction G M]

/-- **Extension to a neighbourhood** of an equivariant map with values in a `G`-ENR `T ⊆ M`, in
terms of functions on `M`. -/
theorem IsGENR.exists_map_near (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) {E : Set M} (hE : IsClosed E) (hEG : ∀ g : G, ∀ x ∈ E, g • x ∈ E)
    (T : SubMulAction G M) (hT : IsGENR G T) {f : M → M} (hf : ContinuousOn f E)
    (hfT : MapsTo f E T) (hfG : ∀ g : G, ∀ x ∈ E, f (g • x) = g • f x) :
    ∃ (U : Set M) (F : M → M), IsOpen U ∧ E ⊆ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ContinuousOn F U ∧ MapsTo F U T ∧ (∀ g : G, ∀ x ∈ U, F (g • x) = g • F x) ∧ EqOn F f E := by
  classical
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  obtain ⟨n, hdim⟩ := hM.isENR.exists_hasCoveringDimLE
  obtain ⟨U, hU, hEU, hUG, F, hFG, hFE⟩ := exists_equivariant_extension_near (Y := T) hG hdim
    (hM.finite_range_orbitTypeOf hG) hE hEG (fun x _ ↦ (hT.fixedPoints _).isENR)
    ⟨fun x ↦ ⟨f x, hfT x.2⟩, hf.domRestrict.subtype_mk _⟩
    fun g x ↦ Subtype.ext (hfG g x x.2)
  let F' : M → M := fun x ↦ if h : x ∈ U then F ⟨x, h⟩ else x
  have hF' : ∀ x (hx : x ∈ U), F' x = F ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  refine ⟨U, F', hU, hEU, hUG, ?_, fun x hx ↦ ?_, fun g x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict F' = fun x ↦ (F x : M) := funext fun x ↦ hF' x x.2
    rw [this]
    fun_prop
  · rw [hF' x hx]
    exact (F _).2
  · rw [hF' _ (hUG g x hx), hF' x hx]
    exact congrArg Subtype.val (hFG g ⟨x, hx⟩)
  · rw [hF' x (hEU hx)]
    exact congrArg Subtype.val (hFE ⟨x, hx⟩)

/-- Two closed invariant sets `A` and `B` are contained in closed invariant sets `M₁` and `M₂` with
`M₁ ∪ M₂ = M` such that `M₁ ∩ B ⊆ A` and `M₂ ∩ A ⊆ B`. -/
private theorem exists_closed_halves [IsTopologicalGroup G] [ContinuousSMul G M]
    [MetrizableSpace M] {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hAG : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (hBG : ∀ g : G, ∀ x ∈ B, g • x ∈ B) (hA0 : A.Nonempty)
    (hB0 : B.Nonempty) :
    ∃ M₁ M₂ : Set M, IsClosed M₁ ∧ IsClosed M₂ ∧ (∀ g : G, ∀ x ∈ M₁, g • x ∈ M₁) ∧
      (∀ g : G, ∀ x ∈ M₂, g • x ∈ M₂) ∧ A ⊆ M₁ ∧ B ⊆ M₂ ∧ M₁ ∪ M₂ = univ ∧ M₁ ∩ B ⊆ A ∧
      M₂ ∩ A ⊆ B := by
  let q := Quotient.mk (orbitRel G M)
  have hq : Continuous q := continuous_quotient_mk'
  have : MetrizableSpace (orbitRel.Quotient G M) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  let _ := metrizableSpaceMetric (orbitRel.Quotient G M)
  let d : Set M → M → ℝ := fun S x ↦ Metric.infDist (q x) (q '' S)
  have hd : ∀ S, Continuous (d S) := fun S ↦ (Metric.continuous_infDist_pt _).comp hq
  have hdG : ∀ S (g : G) x, d S (g • x) = d S x := fun S g x ↦
    congrArg (fun z ↦ Metric.infDist z (q '' S)) (quotient_mk_orbitRel_smul g x)
  have hd0 : ∀ S x, x ∈ S → d S x = 0 := fun S x hx ↦
    Metric.infDist_zero_of_mem (mem_image_of_mem q hx)
  have hd1 : ∀ S : Set M, IsClosed S → (∀ g : G, ∀ x ∈ S, g • x ∈ S) → S.Nonempty →
      ∀ x, d S x = 0 → x ∈ S := fun S hS hSG hne x hx ↦ by
    have h := ((isClosedMap_orbitRel_mk (G := G) S hS).mem_iff_infDist_zero (hne.image q)).2 hx
    obtain ⟨y, hy, hyx⟩ := h
    obtain ⟨g, hg⟩ : ∃ g : G, g • x = y := Quotient.exact hyx
    simpa [← hg] using hSG g⁻¹ y hy
  have hd2 : ∀ S x, 0 ≤ d S x := fun S x ↦ Metric.infDist_nonneg
  refine ⟨{x | d A x ≤ d B x}, {x | d B x ≤ d A x}, isClosed_le (hd A) (hd B),
    isClosed_le (hd B) (hd A), fun g x hx ↦ ?_, fun g x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    eq_univ_of_forall fun x ↦ le_total (d A x) (d B x), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · change d A (g • x) ≤ d B (g • x)
    rw [hdG, hdG]
    exact hx
  · change d B (g • x) ≤ d A (g • x)
    rw [hdG, hdG]
    exact hx
  · exact (hd0 A x hx).trans_le (hd2 B x)
  · exact (hd0 B x hx).trans_le (hd2 A x)
  · exact hd1 A hA hAG hA0 x (le_antisymm (hx.1.trans_eq (hd0 B x hx.2)) (hd2 A x))
  · exact hd1 B hB hBG hB0 x (le_antisymm (hx.1.trans_eq (hd0 A x hx.2)) (hd2 B x))

/-- **Unions of `G`-ENRs.** Let `G` be a compact Lie group, `M` a `G`-ENR and `A`, `B` closed
invariant subspaces such that `A`, `B` and `A ∩ B` are `G`-ENRs. Then `A ∪ B` is a `G`-ENR. -/
theorem IsGENR.union (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M)
    {A B C D : SubMulAction G M} (hA : IsClosed (A : Set M)) (hB : IsClosed (B : Set M))
    (hC : (C : Set M) = (A : Set M) ∩ B) (hD : (D : Set M) = (A : Set M) ∪ B) (hAG : IsGENR G A)
    (hBG : IsGENR G B) (hCG : IsGENR G C) : IsGENR G D := by
  classical
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  rcases (A : Set M).eq_empty_or_nonempty with hA0 | hA0
  · rw [hA0, empty_union] at hD
    rwa [SetLike.coe_injective hD]
  rcases (B : Set M).eq_empty_or_nonempty with hB0 | hB0
  · rw [hB0, union_empty] at hD
    rwa [SetLike.coe_injective hD]
  have hAs : ∀ g : G, ∀ x ∈ (A : Set M), g • x ∈ (A : Set M) := fun g x hx ↦ A.smul_mem g hx
  have hBs : ∀ g : G, ∀ x ∈ (B : Set M), g • x ∈ (B : Set M) := fun g x hx ↦ B.smul_mem g hx
  have hCc : IsClosed (C : Set M) := hC ▸ hA.inter hB
  have hCs : ∀ g : G, ∀ x ∈ (C : Set M), g • x ∈ (C : Set M) := fun g x hx ↦ C.smul_mem g hx
  have hCA : (C : Set M) ⊆ A := hC ▸ inter_subset_left
  have hCB : (C : Set M) ⊆ B := hC ▸ inter_subset_right
  obtain ⟨M₁, M₂, hM₁, hM₂, hM₁G, hM₂G, hAM, hBM, hM₁₂, hM₁B, hM₂A⟩ :=
    exists_closed_halves (G := G) hA hB hAs hBs hA0 hB0
  -- a retraction near the intersection
  obtain ⟨U₀, ρ, hU₀, hCU₀, -, hρ, hρC, hρG, hρe⟩ := hM.exists_map_near hG hCc hCs C hCG
    continuousOn_id (mapsTo_id _) fun _ _ _ ↦ rfl
  obtain ⟨w, hwG, hw1, hw0⟩ := exists_invariant_cutoff hCc hCs hU₀ hCU₀
  have hwc : Continuous fun x ↦ (w x : ℝ) := by fun_prop
  let N : Set M := {x | 1 / 2 ≤ (w x : ℝ)}
  let N' : Set M := {x | 1 / 2 < (w x : ℝ)}
  have hN : IsClosed N := isClosed_le continuous_const hwc
  have hN' : IsOpen N' := isOpen_lt continuous_const hwc
  have hN'N : N' ⊆ N := fun x hx ↦
    le_of_lt (show 1 / 2 < (w x : ℝ) from hx)
  have hwG' : ∀ (g : G) x, (w (g • x) : ℝ) = w x := fun g x ↦ congrArg Subtype.val (hwG g x)
  have hNG : ∀ g : G, ∀ x ∈ N, g • x ∈ N := fun g x hx ↦ by
    change 1 / 2 ≤ (w (g • x) : ℝ)
    rw [hwG' g x]
    exact hx
  have hN'G : ∀ (g : G) x, g • x ∈ N' ↔ x ∈ N' := fun g x ↦ by
    change 1 / 2 < (w (g • x) : ℝ) ↔ _
    rw [hwG' g x]
    exact Iff.rfl
  have hNU : N ⊆ U₀ := fun x hx ↦ by
    by_contra h
    have h1 : 1 / 2 ≤ (w x : ℝ) := hx
    rw [hw0 x h] at h1
    norm_num at h1
  have hCN' : (C : Set M) ⊆ N' := fun x hx ↦ by
    change 1 / 2 < (w x : ℝ)
    rw [hw1 x hx]
    norm_num
  let M₀ : Set M := M₁ ∩ M₂ ∩ N
  have hM₀ : IsClosed M₀ := (hM₁.inter hM₂).inter hN
  have hM₀G : ∀ g : G, ∀ x ∈ M₀, g • x ∈ M₀ := fun g x hx ↦
    ⟨⟨hM₁G g x hx.1.1, hM₂G g x hx.1.2⟩, hNG g x hx.2⟩
  -- the two retractions
  have key : ∀ T : SubMulAction G M, IsClosed (T : Set M) → IsGENR G T → (C : Set M) ⊆ T →
      M₀ ∩ T ⊆ C → ∃ (U : Set M) (F : M → M), IsOpen U ∧ M₀ ∪ T ⊆ U ∧
        (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧ ContinuousOn F U ∧ MapsTo F U T ∧
        (∀ g : G, ∀ x ∈ U, F (g • x) = g • F x) ∧ EqOn F ρ M₀ ∧ ∀ x ∈ T, F x = x := by
    intro T hT hTG hCT hMT
    let f : M → M := fun x ↦ if x ∈ T then x else ρ x
    have hf1 : ∀ x ∈ (T : Set M), f x = x := fun x hx ↦ ite_eq_left hx
    have hf2 : EqOn f ρ M₀ := fun x hx ↦ by
      by_cases h : x ∈ T
      · exact (ite_eq_left h).trans (hρe (hMT ⟨hx, h⟩)).symm
      · exact ite_eq_right h
    have hfc : ContinuousOn f (M₀ ∪ T) :=
      ((hρ.mono (inter_subset_right.trans hNU)).congr hf2).union_of_isClosed
        (continuousOn_id.congr hf1) hM₀ hT
    obtain ⟨U, F, h1, h2, h3, h4, h5, h6, h7⟩ := hM.exists_map_near hG (hM₀.union hT)
      (fun g x hx ↦ hx.imp (hM₀G g x) (T.smul_mem g)) T hTG hfc
      (by
        rintro x (hx | hx)
        · rw [hf2 hx]
          exact hCT (hρC (hNU hx.2))
        · rw [hf1 x hx]
          exact hx) (by
        rintro g x (hx | hx)
        · rw [hf2 hx, hf2 (hM₀G g x hx)]
          exact hρG g x (hNU hx.2)
        · rw [hf1 x hx, hf1 _ (T.smul_mem g hx)])
    exact ⟨U, F, h1, h2, h3, h4, h5, h6, fun x hx ↦ (h7 (Or.inl hx)).trans (hf2 hx),
      fun x hx ↦ (h7 (Or.inr hx)).trans (hf1 x hx)⟩
  obtain ⟨U₁, F₁, hU₁, hTU₁, hU₁G, hF₁, hF₁T, hF₁G, hF₁ρ, hF₁e⟩ := key A hA hAG hCA
    (by rw [hC]; exact fun x hx ↦ ⟨hx.2, hM₂A ⟨hx.1.1.2, hx.2⟩⟩)
  obtain ⟨U₂, F₂, hU₂, hTU₂, hU₂G, hF₂, hF₂T, hF₂G, hF₂ρ, hF₂e⟩ := key B hB hBG hCB
    (by rw [hC]; exact fun x hx ↦ ⟨hM₁B ⟨hx.1.1.1, hx.2⟩, hx.2⟩)
  -- the neighbourhood of the union
  let U : Set M := ((M₁ \ U₁) ∪ (M₂ \ U₂) ∪ ((M₁ ∩ M₂) \ N'))ᶜ
  have hU : IsOpen U := (((hM₁.sdiff hU₁).union (hM₂.sdiff hU₂)).union
    ((hM₁.inter hM₂).sdiff hN')).isOpen_compl
  have hUi : ∀ x, x ∈ U ↔ (x ∈ M₁ → x ∈ U₁) ∧ (x ∈ M₂ → x ∈ U₂) ∧
      (x ∈ M₁ → x ∈ M₂ → x ∈ N') := fun x ↦ by
    simp only [U, mem_compl_iff, mem_union, mem_sdiff, mem_inter_iff]
    tauto
  have hiff : ∀ {S : Set M}, (∀ g : G, ∀ x ∈ S, g • x ∈ S) → ∀ (g : G) x, g • x ∈ S ↔ x ∈ S :=
    fun hS g x ↦ ⟨fun h ↦ by simpa using hS g⁻¹ _ h, hS g x⟩
  have hUG : ∀ g : G, ∀ x ∈ U, g • x ∈ U := fun g x hx ↦ by
    rw [hUi] at hx ⊢
    rwa [hiff hM₁G, hiff hM₂G, hiff hU₁G, hiff hU₂G, hN'G]
  let F : M → M := fun x ↦ if x ∈ M₁ then F₁ x else F₂ x
  have hFM₁ : ∀ x ∈ M₁, F x = F₁ x := fun x hx ↦ ite_eq_left hx
  have hFM₂ : ∀ x ∈ U, x ∈ M₂ → F x = F₂ x := fun x hxU hx ↦ by
    by_cases h : x ∈ M₁
    · have h0 : x ∈ M₀ := ⟨⟨h, hx⟩, hN'N (((hUi x).1 hxU).2.2 h hx)⟩
      rw [hFM₁ x h, hF₁ρ h0, hF₂ρ h0]
    · exact ite_eq_right h
  have hor : ∀ x, x ∈ M₁ ∨ x ∈ M₂ := fun x ↦ hM₁₂.ge (mem_univ x)
  have hFc : Continuous fun x : U ↦ F x := by
    have k1 : ContinuousOn (fun x : U ↦ F x) (Subtype.val ⁻¹' M₁) :=
      (hF₁.comp continuous_subtype_val.continuousOn fun (x : U) hx ↦
        ((hUi x).1 x.2).1 hx).congr fun x hx ↦ hFM₁ x hx
    have k2 : ContinuousOn (fun x : U ↦ F x) (Subtype.val ⁻¹' M₂) :=
      (hF₂.comp continuous_subtype_val.continuousOn fun (x : U) hx ↦
        ((hUi x).1 x.2).2.1 hx).congr fun x hx ↦ hFM₂ x x.2 hx
    rw [← continuousOn_univ]
    exact (k1.union_of_isClosed k2 (hM₁.preimage continuous_subtype_val)
      (hM₂.preimage continuous_subtype_val)).mono fun x _ ↦ hor x
  have hFD : ∀ x ∈ U, F x ∈ D := fun x hx ↦ by
    change F x ∈ (D : Set M)
    rw [hD]
    rcases hor x with h | h
    · rw [hFM₁ x h]
      exact Or.inl (hF₁T (((hUi x).1 hx).1 h))
    · rw [hFM₂ x hx h]
      exact Or.inr (hF₂T (((hUi x).1 hx).2.1 h))
  have hFG : ∀ g : G, ∀ x ∈ U, F (g • x) = g • F x := fun g x hx ↦ by
    rcases hor x with h | h
    · rw [hFM₁ x h, hFM₁ _ (hM₁G g x h)]
      exact hF₁G g x (((hUi x).1 hx).1 h)
    · rw [hFM₂ x hx h, hFM₂ _ (hUG g x hx) (hM₂G g x h)]
      exact hF₂G g x (((hUi x).1 hx).2.1 h)
  have hDU : (D : Set M) ⊆ U := by
    rw [hD]
    rintro x (hx | hx)
    · have hxC : x ∈ M₂ → x ∈ (C : Set M) := fun h ↦ hC ▸ ⟨hx, hM₂A ⟨h, hx⟩⟩
      exact (hUi x).2 ⟨fun _ ↦ hTU₁ (Or.inr hx), fun h ↦ hTU₂ (Or.inr (hCB (hxC h))),
        fun _ h ↦ hCN' (hxC h)⟩
    · have hxC : x ∈ M₁ → x ∈ (C : Set M) := fun h ↦ hC ▸ ⟨hM₁B ⟨h, hx⟩, hx⟩
      exact (hUi x).2 ⟨fun h ↦ hTU₁ (Or.inr (hCA (hxC h))), fun _ ↦ hTU₂ (Or.inr hx),
        fun h _ ↦ hCN' (hxC h)⟩
  have hFe : ∀ x ∈ (D : Set M), F x = x := fun x hx ↦ by
    have hxU := hDU hx
    rw [hD] at hx
    rcases hor x with h | h
    · rw [hFM₁ x h]
      exact hF₁e x (hx.elim id fun hx ↦ hM₁B ⟨h, hx⟩)
    · rw [hFM₂ x hxU h]
      exact hF₂e x (hx.elim (fun hx ↦ hM₂A ⟨h, hx⟩) id)
  let U' : SubMulAction G M := ⟨U, fun g x hx ↦ hUG g x hx⟩
  have hU'G : IsGENR G U' := hM.of_isOpen hG U' hU
  exact hU'G.of_retract (i := fun x : D ↦ (⟨x, hDU x.2⟩ : U'))
    (p := fun x : U' ↦ (⟨F x, hFD x x.2⟩ : D)) (by fun_prop) (hFc.subtype_mk _)
    (fun x ↦ Subtype.ext (hFe x x.2)) (fun _ _ ↦ rfl) fun g x ↦ Subtype.ext (hFG g x x.2)

end TopComb
