module

public import TopComb.TransformationGroups.CollaringTheorem

/-!
# Collaring a compact subspace in a Hausdorff space

The open local collars give compact neighbourhoods at the points of the base. This
suffices for normalization, and compact induction replaces the locally finite gluing
argument. In particular the ambient space need not be paracompact.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function

namespace TopComb.Collaring

variable {X : Type*} [TopologicalSpace X] [T2Space X] {B : Set X}

/-- A compact locally collared base has a global open collar. Any structure preserved
by the local collars can be preserved by the global collar. -/
theorem exists_isCollar_of_compact (hB : IsCompact B) {S : Type*} (s : X → S)
    (hloc : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → X,
      TauCeti.IsCollar (fun u : U => ((u : B) : X)) c ∧ ∀ p, s (c p) = s ((p.1 : B) : X)) :
    ∃ c : B × Ico (0 : ℝ) 1 → X, TauCeti.IsCollar (Subtype.val : B → X) c ∧
      ∀ p, s (c p) = s (p.1 : X) := by
  let := isCompact_iff_compactSpace.mp hB
  let P := fun V : Set B => ∃ (A : Set B) (ρ : B → ℝ) (H : B × Ico (0 : ℝ) 1 → X),
    V ⊆ A ∧ Continuous ρ ∧ (∀ y, 0 ≤ ρ y) ∧ (∀ y, y ∈ A ↔ 0 < ρ y) ∧
      IsCollarOn A H ∧ IsTameOn A H ∧ PreservesStructureOn s A H
  suffices P univ by
    obtain ⟨A, _, H, h, _, _, _, hc, _, hs⟩ := this
    have : A = univ := univ_subset_iff.mp h
    subst A
    exact ⟨H, hc.isCollar_univ, fun p => hs p ⟨trivial, trivial⟩⟩
  apply isCompact_univ.induction_on (p := P)
  · let H := fun p : B × Ico (0 : ℝ) 1 => (p.1 : X)
    exact ⟨∅, fun _ => 0, H, Subset.rfl, continuous_const, fun _ => le_rfl,
      fun _ => by simp, isCollarOn_empty H, isTameOn_empty H, fun _ _ => rfl⟩
  · rintro V W h ⟨A, ρ, H, hW, ht⟩
    exact ⟨A, ρ, H, h.trans hW, ht⟩
  · rintro V W ⟨A, ρ, H, hV, hρ, hρ₀, hA, cA, tA, sA⟩ ⟨C, σ, K, hW, hσ, hσ₀, hC, cC, tC, sC⟩
    obtain ⟨L, hc, ht, _, _, hs⟩ := exists_glue cA cC tA tC hρ hσ hρ₀ hσ₀ hA hC
    exact ⟨A ∪ C, fun y => max (ρ y) (σ y), L, union_subset_union hV hW,
      hρ.max hσ, fun y => (hρ₀ y).trans (le_max_left _ _),
      fun y => by rw [mem_union, hA, hC, lt_max_iff], hc, ht, hs s sA sC⟩
  · intro b _
    obtain ⟨U, hU, hb, c, hc, hs⟩ := hloc b
    let := hU.locallyCompactSpace
    let : LocallyCompactSpace (Ico (0 : ℝ) 1) := by
      apply IsLocallyClosed.locallyCompactSpace
      rw [← Iio_inter_Ici]
      exact isOpen_Iio.isLocallyClosed.inter isClosed_Ici.isLocallyClosed
    have shrink : ∀ D ∈ 𝓝 (b : X), ∃ W ∈ 𝓝 (b : X), IsClosed W ∧ W ⊆ D := by
      intro D hD
      let p : U × Ico (0 : ℝ) 1 := (⟨b, hb⟩, zeroJ)
      have hp : c p = b := hc.apply_zero _
      obtain ⟨K, hK, hpK, hKD⟩ := exists_compact_subset
        (isOpen_interior.preimage hc.isOpenEmbedding.continuous)
        (show p ∈ c ⁻¹' interior D by rw [mem_preimage, hp]; exact mem_interior_iff_mem_nhds.mpr hD)
      refine ⟨c '' K, ?_, (hK.image hc.isOpenEmbedding.continuous).isClosed,
        image_subset_iff.mpr (hKD.trans (preimage_mono interior_subset))⟩
      rw [← hp]
      exact hc.isOpenEmbedding.isOpenMap.image_mem_nhds (mem_interior_iff_mem_nhds.mp hpK)
    obtain ⟨μ, hμ, hμ₀, _, hbμ, hsub, hcol, ht, _⟩ :=
      exists_isTameOn_scale_of_shrink hB.isClosed (isCollarOn_extendCollar hU hc) hb shrink
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hcol.isOpen.mem_nhds hbμ),
      _, μ, _, Subset.rfl, hμ, hμ₀, fun _ => Iff.rfl, hcol, ht, ?_⟩
    intro p hp
    let q : U × Ico (0 : ℝ) 1 := (⟨p.1, hsub hp.1⟩, (scale μ p).2)
    exact (congrArg s (extendCollar_apply c q)).trans (hs q)

/-- The compact collaring theorem in closed-strip form. The lower, half-open strip
has image open in the original Hausdorff space. -/
theorem exists_closedCollar_of_compact (hB : IsCompact B)
    (hloc : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → X,
      TauCeti.IsCollar (fun u : U => ((u : B) : X)) c) :
    ∃ c : B × Icc (0 : ℝ) 1 → X, IsClosedEmbedding c ∧ (∀ b : B, c (b, 0) = b) ∧
      (∀ p, c p ∈ B ↔ p.2 = 0) ∧ IsOpen (c '' {p | p.2 < 1}) := by
  let := isCompact_iff_compactSpace.mp hB
  obtain ⟨f, hf, _⟩ := exists_isCollar_of_compact hB (fun _ => ()) fun b => by
    obtain ⟨U, hU, hb, c, hc⟩ := hloc b
    exact ⟨U, hU, hb, c, hc, fun _ => rfl⟩
  let e := fun p : B × Icc (0 : ℝ) 1 =>
    (p.1, (⟨p.2.val / 2, by have := p.2.property; constructor <;> linarith [this.1, this.2]⟩ :
      Ico (0 : ℝ) 1))
  have he : Continuous e := by unfold e; fun_prop
  have hi : Injective e := by
    intro p q h
    refine Prod.ext (show (e p).1 = (e q).1 from congrArg Prod.fst h) (Subtype.ext ?_)
    have h' : p.2.val / 2 = q.2.val / 2 := congrArg (fun z => z.2.val) h
    linarith
  have hc := (hf.isOpenEmbedding.continuous.comp he).isClosedEmbedding
    (hf.isOpenEmbedding.injective.comp hi)
  have hz : ∀ b : B, (f ∘ e) (b, 0) = b := by
    intro b
    have h : e (b, 0) = (b, zeroJ) := Prod.ext rfl (Subtype.ext (zero_div _))
    rw [comp_apply, h]
    exact hf.apply_zero b
  refine ⟨f ∘ e, hc, hz, fun p => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · exact congrArg Prod.snd (hc.injective (hz ⟨_, h⟩).symm)
  · rcases p with ⟨b, t⟩
    change t = 0 at h
    rw [h, hz]
    exact b.property
  · rw [image_comp]
    have him : e '' {p | p.2 < 1} = {q | q.2.val < 1 / 2} := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact div_lt_div_of_pos_right (show p.2.val < 1 from hp) (by norm_num : (0 : ℝ) < 2)
      · intro h
        change q.2.val < 1 / 2 at h
        have h₀ := q.2.property.1
        refine ⟨(q.1, ⟨2 * q.2.val, by constructor <;> linarith⟩), ?_, ?_⟩
        · change 2 * q.2.val < 1
          linarith
        · exact Prod.ext rfl (Subtype.ext (show 2 * q.2.val / 2 = q.2.val by ring))
    rw [him]
    exact hf.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

end TopComb.Collaring
