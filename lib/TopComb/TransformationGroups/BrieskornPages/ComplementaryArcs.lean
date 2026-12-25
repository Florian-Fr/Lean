module

public import TopComb.TransformationGroups.BrieskornPages.RotatingPhase

/-!
# The product `x ⋆ y` on complementary arcs of pages

Let `X` be a compact Hausdorff space with a circle action and an equivariant function `g`, as in
`TopComb.RotatingPhase`, and let `S_J` be the union of the pages over the angles in `J`. For
`α < β < α + 2π` let `N(α, β)` be the statement that there are classes `x ∈ Ȟᵖ(S_{[α,β]})` and
`y ∈ Ȟᵖ(S_{[β,α+2π]})` with `x ⋆ y ≠ 0` in `Ȟ²ᵖ⁺¹(X)` (`TopComb.RotatingPhase.IsLinked`).

* `TopComb.RotatingPhase.IsLinked.of_isLinked`: `N(α, β)` does not depend on `α` and `β`;
* `TopComb.RotatingPhase.isLinked_of_quadrants`: if `Ȟᵖ⁺¹(X) = 0` and `x ⋆ y ≠ 0` for classes on
  the unions of the second and fourth and of the first and third quadrants, then `N(α, β)` holds
  for an arc of length `π/2`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology Real

namespace TopComb

namespace Cech

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {R : Type} [CommRing R]
  (M : ModuleCat.{0} R) (i : ℕ)

/-- The restriction to a subset that is the whole space is an isomorphism. -/
theorem bijective_cohomologyMap_val {S : Set Y} (hS : S = univ) : Function.Bijective
    (cohomologyMap .rel M i (continuous_subtype_val : Continuous (Subtype.val : ↥S → Y))
      (punit_equivariant _) (A := Subtype.val ⁻¹' ∅) (B := ∅) (fun _ hx => hx)).hom := by
  subst hS
  exact (cohomologyIsoOfHomeomorph .rel M i (Homeomorph.Set.univ Y)
    (A := Subtype.val ⁻¹' ∅) (B := ∅) rfl).toLinearEquiv.bijective

/-- **A map that is injective in cohomology** is so on subsets that are the whole spaces. -/
theorem injective_subsetMap_of_univ (f : C(Y', Y)) {S' : Set Y'} {S : Set Y} (hS' : S' = univ)
    (hS : S = univ) (h : MapsTo f S' S) (hf : Function.Injective
      (cohomologyMap .rel M i f.continuous (punit_equivariant _) (A := ∅) (B := ∅)
        (empty_subset _)).hom) : Function.Injective (subsetMap M i f h) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨y, rfl⟩ := (bijective_cohomologyMap_val M i hS).2 z
  have e := cohomologyMap_apply_eq_apply (B := ∅) (B₁ := Subtype.val ⁻¹' ∅) (B₂ := ∅)
    (B' := Subtype.val ⁻¹' ∅) (f.continuous.restrict h) continuous_subtype_val
    continuous_subtype_val f.continuous (fun _ => rfl) (fun _ hx => hx) (fun _ hx => hx)
    (empty_subset _) (fun _ hx => hx) y
  have h₁ := (map_eq_zero_iff _ (bijective_cohomologyMap_val M i hS').1).1 (e.symm.trans hz)
  rw [(map_eq_zero_iff _ hf).1 h₁, map_zero]

theorem injective_subsetRestrict_of_univ {S' S : Set Y} (hS' : S' = univ) (hS : S = univ)
    (h : S' ⊆ S) : Function.Injective (subsetRestrict ∅ M i h).hom := by
  refine injective_subsetMap_of_univ M i (ContinuousMap.id Y) hS' hS h ?_
  rw [cohomologyMap_eq_id .rel M i (ContinuousMap.id Y).continuous (punit_equivariant _) rfl]
  exact Function.injective_id

variable [T2Space Y] [ParacompactSpace Y] {P Q P₁ Q₁ : Set Y} {p q : ℕ}

/-- **`a ⋆ b ≠ 0` can be tested on smaller closed sets that cover the space.** -/
theorem starProduct_restrict_ne_zero_iff (hP : IsClosed P) (hQ : IsClosed Q) (hP₁ : IsClosed P₁)
    (hQ₁ : IsClosed Q₁) (hPP : P₁ ⊆ P) (hQQ : Q₁ ⊆ Q) (hu : P₁ ∪ Q₁ = univ)
    (a : cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) p)
    (b : cohomology PUnit.{1} ↥Q (Subtype.val ⁻¹' ∅) (Smith.fieldCoeff.{0, 0} R) q) :
    starProduct R hP₁ hQ₁ p q ((subsetRestrict ∅ _ p hPP).hom a)
        ((subsetRestrict ∅ _ q hQQ).hom b) ≠ 0 ↔ starProduct R hP hQ p q a b ≠ 0 := by
  have hu' : P ∪ Q = univ := eq_univ_of_univ_subset (hu ▸ union_subset_union hPP hQQ)
  rw [← starProduct_restrict hP hQ hP₁ hQ₁ hPP hQQ]
  exact (map_eq_zero_iff _ (injective_subsetRestrict_of_univ _ _ hu hu' _)).not

end Cech

namespace RotatingPhase

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] {B : RotatingPhase X}

/-- **A shift by `2π` does not change the arc.** -/
theorem sector_Icc_shift (α β : ℝ) :
    B.sector (Icc (α + 2 * π) (β + 2 * π)) = B.sector (Icc α β) := by
  ext x
  constructor
  · rintro ⟨r, hr, θ, hθ, e⟩
    refine ⟨r, hr, θ - 2 * π, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    rw [e, ← exp_add_two_pi (θ - 2 * π), sub_add_cancel]
  · rintro ⟨r, hr, θ, hθ, e⟩
    refine ⟨r, hr, θ + 2 * π, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    rw [e, exp_add_two_pi]

theorem mem_sector_inter {J J' : Set ℝ} {x : X} (hx : B.g x ≠ 0) (h : x ∈ B.sector J)
    (h' : x ∈ B.sector J') : ∃ θ ∈ J, ∃ n : ℤ, θ + n * (2 * π) ∈ J' := by
  obtain ⟨θ, hθ, e⟩ := mem_sector_iff.1 h
  obtain ⟨θ', hθ', e'⟩ := mem_sector_iff.1 h'
  have hn : (‖B.g x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hn (e'.symm.trans e))
  refine ⟨θ, hθ, n, ?_⟩
  have h₁ : (θ' : ℂ) = θ + n * (2 * π) := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [hn]
    ring
  have h₂ : θ' = θ + n * (2 * π) := by exact_mod_cast h₁
  exact h₂ ▸ hθ'

variable [ContinuousSMul Circle X] [CompactSpace X] [T2Space X] (R : Type) [CommRing R] (p : ℕ)

variable (B) in
/-- **Linked arcs**: there are classes `x`, `y` of degree `p` on `S_{[α,β]}` and `S_{[β,α+2π]}`
with `x ⋆ y ≠ 0`. -/
def IsLinked (α β : ℝ) : Prop :=
  ∃ x y, Cech.starProduct R (isClosed_sector (B := B) (isCompact_Icc (a := α) (b := β)))
    (isClosed_sector (B := B) (isCompact_Icc (a := β) (b := α + 2 * π))) p p x y ≠ 0

variable {R p}

/-- Change of the end between the two arcs. -/
theorem IsLinked.change_end {α β β' : ℝ} (hα : α < β) (hβ : β < α + 2 * π) (hα' : α < β')
    (hβ' : β' < α + 2 * π) (h : B.IsLinked R p α β) : B.IsLinked R p α β' := by
  obtain ⟨x, y, hxy⟩ := h
  have hu := sector_union_eq_univ (B := B) hα.le hβ.le
  have hu' := sector_union_eq_univ (B := B) hα'.le hβ'.le
  rcases le_total β β' with hle | hle
  · obtain ⟨x', rfl⟩ := (bijective_restrict_arc (B := B) (Smith.fieldCoeff.{0, 0} R) p hβ' hα.le
      le_rfl hle).2 x
    refine ⟨x', (Cech.subsetRestrict ∅ _ p (sector_mono (Icc_subset_Icc_left hle))).hom y, ?_⟩
    have h₁ := (Cech.starProduct_restrict_ne_zero_iff (isClosed_sector isCompact_Icc)
      (isClosed_sector isCompact_Icc) (isClosed_sector isCompact_Icc)
      (isClosed_sector isCompact_Icc) (sector_mono (Icc_subset_Icc_right hle)) subset_rfl hu x'
      y).1 (by rwa [Cech.subsetRestrict_self_apply])
    have h₂ := (Cech.starProduct_restrict_ne_zero_iff (isClosed_sector isCompact_Icc)
      (isClosed_sector isCompact_Icc) (isClosed_sector isCompact_Icc)
      (isClosed_sector isCompact_Icc) subset_rfl (sector_mono (Icc_subset_Icc_left hle)) hu' x'
      y).2 h₁
    rwa [Cech.subsetRestrict_self_apply] at h₂
  · obtain ⟨y', rfl⟩ := (bijective_restrict_arc (B := B) (Smith.fieldCoeff.{0, 0} R) p
      (α := β') (β := α + 2 * π) (by linarith) hβ.le hle le_rfl).2 y
    refine ⟨(Cech.subsetRestrict ∅ _ p (sector_mono (Icc_subset_Icc_right hle))).hom x, y', ?_⟩
    have h₁ := (Cech.starProduct_restrict_ne_zero_iff (isClosed_sector isCompact_Icc)
      (isClosed_sector isCompact_Icc) (isClosed_sector isCompact_Icc)
      (isClosed_sector isCompact_Icc) subset_rfl (sector_mono (Icc_subset_Icc_left hle)) hu x
      y').1 (by rwa [Cech.subsetRestrict_self_apply])
    have h₂ := (Cech.starProduct_restrict_ne_zero_iff (isClosed_sector isCompact_Icc)
      (isClosed_sector isCompact_Icc) (isClosed_sector isCompact_Icc)
      (isClosed_sector isCompact_Icc) (sector_mono (Icc_subset_Icc_right hle)) subset_rfl hu' x
      y').2 h₁
    rwa [Cech.subsetRestrict_self_apply] at h₂

/-- The rotations induce the identity on `Ȟⁿ(X)`. -/
theorem injective_rot (M : ModuleCat.{0} R) (n : ℕ) (s : ℝ) : Function.Injective
    (Cech.cohomologyMap .rel M n (B.rot s).continuous (Cech.punit_equivariant _) (A := ∅)
      (B := ∅) (empty_subset _)).hom := by
  have e := Cech.cohomologyMap_eq_of_homotopy (k := .rel) (M := M) (n := n) (B.rotHomotopy s)
    (A := ∅) (B := ∅) (fun _ _ hx => hx) (empty_subset _) (empty_subset _)
  have e' := Cech.cohomologyMap_eq_id .rel M n (ContinuousMap.id X).continuous (fun _ _ => rfl)
    rfl (A := ∅) (empty_subset _)
  rw [show Cech.cohomologyMap .rel M n (B.rot s).continuous (Cech.punit_equivariant _) (A := ∅)
      (B := ∅) (empty_subset _) = 𝟙 _ from e.symm.trans e']
  exact Function.injective_id

/-- Rotation of the two arcs. -/
theorem IsLinked.rotate {α β : ℝ} (hα : α ≤ β) (hβ : β ≤ α + 2 * π) (h : B.IsLinked R p α β)
    (s : ℝ) : B.IsLinked R p (α + s) (β + s) := by
  obtain ⟨x, y, hxy⟩ := h
  have h₁ : MapsTo (B.rot (-s)) (B.sector (Icc (α + s) (β + s))) (B.sector (Icc α β)) :=
    mapsTo_rot _ fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h₂ : MapsTo (B.rot (-s)) (B.sector (Icc (β + s) (α + s + 2 * π)))
      (B.sector (Icc β (α + 2 * π))) :=
    mapsTo_rot _ fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨Cech.subsetMap _ p _ h₁ x, Cech.subsetMap _ p _ h₂ y, ?_⟩
  rw [← Cech.starProduct_map (isClosed_sector isCompact_Icc) (isClosed_sector isCompact_Icc)]
  exact (map_ne_zero_iff _ (Cech.injective_subsetMap_of_univ _ _ _
    (sector_union_eq_univ (by linarith) (by linarith)) (sector_union_eq_univ hα hβ) _
    (injective_rot _ _ _))).2 hxy

/-- **Linking does not depend on the arcs.** -/
theorem IsLinked.of_isLinked {α β α' β' : ℝ} (hα : α < β) (hβ : β < α + 2 * π) (hα' : α' < β')
    (hβ' : β' < α' + 2 * π) (h : B.IsLinked R p α β) : B.IsLinked R p α' β' := by
  have h₁ := (h.change_end (β' := α + (β' - α')) hα hβ (by linarith) (by linarith)).rotate
    (by linarith) (by linarith) (α' - α)
  rwa [show α + (α' - α) = α' by ring, show α + (β' - α') + (α' - α) = β' by ring] at h₁

omit [ContinuousSMul Circle X] in
/-- **From quadrants to complementary arcs**: let `Ȟᵖ⁺¹(X) = 0` and let `x ⋆ y ≠ 0` for classes
`x` on the pages over the second and the fourth and `y` on the pages over the first and the third
quadrant. Then an arc of length `π/2` and its complement are linked. -/
theorem isLinked_of_quadrants (h0 : Subsingleton (Cech.cohomology PUnit.{1} X ∅
    (Smith.fieldCoeff.{0, 0} R) (p + 1)))
    {P' Q' : Set X} (hP' : P' = B.sector (Icc (π / 2) π) ∪ B.sector (Icc (3 * π / 2) (2 * π)))
    (hQ' : Q' = B.sector (Icc 0 (π / 2)) ∪ B.sector (Icc π (3 * π / 2)))
    (hP : IsClosed P') (hQ : IsClosed Q') {x y}
    (hxy : Cech.starProduct R hP hQ p p x y ≠ 0) :
    B.IsLinked R p (3 * π / 2) (2 * π) ∨ B.IsLinked R p (π / 2) π := by
  have hπ := pi_pos
  set U₁ := B.sector (Icc 0 (3 * π / 2)) with hU₁
  set U₂ := B.sector (Icc π (5 * π / 2)) with hU₂
  have hc₁ : IsClosed U₁ := isClosed_sector isCompact_Icc
  have hc₂ : IsClosed U₂ := isClosed_sector isCompact_Icc
  have hshift : B.sector (Icc 0 (π / 2)) = B.sector (Icc (2 * π) (5 * π / 2)) := by
    rw [← sector_Icc_shift]
    congr 2 <;> ring
  have hQ₁ : Q' ⊆ U₁ := hQ' ▸ union_subset (sector_mono (Icc_subset_Icc le_rfl (by linarith)))
    (sector_mono (Icc_subset_Icc (by linarith) le_rfl))
  have hQ₂ : Q' ⊆ U₂ := hQ' ▸ union_subset
    (hshift ▸ sector_mono (Icc_subset_Icc (by linarith) le_rfl))
    (sector_mono (Icc_subset_Icc le_rfl (by linarith)))
  have hU : U₁ ∩ U₂ ⊆ Q' := by
    rintro z ⟨h₁, h₂⟩
    rw [hQ']
    by_cases hz : B.g z = 0
    · exact Or.inl (mem_sector_of_eq_zero (nonempty_Icc.2 (by positivity)) hz)
    · obtain ⟨θ, hθ, e⟩ := mem_sector_iff.1 h₁
      obtain ⟨θ', hθ', n, hn⟩ := mem_sector_inter hz
        (mem_sector_iff.2 ⟨θ, rfl, e⟩ : z ∈ B.sector {θ}) h₂
      obtain rfl : θ' = θ := hθ'
      have hn₁ : (-1 : ℝ) < n := by
        by_contra hc
        nlinarith [hn.1, hθ.2]
      have hn₂ : (n : ℝ) < 2 := by
        by_contra hc
        nlinarith [hn.2, hθ.1]
      have hn₁' : -1 < n := by exact_mod_cast hn₁
      have hn₂' : n < 2 := by exact_mod_cast hn₂
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · refine Or.inr (mem_sector_iff.2 ⟨θ', ⟨?_, hθ.2⟩, e⟩)
        simpa using hn.1
      · refine Or.inl (mem_sector_iff.2 ⟨θ', ⟨hθ.1, ?_⟩, e⟩)
        have := hn.2
        push_cast at this
        linarith
  have hu : U₁ ∪ U₂ = univ := by
    refine eq_univ_of_univ_subset ?_
    rw [← sector_Icc_add_two_pi (B := B) 0, hU₁, hU₂, sector_union]
    refine sector_mono fun θ hθ => ?_
    rcases le_total θ (3 * π / 2) with h | h
    · exact Or.inl ⟨hθ.1, h⟩
    · exact Or.inr ⟨by linarith, by linarith [hθ.2]⟩
  have h0' : Subsingleton (Cech.cohomology PUnit.{1} ↥(U₁ ∪ U₂) (Subtype.val ⁻¹' ∅)
      (Smith.fieldCoeff.{0, 0} R) (p + 1)) :=
    (Cech.bijective_cohomologyMap_val _ _ hu).2.subsingleton
  -- the class `y` is a difference of restrictions
  obtain ⟨⟨y₁, y₂⟩, hy⟩ := (Cech.exact_prodToInter_unionConnecting isClosed_empty hc₁ hc₂
    (Smith.fieldCoeff.{0, 0} R) p ((Cech.subsetRestrict ∅ _ p hU).hom y)).1
      (Subsingleton.elim _ _)
  have hy' : y = (Cech.subsetRestrict ∅ _ p hQ₁).hom y₁ -
      (Cech.subsetRestrict ∅ _ p hQ₂).hom y₂ := by
    have h₁ := congrArg (Cech.subsetRestrict ∅ _ p (subset_inter hQ₁ hQ₂)).hom hy
    rw [Cech.subsetRestrict_apply_apply, Cech.subsetRestrict_self_apply] at h₁
    rw [← h₁]
    change (Cech.subsetRestrict ∅ _ p (subset_inter hQ₁ hQ₂)).hom
      ((Cech.subsetRestrict ∅ _ p inter_subset_left).hom y₁ +
        -(Cech.subsetRestrict ∅ _ p inter_subset_right).hom y₂) = _
    rw [map_add, map_neg, Cech.subsetRestrict_apply_apply, Cech.subsetRestrict_apply_apply,
      sub_eq_add_neg]
  have hPQ : P' ∪ Q' = univ := by
    refine eq_univ_of_univ_subset ?_
    rw [← sector_Icc_add_two_pi (B := B) 0]
    simp only [hP', hQ', sector_union]
    refine sector_mono fun θ hθ => ?_
    rcases le_total θ (π / 2) with h | h
    · exact Or.inr (Or.inl ⟨hθ.1, h⟩)
    rcases le_total θ π with h' | h'
    · exact Or.inl (Or.inl ⟨h, h'⟩)
    rcases le_total θ (3 * π / 2) with h'' | h''
    · exact Or.inr (Or.inr ⟨h', h''⟩)
    · exact Or.inl (Or.inr ⟨h'', by linarith [hθ.2]⟩)
  -- the passage to one arc and its complement
  have key : ∀ {α β : ℝ} {U : Set X} (hUc : IsClosed U) (hQU : Q' ⊆ U)
      (hα : B.sector (Icc α β) ⊆ P') (hαβ : α ≤ β) (hβ : β ≤ α + 2 * π)
      (hUβ : B.sector (Icc β (α + 2 * π)) ⊆ U) (z),
      Cech.starProduct R hP hQ p p x ((Cech.subsetRestrict ∅ _ p hQU).hom z) ≠ 0 →
        B.IsLinked R p α β := by
    intro α β U hUc hQU hα hαβ hβ hUβ z hz
    refine ⟨(Cech.subsetRestrict ∅ _ p hα).hom x, (Cech.subsetRestrict ∅ _ p hUβ).hom z, ?_⟩
    refine (Cech.starProduct_restrict_ne_zero_iff hP hUc _ _ hα hUβ
      (sector_union_eq_univ hαβ hβ) x z).2 ?_
    refine (Cech.starProduct_restrict_ne_zero_iff hP hUc hP hQ subset_rfl hQU hPQ x z).1 ?_
    rwa [Cech.subsetRestrict_self_apply]
  rw [hy', map_sub] at hxy
  by_cases h₁ : Cech.starProduct R hP hQ p p x ((Cech.subsetRestrict ∅ _ p hQ₁).hom y₁) = 0
  · right
    rw [h₁, zero_sub, neg_ne_zero] at hxy
    refine key hc₂ hQ₂ (hP' ▸ subset_union_left) (by linarith) (by linarith) ?_ y₂ hxy
    exact sector_mono (Icc_subset_Icc le_rfl (by linarith))
  · left
    refine key hc₁ hQ₁ (hP' ▸ subset_union_right) (by linarith) (by linarith) ?_ y₁ h₁
    rw [hU₁, ← sector_Icc_shift 0]
    exact sector_mono (Icc_subset_Icc (by linarith) le_rfl)

end RotatingPhase

end TopComb
