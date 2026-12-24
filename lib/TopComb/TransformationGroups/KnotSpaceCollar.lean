module

public import TopComb.TransformationGroups.SecondClassificationTheoremContractible
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# The collar of the complement of a closed subset of the boundary

Let `c : B × [0, 2] → X` be a collar of the boundary `B` of `X` and `A ⊆ B` a closed set. For a
function `δ : B → [0, 1]` with zero set `A` the map `(b, t) ↦ c(b, δ(b) t)` is a collar of the
boundary `B - A` of `X - A` (`TopComb.BoundaryCollar.delete`). If `X` is contractible, then so is
`X - A` (`TopComb.BoundaryCollar.contractibleSpace_compl`), by pushing `X - A` into `X - B` along
the collar. This is used for the `O(n)`-spaces of Section V.10 of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972).
-/

@[expose] public section

noncomputable section

open Set Metric Topology TopologicalSpace Function unitInterval

namespace TopComb

namespace BoundaryCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

/-! ### Pushing the boundary into the interior -/

/-- The point `max t s` of `[0, 2]`. -/
def maxIcc : C(Icc (0 : ℝ) 2 × I, Icc (0 : ℝ) 2) :=
  ⟨fun p => ⟨max (p.1 : ℝ) p.2, le_max_of_le_left p.1.2.1,
    max_le p.1.2.2 (p.2.2.2.trans one_le_two)⟩, by fun_prop⟩

open Classical in
/-- The push `c(b, t) ↦ c(b, max t s)`, the identity off the collar. -/
def pushTo (p : X × I) : X :=
  if h : p.1 ∈ range c.toFun then
    c.toFun ((c.isClosedEmbedding.isEmbedding.toHomeomorph.symm ⟨p.1, h⟩).1,
      maxIcc ((c.isClosedEmbedding.isEmbedding.toHomeomorph.symm ⟨p.1, h⟩).2, p.2))
  else p.1

theorem pushTo_apply (b : B) (t : Icc (0 : ℝ) 2) (s : I) :
    c.pushTo (c.toFun (b, t), s) = c.toFun (b, maxIcc (t, s)) := by
  have h : c.isClosedEmbedding.isEmbedding.toHomeomorph.symm
      ⟨c.toFun (b, t), mem_range_self _⟩ = (b, t) :=
    c.isClosedEmbedding.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
  rw [pushTo, dite_eq_left (mem_range_self _), h]

theorem pushTo_of_notMem {x : X} (hx : x ∉ c.toFun '' {p | (p.2 : ℝ) < 2}) (s : I) :
    c.pushTo (x, s) = x := by
  by_cases h : x ∈ range c.toFun
  · obtain ⟨⟨b, t⟩, rfl⟩ := h
    rw [pushTo_apply]
    have hp : (t : ℝ) = 2 := le_antisymm t.2.2 (not_lt.1 fun h' => hx ⟨_, h', rfl⟩)
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    change max (t : ℝ) s = t
    rw [hp]
    exact max_eq_left (s.2.2.trans one_le_two)
  · exact dite_eq_right h

theorem continuous_pushTo : Continuous c.pushTo := by
  have hA : IsClosed (Prod.fst ⁻¹' range c.toFun : Set (X × I)) :=
    c.isClosedEmbedding.isClosed_range.preimage continuous_fst
  have hC : IsClosed (Prod.fst ⁻¹' (c.toFun '' {p | (p.2 : ℝ) < 2})ᶜ : Set (X × I)) :=
    c.isOpen_image_lt.isClosed_compl.preimage continuous_fst
  have hAC : (Prod.fst ⁻¹' range c.toFun : Set (X × I)) ∪
      Prod.fst ⁻¹' (c.toFun '' {p | (p.2 : ℝ) < 2})ᶜ = univ :=
    eq_univ_of_forall fun x => by
      by_cases h : x.1 ∈ range c.toFun
      · exact Or.inl h
      · exact Or.inr fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
  rw [← continuousOn_univ, ← hAC]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hC
  · rw [continuousOn_iff_continuous_domRestrict]
    let e := c.isClosedEmbedding.isEmbedding.toHomeomorph
    have h₁ : Continuous fun x : (Prod.fst ⁻¹' range c.toFun : Set (X × I)) =>
        e.symm ⟨x.1.1, x.2⟩ := e.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have h₂ : Continuous fun x : (Prod.fst ⁻¹' range c.toFun : Set (X × I)) =>
        c.toFun ((e.symm ⟨x.1.1, x.2⟩).1, maxIcc ((e.symm ⟨x.1.1, x.2⟩).2, x.1.2)) :=
      c.toFun.continuous.comp ((continuous_fst.comp h₁).prodMk (maxIcc.continuous.comp
        ((continuous_snd.comp h₁).prodMk (continuous_snd.comp continuous_subtype_val))))
    refine h₂.congr fun x => ?_
    rw [domRestrict_apply, pushTo, dite_eq_left (show x.1.1 ∈ range c.toFun from x.2)]
  · exact continuousOn_fst.congr fun x hx => c.pushTo_of_notMem hx x.2

theorem pushTo_zero (x : X) : c.pushTo (x, 0) = x := by
  by_cases h : x ∈ range c.toFun
  · obtain ⟨⟨b, t⟩, rfl⟩ := h
    rw [pushTo_apply]
    congr 1
    exact Prod.ext rfl (Subtype.ext (max_eq_left t.2.1))
  · exact dite_eq_right h

theorem bottom_eq (b : B) : c.bottom b = c.toFun (b, ⟨0, le_rfl, zero_le_two⟩) :=
  rfl

/-- The push maps only boundary points to the boundary. -/
theorem pushTo_eq_bottom {x : X} {s : I} {b : B} (h : c.pushTo (x, s) = c.bottom b) :
    x = c.bottom b ∧ s = 0 := by
  by_cases hx : x ∈ range c.toFun
  · obtain ⟨⟨b', t⟩, rfl⟩ := hx
    rw [pushTo_apply, bottom_eq] at h
    have h1 := c.isClosedEmbedding.injective h
    have h2 : max (t : ℝ) s = 0 := congrArg (fun p => ((p.2 : Icc (0 : ℝ) 2) : ℝ)) h1
    have ht : (t : ℝ) = 0 := le_antisymm ((le_max_left _ _).trans h2.le) t.2.1
    have hs : (s : ℝ) = 0 := le_antisymm ((le_max_right _ _).trans h2.le) s.2.1
    refine ⟨?_, Subtype.ext hs⟩
    rw [bottom_eq]
    exact congrArg c.toFun (Prod.ext (congrArg (fun p => p.1) h1) (Subtype.ext ht))
  · rw [pushTo, dite_eq_right hx] at h
    exact absurd ⟨_, h.symm⟩ hx

/-- **`X - A` is contractible with `X`** for every subset `A` of the boundary. -/
theorem contractibleSpace_compl [ContractibleSpace X] (A : Set B) :
    ContractibleSpace ↥(c.bottom '' A)ᶜ := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x₀, ⟨C⟩⟩ := id_nullhomotopic X
  -- first push into the interior, then contract `X` and push the contraction into the interior
  have h1 : ∀ x : X, c.pushTo (x, 1) ∈ (c.bottom '' A)ᶜ := fun x hx => by
    obtain ⟨b, -, hb⟩ := hx
    exact one_ne_zero (c.pushTo_eq_bottom hb.symm).2
  refine ⟨⟨c.pushTo (x₀, 1), h1 _⟩, ?_⟩
  have h₁ : (ContinuousMap.id ↥(c.bottom '' A)ᶜ).Homotopic
      ⟨fun x => ⟨c.pushTo (x.1, 1), h1 _⟩, (c.continuous_pushTo.comp
        (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩ :=
    ⟨{ toFun := fun p => ⟨c.pushTo (p.2.1, p.1), fun ⟨b, hb, h⟩ =>
          p.2.2 ⟨b, hb, (c.pushTo_eq_bottom h.symm).1.symm⟩⟩
       continuous_toFun := (c.continuous_pushTo.comp ((continuous_subtype_val.comp
          continuous_snd).prodMk continuous_fst)).subtype_mk _
       map_zero_left := fun x => Subtype.ext (c.pushTo_zero x)
       map_one_left := fun x => rfl }⟩
  refine h₁.trans ⟨{ toFun := fun p => ⟨c.pushTo (C (p.1, p.2.1), 1), h1 _⟩
                     continuous_toFun := (c.continuous_pushTo.comp ((C.continuous.comp
                        (continuous_fst.prodMk (continuous_subtype_val.comp
                          continuous_snd))).prodMk continuous_const)).subtype_mk _
                     map_zero_left := fun x => Subtype.ext ?_
                     map_one_left := fun x => Subtype.ext ?_ }⟩
  · change c.pushTo (C (0, x.1), 1) = c.pushTo (x.1, 1)
    rw [C.apply_zero]
    rfl
  · change c.pushTo (C (1, x.1), 1) = c.pushTo (x₀, 1)
    rw [C.apply_one]
    rfl

/-! ### The collar of `B - A` in `X - A` -/

variable {A : Set B} (δ : C(B, I)) (hδ : ∀ b, δ b = 0 ↔ b ∈ A)

/-- The map `(b, t) ↦ (b, δ(b) t)`. -/
def scaleIcc : C(↥Aᶜ × Icc (0 : ℝ) 2, B × Icc (0 : ℝ) 2) :=
  ⟨fun p => (p.1, ⟨δ p.1 * p.2, mul_nonneg (δ p.1).2.1 p.2.2.1,
    (mul_le_of_le_one_left p.2.2.1 (δ p.1).2.2).trans p.2.2.2⟩), by fun_prop⟩

include hδ in
theorem scale_pos (b : ↥Aᶜ) : 0 < (δ b : ℝ) :=
  lt_of_le_of_ne (δ b).2.1 fun h => b.2 ((hδ b).1 (Subtype.ext h.symm))

include hδ in
theorem isEmbedding_scaleIcc : IsEmbedding (scaleIcc δ (A := A)) := by
  let r : C(↥Aᶜ × Icc (0 : ℝ) 2, ↥Aᶜ × ℝ) := ⟨fun p => (p.1, p.2), by fun_prop⟩
  have hr : IsEmbedding r := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let φ : ↥Aᶜ × Icc (0 : ℝ) 2 → ↥Aᶜ × Icc (0 : ℝ) 2 := fun p => (p.1, (scaleIcc δ p).2)
  have hφ : Continuous φ := continuous_fst.prodMk (continuous_snd.comp (scaleIcc δ).continuous)
  let ψ : ↥Aᶜ × Icc (0 : ℝ) 2 → ↥Aᶜ × ℝ := fun p => (p.1, p.2 / δ p.1)
  have hψ : Continuous ψ := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).div (by fun_prop) fun p =>
      (scale_pos δ hδ p.1).ne')
  have hψφ : ψ ∘ φ = r := funext fun p => by
    refine Prod.ext rfl ?_
    change (δ p.1 : ℝ) * p.2 / δ p.1 = p.2
    rw [mul_div_cancel_left₀ _ (scale_pos δ hδ p.1).ne']
  have he : IsEmbedding φ := .of_comp hφ hψ (hψφ ▸ hr)
  exact (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp he

include hδ in
theorem range_scaleIcc_image {s : ℝ} (hs' : s ≤ 2) :
    scaleIcc δ (A := A) '' {p | (p.2 : ℝ) ≤ s} = {p | (p.2 : ℝ) ≤ δ p.1 * s ∧ p.1 ∉ A} := by
  ext ⟨b, t⟩
  constructor
  · rintro ⟨⟨b', t'⟩, ht, h⟩
    obtain rfl : (b' : B) = b := congrArg Prod.fst h
    have h2 : (δ b' : ℝ) * t' = t := congrArg (fun p => ((p.2 : Icc (0 : ℝ) 2) : ℝ)) h
    exact ⟨h2 ▸ mul_le_mul_of_nonneg_left ht (δ b').2.1, b'.2⟩
  · rintro ⟨ht, hb⟩
    have h0 := scale_pos δ hδ ⟨b, hb⟩
    have h1 : (t : ℝ) / δ b ≤ s := (div_le_iff₀' h0).2 ht
    refine ⟨(⟨b, hb⟩, ⟨t / δ b, div_nonneg t.2.1 h0.le, h1.trans hs'⟩), h1, ?_⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    exact mul_div_cancel₀ _ h0.ne'

/-- **The collar `(b, t) ↦ c(b, δ(b) t)` of `B - A` in `X - A`**, where `A` is the zero set of
`δ : B → [0, 1]`. -/
def delete : BoundaryCollar ↥Aᶜ ↥(c.bottom '' A)ᶜ where
  toFun := ⟨fun p => ⟨c.toFun (scaleIcc δ p), fun ⟨b, hb, h⟩ => by
      have h1 : b = p.1 := congrArg Prod.fst (c.isClosedEmbedding.injective h)
      exact p.1.2 (h1 ▸ hb)⟩,
    (c.toFun.continuous.comp (scaleIcc δ).continuous).subtype_mk _⟩
  isClosedEmbedding := by
    refine ⟨.of_comp (ContinuousMap.continuous _) continuous_subtype_val
      (c.isClosedEmbedding.isEmbedding.comp (isEmbedding_scaleIcc δ hδ)), ?_⟩
    have hcl : IsClosed (c.toFun '' {p | (p.2 : ℝ) ≤ δ p.1 * 2}) :=
      c.isClosedEmbedding.isClosedMap _ (isClosed_le (by fun_prop) (by fun_prop))
    convert hcl.preimage (continuous_subtype_val (p := (· ∈ (c.bottom '' A)ᶜ))) using 1
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ((range_scaleIcc_image δ hδ le_rfl).le
        ⟨p, p.2.2.2, rfl⟩).1, rfl⟩
    · rintro ⟨⟨b, t⟩, ht, h⟩
      have hb : b ∉ A := fun hb => x.2 ⟨b, hb, by
        rw [← h, bottom_eq]
        have h0 : (t : ℝ) = 0 := le_antisymm (by
          have ht' : (t : ℝ) ≤ δ b * 2 := ht
          rwa [(hδ b).2 hb, Icc.coe_zero, zero_mul] at ht') t.2.1
        exact congrArg c.toFun (Prod.ext rfl (Subtype.ext h0.symm))⟩
      obtain ⟨p, -, hp⟩ := (range_scaleIcc_image δ hδ le_rfl).ge
        (show (b, t) ∈ {p : B × Icc (0 : ℝ) 2 | (p.2 : ℝ) ≤ δ p.1 * 2 ∧ p.1 ∉ A} from ⟨ht, hb⟩)
      refine ⟨p, Subtype.ext ?_⟩
      change c.toFun (scaleIcc δ p) = _
      rw [hp, h]
  isOpen_image_lt := by
    have hO : IsOpen {p : B × Icc (0 : ℝ) 2 | (p.2 : ℝ) < δ p.1 * 2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨V, hV, hVO⟩ := c.isClosedEmbedding.isInducing.isOpen_iff.1 hO
    convert (c.isOpen_image_lt.inter hV).preimage
      (continuous_subtype_val (p := (· ∈ (c.bottom '' A)ᶜ))) using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : (p.2 : ℝ) < 2 := hp
      have h1 : ((scaleIcc δ p).2 : ℝ) < δ p.1 * 2 :=
        mul_lt_mul_of_pos_left hp' (scale_pos δ hδ p.1)
      refine ⟨⟨_, ?_, rfl⟩, ?_⟩
      · exact h1.trans_le (mul_le_of_le_one_left zero_le_two (δ p.1).2.2)
      · change scaleIcc δ p ∈ c.toFun ⁻¹' V
        rw [hVO]
        exact h1
    · rintro ⟨⟨⟨b, t⟩, -, h⟩, hxV⟩
      have h1 : (b, t) ∈ c.toFun ⁻¹' V := by
        change c.toFun (b, t) ∈ V
        rw [h]
        exact hxV
      rw [hVO] at h1
      have h1' : (t : ℝ) < δ b * 2 := h1
      have hb : b ∉ A := fun hb => by
        rw [(hδ b).2 hb, Icc.coe_zero, zero_mul] at h1'
        exact absurd t.2.1 (not_le.2 h1')
      have h0 := scale_pos δ hδ ⟨b, hb⟩
      have h2 : (t : ℝ) / δ b < 2 := (div_lt_iff₀' h0).2 h1'
      refine ⟨(⟨b, hb⟩, ⟨t / δ b, div_nonneg t.2.1 h0.le, h2.le⟩), h2, Subtype.ext ?_⟩
      refine Eq.trans ?_ h
      exact congrArg c.toFun (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ h0.ne')))

theorem delete_bottom (b : ↥Aᶜ) : ((c.delete δ hδ).bottom b : X) = c.bottom b := by
  change c.toFun _ = c.toFun _
  exact congrArg c.toFun (Prod.ext rfl (Subtype.ext (mul_zero _)))

/-- Every closed subset of a metrizable space is the zero set of a map to `[0, 1]`. -/
theorem exists_eq_zero_iff [MetrizableSpace B] (hA : IsClosed A) :
    ∃ δ : C(B, I), ∀ b, δ b = 0 ↔ b ∈ A := by
  classical
  let := metrizableSpaceMetric B
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨ContinuousMap.const _ 1, fun b => by simp⟩
  · refine ⟨⟨fun b => ⟨min (infDist b A) 1, le_min infDist_nonneg zero_le_one, min_le_right _ _⟩,
      ((continuous_infDist_pt A).min continuous_const).subtype_mk _⟩, fun b => ?_⟩
    rw [hA.mem_iff_infDist_zero hne, Subtype.ext_iff]
    change min (infDist b A) 1 = 0 ↔ _
    constructor
    · intro h
      rcases min_choice (infDist b A) 1 with h' | h' <;> rw [h'] at h
      · exact h
      · exact absurd h one_ne_zero
    · intro h
      rw [h]
      exact min_eq_left zero_le_one

end BoundaryCollar

end TopComb
