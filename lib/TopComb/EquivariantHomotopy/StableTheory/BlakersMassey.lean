module

public import TopComb.EquivariantHomotopy.StableTheory.DoubleCylinder

/-!
# Attaching an `n`-connected pair

Let `(X, A)` be an `n`-connected pair, where `A` is closed and a deformation retract of an open
neighbourhood `U` in `X`, and let `f : A → Y` be a map. Then the pair `(Y ∪_f X, Y)` is
`n`-connected (`TopComb.isNConnected_adjunctionSpace_inr`). This is the special case of the
excision theorem of Blakers and Massey in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
Lemma II.(2.3), p. 105.

By the deformation, a map of a disk into `Y ∪_f X` lifts up to homotopy to the double mapping
cylinder (`TopComb.exists_lift_doubleCylinder`), and for the double mapping cylinder the
statement is `TopComb.DoubleCylinder.hasDiskLifting_inr`. That theorem needs a surjective map `f`;
the general case follows by adding `Y` to `X` and to `A`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

universe u v

/-- A deformation of an open set, with a time parameter which vanishes outside, is continuous. -/
theorem continuous_deform {T W : Type*} [TopologicalSpace T] [TopologicalSpace W] {h : I × W → W}
    {U : Set W} (hc : ContinuousOn h (univ ×ˢ U)) (h0 : ∀ x, h (0, x) = x) {ζ : T → W} {s : T → I}
    (hζ : Continuous ζ) (hs : Continuous s) {K K' : Set T} (hK : IsClosed K) (hK' : IsClosed K')
    (hKK' : K ∪ K' = univ) (h1 : ∀ d ∈ K, ζ d ∈ U) (h2 : ∀ d ∈ K', s d = 0) :
    Continuous fun d ↦ h (s d, ζ d) := by
  rw [← continuousOn_univ, ← hKK']
  refine ContinuousOn.union_of_isClosed ?_ ?_ hK hK'
  · exact hc.comp (hs.prodMk hζ).continuousOn fun d hd ↦ ⟨mem_univ _, h1 d hd⟩
  · refine hζ.continuousOn.congr fun d hd ↦ ?_
    rw [h2 d hd, h0]

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}

/-- The deformation of `Y ∪_f X` induced by a deformation of `X` which fixes `A`. -/
def attachDeform (f : C(A, Y)) (h : I × X → X) (hA : ∀ t, ∀ a ∈ A, h (t, a) = a)
    (p : I × AdjunctionSpace A f) : AdjunctionSpace A f :=
  Quot.lift (Sum.elim (fun x ↦ (AdjunctionSpace.inl (h (p.1, x)) : AdjunctionSpace A f))
    AdjunctionSpace.inr) (by
      rintro _ _ ⟨a⟩
      change AdjunctionSpace.inl (h (p.1, a)) = _
      rw [hA p.1 a a.2]
      exact AdjunctionSpace.inl_coe a) p.2

section Deform

variable {f : C(A, Y)} {h : I × X → X} {hA : ∀ t, ∀ a ∈ A, h (t, a) = a} {U : Set X}

theorem attachDeform_inl (t : I) (x : X) :
    attachDeform f h hA (t, AdjunctionSpace.inl x) = AdjunctionSpace.inl (h (t, x)) := rfl

theorem attachDeform_inr (t : I) (y : Y) :
    attachDeform f h hA (t, AdjunctionSpace.inr y) = AdjunctionSpace.inr y := rfl

theorem attachDeform_zero (h0 : ∀ x, h (0, x) = x) (z : AdjunctionSpace A f) :
    attachDeform f h hA (0, z) = z := by
  rcases AdjunctionSpace.inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [attachDeform_inl, h0]
  · rfl

/-- The neighbourhood `Y ∪ U` of `Y` in `Y ∪_f X`. -/
def attachNhd (f : C(A, Y)) (U : Set X) : Set (AdjunctionSpace A f) :=
  AdjunctionSpace.inl '' U ∪ range AdjunctionSpace.inr

theorem inl_mem_attachNhd (hAU : A ⊆ U) {x : X} :
    (AdjunctionSpace.inl x : AdjunctionSpace A f) ∈ attachNhd f U ↔ x ∈ U := by
  refine ⟨?_, fun hx ↦ .inl ⟨x, hx, rfl⟩⟩
  rintro (⟨x', hx', h⟩ | h)
  · by_cases hx : x ∈ A
    · exact hAU hx
    · exact ((AdjunctionSpace.inl_eq_inl_iff hx).1 h.symm) ▸ hx'
  · exact hAU (AdjunctionSpace.inl_mem_range_inr_iff.1 h)

theorem isOpen_attachNhd (hU : IsOpen U) (hAU : A ⊆ U) : IsOpen (attachNhd f U) := by
  refine AdjunctionSpace.isOpen_iff.2 ⟨?_, ?_⟩
  · convert hU using 1
    exact Set.ext fun x ↦ inl_mem_attachNhd hAU
  · convert isOpen_univ using 1
    exact eq_univ_of_forall fun y ↦ .inr ⟨y, rfl⟩

/-- The induced deformation is continuous on `I × (Y ∪ U)`. -/
theorem continuousOn_attachDeform (hU : IsOpen U) (hAU : A ⊆ U)
    (hc : ContinuousOn h (univ ×ˢ U)) :
    ContinuousOn (attachDeform f h hA) (univ ×ˢ attachNhd f U) := by
  have hW := isOpen_attachNhd (f := f) hU hAU
  have hq : IsQuotientMap ((attachNhd f U).restrictPreimage
      (AdjunctionSpace.mk : X ⊕ Y → AdjunctionSpace A f)) :=
    AdjunctionSpace.isQuotientMap_mk.restrictPreimage_isOpen hW
  let G : I × (X ⊕ Y) → AdjunctionSpace A f := fun p ↦ attachDeform f h hA
    (p.1, AdjunctionSpace.mk p.2)
  have hG : ∀ (t : I) (s : X ⊕ Y), (AdjunctionSpace.mk s : AdjunctionSpace A f) ∈ attachNhd f U →
      ContinuousAt G (t, s) := by
    rintro t (x | y) hs
    · refine ((IsOpenEmbedding.id.prodMap IsOpenEmbedding.inl).continuousAt_iff
        (x := (t, x))).1 ?_
      refine AdjunctionSpace.continuous_inl.continuousAt.comp ?_
      exact hc.continuousAt ((isOpen_univ.prod hU).mem_nhds
        ⟨mem_univ _, (inl_mem_attachNhd (f := f) hAU).1 hs⟩)
    · refine ((IsOpenEmbedding.id.prodMap IsOpenEmbedding.inr).continuousAt_iff
        (x := (t, y))).1 ?_
      exact (AdjunctionSpace.continuous_inr.comp continuous_snd).continuousAt
  have h1 : Continuous fun p : I × attachNhd f U ↦ attachDeform f h hA (p.1, p.2) := by
    refine hq.continuous_lift_prod_right (g := fun p : I × attachNhd f U ↦
      attachDeform f h hA (p.1, p.2)) (continuous_iff_continuousAt.2 fun p ↦ ?_)
    exact ContinuousAt.comp (g := G) (f := fun p : I × (AdjunctionSpace.mk ⁻¹' attachNhd f U :
      Set (X ⊕ Y)) ↦ (p.1, p.2.1)) (hG p.1 p.2.1 p.2.2) (by fun_prop)
  rintro ⟨t, z⟩ ⟨-, hz⟩
  refine ContinuousAt.continuousWithinAt ?_
  exact ((IsOpenEmbedding.id.prodMap hW.isOpenEmbedding_subtypeVal).continuousAt_iff
    (x := (t, ⟨z, hz⟩))).1 h1.continuousAt

end Deform

/-! ### Lifting to the double mapping cylinder -/

/-- The number `min(1, max(0, t))`, with the values `clamp(4 - 6 l)` and `clamp(3 - 6 l)`. -/
def clampAt (c : ℝ) (l : ℝ) : I := projIcc 0 1 zero_le_one (c - 6 * l)

theorem continuous_clampAt (c : ℝ) : Continuous (clampAt c) :=
  continuous_projIcc.comp (by fun_prop)

theorem clampAt_eq_one {c l : ℝ} (h : 1 ≤ c - 6 * l) : clampAt c l = 1 :=
  projIcc_of_right_le _ h

theorem clampAt_eq_zero {c l : ℝ} (h : c - 6 * l ≤ 0) : clampAt c l = 0 :=
  projIcc_of_le_left _ h

/-- **Lifting to the double mapping cylinder.** Let `A` be a closed subset of `X` and let `h` be a
deformation of the open neighbourhood `U` of `A` into `A` which fixes `A`. For every map
`b : P → Y ∪_f X` on a compact Hausdorff space there is a map `b'` into the double mapping cylinder
whose projection is homotopic to `b` relative to `b⁻¹(Y)`, and `b' = b` on `b⁻¹(Y)`. -/
theorem exists_lift_doubleCylinder {f : C(A, Y)} (hAc : IsClosed A) {U : Set X} (hU : IsOpen U)
    (hAU : A ⊆ U) {h : I × X → X} (hc : ContinuousOn h (univ ×ˢ U)) (h0 : ∀ x, h (0, x) = x)
    (hA : ∀ t, ∀ a ∈ A, h (t, a) = a) (h1 : ∀ x ∈ U, h (1, x) ∈ A) {P : Type*}
    [TopologicalSpace P] [NormalSpace P] (b : C(P, AdjunctionSpace A f)) :
    ∃ b' : C(P, DoubleCylinder f), b.HomotopicRel ((DoubleCylinder.proj f).comp b')
      (b ⁻¹' range AdjunctionSpace.inr) ∧
        ∀ x y, b x = AdjunctionSpace.inr y → b' x = AdjunctionSpace.inr y := by
  classical
  have hY : IsClosedEmbedding (AdjunctionSpace.inr : Y → AdjunctionSpace A f) :=
    AdjunctionSpace.isClosedEmbedding_inr hAc f.continuous
  have hW := isOpen_attachNhd (f := f) hU hAU
  obtain ⟨l, hl0, hl1, hl⟩ := exists_continuous_zero_one_of_isClosed
    (hY.isClosed_range.preimage b.continuous) (hW.isClosed_compl.preimage b.continuous)
    (Set.disjoint_left.2 fun x hx hx' ↦ hx' (.inr hx))
  have hlU : ∀ x, l x < 1 → b x ∈ attachNhd f U := fun x hx ↦ by
    by_contra h
    exact hx.ne (hl1 h)
  have hlc := l.continuous
  -- The two closed sets.
  let T₀ : Set P := {x | l x ≤ 1 / 3}
  let T₁ : Set P := {x | 1 / 3 ≤ l x}
  have hT₀ : IsClosed T₀ := isClosed_le hlc continuous_const
  have hT₁ : IsClosed T₁ := isClosed_le continuous_const hlc
  have hT : ∀ x, x ∉ T₀ → x ∈ T₁ := fun x hx ↦ by
    have h : ¬ l x ≤ 1 / 3 := hx
    exact (not_le.1 h).le
  let H := attachDeform f h hA
  have hH := continuousOn_attachDeform (f := f) (hA := hA) hU hAU hc
  -- The homotopy in the adjunction space.
  have hL : Continuous fun p : I × P ↦ H (p.1 * clampAt 4 (l p.2), b p.2) := by
    refine continuous_deform hH (attachDeform_zero h0) (ζ := fun p : I × P ↦ b p.2)
      (s := fun p : I × P ↦ p.1 * clampAt 4 (l p.2)) (b.continuous.comp continuous_snd)
      (continuous_fst.mul ((continuous_clampAt 4).comp (hlc.comp continuous_snd)))
      (K := {p | l p.2 ≤ 2 / 3}) (K' := {p | 2 / 3 ≤ l p.2})
      (isClosed_le (hlc.comp continuous_snd) continuous_const)
      (isClosed_le continuous_const (hlc.comp continuous_snd))
      (eq_univ_of_forall fun p ↦ le_total (l p.2) (2 / 3)) (fun p hp ↦ hlU _ ?_) fun p hp ↦ ?_
    · have : l p.2 ≤ 2 / 3 := hp
      linarith
    · have hp' : 2 / 3 ≤ l p.2 := hp
      change p.1 * clampAt 4 (l p.2) = 0
      rw [clampAt_eq_zero (by linarith), mul_zero]
  -- The part in `Y`.
  let eY : Y ≃ₜ range (AdjunctionSpace.inr : Y → AdjunctionSpace A f) := hY.isEmbedding.toHomeomorph
  have hr : ∀ x ∈ T₀, H (1, b x) ∈ range (AdjunctionSpace.inr : Y → AdjunctionSpace A f) := by
    intro x hx
    have hx' : l x ≤ 1 / 3 := hx
    have h2 := hlU x (by linarith)
    rcases AdjunctionSpace.inl_or_inr (b x) with ⟨w, hw⟩ | ⟨y, hy⟩
    · rw [← hw] at h2 ⊢
      exact AdjunctionSpace.inl_mem_range_inr_iff.2 (h1 w ((inl_mem_attachNhd hAU).1 h2))
    · rw [← hy]
      exact ⟨y, rfl⟩
  have hrc : Continuous fun x : T₀ ↦ H (1, b x) := by
    refine (hH.comp_continuous (f := fun x : T₀ ↦ ((1 : I), b x))
      (continuous_const.prodMk (b.continuous.comp continuous_subtype_val)) fun x ↦ ?_)
    have hx' : l x ≤ 1 / 3 := x.2
    exact ⟨mem_univ _, hlU x (by linarith)⟩
  let r : C(T₀, Y) := ⟨fun x ↦ eY.symm ⟨H (1, b x), hr x x.2⟩,
    eY.symm.continuous.comp (Continuous.subtype_mk hrc _)⟩
  have hr' : ∀ x, (AdjunctionSpace.inr (r x) : AdjunctionSpace A f) = H (1, b x) := fun x ↦
    congrArg Subtype.val (eY.apply_symm_apply ⟨H (1, b x), hr x x.2⟩)
  -- The part in `X × {0} ∪ A × [0, 1]`.
  let hopen := AdjunctionSpace.isOpenEmbedding_inl_compl (f := f) hAc
  have hz : ∀ x ∈ T₁, b x ∈ range fun x : (Aᶜ : Set X) ↦
      (AdjunctionSpace.inl (x : X) : AdjunctionSpace A f) := fun x hx ↦ by
    have hx' : 1 / 3 ≤ l x := hx
    rcases AdjunctionSpace.inl_or_inr (b x) with ⟨w, hw⟩ | ⟨y, hy⟩
    · by_cases hwA : w ∈ A
      · have h2 : l x = 0 := hl0 ⟨_, (AdjunctionSpace.inl_eq_inr_of_mem hwA).symm.trans hw⟩
        linarith
      · exact ⟨⟨w, hwA⟩, hw⟩
    · have h2 : l x = 0 := hl0 ⟨y, hy⟩
      linarith
  let ζ : T₁ → X := fun x ↦ (hopen.isEmbedding.toHomeomorph.symm ⟨b x, hz x x.2⟩ : (Aᶜ : Set X))
  have hζc : Continuous ζ := continuous_subtype_val.comp
    (hopen.isEmbedding.toHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk (b.continuous.comp continuous_subtype_val) _))
  have hζ : ∀ x, (AdjunctionSpace.inl (ζ x) : AdjunctionSpace A f) = b x := fun x ↦
    congrArg Subtype.val (hopen.isEmbedding.toHomeomorph.apply_symm_apply ⟨b x, hz x x.2⟩)
  have hζU : ∀ x : T₁, l x < 1 → ζ x ∈ U := fun x hx ↦
    (inl_mem_attachNhd (f := f) hAU).1 ((hζ x).symm ▸ hlU x hx)
  have hwc : Continuous fun x : T₁ ↦ h (clampAt 4 (l x), ζ x) := by
    refine continuous_deform hc h0 (s := fun x : T₁ ↦ clampAt 4 (l x)) hζc
      ((continuous_clampAt 4).comp (hlc.comp continuous_subtype_val))
      (K := {x | l x ≤ 2 / 3}) (K' := {x | 2 / 3 ≤ l x})
      (isClosed_le (hlc.comp continuous_subtype_val) continuous_const)
      (isClosed_le continuous_const (hlc.comp continuous_subtype_val))
      (eq_univ_of_forall fun p ↦ le_total (l p) (2 / 3)) (fun x hx ↦ hζU _ ?_) fun x hx ↦ ?_
    · have : l x ≤ 2 / 3 := hx
      linarith
    · have hx' : 2 / 3 ≤ l x := hx
      exact clampAt_eq_zero (by linarith)
  have hwA : ∀ x : T₁, clampAt 3 (l x) = 0 ∨ h (clampAt 4 (l x), ζ x) ∈ A := fun x ↦ by
    by_cases hx : (3 : ℝ) - 6 * l x ≤ 0
    · exact .inl (clampAt_eq_zero hx)
    · refine .inr ?_
      rw [clampAt_eq_one (by linarith)]
      exact h1 _ (hζU x (by linarith))
  have hwc' : Continuous fun x : T₁ ↦ (h (clampAt 4 (l x), ζ x), clampAt 3 (l x)) :=
    hwc.prodMk ((continuous_clampAt 3).comp (hlc.comp continuous_subtype_val))
  let w : C(T₁, HalfCylinder A) :=
    ⟨fun x ↦ ⟨(h (clampAt 4 (l x), ζ x), clampAt 3 (l x)), hwA x⟩, hwc'.subtype_mk hwA⟩
  have hglue : ∀ (x : P) (hx₀ : x ∈ T₀) (hx₁ : x ∈ T₁),
      (AdjunctionSpace.inl (w ⟨x, hx₁⟩) : DoubleCylinder f) =
        AdjunctionSpace.inr (r ⟨x, hx₀⟩) := fun x hx₀ hx₁ ↦ by
    have hx : l x = 1 / 3 := le_antisymm hx₀ hx₁
    have h2 : w ⟨x, hx₁⟩ ∈ cylinderTop A := clampAt_eq_one (by
      change (1 : ℝ) ≤ 3 - 6 * l x
      rw [hx]
      norm_num)
    rw [AdjunctionSpace.inl_eq_inr_of_mem h2]
    refine congrArg AdjunctionSpace.inr
      (AdjunctionSpace.inr_injective (A := A) (f := f) (Eq.trans ?_ (hr' ⟨x, hx₀⟩).symm))
    refine (AdjunctionSpace.inl_eq_inr_of_mem (mem_of_mem_cylinderTop h2)).symm.trans ?_
    change AdjunctionSpace.inl (h (clampAt 4 (l x), ζ ⟨x, hx₁⟩)) = H (1, b x)
    rw [clampAt_eq_one (by rw [hx]; norm_num), ← hζ ⟨x, hx₁⟩]
    rfl
  let β : P → DoubleCylinder f := fun x ↦ if hx : x ∈ T₀ then AdjunctionSpace.inr (r ⟨x, hx⟩)
    else AdjunctionSpace.inl (w ⟨x, hT x hx⟩)
  have hβ₀ : ∀ x : T₀, β x = AdjunctionSpace.inr (r x) := fun x ↦ dite_eq_left x.2
  have hβ₁ : ∀ x : T₁, β x = AdjunctionSpace.inl (w x) := fun x ↦ by
    by_cases hx : (x : P) ∈ T₀
    · exact (hβ₀ ⟨x, hx⟩).trans (hglue x hx x.2).symm
    · exact dite_eq_right hx
  have hβ : Continuous β := by
    rw [← continuousOn_univ, show (univ : Set P) = T₀ ∪ T₁ from
      (eq_univ_of_forall fun x ↦ le_total (l x) (1 / 3)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hT₀ hT₁
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      rw [show T₀.domRestrict β = fun x ↦ AdjunctionSpace.inr (r x) from funext hβ₀]
      exact AdjunctionSpace.continuous_inr.comp r.continuous
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      rw [show T₁.domRestrict β = fun x ↦ AdjunctionSpace.inl (w x) from funext hβ₁]
      exact AdjunctionSpace.continuous_inl.comp w.continuous
  have hproj : ∀ x, DoubleCylinder.proj f (β x) = H (clampAt 4 (l x), b x) := fun x ↦ by
    by_cases hx : x ∈ T₀
    · rw [hβ₀ ⟨x, hx⟩]
      refine (hr' ⟨x, hx⟩).trans ?_
      have hx' : l x ≤ 1 / 3 := hx
      rw [clampAt_eq_one (by linarith)]
    · rw [hβ₁ ⟨x, hT x hx⟩, ← hζ ⟨x, hT x hx⟩]
      rfl
  refine ⟨⟨β, hβ⟩, ⟨{
    toFun := fun p ↦ H (p.1 * clampAt 4 (l p.2), b p.2)
    continuous_toFun := hL
    map_zero_left := fun x ↦ by
      change H (0 * clampAt 4 (l x), b x) = b x
      rw [zero_mul]
      exact attachDeform_zero h0 _
    map_one_left := fun x ↦ by
      change H (1 * clampAt 4 (l x), b x) = _
      rw [one_mul]
      exact (hproj x).symm
    prop' := fun t x hx ↦ by
      obtain ⟨y, hy⟩ := hx
      change H (t * clampAt 4 (l x), b x) = b x
      rw [← hy]
      rfl }⟩, fun x y hy ↦ ?_⟩
  have hx : x ∈ T₀ := by
    change l x ≤ 1 / 3
    rw [hl0 ⟨y, hy.symm⟩]
    norm_num
  refine (hβ₀ ⟨x, hx⟩).trans (congrArg AdjunctionSpace.inr
    (AdjunctionSpace.inr_injective (A := A) (f := f) ((hr' ⟨x, hx⟩).trans ?_)))
  change H (1, b x) = _
  rw [hy]
  rfl

/-! ### Adding a space to a pair -/

/-- The inclusion `A ⊕ Y → X ⊕ Y`. -/
def sumInclusion (A : Set X) (Y : Type v) [TopologicalSpace Y] : C(A ⊕ Y, X ⊕ Y) :=
  ⟨Sum.map (↑) id, continuous_subtype_val.sumMap continuous_id⟩

theorem isClosedEmbedding_sumInclusion (hA : IsClosed A) :
    IsClosedEmbedding (sumInclusion A Y) :=
  .of_continuous_injective_isClosedMap (sumInclusion A Y).continuous
    (Subtype.val_injective.sumMap Function.injective_id)
    (hA.isClosedEmbedding_subtypeVal.isClosedMap.sumMap IsClosedMap.id)

/-- If `(X, A)` is `n`-connected, then so is `(X ⊕ Y, A ⊕ Y)`. -/
theorem isNConnected_sumInclusion {n : ℕ} (hA : (ContinuousMap.subtypeVal A).IsNConnected n) :
    (sumInclusion A Y).IsNConnected n := by
  refine isNConnected_of_hasDiskLifting fun q hq ↦
    .of_homotopicRel (IsDiskPair.cube q) fun a b hab ↦ ?_
  -- A map of the connected space `I^q` into a sum has its image in one summand.
  have hb : (∀ x, (b x).isLeft = true) ∨ ∀ x, (b x).isLeft = false := by
    have h1 : Continuous fun x ↦ (b x).isLeft :=
      (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
        Continuous (Sum.isLeft : X ⊕ Y → Bool)).comp b.continuous
    have h2 := h1.isConst_of_preconnectedSpace
    rcases h3 : (b fun _ ↦ 0).isLeft with _ | _
    · exact .inr fun x ↦ (h2 _ _).trans h3
    · exact .inl fun x ↦ (h2 _ _).trans h3
  rcases hb with hb | hb
  · obtain ⟨b₁, hb₁⟩ : ∃ b₁ : C(Fin q → I, X), ∀ x, b x = .inl (b₁ x) := by
      choose g hg using fun x ↦ Sum.isLeft_iff.1 (hb x)
      exact ⟨⟨g, IsOpenEmbedding.inl.isEmbedding.continuous_iff.2
        (by rw [show Sum.inl ∘ g = b from funext fun x ↦ (hg x).symm]; exact b.continuous)⟩, hg⟩
    obtain ⟨a₁, ha₁⟩ : ∃ a₁ : C(Cube.boundary (Fin q), A), ∀ x, a x = .inl (a₁ x) := by
      have h1 : ∀ x, ∃ y, a x = .inl y := fun x ↦ by
        rcases h2 : a x with y | y
        · exact ⟨y, rfl⟩
        · have h3 := (hab x).symm.trans (hb₁ x)
          rw [h2] at h3
          exact (Sum.inr_ne_inl h3).elim
      choose g hg using h1
      exact ⟨⟨g, IsOpenEmbedding.inl.isEmbedding.continuous_iff.2
        (by rw [show Sum.inl ∘ g = a from funext fun x ↦ (hg x).symm]; exact a.continuous)⟩, hg⟩
    obtain ⟨a', ha', ⟨L⟩⟩ := (hA.hasDiskLifting hq).exists_homotopicRel (IsDiskPair.cube q) a₁ b₁
      fun x ↦ by
        have h3 := (hb₁ x).symm.trans (hab x)
        rw [ha₁] at h3
        exact Sum.inl_injective h3
    refine ⟨⟨fun x ↦ .inl (a' x), continuous_inl.comp a'.continuous⟩,
      fun x ↦ (congrArg Sum.inl (ha' x)).trans (ha₁ x).symm, ⟨{
        toFun := fun p ↦ .inl (L p)
        continuous_toFun := continuous_inl.comp L.continuous
        map_zero_left := fun x ↦ (congrArg Sum.inl (L.apply_zero x)).trans (hb₁ x).symm
        map_one_left := fun x ↦ congrArg Sum.inl (L.apply_one x)
        prop' := fun t x hx ↦ (congrArg Sum.inl (L.eq_fst t hx)).trans (hb₁ x).symm }⟩⟩
  · obtain ⟨b₁, hb₁⟩ : ∃ b₁ : C(Fin q → I, Y), ∀ x, b x = .inr (b₁ x) := by
      choose g hg using fun x ↦ Sum.isLeft_eq_false.1 (hb x) |> Sum.isRight_iff.1
      exact ⟨⟨g, IsOpenEmbedding.inr.isEmbedding.continuous_iff.2
        (by rw [show Sum.inr ∘ g = b from funext fun x ↦ (hg x).symm]; exact b.continuous)⟩, hg⟩
    have hb' : (sumInclusion A Y).comp ⟨fun x ↦ .inr (b₁ x), continuous_inr.comp b₁.continuous⟩ =
        b := ContinuousMap.ext fun x ↦ (hb₁ x).symm
    refine ⟨⟨fun x ↦ .inr (b₁ x), continuous_inr.comp b₁.continuous⟩, fun x ↦
      (Subtype.val_injective.sumMap Function.injective_id) ?_, hb'.symm ▸ .refl _⟩
    exact (hb₁ x).symm.trans (hab x)

/-! ### The theorem -/

/-- The statement for surjective `f`, in the form of disk lifting. -/
theorem hasDiskLifting_adjunctionSpace_inr {f : C(A, Y)} (hf : Function.Surjective f)
    (hAc : IsClosed A) {U : Set X} (hU : IsOpen U) (hAU : A ⊆ U) {h : I × X → X}
    (hc : ContinuousOn h (univ ×ˢ U)) (h0 : ∀ x, h (0, x) = x) (hA : ∀ t, ∀ a ∈ A, h (t, a) = a)
    (h1 : ∀ x ∈ U, h (1, x) ∈ A) {n q : ℕ} (hq : q ≤ n)
    (hX : (ContinuousMap.subtypeVal A).IsNConnected n) :
    HasDiskLifting (⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩ :
      C(Y, AdjunctionSpace A f)) q := by
  refine .of_homotopicRel (IsDiskPair.cube q) fun a b hab ↦ ?_
  obtain ⟨b', hb', hbY⟩ := exists_lift_doubleCylinder hAc hU hAU hc h0 hA h1 b
  obtain ⟨a', ha', L⟩ := (DoubleCylinder.hasDiskLifting_inr hq hf hX).exists_homotopicRel
    (IsDiskPair.cube q) a b' fun x ↦ hbY x (a x) (hab x)
  refine ⟨a', ha', ?_⟩
  have h2 : b.HomotopicRel ((DoubleCylinder.proj f).comp b') (Cube.boundary (Fin q)) := by
    obtain ⟨K⟩ := hb'
    exact ⟨{ K.toHomotopy with
      prop' := fun t x hx ↦ K.eq_fst t ⟨a ⟨x, hx⟩, (hab ⟨x, hx⟩).symm⟩ }⟩
  exact h2.trans (L.comp_continuousMap (DoubleCylinder.proj f))

/-- **Attaching an `n`-connected pair** (T. tom Dieck, *Transformation Groups*, Lemma II.(2.3),
p. 105). Let `A` be a closed subset of `X` with an open neighbourhood `U` and let `h` be a
deformation of `U` in `X` into `A` which fixes `A`. If the pair `(X, A)` is `n`-connected, then for
every map `f : A → Y` the pair `(Y ∪_f X, Y)` is `n`-connected. -/
theorem isNConnected_adjunctionSpace_inr {f : C(A, Y)} (hAc : IsClosed A) {U : Set X}
    (hU : IsOpen U) (hAU : A ⊆ U) {h : I × X → X} (hc : ContinuousOn h (univ ×ˢ U))
    (h0 : ∀ x ∈ U, h (0, x) = x) (hA : ∀ t, ∀ a ∈ A, h (t, a) = a) (h1 : ∀ x ∈ U, h (1, x) ∈ A)
    {n : ℕ} (hX : (ContinuousMap.subtypeVal A).IsNConnected n) :
    (⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩ :
      C(Y, AdjunctionSpace A f)).IsNConnected n := by
  classical
  have hj := isClosedEmbedding_sumInclusion (Y := Y) hAc
  let A' : Set (X ⊕ Y) := range (sumInclusion A Y)
  let e : A ⊕ Y ≃ₜ A' := hj.isEmbedding.toHomeomorph
  let f' : C(A', Y) := ⟨fun z ↦ Sum.elim f id (e.symm z),
    (f.continuous.sumElim continuous_id).comp e.symm.continuous⟩
  have hf' : ∀ s, f' (e s) = Sum.elim f id s := fun s ↦
    congrArg (Sum.elim f id) (e.symm_apply_apply s)
  have hf : Function.Surjective f' := fun y ↦ ⟨e (.inr y), hf' _⟩
  -- The deformation of the sum.
  let U' : Set (X ⊕ Y) := Sum.inl '' U ∪ range Sum.inr
  have hU'l : ∀ x, (Sum.inl x : X ⊕ Y) ∈ U' → x ∈ U := by
    rintro x (⟨x', hx', h⟩ | ⟨y, hy⟩)
    · exact Sum.inl_injective h ▸ hx'
    · exact (Sum.inr_ne_inl hy).elim
  let h₀ : I × X → X := fun p ↦ if p.1 = 0 then p.2 else h p
  have hh₀ : ∀ t, ∀ x ∈ U, h₀ (t, x) = h (t, x) := fun t x hx ↦ by
    by_cases ht : t = 0
    · subst ht
      exact (ite_eq_left rfl).trans (h0 x hx).symm
    · exact ite_eq_right ht
  have hc₀ : ContinuousOn h₀ (univ ×ˢ U) := hc.congr fun p hp ↦ hh₀ p.1 p.2 hp.2
  let h' : I × (X ⊕ Y) → X ⊕ Y := fun p ↦ Sum.map (fun x ↦ h₀ (p.1, x)) id p.2
  have hc' : ContinuousOn h' (univ ×ˢ U') := by
    rintro ⟨t, x | y⟩ ⟨-, hs⟩
    · refine ContinuousAt.continuousWithinAt (((IsOpenEmbedding.id.prodMap
        IsOpenEmbedding.inl).continuousAt_iff (x := (t, x))).1 ?_)
      exact continuous_inl.continuousAt.comp (hc₀.continuousAt ((isOpen_univ.prod hU).mem_nhds
        ⟨mem_univ _, hU'l x hs⟩))
    · refine ContinuousAt.continuousWithinAt (((IsOpenEmbedding.id.prodMap
        IsOpenEmbedding.inr).continuousAt_iff (x := (t, y))).1 ?_)
      exact (continuous_inr.comp continuous_snd).continuousAt
  have hX' : (ContinuousMap.subtypeVal A').IsNConnected n := by
    have h2 := (isNConnected_sumInclusion (Y := Y) hX).comp
      (e.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected n)
    convert h2 using 1
    exact ContinuousMap.ext fun z ↦ (congrArg Subtype.val (e.apply_symm_apply z)).symm
  -- The two adjunction spaces.
  let k : C(AdjunctionSpace A f, AdjunctionSpace A' f') := AdjunctionSpace.desc
    ⟨fun x ↦ AdjunctionSpace.inl (.inl x), AdjunctionSpace.continuous_inl.comp continuous_inl⟩
    ⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩ fun a ↦
      (AdjunctionSpace.inl_coe (e (.inl a))).trans (congrArg AdjunctionSpace.inr (hf' (.inl a)))
  let g : C(AdjunctionSpace A' f', AdjunctionSpace A f) := AdjunctionSpace.desc
    ⟨Sum.elim AdjunctionSpace.inl AdjunctionSpace.inr,
      AdjunctionSpace.continuous_inl.sumElim AdjunctionSpace.continuous_inr⟩
    ⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩ fun a ↦ by
      obtain ⟨s, rfl⟩ := e.surjective a
      rw [hf']
      rcases s with a | y
      · exact AdjunctionSpace.inl_coe a
      · rfl
  have hgk : ∀ z, g (k z) = z := fun z ↦ by
    rcases AdjunctionSpace.inl_or_inr z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rfl
  refine isNConnected_of_hasDiskLifting fun q hq ↦
    .of_homotopicRel (IsDiskPair.cube q) fun a b hab ↦ ?_
  obtain ⟨a', ha', L⟩ := (hasDiskLifting_adjunctionSpace_inr hf hj.isClosed_range (U := U')
    ((IsOpenEmbedding.inl.isOpenMap U hU).union isOpen_range_inr) (by
      rintro _ ⟨a | y, rfl⟩
      · exact .inl ⟨a, hAU a.2, rfl⟩
      · exact .inr ⟨y, rfl⟩) hc' (by
      rintro (x | y)
      · exact congrArg Sum.inl (ite_eq_left rfl)
      · rfl) (by
      rintro t _ ⟨a | y, rfl⟩
      · exact congrArg Sum.inl ((hh₀ t a (hAU a.2)).trans (hA t a a.2))
      · rfl) (by
      rintro (x | y) hs
      · have hx := hU'l x hs
        exact ⟨.inl ⟨_, h1 x hx⟩, congrArg Sum.inl (hh₀ 1 x hx).symm⟩
      · exact ⟨.inr y, rfl⟩) hq hX').exists_homotopicRel (IsDiskPair.cube q) a (k.comp b)
        fun x ↦ congrArg k (hab x)
  refine ⟨a', ha', ?_⟩
  have h2 := L.comp_continuousMap g
  rwa [show g.comp (k.comp b) = b from ContinuousMap.ext fun x ↦ hgk _] at h2

end TopComb
