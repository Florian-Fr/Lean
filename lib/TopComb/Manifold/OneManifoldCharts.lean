module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs in a space and the two-chart lemma

An *arc* in a space `Y` is an open partial homeomorphism `φ : ℝ → Y` whose source is a bounded open
interval `(a, b)`; its target is an open subset of `Y` homeomorphic to `(a, b)`. This file glues
two arcs `φ` (on `(a, b)`) and `ψ` (on `(k₁, k₂)`) of a Hausdorff space whose targets meet.

The analysis is that of the transition `τ = ψ⁻¹ ∘ φ` on the open set `A = φ⁻¹(ψ(k₁, k₂))`. If an
open interval `(p, q) ⊆ A` ends at a point `p` of `(a, b) \ A`, then `τ` is strictly monotone on
`(p, q)` and tends to an end of `(k₁, k₂)` at `p`: a finite limit `L ∈ (k₁, k₂)` would give
`φ p = ψ L` by uniqueness of limits, so `p ∈ A` (`TopComb.OneManifold.endpoint_left`). Hence a
component of `A` lying between two points of `(a, b) \ A` is mapped onto all of `(k₁, k₂)`, and
otherwise each component of `A` is an end segment of `(a, b)` mapped onto an end segment of
`(k₁, k₂)`. With one end segment the union of the targets is the target of an arc extending `φ`
(`TopComb.OneManifold.exists_extendTop`); with two the space is a circle
(`TopComb.OneManifold.nonempty_homeomorph_circle_of_two_ends`).

## Main results

* `TopComb.OneManifold.mkArc`: the arc defined by a map injective, continuous and open on an open
  set of reals.
* `TopComb.OneManifold.exists_glue`: the two-chart lemma. Either the space is homeomorphic to the
  circle, or there is an arc on a larger interval, within prescribed bounds, which extends `φ` and
  whose target is the union of the targets of `φ` and `ψ`.
-/

@[expose] public section

open Set Filter Topology

open scoped Pointwise

namespace TopComb.OneManifold

/-! ### Intervals of real numbers -/

/-- **Invariance of domain on the line.** A map of reals which is continuous and injective on an
open set has an open image. -/
theorem isOpen_image_of_continuousOn_of_injOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) :=
  hU.image_of_continuousOn_of_injOn (E := ℝ) (F := ℝ) hf hinj rfl

/-- An open, preconnected, bounded and nonempty set of reals is the open interval between its
infimum and its supremum. -/
theorem eq_Ioo_of_isOpen_of_isPreconnected {S : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S)
    (hne : S.Nonempty) (hb : BddBelow S) (ha : BddAbove S) : S = Ioo (sInf S) (sSup S) := by
  ext t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hS.mem_nhds ht)
    have h1 : (l + t) / 2 ∈ S := hsub ⟨by linarith, by linarith⟩
    have h2 : (t + u) / 2 ∈ S := hsub ⟨by linarith, by linarith⟩
    exact ⟨(csInf_le hb h1).trans_lt (by linarith), (le_csSup ha h2).trans_lt' (by linarith)⟩
  · obtain ⟨s₁, hs₁, h₁⟩ := exists_lt_of_csInf_lt hne ht.1
    obtain ⟨s₂, hs₂, h₂⟩ := exists_lt_of_lt_csSup hne ht.2
    exact hc.ordConnected.out hs₁ hs₂ ⟨h₁.le, h₂.le⟩

/-- The image of an open interval under a map which is continuous, injective and bounded on it is
the open interval between the infimum and the supremum of the image. -/
theorem image_Ioo_eq_Ioo {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q) (hf : ContinuousOn f (Ioo p q))
    (hinj : InjOn f (Ioo p q)) (hb : BddBelow (f '' Ioo p q)) (ha : BddAbove (f '' Ioo p q)) :
    f '' Ioo p q = Ioo (sInf (f '' Ioo p q)) (sSup (f '' Ioo p q)) :=
  eq_Ioo_of_isOpen_of_isPreconnected (isOpen_image_of_continuousOn_of_injOn isOpen_Ioo hf hinj)
    (isPreconnected_Ioo.image f hf) ((nonempty_Ioo.2 hpq).image f) hb ha

/-- A function is not both strictly increasing and strictly decreasing on a nonempty open
interval. -/
theorem not_strictMonoOn_and_strictAntiOn {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q) :
    ¬ (StrictMonoOn f (Ioo p q) ∧ StrictAntiOn f (Ioo p q)) := by
  rintro ⟨h₁, h₂⟩
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hm' : (p + 3 * q) / 4 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hlt : (p + q) / 2 < (p + 3 * q) / 4 := by linarith
  exact (h₁ hm hm' hlt).asymm (h₂ hm hm' hlt)

/-! ### Arcs -/

variable {Y : Type*} [TopologicalSpace Y]

/-- **The arc of a map.** A map `f : ℝ → Y` which is injective and continuous on an open set `s`
and sends open subsets of `s` to open sets is an open partial homeomorphism with source `s`. -/
noncomputable def mkArc (f : ℝ → Y) {s : Set ℝ} (hs : IsOpen s) (hinj : InjOn f s)
    (hc : ContinuousOn f s) (ho : ∀ O, IsOpen O → O ⊆ s → IsOpen (f '' O)) :
    OpenPartialHomeomorph ℝ Y :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f s) hc
    (by
      intro O hO
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      change IsOpen ((fun x : s => f x) '' (Subtype.val ⁻¹' O'))
      have : (fun x : s => f x) '' (Subtype.val ⁻¹' O') = f '' (O' ∩ s) := by
        ext y
        constructor
        · rintro ⟨⟨t, ht⟩, htO, rfl⟩
          exact ⟨t, ⟨htO, ht⟩, rfl⟩
        · rintro ⟨t, ⟨htO, ht⟩, rfl⟩
          exact ⟨⟨t, ht⟩, htO, rfl⟩
      exact this ▸ ho _ (hO'.inter hs) inter_subset_right)
    hs

section mkArc

variable (f : ℝ → Y) {s : Set ℝ} (hs : IsOpen s) (hinj : InjOn f s) (hc : ContinuousOn f s)
  (ho : ∀ O, IsOpen O → O ⊆ s → IsOpen (f '' O))

/-- The arc of a map is the map. -/
@[simp] theorem coe_mkArc : ⇑(mkArc f hs hinj hc ho) = f := rfl

/-- The source of the arc of a map on `s` is `s`. -/
@[simp] theorem mkArc_source : (mkArc f hs hinj hc ho).source = s := rfl

/-- The target of the arc of a map on `s` is the image of `s`. -/
@[simp] theorem mkArc_target : (mkArc f hs hinj hc ho).target = f '' s := rfl

end mkArc

/-- **Reflection of an arc.** The arc `t ↦ φ (-t)`. -/
noncomputable def reflect (φ : OpenPartialHomeomorph ℝ Y) : OpenPartialHomeomorph ℝ Y :=
  (Homeomorph.neg ℝ).toOpenPartialHomeomorph.trans φ

section reflect

variable (φ : OpenPartialHomeomorph ℝ Y)

/-- The reflected arc at `t` is the arc at `-t`. -/
@[simp] theorem reflect_apply (t : ℝ) : reflect φ t = φ (-t) := rfl

/-- The inverse of the reflected arc is the negative of the inverse. -/
@[simp] theorem reflect_symm_apply (y : Y) : (reflect φ).symm y = -φ.symm y := rfl

/-- The reflected arc of an arc with source `(a, b)` has source `(-b, -a)`. -/
theorem reflect_source {a b : ℝ} (h : φ.source = Ioo a b) :
    (reflect φ).source = Ioo (-b) (-a) := by
  ext t
  simp only [reflect, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter, mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_neg, h,
    mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Reflection does not change the target. -/
@[simp] theorem reflect_target : (reflect φ).target = φ.target := by
  simp [reflect]

/-- Reflecting twice gives back the arc. -/
theorem reflect_reflect_apply (t : ℝ) : reflect (reflect φ) t = φ t := by simp

end reflect

/-! ### The transition between two arcs -/

section Transition

variable (φ ψ : OpenPartialHomeomorph ℝ Y)

/-- The parameters of `φ` whose image lies in the target of `ψ`. -/
def overlap : Set ℝ := φ.source ∩ φ ⁻¹' ψ.target

/-- The transition `ψ⁻¹ ∘ φ`. -/
def trans' (t : ℝ) : ℝ := ψ.symm (φ t)

variable {φ ψ}

/-- The overlap of two arcs is open. -/
theorem isOpen_overlap : IsOpen (overlap φ ψ) := φ.isOpen_inter_preimage ψ.open_target

/-- The transition is continuous on the overlap. -/
theorem continuousOn_trans' : ContinuousOn (trans' φ ψ) (overlap φ ψ) :=
  ψ.continuousOn_symm.comp (φ.continuousOn.mono inter_subset_left) fun _ ht => ht.2

/-- The transition sends the overlap into the source of the second arc. -/
theorem trans'_mem_source {t : ℝ} (ht : t ∈ overlap φ ψ) : trans' φ ψ t ∈ ψ.source :=
  ψ.map_target ht.2

/-- The second arc after the transition is the first arc, on the overlap. -/
theorem apply_trans' {t : ℝ} (ht : t ∈ overlap φ ψ) : ψ (trans' φ ψ t) = φ t :=
  ψ.right_inv ht.2

/-- The transition is injective on the overlap. -/
theorem injOn_trans' : InjOn (trans' φ ψ) (overlap φ ψ) := fun t ht t' ht' h =>
  φ.injOn ht.1 ht'.1 (by rw [← apply_trans' ht, ← apply_trans' ht', h])

/-- A point of the source of `ψ` is sent into the target of `φ` exactly when it is a value of the
transition. -/
theorem mem_target_iff {s : ℝ} (hs : s ∈ ψ.source) :
    ψ s ∈ φ.target ↔ ∃ t ∈ overlap φ ψ, trans' φ ψ t = s := by
  refine ⟨fun h => ⟨φ.symm (ψ s), ⟨φ.map_target h, ?_⟩, ?_⟩, ?_⟩
  · rw [mem_preimage, φ.right_inv h]
    exact ψ.map_source hs
  · rw [trans', φ.right_inv h, ψ.left_inv hs]
  · rintro ⟨t, ht, rfl⟩
    rw [apply_trans' ht]
    exact φ.map_source ht.1

/-- The overlap of a reflected arc is the negative of the overlap. -/
theorem reflect_overlap : overlap (reflect φ) ψ = Neg.neg ⁻¹' overlap φ ψ := by
  ext t
  simp [overlap, reflect]

/-- The transition from a reflected arc is the transition at `-t`. -/
theorem trans'_reflect_left (t : ℝ) : trans' (reflect φ) ψ t = trans' φ ψ (-t) := rfl

/-- The transition into a reflected arc is the negative of the transition. -/
theorem trans'_reflect_right (t : ℝ) : trans' φ (reflect ψ) t = -trans' φ ψ t := rfl

/-- Reflecting the second arc does not change the overlap. -/
theorem overlap_reflect_right : overlap φ (reflect ψ) = overlap φ ψ := by
  simp [overlap]

/-- The overlap of two reflected arcs is the negative of the overlap. -/
theorem overlap_reflect_reflect : overlap (reflect φ) (reflect ψ) = Neg.neg ⁻¹' overlap φ ψ := by
  rw [overlap_reflect_right, reflect_overlap]

/-- The transition between two reflected arcs is `t ↦ -τ (-t)`. -/
theorem trans'_reflect_reflect (t : ℝ) : trans' (reflect φ) (reflect ψ) t = -trans' φ ψ (-t) :=
  rfl

/-- Images under the transition into a reflected arc are the negatives of the images under
the transition. -/
theorem image_trans'_reflect_right (S : Set ℝ) :
    trans' φ (reflect ψ) '' S = -(trans' φ ψ '' S) := by
  ext r
  simp only [mem_image, Set.mem_neg, trans'_reflect_right]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by ring⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by rw [h, neg_neg]⟩

/-- Reflecting the second arc turns a strictly decreasing transition into a strictly
increasing one. -/
theorem strictMonoOn_trans'_reflect_right {S : Set ℝ} (h : StrictAntiOn (trans' φ ψ) S) :
    StrictMonoOn (trans' φ (reflect ψ)) S := fun _ ht _ ht' htt' => neg_lt_neg (h ht ht' htt')

/-- The transition takes no common value on two disjoint parts of the overlap. -/
theorem disjoint_image_trans' {S T : Set ℝ} (hS : S ⊆ overlap φ ψ) (hT : T ⊆ overlap φ ψ)
    (hST : Disjoint S T) : Disjoint (trans' φ ψ '' S) (trans' φ ψ '' T) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
  exact Set.disjoint_left.1 hST ht (injOn_trans' (hS ht) (hT ht') h.symm ▸ ht')

/-- An arc with source `(k₁, k₂)` sends subsets of `(k₁, k₂)` into its target. -/
theorem image_subset_target {k₁ k₂ : ℝ} (hψ : ψ.source = Ioo k₁ k₂) {S : Set ℝ}
    (hS : S ⊆ Ioo k₁ k₂) : ψ '' S ⊆ ψ.target := by
  rintro _ ⟨r, hr, rfl⟩
  exact ψ.map_source (hψ ▸ hS hr)

/-- The second arc sends the image of a part of the overlap under the transition into the target
of the first arc. -/
theorem image_overlap_subset_target {S : Set ℝ} (hS : S ⊆ overlap φ ψ) :
    ψ '' (trans' φ ψ '' S) ⊆ φ.target := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  show ψ (trans' φ ψ t) ∈ φ.target
  rw [apply_trans' (hS ht)]
  exact φ.map_source (hS ht).1

variable {a b k₁ k₂ : ℝ} (hφ : φ.source = Ioo a b) (hψ : ψ.source = Ioo k₁ k₂)
include hψ

/-- The transition takes values in the parameter interval of the second arc. -/
theorem trans'_mem_Ioo {t : ℝ} (ht : t ∈ overlap φ ψ) : trans' φ ψ t ∈ Ioo k₁ k₂ :=
  hψ ▸ trans'_mem_source ht

/-- Images under the transition are bounded below. -/
theorem bddBelow_image_trans' {S : Set ℝ} (hS : S ⊆ overlap φ ψ) :
    BddBelow (trans' φ ψ '' S) :=
  ⟨k₁, by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hS ht)).1.le⟩

/-- Images under the transition are bounded above. -/
theorem bddAbove_image_trans' {S : Set ℝ} (hS : S ⊆ overlap φ ψ) :
    BddAbove (trans' φ ψ '' S) :=
  ⟨k₂, by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hS ht)).2.le⟩

/-- The image of an open interval contained in the overlap under the transition. -/
theorem image_trans'_Ioo {p q : ℝ} (hpq : p < q) (hsub : Ioo p q ⊆ overlap φ ψ) :
    trans' φ ψ '' Ioo p q =
      Ioo (sInf (trans' φ ψ '' Ioo p q)) (sSup (trans' φ ψ '' Ioo p q)) :=
  image_Ioo_eq_Ioo hpq (continuousOn_trans'.mono hsub) (injOn_trans'.mono hsub)
    (bddBelow_image_trans' hψ hsub) (bddAbove_image_trans' hψ hsub)

omit hψ in
/-- On an open interval inside the overlap, the transition is strictly increasing or strictly
decreasing. -/
theorem strictMonoOn_or_strictAntiOn {p q : ℝ} (hpq : p < q) (hsub : Ioo p q ⊆ overlap φ ψ) :
    StrictMonoOn (trans' φ ψ) (Ioo p q) ∨ StrictAntiOn (trans' φ ψ) (Ioo p q) :=
  (continuousOn_trans'.mono hsub).strictMonoOn_of_injOn_Ioo hpq (injOn_trans'.mono hsub)

variable [T2Space Y]

omit hψ in
/-- **No interior limit.** If the transition tends to a point of the source of `ψ` along a filter
converging to a point `p` of the source of `φ`, then `φ p` lies in the target of `ψ`. -/
theorem mem_target_of_tendsto {p L : ℝ} {F : Filter ℝ} [F.NeBot] (hF : F ≤ 𝓝 p)
    (hp : p ∈ φ.source) (hev : ∀ᶠ t in F, t ∈ overlap φ ψ) (hL : L ∈ ψ.source)
    (hτ : Tendsto (trans' φ ψ) F (𝓝 L)) : φ p ∈ ψ.target := by
  have h₁ : Tendsto φ F (𝓝 (φ p)) := (φ.continuousAt hp).tendsto.mono_left hF
  have h₂ : Tendsto (fun t => ψ (trans' φ ψ t)) F (𝓝 (ψ L)) :=
    (ψ.continuousAt hL).tendsto.comp hτ
  have h₃ : Tendsto φ F (𝓝 (ψ L)) :=
    h₂.congr' (hev.mono fun t ht => apply_trans' ht)
  rw [tendsto_nhds_unique h₁ h₃]
  exact ψ.map_source hL

include hφ

/-- **The transition at a left end.** If `(p, q)` lies in the overlap and `p` is a point of
`(a, b)` outside it, the transition is strictly increasing on `(p, q)` with infimum `k₁`, or
strictly decreasing with supremum `k₂`. -/
theorem endpoint_left {p q : ℝ} (hpq : p < q) (hp : p ∈ Ioo a b) (hpA : p ∉ overlap φ ψ)
    (hsub : Ioo p q ⊆ overlap φ ψ) :
    (StrictMonoOn (trans' φ ψ) (Ioo p q) ∧ sInf (trans' φ ψ '' Ioo p q) = k₁) ∨
      (StrictAntiOn (trans' φ ψ) (Ioo p q) ∧ sSup (trans' φ ψ '' Ioo p q) = k₂) := by
  have hne : (Ioo p q).Nonempty := nonempty_Ioo.2 hpq
  have hev : ∀ᶠ t in 𝓝[>] p, t ∈ overlap φ ψ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hpq) hsub
  have hpS : p ∈ φ.source := hφ ▸ hp
  have hpT : φ p ∉ ψ.target := fun h => hpA ⟨hpS, h⟩
  have hm := hne.some_mem
  have hτm := trans'_mem_Ioo hψ (hsub hm)
  rcases strictMonoOn_or_strictAntiOn hpq hsub with hmono | hanti
  · refine Or.inl ⟨hmono, ?_⟩
    have hlim := hmono.monotoneOn.tendsto_nhdsWithin_Ioo_right hne
      (bddBelow_image_trans' hψ hsub)
    have hle : k₁ ≤ sInf (trans' φ ψ '' Ioo p q) :=
      le_csInf (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hsub ht)).1.le)
    have hlt : sInf (trans' φ ψ '' Ioo p q) < k₂ :=
      (csInf_le (bddBelow_image_trans' hψ hsub) (mem_image_of_mem _ hm)).trans_lt hτm.2
    refine (eq_or_lt_of_le hle).elim Eq.symm fun h => ?_
    exact absurd (mem_target_of_tendsto nhdsWithin_le_nhds hpS hev (hψ ▸ ⟨h, hlt⟩) hlim) hpT
  · refine Or.inr ⟨hanti, ?_⟩
    have hlim := hanti.antitoneOn.tendsto_nhdsWithin_Ioo_right hne
      (bddAbove_image_trans' hψ hsub)
    have hle : sSup (trans' φ ψ '' Ioo p q) ≤ k₂ :=
      csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hsub ht)).2.le)
    have hlt : k₁ < sSup (trans' φ ψ '' Ioo p q) :=
      hτm.1.trans_le (le_csSup (bddAbove_image_trans' hψ hsub) (mem_image_of_mem _ hm))
    refine (eq_or_lt_of_le hle).elim id fun h => ?_
    exact absurd (mem_target_of_tendsto nhdsWithin_le_nhds hpS hev (hψ ▸ ⟨hlt, h⟩) hlim) hpT

/-- **The transition at a right end.** If `(p, q)` lies in the overlap and `q` is a point of
`(a, b)` outside it, the transition is strictly increasing on `(p, q)` with supremum `k₂`, or
strictly decreasing with infimum `k₁`. -/
theorem endpoint_right {p q : ℝ} (hpq : p < q) (hq : q ∈ Ioo a b) (hqA : q ∉ overlap φ ψ)
    (hsub : Ioo p q ⊆ overlap φ ψ) :
    (StrictMonoOn (trans' φ ψ) (Ioo p q) ∧ sSup (trans' φ ψ '' Ioo p q) = k₂) ∨
      (StrictAntiOn (trans' φ ψ) (Ioo p q) ∧ sInf (trans' φ ψ '' Ioo p q) = k₁) := by
  have hne : (Ioo p q).Nonempty := nonempty_Ioo.2 hpq
  have hev : ∀ᶠ t in 𝓝[<] q, t ∈ overlap φ ψ :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hpq) hsub
  have hqS : q ∈ φ.source := hφ ▸ hq
  have hqT : φ q ∉ ψ.target := fun h => hqA ⟨hqS, h⟩
  have hm := hne.some_mem
  have hτm := trans'_mem_Ioo hψ (hsub hm)
  rcases strictMonoOn_or_strictAntiOn hpq hsub with hmono | hanti
  · refine Or.inl ⟨hmono, ?_⟩
    have hlim := hmono.monotoneOn.tendsto_nhdsWithin_Ioo_left hne
      (bddAbove_image_trans' hψ hsub)
    have hle : sSup (trans' φ ψ '' Ioo p q) ≤ k₂ :=
      csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hsub ht)).2.le)
    have hlt : k₁ < sSup (trans' φ ψ '' Ioo p q) :=
      hτm.1.trans_le (le_csSup (bddAbove_image_trans' hψ hsub) (mem_image_of_mem _ hm))
    refine (eq_or_lt_of_le hle).elim id fun h => ?_
    exact absurd (mem_target_of_tendsto nhdsWithin_le_nhds hqS hev (hψ ▸ ⟨hlt, h⟩) hlim) hqT
  · refine Or.inr ⟨hanti, ?_⟩
    have hlim := hanti.antitoneOn.tendsto_nhdsWithin_Ioo_left hne
      (bddBelow_image_trans' hψ hsub)
    have hle : k₁ ≤ sInf (trans' φ ψ '' Ioo p q) :=
      le_csInf (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hsub ht)).1.le)
    have hlt : sInf (trans' φ ψ '' Ioo p q) < k₂ :=
      (csInf_le (bddBelow_image_trans' hψ hsub) (mem_image_of_mem _ hm)).trans_lt hτm.2
    refine (eq_or_lt_of_le hle).elim Eq.symm fun h => ?_
    exact absurd (mem_target_of_tendsto nhdsWithin_le_nhds hqS hev (hψ ▸ ⟨h, hlt⟩) hlim) hqT

end Transition


/-! ### Points outside the overlap -/

section Outside

variable {φ ψ : OpenPartialHomeomorph ℝ Y}

/-- Below a point `t` of the overlap and above a point `s` outside it, there is a last point `p`
outside the overlap, and `(p, t)` lies in the overlap. -/
theorem exists_outside_overlap_left {s t : ℝ} (hsA : s ∉ overlap φ ψ) (ht : t ∈ overlap φ ψ)
    (hst : s < t) :
    ∃ p, s ≤ p ∧ p < t ∧ p ∉ overlap φ ψ ∧ Ioo p t ⊆ overlap φ ψ := by
  have hK : IsCompact (Icc s t \ overlap φ ψ) := isCompact_Icc.diff isOpen_overlap
  have hp := hK.sSup_mem ⟨s, ⟨le_rfl, hst.le⟩, hsA⟩
  refine ⟨_, hp.1.1, lt_of_le_of_ne hp.1.2 fun h => hp.2 (h.symm ▸ ht), hp.2, fun r hr => ?_⟩
  by_contra hrA
  exact (le_csSup hK.bddAbove ⟨⟨hp.1.1.trans hr.1.le, hr.2.le⟩, hrA⟩).not_gt hr.1

/-- Above a point `t` of the overlap and below a point `s` outside it, there is a first point `q`
outside the overlap, and `(t, q)` lies in the overlap. -/
theorem exists_outside_overlap_right {s t : ℝ} (hsA : s ∉ overlap φ ψ) (ht : t ∈ overlap φ ψ)
    (hts : t < s) :
    ∃ q, t < q ∧ q ≤ s ∧ q ∉ overlap φ ψ ∧ Ioo t q ⊆ overlap φ ψ := by
  have hK : IsCompact (Icc t s \ overlap φ ψ) := isCompact_Icc.diff isOpen_overlap
  have hq := hK.sInf_mem ⟨s, ⟨hts.le, le_rfl⟩, hsA⟩
  refine ⟨_, lt_of_le_of_ne hq.1.1 fun h => hq.2 (h ▸ ht), hq.1.2, hq.2, fun r hr => ?_⟩
  by_contra hrA
  exact (csInf_le hK.bddBelow ⟨⟨hr.1.le, hr.2.le.trans hq.1.2⟩, hrA⟩).not_gt hr.2

variable [T2Space Y] {a b k₁ k₂ : ℝ} (hφ : φ.source = Ioo a b) (hψ : ψ.source = Ioo k₁ k₂)
include hφ hψ

/-- **A component between two points outside the overlap.** If a point of the overlap lies
between two points of `(a, b)` outside it, then the target of `ψ` lies in the target of `φ`. -/
theorem target_subset_of_between {s t s' : ℝ} (hs : s ∈ Ioo a b) (hsA : s ∉ overlap φ ψ)
    (hs' : s' ∈ Ioo a b) (hs'A : s' ∉ overlap φ ψ) (ht : t ∈ overlap φ ψ) (h₁ : s < t)
    (h₂ : t < s') : ψ.target ⊆ φ.target := by
  obtain ⟨p, hsp, hpt, hpA, hpsub⟩ := exists_outside_overlap_left hsA ht h₁
  obtain ⟨q, htq, hqs, hqA, hqsub⟩ := exists_outside_overlap_right hs'A ht h₂
  have hpq : p < q := hpt.trans htq
  have hsub : Ioo p q ⊆ overlap φ ψ := fun r hr => by
    rcases lt_trichotomy r t with h | rfl | h
    · exact hpsub ⟨hr.1, h⟩
    · exact ht
    · exact hqsub ⟨h, hr.2⟩
  have htab : t ∈ Ioo a b := hφ ▸ ht.1
  have hp : p ∈ Ioo a b := ⟨hs.1.trans_le hsp, hpt.trans htab.2⟩
  have hq : q ∈ Ioo a b := ⟨htab.1.trans htq, hqs.trans_lt hs'.2⟩
  have himg : trans' φ ψ '' Ioo p q = Ioo k₁ k₂ := by
    rw [image_trans'_Ioo hψ hpq hsub]
    rcases endpoint_left hφ hψ hpq hp hpA hsub with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      rcases endpoint_right hφ hψ hpq hq hqA hsub with ⟨h2, e2⟩ | ⟨h2, e2⟩
    · rw [e1, e2]
    · exact absurd ⟨h1, h2⟩ (not_strictMonoOn_and_strictAntiOn hpq)
    · exact absurd ⟨h2, h1⟩ (not_strictMonoOn_and_strictAntiOn hpq)
    · rw [e1, e2]
  rw [← ψ.image_source_eq_target, hψ, ← himg, image_image]
  rintro _ ⟨r, hr, rfl⟩
  show ψ (trans' φ ψ r) ∈ φ.target
  rw [apply_trans' (hsub hr)]
  exact φ.map_source (hsub hr).1

end Outside

/-! ### Extending an arc -/

section Extend

variable {φ ψ : OpenPartialHomeomorph ℝ Y} {a b k₁ k₂ : ℝ} (hφ : φ.source = Ioo a b)
  (hψ : ψ.source = Ioo k₁ k₂)
include hφ hψ

/-- **Extension at the upper end.** Suppose that on an end segment `(c, b)` of the source of `φ`
the transition `τ = ψ⁻¹ ∘ φ` is defined and strictly increasing, with supremum `d`, and that `ψ`
sends `[d, k₂)` outside the target of `φ`. Then `φ` extends to an arc on `(a, b')`, for some `b'`
below any prescribed bound, whose target is the target of `φ` together with `ψ [d, k₂)`. -/
theorem exists_extendTop {c : ℝ} (hac : a ≤ c) (hcb : c < b) (hsub : Ioo c b ⊆ overlap φ ψ)
    (hmono : StrictMonoOn (trans' φ ψ) (Ioo c b))
    (hdisj : ∀ r ∈ Ico (sSup (trans' φ ψ '' Ioo c b)) k₂, ψ r ∉ φ.target) {B : ℝ} (hB : b < B) :
    ∃ (φ' : OpenPartialHomeomorph ℝ Y) (b' : ℝ), b ≤ b' ∧ b' < B ∧ φ'.source = Ioo a b' ∧
      EqOn φ' φ (Ioo a b) ∧
        φ'.target = φ.target ∪ ψ '' Ico (sSup (trans' φ ψ '' Ioo c b)) k₂ := by
  set τ := trans' φ ψ with hτdef
  set d := sSup (τ '' Ioo c b) with hd
  have hne : (Ioo c b).Nonempty := nonempty_Ioo.2 hcb
  have hbdd := bddAbove_image_trans' hψ hsub
  have hτd : ∀ t ∈ Ioo c b, τ t < d := fun t ht =>
    (hmono ht ⟨ht.1.trans (by linarith [ht.2] : t < (t + b) / 2), by linarith [ht.2]⟩
      (by linarith [ht.2])).trans_le (le_csSup hbdd (mem_image_of_mem _
        ⟨ht.1.trans (by linarith [ht.2] : t < (t + b) / 2), by linarith [ht.2]⟩))
  have hk₁d : k₁ < d := (trans'_mem_Ioo hψ (hsub hne.some_mem)).1.trans (hτd _ hne.some_mem)
  have hdk₂ : d ≤ k₂ :=
    csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hsub ht)).2.le)
  have hlim : Tendsto τ (𝓝[<] b) (𝓝 d) := hmono.monotoneOn.tendsto_nhdsWithin_Ioo_left hne hbdd
  rcases hdk₂.eq_or_lt with hdk | hdk
  · refine ⟨φ, b, le_rfl, hB, hφ, fun _ _ => rfl, ?_⟩
    rw [hdk, Ico_self, image_empty, union_empty]
  set b' := (b + B) / 2
  have hbb' : b < b' := by simp only [b']; linarith
  have hb'B : b' < B := by simp only [b']; linarith
  set m := (k₂ - d) / (b' - b)
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  set σ : ℝ → ℝ := fun t => d + (t - b) * m
  have hσc : Continuous σ := by fun_prop
  have hσ : ∀ t ∈ Ico b b', σ t ∈ Ico d k₂ := by
    intro t ht
    have h1 : 0 ≤ (t - b) * m := mul_nonneg (by linarith [ht.1]) hm.le
    have h2 : (t - b) * m < (b' - b) * m := mul_lt_mul_of_pos_right (by linarith [ht.2]) hm
    have h3 : (b' - b) * m = k₂ - d := by simp only [m]; field_simp
    exact ⟨by simp only [σ]; linarith, by simp only [σ]; linarith⟩
  have hσimg : σ '' Ico b b' = Ico d k₂ := by
    refine (MapsTo.image_subset fun t ht => hσ t ht).antisymm fun r hr =>
      ⟨b + (r - d) / m, ⟨?_, ?_⟩, ?_⟩
    · have : 0 ≤ (r - d) / m := div_nonneg (by linarith [hr.1]) hm.le
      linarith
    · have : (r - d) / m < b' - b := by
        rw [div_lt_iff₀ hm]
        have h3 : (b' - b) * m = k₂ - d := by simp only [m]; field_simp
        linarith [hr.2]
      linarith
    · simp only [σ]; field_simp; ring
  set g : ℝ → ℝ := fun t => if t < b then τ t else σ t
  set f : ℝ → Y := fun t => if t < b then φ t else ψ (σ t)
  have hfg : ∀ t ∈ Ioo c b', f t = ψ (g t) := by
    intro t ht
    by_cases h : t < b
    · simp only [f, g, h, ↓reduceIte]; exact (apply_trans' (hsub ⟨ht.1, h⟩)).symm
    · simp only [f, g, h, ↓reduceIte]
  have hgmem : ∀ t ∈ Ioo c b', g t ∈ Ioo k₁ k₂ := by
    intro t ht
    by_cases h : t < b
    · simp only [g, h, ↓reduceIte]; exact trans'_mem_Ioo hψ (hsub ⟨ht.1, h⟩)
    · simp only [g, h, ↓reduceIte]
      have := hσ t ⟨not_lt.1 h, ht.2⟩
      exact ⟨hk₁d.trans_le this.1, this.2⟩
  have hgmono : StrictMonoOn g (Ioo c b') := by
    intro t ht t' ht' htt'
    by_cases h' : t' < b
    · have h : t < b := htt'.trans h'
      simp only [g, h, ↓reduceIte, h', ↓reduceIte]
      exact hmono ⟨ht.1, h⟩ ⟨ht'.1, h'⟩ htt'
    · by_cases h : t < b
      · simp only [g, h, ↓reduceIte, h', ↓reduceIte]
        exact (hτd t ⟨ht.1, h⟩).trans_le (hσ t' ⟨not_lt.1 h', ht'.2⟩).1
      · simp only [g, h, ↓reduceIte, h', ↓reduceIte, σ]
        have := mul_lt_mul_of_pos_right (by linarith : t - b < t' - b) hm
        linarith
  have hgcont : ContinuousOn g (Ioo c b') := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rcases lt_trichotomy t b with h | rfl | h
    · have hev : τ =ᶠ[𝓝 t] g := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp only [g, (show s < b from hs), ↓reduceIte]
      exact ((continuousOn_trans'.continuousAt
        (isOpen_overlap.mem_nhds (hsub ⟨ht.1, h⟩)))).congr hev
    · have hgt : g t = d := by simp [g, σ]
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, hgt]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [g, (show s < t from hs), ↓reduceIte]
      · refine hσc.continuousWithinAt.congr (fun s hs => ?_) ?_
        · simp only [g, (not_lt.2 (show t ≤ s from hs)), ↓reduceIte]
        · simp only [g, lt_irrefl, ↓reduceIte]
    · have hev : σ =ᶠ[𝓝 t] g := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        simp only [g, not_lt.2 (le_of_lt (show b < s from hs)), ↓reduceIte]
      exact hσc.continuousAt.congr hev
  have hfcont : ContinuousOn f (Ioo a b') := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    by_cases h : t < b
    · have hev : φ =ᶠ[𝓝 t] f := by
        filter_upwards [Iio_mem_nhds h] with s hs
        simp only [f, (show s < b from hs), ↓reduceIte]
      exact (φ.continuousAt (hφ ▸ ⟨ht.1, h⟩)).congr hev
    · have htc : t ∈ Ioo c b' := ⟨hcb.trans_le (not_lt.1 h), ht.2⟩
      have hev : (fun s => ψ (g s)) =ᶠ[𝓝 t] f := by
        filter_upwards [isOpen_Ioo.mem_nhds htc] with s hs
        exact (hfg s hs).symm
      exact ((ψ.continuousAt (hψ ▸ hgmem t htc)).comp
        (hgcont.continuousAt (isOpen_Ioo.mem_nhds htc))).congr hev
  have hfinj : InjOn f (Ioo a b') := by
    intro t ht t' ht' h
    have hcross : ∀ {u v}, u ∈ Ioo a b' → v ∈ Ioo a b' → u < b → ¬ v < b → f u ≠ f v := by
      intro u v hu hv hu' hv' huv
      simp only [f, hu', ↓reduceIte, hv', ↓reduceIte] at huv
      exact hdisj _ (hσ v ⟨not_lt.1 hv', hv.2⟩) (huv ▸ φ.map_source (hφ ▸ ⟨hu.1, hu'⟩))
    by_cases h1 : t < b <;> by_cases h2 : t' < b
    · simp only [f, h1, ↓reduceIte, h2, ↓reduceIte] at h
      exact φ.injOn (hφ ▸ ⟨ht.1, h1⟩) (hφ ▸ ⟨ht'.1, h2⟩) h
    · exact absurd h (hcross ht ht' h1 h2)
    · exact absurd h.symm (hcross ht' ht h2 h1)
    · simp only [f, h1, ↓reduceIte, h2, ↓reduceIte] at h
      have hs := hσ t ⟨not_lt.1 h1, ht.2⟩
      have hs' := hσ t' ⟨not_lt.1 h2, ht'.2⟩
      have := ψ.injOn (hψ ▸ ⟨hk₁d.trans_le hs.1, hs.2⟩) (hψ ▸ ⟨hk₁d.trans_le hs'.1, hs'.2⟩) h
      simp only [σ] at this
      have := mul_right_cancel₀ hm.ne' (add_left_cancel this)
      linarith
  have hfopen : ∀ O, IsOpen O → O ⊆ Ioo a b' → IsOpen (f '' O) := by
    intro O hO hOsub
    have heq : f '' O = φ '' (O ∩ Ioo a b) ∪ ψ '' (g '' (O ∩ Ioo c b')) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        by_cases h : t < b
        · exact Or.inl ⟨t, ⟨ht, (hOsub ht).1, h⟩, by simp only [f, h, ↓reduceIte]⟩
        · have htc : t ∈ Ioo c b' := ⟨hcb.trans_le (not_lt.1 h), (hOsub ht).2⟩
          exact Or.inr ⟨g t, ⟨t, ⟨ht, htc⟩, rfl⟩, (hfg t htc).symm⟩
      · rintro (⟨t, ⟨ht, ht'⟩, rfl⟩ | ⟨_, ⟨t, ⟨ht, ht'⟩, rfl⟩, rfl⟩)
        · exact ⟨t, ht, by simp only [f, ht'.2, ↓reduceIte]⟩
        · exact ⟨t, ht, hfg t ht'⟩
    rw [heq]
    refine (φ.isOpen_image_of_subset_source (hO.inter isOpen_Ioo)
      (hφ ▸ inter_subset_right)).union (ψ.isOpen_image_of_subset_source ?_ ?_)
    · exact isOpen_image_of_continuousOn_of_injOn (hO.inter isOpen_Ioo)
        (hgcont.mono inter_subset_right) (hgmono.injOn.mono inter_subset_right)
    · rintro _ ⟨t, ht, rfl⟩
      rw [hψ]
      exact hgmem t ht.2
  refine ⟨mkArc f isOpen_Ioo hfinj hfcont hfopen, b', hbb'.le, hb'B, rfl,
    fun t ht => by simp only [coe_mkArc, f, ht.2, ↓reduceIte], ?_⟩
  rw [mkArc_target, ← Ioo_union_Ico_eq_Ioo (hac.trans_lt hcb) hbb'.le, image_union,
    ← φ.image_source_eq_target, hφ, ← hσimg, image_image]
  congr 1
  · exact image_congr fun t ht => by simp only [f, ht.2, ↓reduceIte]
  · exact image_congr fun t ht => by simp only [f, not_lt.2 ht.1, ↓reduceIte]


/-- **Extension at the lower end.** The mirror image of `TopComb.OneManifold.exists_extendTop`:
if on an end segment `(a, c)` the transition is defined and strictly increasing, with infimum `d`,
and `ψ` sends `(k₁, d]` outside the target of `φ`, then `φ` extends to an arc on `(a', b)` whose
target is the target of `φ` together with `ψ (k₁, d]`. -/
theorem exists_extendBot {c : ℝ} (hac : a < c) (hcb : c ≤ b) (hsub : Ioo a c ⊆ overlap φ ψ)
    (hmono : StrictMonoOn (trans' φ ψ) (Ioo a c))
    (hdisj : ∀ r ∈ Ioc k₁ (sInf (trans' φ ψ '' Ioo a c)), ψ r ∉ φ.target) {A : ℝ} (hA : A < a) :
    ∃ (φ' : OpenPartialHomeomorph ℝ Y) (a' : ℝ), A < a' ∧ a' ≤ a ∧ φ'.source = Ioo a' b ∧
      EqOn φ' φ (Ioo a b) ∧
        φ'.target = φ.target ∪ ψ '' Ioc k₁ (sInf (trans' φ ψ '' Ioo a c)) := by
  set d := sInf (trans' φ ψ '' Ioo a c)
  have hsup : sSup (trans' (reflect φ) (reflect ψ) '' Ioo (-c) (-a)) = -d := by
    have himg : trans' (reflect φ) (reflect ψ) '' Ioo (-c) (-a) =
        -(trans' φ ψ '' Ioo a c) := by
      ext r
      simp only [mem_image, Set.mem_neg, trans'_reflect_reflect, mem_Ioo]
      constructor
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        exact ⟨-t, ⟨by linarith, by linarith⟩, by ring⟩
      · rintro ⟨t, ⟨h1, h2⟩, ht⟩
        exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [neg_neg, ht, neg_neg]⟩
    rw [himg, Real.sSup_neg]
  obtain ⟨φ', b', hb', hb'B, hs', heq, ht'⟩ :=
    exists_extendTop (reflect_source φ hφ) (reflect_source ψ hψ) (c := -c) (by linarith)
      (by linarith)
      (fun t ht => by
        rw [overlap_reflect_reflect]
        exact hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht t' ht' h => by
        simp only [trans'_reflect_reflect]
        exact neg_lt_neg (hmono ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith)))
      (fun r hr => by
        rw [hsup] at hr
        rw [reflect_apply, reflect_target]
        exact hdisj (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (B := -A) (by linarith)
  refine ⟨reflect φ', -b', by linarith, by linarith, by rw [reflect_source φ' hs', neg_neg],
    fun t ht => ?_, ?_⟩
  · rw [reflect_apply, heq ⟨by linarith [ht.2], by linarith [ht.1]⟩, reflect_apply, neg_neg]
  · rw [reflect_target, ht', reflect_target, hsup]
    congr 1
    ext y
    constructor
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      exact ⟨-r, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      exact ⟨-r, ⟨by linarith, by linarith⟩, by rw [reflect_apply, neg_neg]⟩

/-- **Gluing along an upper end segment.** If the overlap is an upper end segment `(q, b)` of the
source of `φ`, on which the transition increases from `k₁`, then `φ` extends to an arc whose
target is the union of the targets of `φ` and `ψ`. -/
theorem exists_glue_top {q : ℝ} (hq : q ∈ Ioo a b) (hsubA : Ioo q b ⊆ overlap φ ψ)
    (hAsub : overlap φ ψ ⊆ Ioo q b) (hmono : StrictMonoOn (trans' φ ψ) (Ioo q b))
    (hinf : sInf (trans' φ ψ '' Ioo q b) = k₁) {B : ℝ} (hB : b < B) :
    ∃ (φ' : OpenPartialHomeomorph ℝ Y) (b' : ℝ), b ≤ b' ∧ b' < B ∧ φ'.source = Ioo a b' ∧
      EqOn φ' φ (Ioo a b) ∧ φ'.target = φ.target ∪ ψ.target := by
  set d := sSup (trans' φ ψ '' Ioo q b)
  have himg : trans' φ ψ '' Ioo q b = Ioo k₁ d := by rw [image_trans'_Ioo hψ hq.2 hsubA, hinf]
  have hd : k₁ < d := nonempty_Ioo.1 (himg ▸ (nonempty_Ioo.2 hq.2).image _)
  have hdk : d ≤ k₂ := csSup_le ((nonempty_Ioo.2 hq.2).image _)
    (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hsubA ht)).2.le)
  have hdisj : ∀ r ∈ Ico d k₂, ψ r ∉ φ.target := by
    intro r hr h
    obtain ⟨t, ht, rfl⟩ := (mem_target_iff (hψ ▸ ⟨hd.trans_le hr.1, hr.2⟩)).1 h
    have := himg ▸ mem_image_of_mem (trans' φ ψ) (hAsub ht)
    exact absurd hr.1 (not_le.2 this.2)
  obtain ⟨φ', b', h1, h2, h3, h4, h5⟩ :=
    exists_extendTop hφ hψ hq.1.le hq.2 hsubA hmono hdisj hB
  refine ⟨φ', b', h1, h2, h3, h4, ?_⟩
  have hT : ψ '' Ioo k₁ d ⊆ φ.target := himg ▸ image_overlap_subset_target hsubA
  rw [h5]
  change φ.target ∪ ψ '' Ico d k₂ = _
  rw [← ψ.image_source_eq_target, hψ, ← Ioo_union_Ico_eq_Ioo hd hdk, image_union,
    ← union_assoc, union_eq_left.2 hT]

/-- **Gluing along a lower end segment.** If the overlap is a lower end segment `(a, q)` of the
source of `φ`, on which the transition increases to `k₂`, then `φ` extends to an arc whose target
is the union of the targets of `φ` and `ψ`. -/
theorem exists_glue_bot {q : ℝ} (hq : q ∈ Ioo a b) (hsubA : Ioo a q ⊆ overlap φ ψ)
    (hAsub : overlap φ ψ ⊆ Ioo a q) (hmono : StrictMonoOn (trans' φ ψ) (Ioo a q))
    (hsup : sSup (trans' φ ψ '' Ioo a q) = k₂) {A : ℝ} (hA : A < a) :
    ∃ (φ' : OpenPartialHomeomorph ℝ Y) (a' : ℝ), A < a' ∧ a' ≤ a ∧ φ'.source = Ioo a' b ∧
      EqOn φ' φ (Ioo a b) ∧ φ'.target = φ.target ∪ ψ.target := by
  set d := sInf (trans' φ ψ '' Ioo a q)
  have himg : trans' φ ψ '' Ioo a q = Ioo d k₂ := by rw [image_trans'_Ioo hψ hq.1 hsubA, hsup]
  have hd : d < k₂ := nonempty_Ioo.1 (himg ▸ (nonempty_Ioo.2 hq.1).image _)
  have hkd : k₁ ≤ d := le_csInf ((nonempty_Ioo.2 hq.1).image _)
    (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hsubA ht)).1.le)
  have hdisj : ∀ r ∈ Ioc k₁ d, ψ r ∉ φ.target := by
    intro r hr h
    obtain ⟨t, ht, rfl⟩ := (mem_target_iff (hψ ▸ ⟨hr.1, hr.2.trans_lt hd⟩)).1 h
    have := himg ▸ mem_image_of_mem (trans' φ ψ) (hAsub ht)
    exact absurd hr.2 (not_le.2 this.1)
  obtain ⟨φ', a', h1, h2, h3, h4, h5⟩ :=
    exists_extendBot hφ hψ hq.1 hq.2.le hsubA hmono hdisj hA
  refine ⟨φ', a', h1, h2, h3, h4, ?_⟩
  have hT : ψ '' Ioo d k₂ ⊆ φ.target := himg ▸ image_overlap_subset_target hsubA
  rw [h5]
  change φ.target ∪ ψ '' Ioc k₁ d = _
  rw [← ψ.image_source_eq_target, hψ, ← Ioc_union_Ioo_eq_Ioo hkd hd, image_union,
    union_comm (ψ '' Ioc k₁ d), ← union_assoc, union_eq_left.2 hT]

/-- **Gluing an arc inside a chart.** If the whole source of `φ` lies in the overlap and the
transition is increasing, then `φ` extends to an arc whose target is the union of the targets. -/
theorem exists_glue_inside (hab : a < b) (hall : Ioo a b ⊆ overlap φ ψ)
    (hmono : StrictMonoOn (trans' φ ψ) (Ioo a b)) {A B : ℝ} (hA : A < a) (hB : b < B) :
    ∃ (φ' : OpenPartialHomeomorph ℝ Y) (a' b' : ℝ), A < a' ∧ a' ≤ a ∧ b ≤ b' ∧ b' < B ∧
      φ'.source = Ioo a' b' ∧ EqOn φ' φ (Ioo a b) ∧ φ'.target = φ.target ∪ ψ.target := by
  set d₁ := sInf (trans' φ ψ '' Ioo a b)
  set d₂ := sSup (trans' φ ψ '' Ioo a b)
  have himg : trans' φ ψ '' Ioo a b = Ioo d₁ d₂ := image_trans'_Ioo hψ hab hall
  have hd : d₁ < d₂ := nonempty_Ioo.1 (himg ▸ (nonempty_Ioo.2 hab).image _)
  have hk₁ : k₁ ≤ d₁ := le_csInf ((nonempty_Ioo.2 hab).image _)
    (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hall ht)).1.le)
  have hk₂ : d₂ ≤ k₂ := csSup_le ((nonempty_Ioo.2 hab).image _)
    (by rintro _ ⟨t, ht, rfl⟩; exact (trans'_mem_Ioo hψ (hall ht)).2.le)
  have hmem : ∀ r ∈ Ioo k₁ k₂, ψ r ∈ φ.target → r ∈ Ioo d₁ d₂ := by
    intro r hr h
    obtain ⟨t, ht, rfl⟩ := (mem_target_iff (hψ ▸ hr)).1 h
    exact himg ▸ mem_image_of_mem _ (hφ ▸ ht.1)
  obtain ⟨φ₁, b₁, hb₁, hb₁B, hs₁, heq₁, ht₁⟩ :=
    exists_extendTop hφ hψ le_rfl hab hall hmono
      (fun r hr h => absurd hr.1 (not_le.2 (hmem r ⟨hk₁.trans_lt (hd.trans_le hr.1), hr.2⟩ h).2))
      hB
  have htr : EqOn (trans' φ₁ ψ) (trans' φ ψ) (Ioo a b) := fun t ht => by
    simp only [trans', heq₁ ht]
  have hsub₂ : Ioo a b ⊆ overlap φ₁ ψ := fun t ht =>
    ⟨hs₁ ▸ ⟨ht.1, ht.2.trans_le hb₁⟩, by rw [mem_preimage, heq₁ ht]; exact (hall ht).2⟩
  have himg₂ : trans' φ₁ ψ '' Ioo a b = trans' φ ψ '' Ioo a b := image_congr htr
  obtain ⟨φ₂, a₂, ha₂A, ha₂, hs₂, heq₂, ht₂⟩ :=
    exists_extendBot hs₁ hψ hab hb₁ hsub₂ (hmono.congr htr.symm)
      (fun r hr h => by
        rw [himg₂] at hr
        rw [ht₁] at h
        rcases h with h | ⟨r', hr', hrr'⟩
        · exact absurd hr.2 (not_le.2 (hmem r ⟨hr.1, hr.2.trans_lt (hd.trans_le hk₂)⟩ h).1)
        · have := ψ.injOn (hψ ▸ ⟨hr.1.trans_le (hr.2.trans (hd.le.trans hr'.1)), hr'.2⟩)
            (hψ ▸ ⟨hr.1, hr.2.trans_lt (hd.trans_le hk₂)⟩) hrr'
          linarith [hr.2, hr'.1])
      hA
  refine ⟨φ₂, a₂, b₁, ha₂A, ha₂, hb₁, hb₁B, hs₂, fun t ht => (heq₂ ⟨ht.1, ht.2.trans_le hb₁⟩).trans
    (heq₁ ht), ?_⟩
  rw [ht₂, ht₁, himg₂]
  refine subset_antisymm (union_subset (union_subset subset_union_left
    (subset_union_right.trans' (image_subset_target hψ fun r hr => ⟨?_, hr.2⟩)))
    (subset_union_right.trans' (image_subset_target hψ fun r hr => ⟨hr.1, ?_⟩)))
    (union_subset (subset_union_left.trans subset_union_left) ?_)
  · exact hk₁.trans_lt (hd.trans_le hr.1)
  · exact hr.2.trans_lt (hd.trans_le hk₂)
  · rw [← ψ.image_source_eq_target, hψ]
    rintro _ ⟨r, hr, rfl⟩
    by_cases h₁ : r ≤ d₁
    · exact Or.inr ⟨r, ⟨hr.1, h₁⟩, rfl⟩
    by_cases h₂ : d₂ ≤ r
    · exact Or.inl (Or.inr ⟨r, ⟨h₂, hr.2⟩, rfl⟩)
    · refine Or.inl (Or.inl ?_)
      have : r ∈ trans' φ ψ '' Ioo a b := himg ▸ ⟨not_le.1 h₁, not_le.1 h₂⟩
      exact image_overlap_subset_target hall ⟨r, this, rfl⟩

end Extend


/-! ### Two end segments: the circle -/

section Circle

variable {φ ψ : OpenPartialHomeomorph ℝ Y} {a b k₁ k₂ : ℝ} (hφ : φ.source = Ioo a b)
  (hψ : ψ.source = Ioo k₁ k₂)
include hφ hψ

/-- **Two end segments give a circle.** If the overlap consists of a lower end segment `(a, q')`
and an upper end segment `(q, b)` of the source of `φ`, on both of which the transition is
increasing (towards `k₂` on the first and from `k₁` on the second), then the targets of `φ` and
`ψ` cover the connected space `Y`, and `Y` is homeomorphic to the circle. -/
theorem nonempty_homeomorph_circle_of_two_ends [T2Space Y] [ConnectedSpace Y] {q' q : ℝ}
    (haq' : a < q') (hq'q : q' ≤ q) (hqb : q < b) (h₁ : Ioo a q' ⊆ overlap φ ψ)
    (h₂ : Ioo q b ⊆ overlap φ ψ) (hout : ∀ t ∈ Icc q' q, t ∉ overlap φ ψ)
    (hm₁ : StrictMonoOn (trans' φ ψ) (Ioo a q')) (hm₂ : StrictMonoOn (trans' φ ψ) (Ioo q b))
    (he₁ : sSup (trans' φ ψ '' Ioo a q') = k₂) (he₂ : sInf (trans' φ ψ '' Ioo q b) = k₁) :
    Nonempty (Y ≃ₜ Circle) := by
  set τ := trans' φ ψ with hτ
  set d₁ := sSup (τ '' Ioo q b)
  set d₂ := sInf (τ '' Ioo a q')
  have hi₁ : τ '' Ioo a q' = Ioo d₂ k₂ := by rw [image_trans'_Ioo hψ haq' h₁, he₁]
  have hi₂ : τ '' Ioo q b = Ioo k₁ d₁ := by rw [image_trans'_Ioo hψ hqb h₂, he₂]
  have hn₁ : d₂ < k₂ := nonempty_Ioo.1 (hi₁ ▸ (nonempty_Ioo.2 haq').image _)
  have hn₂ : k₁ < d₁ := nonempty_Ioo.1 (hi₂ ▸ (nonempty_Ioo.2 hqb).image _)
  have hd : d₁ ≤ d₂ := by
    by_contra hlt
    rw [not_le] at hlt
    have hdisj := disjoint_image_trans' h₁ h₂ (Set.disjoint_left.2 fun t ht ht' =>
      (ht.2.trans_le (hq'q.trans ht'.1.le)).false)
    rw [hi₁, hi₂] at hdisj
    have hk : k₁ < k₂ := by
      have := trans'_mem_Ioo hψ (h₂ (nonempty_Ioo.2 hqb).some_mem)
      linarith [this.1, this.2]
    have := max_lt (lt_min hn₂ hk) (lt_min hlt hn₁)
    have h₃ := le_max_left k₁ d₂
    have h₄ := le_max_right k₁ d₂
    have h₅ := min_le_left d₁ k₂
    have h₆ := min_le_right d₁ k₂
    exact Set.disjoint_left.1 hdisj (show (max k₁ d₂ + min d₁ k₂) / 2 ∈ Ioo d₂ k₂ from
      ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
  set t₁ := (a + q') / 2
  set t₂ := (q + b) / 2
  have ht₁ : t₁ ∈ Ioo a q' := ⟨by simp only [t₁]; linarith, by simp only [t₁]; linarith⟩
  have ht₂ : t₂ ∈ Ioo q b := ⟨by simp only [t₂]; linarith, by simp only [t₂]; linarith⟩
  have hτ₁ : τ t₁ ∈ Ioo d₂ k₂ := hi₁ ▸ mem_image_of_mem τ ht₁
  have hτ₂ : τ t₂ ∈ Ioo k₁ d₁ := hi₂ ▸ mem_image_of_mem τ ht₂
  have ht₁₂ : t₁ < t₂ := by linarith [ht₁.2, ht₂.1]
  have hτ₁₂ : τ t₂ < τ t₁ := by linarith [hτ₁.1, hτ₂.2]
  set L := t₂ - t₁
  set M := τ t₁ - τ t₂
  have hL : 0 < L := by simp only [L]; linarith
  have hM : 0 < M := by simp only [M]; linarith
  have hIφ : Icc t₁ t₂ ⊆ φ.source := hφ ▸ Icc_subset_Ioo ht₁.1 ht₂.2
  have hIψ : Icc (τ t₂) (τ t₁) ⊆ ψ.source := hψ ▸ Icc_subset_Ioo hτ₂.1 hτ₁.2
  set α : ℝ → ℝ := fun u => t₁ + max 0 (min u 1) * L
  set β : ℝ → ℝ := fun u => τ t₂ + (max 1 (min u 2) - 1) * M
  have hαI : ∀ u, α u ∈ Icc t₁ t₂ := fun u => by
    have h0 : 0 ≤ max 0 (min u 1) := le_max_left _ _
    have h1 : max 0 (min u 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    exact ⟨by simp only [α]; nlinarith, by simp only [α, L]; nlinarith⟩
  have hβI : ∀ u, β u ∈ Icc (τ t₂) (τ t₁) := fun u => by
    have h0 : 1 ≤ max 1 (min u 2) := le_max_left _ _
    have h1 : max 1 (min u 2) ≤ 2 := max_le one_le_two (min_le_right _ _)
    exact ⟨by simp only [β]; nlinarith, by simp only [β, M]; nlinarith⟩
  have hjoin : φ t₂ = ψ (τ t₂) := (apply_trans' (h₂ ht₂)).symm
  have hjoin' : φ t₁ = ψ (τ t₁) := (apply_trans' (h₁ ht₁)).symm
  set f : ℝ → Y := fun u => if u ≤ 1 then φ (α u) else ψ (β u)
  have hcont : Continuous f :=
    Continuous.if_le (φ.continuousOn.comp_continuous (by fun_prop) fun u => hIφ (hαI u))
      (ψ.continuousOn.comp_continuous (by fun_prop) fun u => hIψ (hβI u)) continuous_id
      continuous_const fun u (hu : u = 1) => by
        subst hu
        have e₁ : t₁ + max 0 (min 1 1) * L = t₂ := by simp only [L]; norm_num
        have e₂ : τ t₂ + (max 1 (min 1 2) - 1) * M = τ t₂ := by norm_num
        simp only [α, β, e₁, e₂, hjoin]
  have hfφ : ∀ u ∈ Icc (0 : ℝ) 1, f u = φ (t₁ + u * L) := fun u hu => by
    simp only [f, hu.2, ↓reduceIte, α, min_eq_left hu.2, max_eq_right hu.1]
  have hfψ : ∀ u ∈ Icc (1 : ℝ) 2, f u = ψ (τ t₂ + (u - 1) * M) := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · subst h
      simp only [f, le_refl, ↓reduceIte, α, min_self, max_eq_right zero_le_one, one_mul, L,
        add_sub_cancel, sub_self, zero_mul, add_zero, hjoin]
    · simp only [f, not_le.2 h, ↓reduceIte, β, min_eq_left hu.2, max_eq_right hu.1]
  have hf02 : f 0 = f 2 := by
    rw [hfφ 0 ⟨le_rfl, zero_le_one⟩, hfψ 2 ⟨one_le_two, le_rfl⟩, zero_mul, add_zero, hjoin']
    congr 1
    simp only [M]
    ring
  have hφpart : ∀ t ∈ Icc t₁ t₂, φ t ∈ f '' Icc 0 2 := by
    intro t ht
    have h0 : 0 ≤ (t - t₁) / L := div_nonneg (by linarith [ht.1]) hL.le
    have h1 : (t - t₁) / L ≤ 1 := (div_le_one hL).2 (by simp only [L]; linarith [ht.2])
    refine ⟨(t - t₁) / L, ⟨h0, h1.trans one_le_two⟩, ?_⟩
    rw [hfφ _ ⟨h0, h1⟩]
    congr 1
    field_simp
    ring
  have hψpart : ∀ r ∈ Icc (τ t₂) (τ t₁), ψ r ∈ f '' Icc 0 2 := by
    intro r hr
    have h0 : 0 ≤ (r - τ t₂) / M := div_nonneg (by linarith [hr.1]) hM.le
    have h1 : (r - τ t₂) / M ≤ 1 := (div_le_one hM).2 (by simp only [M]; linarith [hr.2])
    refine ⟨1 + (r - τ t₂) / M, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hfψ _ ⟨by linarith, by linarith⟩]
    congr 1
    field_simp
    ring
  have hcover : φ.target ∪ ψ.target ⊆ f '' Icc 0 2 := by
    rintro y (hy | hy)
    · obtain ⟨t, ht, rfl⟩ := (φ.image_source_eq_target ▸ hy : y ∈ φ '' φ.source)
      rw [hφ] at ht
      by_cases h₃ : t < t₁
      · have htA : t ∈ Ioo a q' := ⟨ht.1, h₃.trans ht₁.2⟩
        rw [← apply_trans' (h₁ htA)]
        refine hψpart _ ⟨?_, (hm₁ htA ht₁ h₃).le⟩
        have := hi₁ ▸ mem_image_of_mem τ htA
        linarith [this.1, hτ₂.2]
      by_cases h₄ : t ≤ t₂
      · exact hφpart t ⟨not_lt.1 h₃, h₄⟩
      · have htA : t ∈ Ioo q b := ⟨ht₂.1.trans (not_le.1 h₄), ht.2⟩
        rw [← apply_trans' (h₂ htA)]
        refine hψpart _ ⟨(hm₂ ht₂ htA (not_le.1 h₄)).le, ?_⟩
        have := hi₂ ▸ mem_image_of_mem τ htA
        linarith [this.2, hτ₁.1]
    · obtain ⟨r, hr, rfl⟩ := (ψ.image_source_eq_target ▸ hy : y ∈ ψ '' ψ.source)
      rw [hψ] at hr
      by_cases h₃ : r < τ t₂
      · obtain ⟨t, ht, rfl⟩ : r ∈ τ '' Ioo q b := hi₂ ▸ ⟨hr.1, h₃.trans hτ₂.2⟩
        rw [apply_trans' (h₂ ht)]
        refine hφpart t ⟨by linarith [ht.1, ht₁.2], ?_⟩
        by_contra h₅
        exact (hm₂ ht₂ ht (not_le.1 h₅)).not_gt h₃
      by_cases h₄ : r ≤ τ t₁
      · exact hψpart r ⟨not_lt.1 h₃, h₄⟩
      · obtain ⟨t, ht, rfl⟩ : r ∈ τ '' Ioo a q' := hi₁ ▸ ⟨hτ₁.1.trans (not_le.1 h₄), hr.2⟩
        rw [apply_trans' (h₁ ht)]
        refine hφpart t ⟨?_, by linarith [ht.2, ht₂.1]⟩
        by_contra h₅
        exact (hm₁ ht ht₁ (not_le.1 h₅)).not_gt (not_le.1 h₄)
  have hsub : f '' Icc 0 2 ⊆ φ.target ∪ ψ.target := by
    rintro _ ⟨u, -, rfl⟩
    by_cases h : u ≤ 1
    · left
      simp only [f, h, ↓reduceIte]
      exact φ.map_source (hIφ (hαI u))
    · right
      simp only [f, h, ↓reduceIte]
      exact ψ.map_source (hIψ (hβI u))
  have himage : f '' Icc 0 2 = univ := by
    refine IsClopen.eq_univ ⟨(isCompact_Icc.image hcont).isClosed, ?_⟩
      ⟨f 0, 0, ⟨le_rfl, zero_le_two⟩, rfl⟩
    rw [hsub.antisymm hcover]
    exact φ.open_target.union ψ.open_target
  have hcross : ∀ t ∈ Icc t₁ t₂, ∀ r ∈ Ioo (τ t₂) (τ t₁), φ t ≠ ψ r := by
    intro t ht r hr h
    have hrs := hIψ (Ioo_subset_Icc_self hr)
    have htA : t ∈ overlap φ ψ := ⟨hIφ ht, by rw [mem_preimage, h]; exact ψ.map_source hrs⟩
    have hτt : τ t = r := by simp only [τ, trans', h]; exact ψ.left_inv hrs
    rcases lt_or_ge t q' with h₃ | h₃
    · have := hm₁.monotoneOn ht₁ ⟨ht₁.1.trans_le ht.1, h₃⟩ ht.1
      linarith [hr.2]
    · rcases le_or_gt t q with h₄ | h₄
      · exact hout t ⟨h₃, h₄⟩ htA
      · have := hm₂.monotoneOn ⟨h₄, ht.2.trans_lt ht₂.2⟩ ht₂ ht.2
        linarith [hr.1]
  have hinj : InjOn f (Ico 0 2) := by
    intro u hu v hv h
    have hIu : ∀ w ∈ Icc (0 : ℝ) 1, t₁ + w * L ∈ Icc t₁ t₂ := fun w hw =>
      ⟨by nlinarith [hw.1], by simp only [L]; nlinarith [hw.2]⟩
    have hJu : ∀ w ∈ Ioo (1 : ℝ) 2, τ t₂ + (w - 1) * M ∈ Ioo (τ t₂) (τ t₁) := fun w hw =>
      ⟨by nlinarith [hw.1], by simp only [M]; nlinarith [hw.2]⟩
    by_cases hu1 : u ≤ 1 <;> by_cases hv1 : v ≤ 1
    · rw [hfφ u ⟨hu.1, hu1⟩, hfφ v ⟨hv.1, hv1⟩] at h
      have := φ.injOn (hIφ (hIu u ⟨hu.1, hu1⟩)) (hIφ (hIu v ⟨hv.1, hv1⟩)) h
      exact mul_right_cancel₀ hL.ne' (add_left_cancel this)
    · rw [hfφ u ⟨hu.1, hu1⟩, hfψ v ⟨(not_le.1 hv1).le, hv.2.le⟩] at h
      exact absurd h (hcross _ (hIu u ⟨hu.1, hu1⟩) _ (hJu v ⟨not_le.1 hv1, hv.2⟩))
    · rw [hfψ u ⟨(not_le.1 hu1).le, hu.2.le⟩, hfφ v ⟨hv.1, hv1⟩] at h
      exact absurd h.symm (hcross _ (hIu v ⟨hv.1, hv1⟩) _ (hJu u ⟨not_le.1 hu1, hu.2⟩))
    · rw [hfψ u ⟨(not_le.1 hu1).le, hu.2.le⟩, hfψ v ⟨(not_le.1 hv1).le, hv.2.le⟩] at h
      have := ψ.injOn (hIψ (Ioo_subset_Icc_self (hJu u ⟨not_le.1 hu1, hu.2⟩)))
        (hIψ (Ioo_subset_Icc_self (hJu v ⟨not_le.1 hv1, hv.2⟩))) h
      have := mul_right_cancel₀ hM.ne' (add_left_cancel this)
      linarith
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  set g : AddCircle (2 : ℝ) → Y := AddCircle.liftIco 2 0 f
  have hgc : Continuous g := AddCircle.liftIco_continuous (by rw [zero_add]; exact hf02)
    (by rw [zero_add]; exact hcont.continuousOn)
  have hginj : Function.Injective g := by
    intro x y hxy
    change f (AddCircle.equivIco 2 0 x) = f (AddCircle.equivIco 2 0 y) at hxy
    have hx : ((AddCircle.equivIco 2 0 x) : ℝ) ∈ Ico 0 2 := by
      simpa using (AddCircle.equivIco 2 0 x).2
    have hy : ((AddCircle.equivIco 2 0 y) : ℝ) ∈ Ico 0 2 := by
      simpa using (AddCircle.equivIco 2 0 y).2
    exact (AddCircle.equivIco 2 0).injective (Subtype.ext (hinj hx hy hxy))
  have hgsurj : Function.Surjective g := by
    intro y
    obtain ⟨u, hu, rfl⟩ : y ∈ f '' Icc 0 2 := himage ▸ mem_univ y
    rcases hu.2.lt_or_eq with h | h
    · exact ⟨u, AddCircle.liftIco_coe_apply (by rw [zero_add]; exact ⟨hu.1, h⟩)⟩
    · refine ⟨((0 : ℝ) : AddCircle (2 : ℝ)), ?_⟩
      rw [h, ← hf02]
      exact AddCircle.liftIco_coe_apply (by rw [zero_add]; exact ⟨le_rfl, two_pos⟩)
  exact ⟨(hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩)).symm.trans
    (AddCircle.homeomorphCircle two_ne_zero)⟩

end Circle


/-! ### The two-chart lemma -/

section Glue

variable {φ ψ : OpenPartialHomeomorph ℝ Y} {a b k₁ k₂ : ℝ} (hφ : φ.source = Ioo a b)
  (hψ : ψ.source = Ioo k₁ k₂)
include hφ hψ

/-- **The two-chart lemma.** Let `φ` and `ψ` be arcs of a connected Hausdorff space `Y`, on
`(a, b)` and `(k₁, k₂)`, whose targets meet. Then either `Y` is homeomorphic to the circle, or
`φ` extends to an arc on an interval `(a', b')` with `A < a' ≤ a` and `b ≤ b' < B`, for any
prescribed bounds `A < a` and `B > b`, whose target is the union of the targets of `φ` and
`ψ`. -/
theorem exists_glue [T2Space Y] [ConnectedSpace Y] (hab : a < b)
    (hmeet : (φ.target ∩ ψ.target).Nonempty) {A B : ℝ} (hA : A < a) (hB : b < B) :
    Nonempty (Y ≃ₜ Circle) ∨ ∃ (φ' : OpenPartialHomeomorph ℝ Y) (a' b' : ℝ), A < a' ∧ a' ≤ a ∧
      b ≤ b' ∧ b' < B ∧ φ'.source = Ioo a' b' ∧ EqOn φ' φ (Ioo a b) ∧
        φ'.target = φ.target ∪ ψ.target := by
  by_cases hsub : ψ.target ⊆ φ.target
  · exact Or.inr ⟨φ, a, b, hA, le_rfl, le_rfl, hB, hφ, fun _ _ => rfl,
      (union_eq_left.2 hsub).symm⟩
  have hψ' := reflect_source ψ hψ
  have hov : overlap φ (reflect ψ) = overlap φ ψ := overlap_reflect_right
  obtain ⟨t₀, ht₀⟩ : (overlap φ ψ).Nonempty := by
    obtain ⟨y, hy₁, hy₂⟩ := hmeet
    exact ⟨φ.symm y, φ.map_target hy₁, by rw [mem_preimage, φ.right_inv hy₁]; exact hy₂⟩
  have hAab : ∀ t ∈ overlap φ ψ, t ∈ Ioo a b := fun t ht => hφ ▸ ht.1
  by_cases hall : Ioo a b ⊆ overlap φ ψ
  · right
    rcases strictMonoOn_or_strictAntiOn hab hall with hm | hm
    · exact exists_glue_inside hφ hψ hab hall hm hA hB
    · obtain ⟨φ', a', b', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_glue_inside hφ hψ' hab
        (hov ▸ hall) (strictMonoOn_trans'_reflect_right hm) hA hB
      exact ⟨φ', a', b', h₁, h₂, h₃, h₄, h₅, h₆, by rw [h₇, reflect_target]⟩
  obtain ⟨s, hs, hsA⟩ := not_subset.1 hall
  have hbetween : ∀ {s₁ t s₂ : ℝ}, s₁ ∈ Ioo a b → s₁ ∉ overlap φ ψ → s₂ ∈ Ioo a b →
      s₂ ∉ overlap φ ψ → t ∈ overlap φ ψ → s₁ < t → t < s₂ → False :=
    fun h₁ h₂ h₃ h₄ h₅ h₆ h₇ => hsub (target_subset_of_between hφ hψ h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  have hsplit : ∀ t ∈ overlap φ ψ, s < t ∨ t < s := fun t ht =>
    lt_or_gt_of_ne fun (h : s = t) => hsA (h ▸ ht)
  have hup : (∃ t ∈ overlap φ ψ, s < t) → ∃ q, q ∈ Ioo a b ∧ s ≤ q ∧ q ∉ overlap φ ψ ∧
      Ioo q b ⊆ overlap φ ψ ∧ ∀ t ∈ overlap φ ψ, s < t → q < t := by
    rintro ⟨t, ht, hst⟩
    obtain ⟨q, hsq, hqt, hqA, hqsub⟩ := exists_outside_overlap_left hsA ht hst
    have hq : q ∈ Ioo a b := ⟨hs.1.trans_le hsq, hqt.trans (hAab t ht).2⟩
    refine ⟨q, hq, hsq, hqA, fun r hr => ?_, fun t' ht' hst' => ?_⟩
    · rcases lt_trichotomy r t with h | rfl | h
      · exact hqsub ⟨hr.1, h⟩
      · exact ht
      · by_contra hrA
        exact hbetween hs hsA ⟨hs.1.trans (hst.trans h), hr.2⟩ hrA ht hst h
    · by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with h | h
      · exact hqA (h ▸ ht')
      · exact hbetween hs hsA hq hqA ht' hst' h
  have hdown : (∃ t ∈ overlap φ ψ, t < s) → ∃ q, q ∈ Ioo a b ∧ q ≤ s ∧ q ∉ overlap φ ψ ∧
      Ioo a q ⊆ overlap φ ψ ∧ ∀ t ∈ overlap φ ψ, t < s → t < q := by
    rintro ⟨t, ht, hts⟩
    obtain ⟨q, htq, hqs, hqA, hqsub⟩ := exists_outside_overlap_right hsA ht hts
    have hq : q ∈ Ioo a b := ⟨(hAab t ht).1.trans htq, hqs.trans_lt hs.2⟩
    refine ⟨q, hq, hqs, hqA, fun r hr => ?_, fun t' ht' hts' => ?_⟩
    · rcases lt_trichotomy r t with h | rfl | h
      · by_contra hrA
        exact hbetween ⟨hr.1, h.trans (hts.trans hs.2)⟩ hrA hs hsA ht h hts
      · exact ht
      · exact hqsub ⟨h, hr.2⟩
    · by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with h | h
      · exact hqA (h.symm ▸ ht')
      · exact hbetween hq hqA hs hsA ht' h hts'
  by_cases hp : ∃ t ∈ overlap φ ψ, s < t <;> by_cases hn : ∃ t ∈ overlap φ ψ, t < s
  · left
    obtain ⟨q, hq, hsq, hqA, hqsub, hq₁⟩ := hup hp
    obtain ⟨q', hq', hq's, hq'A, hq'sub, hq'₁⟩ := hdown hn
    have hout : ∀ t ∈ Icc q' q, t ∉ overlap φ ψ := by
      intro t ht htA
      rcases hsplit t htA with h | h
      · exact (hq₁ t htA h).not_ge ht.2
      · exact (hq'₁ t htA h).not_ge ht.1
    have hq'q : q' ≤ q := hq's.trans hsq
    have hdisj := disjoint_image_trans' hq'sub hqsub (Set.disjoint_left.2 fun t ht ht' =>
      (ht.2.trans_le (hq'q.trans ht'.1.le)).false)
    rw [image_trans'_Ioo hψ hq'.1 hq'sub, image_trans'_Ioo hψ hq.2 hqsub] at hdisj
    have hn₁ := nonempty_Ioo.1 (image_trans'_Ioo hψ hq'.1 hq'sub ▸
      (nonempty_Ioo.2 hq'.1).image (trans' φ ψ))
    have hn₂ := nonempty_Ioo.1 (image_trans'_Ioo hψ hq.2 hqsub ▸
      (nonempty_Ioo.2 hq.2).image (trans' φ ψ))
    rcases endpoint_left hφ hψ hq.2 hq hqA hqsub with ⟨m₂, e₂⟩ | ⟨m₂, e₂⟩ <;>
      rcases endpoint_right hφ hψ hq'.1 hq' hq'A hq'sub with ⟨m₁, e₁⟩ | ⟨m₁, e₁⟩
    · exact nonempty_homeomorph_circle_of_two_ends hφ hψ hq'.1 hq'q hq.2 hq'sub hqsub hout m₁
        m₂ e₁ e₂
    · rw [e₁] at hdisj hn₁
      rw [e₂] at hdisj hn₂
      exfalso
      refine Set.disjoint_left.1 hdisj (show k₁ + (min (sSup (trans' φ ψ '' Ioo a q'))
        (sSup (trans' φ ψ '' Ioo q b)) - k₁) / 2 ∈ _ from ⟨?_, ?_⟩) ⟨?_, ?_⟩ <;>
        linarith [min_le_left (sSup (trans' φ ψ '' Ioo a q')) (sSup (trans' φ ψ '' Ioo q b)),
          min_le_right (sSup (trans' φ ψ '' Ioo a q')) (sSup (trans' φ ψ '' Ioo q b)),
          lt_min hn₁ hn₂]
    · rw [e₁] at hdisj hn₁
      rw [e₂] at hdisj hn₂
      exfalso
      refine Set.disjoint_left.1 hdisj (show k₂ - (k₂ - max (sInf (trans' φ ψ '' Ioo a q'))
        (sInf (trans' φ ψ '' Ioo q b))) / 2 ∈ _ from ⟨?_, ?_⟩) ⟨?_, ?_⟩ <;>
        linarith [le_max_left (sInf (trans' φ ψ '' Ioo a q')) (sInf (trans' φ ψ '' Ioo q b)),
          le_max_right (sInf (trans' φ ψ '' Ioo a q')) (sInf (trans' φ ψ '' Ioo q b)),
          max_lt hn₁ hn₂]
    · refine nonempty_homeomorph_circle_of_two_ends hφ hψ' hq'.1 hq'q hq.2 (hov ▸ hq'sub)
        (hov ▸ hqsub) (hov ▸ hout) (strictMonoOn_trans'_reflect_right m₁)
        (strictMonoOn_trans'_reflect_right m₂) ?_ ?_
      · rw [image_trans'_reflect_right, Real.sSup_neg, e₁]
      · rw [image_trans'_reflect_right, Real.sInf_neg, e₂]
  · right
    obtain ⟨q, hq, hsq, hqA, hqsub, hq₁⟩ := hup hp
    have hAsub : overlap φ ψ ⊆ Ioo q b := fun t ht =>
      ⟨hq₁ t ht ((hsplit t ht).resolve_right fun h => hn ⟨t, ht, h⟩), (hAab t ht).2⟩
    rcases endpoint_left hφ hψ hq.2 hq hqA hqsub with ⟨m, e⟩ | ⟨m, e⟩
    · obtain ⟨φ', b', h₁, h₂, h₃, h₄, h₅⟩ := exists_glue_top hφ hψ hq hqsub hAsub m e hB
      exact ⟨φ', a, b', hA, le_rfl, h₁, h₂, h₃, h₄, h₅⟩
    · obtain ⟨φ', b', h₁, h₂, h₃, h₄, h₅⟩ := exists_glue_top hφ hψ' hq (hov ▸ hqsub)
        (hov ▸ hAsub) (strictMonoOn_trans'_reflect_right m)
        (by rw [image_trans'_reflect_right, Real.sInf_neg, e]) hB
      exact ⟨φ', a, b', hA, le_rfl, h₁, h₂, h₃, h₄, by rw [h₅, reflect_target]⟩
  · right
    obtain ⟨q, hq, hqs, hqA, hqsub, hq₁⟩ := hdown hn
    have hAsub : overlap φ ψ ⊆ Ioo a q := fun t ht =>
      ⟨(hAab t ht).1, hq₁ t ht ((hsplit t ht).resolve_left fun h => hp ⟨t, ht, h⟩)⟩
    rcases endpoint_right hφ hψ hq.1 hq hqA hqsub with ⟨m, e⟩ | ⟨m, e⟩
    · obtain ⟨φ', a', h₁, h₂, h₃, h₄, h₅⟩ := exists_glue_bot hφ hψ hq hqsub hAsub m e hA
      exact ⟨φ', a', b, h₁, h₂, le_rfl, hB, h₃, h₄, h₅⟩
    · obtain ⟨φ', a', h₁, h₂, h₃, h₄, h₅⟩ := exists_glue_bot hφ hψ' hq (hov ▸ hqsub)
        (hov ▸ hAsub) (strictMonoOn_trans'_reflect_right m)
        (by rw [image_trans'_reflect_right, Real.sSup_neg, e]) hA
      exact ⟨φ', a', b, h₁, h₂, le_rfl, hB, h₃, h₄, by rw [h₅, reflect_target]⟩
  · exact absurd ((hsplit t₀ ht₀).elim (fun h => hp ⟨t₀, ht₀, h⟩) fun h => hn ⟨t₀, ht₀, h⟩)
      id

end Glue

end TopComb.OneManifold
