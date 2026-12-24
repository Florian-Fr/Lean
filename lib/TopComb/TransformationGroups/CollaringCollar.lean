module

public import TopComb.TransformationGroups.CollaringSpindle
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global

/-!
# Collars of open subsets of a closed subspace

Collars in the sense of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Section V.1, pp. 225–227, for a subspace `B` of a space `X`, with `J = [0, 1)`. A
collar of an open subset `A` of `B` is recorded by a map `H : B × J → X` that is an open
embedding on `A × J` with `H(a, 0) = a` (`TopComb.Collaring.IsCollarOn`); only its values on
`A × J` matter. Working with maps on all of `B × J` lets collars over different open subsets of
`B` be compared and glued. `TopComb.Collaring.isCollar_iff_isCollarOn` identifies these collars
with TauCeti's `TauCeti.IsCollar`.

The book calls a collar `h` of `A` **normal** if `closure (h(V × J)) ∩ B = closure V` for every
open `V ⊆ A` (p. 227; `TopComb.Collaring.IsNormalOn`). The proofs of Lemma V.1.3 and Theorem V.1.4
use two properties of the collars they produce at points `b` of `B` outside `A`
(`TopComb.Collaring.IsTameOn`): points of `H(A × J)` near `b` have their whole vertical segment
below them near `b`, and points of `A × J` near `(b, 0)` are mapped near `b`. Tame collars are
normal (`TopComb.Collaring.IsTameOn.isNormalOn`).

* `TopComb.Collaring.IsCollarOn.comp`: precomposition with a map that is an open embedding of
  `A' × J` into `A × J` fixing the zero slice;
* `TopComb.Collaring.IsCollarOn.scale`: the collar `(b, t) ↦ H(b, λ(b) t)` for `0 < λ ≤ 1`;
* `TopComb.Collaring.IsCollarOn.isTameAt`: a collar is tame at the points of its domain;
* `TopComb.Collaring.exists_isTameOn_of_isCollar`: the normalization of p. 227, a tame collar of
  an open neighbourhood `{μ > 0}` of a point `b₀`, obtained from any collar of a neighbourhood of
  `b₀` by shrinking it into a spindle.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function

namespace TopComb

namespace Collaring

/-! ### Depth values -/

/-- The depth `r` as a point of `J = [0, 1)`: `max r 0` for `r < 1`, and `0` otherwise. -/
def toJ (r : ℝ) : Ico (0 : ℝ) 1 :=
  if h : r < 1 then ⟨max r 0, le_max_right _ _, max_lt h zero_lt_one⟩ else zeroJ

theorem coe_toJ {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : (toJ r : ℝ) = r := by
  rw [toJ, dite_eq_left h1]
  exact max_eq_left h0

theorem toJ_coe (t : Ico (0 : ℝ) 1) : toJ t = t := Subtype.ext (coe_toJ t.2.1 t.2.2)

theorem continuousOn_toJ : ContinuousOn toJ (Iio 1) := by
  have hc : Continuous fun r : Iio (1 : ℝ) =>
      (⟨max (r : ℝ) 0, le_max_right _ _, max_lt r.2 zero_lt_one⟩ : Ico (0 : ℝ) 1) :=
    (continuous_subtype_val.max continuous_const).subtype_mk _
  refine continuousOn_iff_continuous_domRestrict.2 (hc.congr fun r => ?_)
  rw [domRestrict_apply, toJ, dite_eq_left (show (r : ℝ) < 1 from r.2)]

theorem continuousOn_toJ_comp {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} {s : Set Z}
    (hf : ContinuousOn f s) (hs : ∀ z ∈ s, f z < 1) : ContinuousOn (fun z => toJ (f z)) s :=
  continuousOn_toJ.comp hf hs

/-! ### Open embeddings on open subsets -/

section OpenEmb

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

/-- `k` is an **open embedding on the open set `D`**: continuous and injective on `D`, and open
on the open subsets of `D`. -/
structure IsOpenEmbOn (D : Set α) (k : α → β) : Prop where
  isOpen_dom : IsOpen D
  continuousOn : ContinuousOn k D
  injOn : InjOn k D
  isOpen_image : ∀ V ⊆ D, IsOpen V → IsOpen (k '' V)

/-- The partial inverse of `k` on `D`, with default value `d`. -/
def invOn (D : Set α) (k : α → β) (d : α) (x : β) : α :=
  open scoped Classical in
  if h : ∃ q ∈ D, k q = x then h.choose else d

omit [TopologicalSpace α] [TopologicalSpace β] in
theorem invOn_spec {D : Set α} {k : α → β} (d : α) {x : β} (hx : x ∈ k '' D) :
    invOn D k d x ∈ D ∧ k (invOn D k d x) = x := by
  have h : ∃ q ∈ D, k q = x := hx
  rw [invOn, dite_eq_left h]
  exact h.choose_spec

namespace IsOpenEmbOn

variable {D E : Set α} {k k' : α → β}

theorem mono (h : IsOpenEmbOn D k) (hE : IsOpen E) (hED : E ⊆ D) : IsOpenEmbOn E k :=
  ⟨hE, h.continuousOn.mono hED, h.injOn.mono hED,
    fun V hV hVo => h.isOpen_image V (hV.trans hED) hVo⟩

theorem congr (h : IsOpenEmbOn D k) (hkk : EqOn k k' D) : IsOpenEmbOn D k' :=
  ⟨h.isOpen_dom, h.continuousOn.congr hkk.symm, h.injOn.congr hkk, fun V hV hVo => by
    rw [← (hkk.mono hV).image_eq]
    exact h.isOpen_image V hV hVo⟩

theorem comp {E : Set γ} {φ : γ → α} (h : IsOpenEmbOn D k) (hφ : IsOpenEmbOn E φ)
    (hmaps : MapsTo φ E D) : IsOpenEmbOn E (k ∘ φ) :=
  ⟨hφ.isOpen_dom, h.continuousOn.comp hφ.continuousOn hmaps, h.injOn.comp hφ.injOn hmaps,
    fun V hV hVo => by
      rw [image_comp]
      exact h.isOpen_image _ ((image_mono hV).trans hmaps.image_subset)
        (hφ.isOpen_image V hV hVo)⟩

theorem union (h₁ : IsOpenEmbOn D k) (h₂ : IsOpenEmbOn E k)
    (hinj : ∀ p ∈ D, ∀ q ∈ E, k p = k q → p = q) : IsOpenEmbOn (D ∪ E) k where
  isOpen_dom := h₁.isOpen_dom.union h₂.isOpen_dom
  continuousOn := h₁.continuousOn.union_of_isOpen h₂.continuousOn h₁.isOpen_dom h₂.isOpen_dom
  injOn := by
    rintro p (hp | hp) q (hq | hq) hpq
    · exact h₁.injOn hp hq hpq
    · exact hinj p hp q hq hpq
    · exact (hinj q hq p hp hpq.symm).symm
    · exact h₂.injOn hp hq hpq
  isOpen_image V hV hVo := by
    have hV' : V = (V ∩ D) ∪ (V ∩ E) := by rw [← inter_union_distrib_left, inter_eq_left.2 hV]
    rw [hV', image_union]
    exact (h₁.isOpen_image _ inter_subset_right (hVo.inter h₁.isOpen_dom)).union
      (h₂.isOpen_image _ inter_subset_right (hVo.inter h₂.isOpen_dom))

/-- A map with a continuous left inverse on its open image is an open embedding. -/
theorem of_leftInvOn (hD : IsOpen D) (hk : ContinuousOn k D) (hkD : IsOpen (k '' D))
    {g : β → α} (hg : ContinuousOn g (k '' D)) (hgk : ∀ x ∈ D, g (k x) = x) :
    IsOpenEmbOn D k where
  isOpen_dom := hD
  continuousOn := hk
  injOn x hx y hy hxy := by rw [← hgk x hx, ← hgk y hy, hxy]
  isOpen_image V hV hVo := by
    convert hg.isOpen_inter_preimage hkD hVo using 1
    ext z
    constructor
    · rintro ⟨x, hxV, rfl⟩
      exact ⟨mem_image_of_mem k (hV hxV), by rw [mem_preimage, hgk x (hV hxV)]; exact hxV⟩
    · rintro ⟨⟨x, hxD, rfl⟩, hz⟩
      rw [mem_preimage, hgk x hxD] at hz
      exact mem_image_of_mem k hz

variable (h : IsOpenEmbOn D k)
include h

theorem isOpen_image_dom : IsOpen (k '' D) := h.isOpen_image D subset_rfl h.isOpen_dom

/-- The partial inverse does not depend on the default value on the image. -/
theorem invOn_eq (d d' : α) {x : β} (hx : x ∈ k '' D) : invOn D k d x = invOn D k d' x :=
  h.injOn (invOn_spec d hx).1 (invOn_spec d' hx).1
    ((invOn_spec d hx).2.trans (invOn_spec d' hx).2.symm)

theorem invOn_apply (d : α) {p : α} (hp : p ∈ D) : invOn D k d (k p) = p :=
  h.injOn (invOn_spec d (mem_image_of_mem k hp)).1 hp (invOn_spec d (mem_image_of_mem k hp)).2

/-- The partial inverse of an open embedding on `D` is continuous on the image of `D`. -/
theorem continuousOn_invOn (d : α) : ContinuousOn (invOn D k d) (k '' D) := by
  refine (continuousOn_open_iff h.isOpen_image_dom).2 fun t ht => ?_
  convert h.isOpen_image _ inter_subset_left (h.isOpen_dom.inter ht) using 1
  ext x
  constructor
  · rintro ⟨hx, hxt⟩
    exact ⟨_, ⟨(invOn_spec d hx).1, hxt⟩, (invOn_spec d hx).2⟩
  · rintro ⟨p, ⟨hp, hpt⟩, rfl⟩
    exact ⟨mem_image_of_mem k hp, by rw [mem_preimage, h.invOn_apply d hp]; exact hpt⟩

/-- Points of `D` converge to `p ∈ D` when their images converge to `k p`. -/
theorem mem_nhds_image {p : α} (hp : p ∈ D) {V : Set α} (hV : V ∈ 𝓝 p) :
    ∀ᶠ x in 𝓝 (k p), ∀ q ∈ D, k q = x → q ∈ V := by
  obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.1 hV
  filter_upwards [(h.isOpen_image _ inter_subset_left (h.isOpen_dom.inter hWo)).mem_nhds
    ⟨p, ⟨hp, hpW⟩, rfl⟩] with x hx q hq hqx
  obtain ⟨q', hq', hq'q⟩ := hx
  exact hWV (h.injOn hq'.1 hq (hq'q.trans hqx.symm) ▸ hq'.2)

end IsOpenEmbOn

end OpenEmb

/-! ### Neighbourhoods of `(b, 0)` -/

section Box

variable {Y : Type*} [TopologicalSpace Y]

theorem box_mem_nhds {b : Y} {N : Set Y} (hN : N ∈ 𝓝 b) {ε : ℝ} (hε : 0 < ε) :
    {p : Y × Ico (0 : ℝ) 1 | p.1 ∈ N ∧ (p.2 : ℝ) < ε} ∈ 𝓝 (b, zeroJ) := by
  rw [nhds_prod_eq]
  exact prod_mem_prod hN
    ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by simpa using hε))

theorem exists_box {b : Y} {E : Set (Y × Ico (0 : ℝ) 1)} (hE : E ∈ 𝓝 (b, zeroJ)) :
    ∃ N ∈ 𝓝 b, ∃ ε > (0 : ℝ), ∀ p : Y × Ico (0 : ℝ) 1, p.1 ∈ N → (p.2 : ℝ) < ε → p ∈ E := by
  rw [nhds_prod_eq] at hE
  obtain ⟨N, hN, V, hV, hNV⟩ := mem_prod_iff.1 hE
  rw [nhds_subtype, mem_comap] at hV
  obtain ⟨T, hT, hTV⟩ := hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hT
  refine ⟨N, hN, ε, hε, fun p h1 h2 => hNV ⟨h1, hTV (hball ?_)⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, coe_zeroJ, sub_zero, abs_of_nonneg p.2.2.1]
  exact h2

/-- A map that keeps the first coordinate and lowers the depth tends to `(b, 0)` at `(b, 0)`. -/
theorem tendsto_of_snd_le {f : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1}
    {S T : Set (Y × Ico (0 : ℝ) 1)} (hST : MapsTo f S T) (hf1 : ∀ p ∈ S, (f p).1 = p.1)
    (hf2 : ∀ p ∈ S, (f p).2 ≤ p.2) (b : Y) :
    Tendsto f (𝓝[S] (b, zeroJ)) (𝓝[T] (b, zeroJ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨fun E hE => ?_, eventually_nhdsWithin_of_forall hST⟩
  obtain ⟨N, hN, ε, hε, hNE⟩ := exists_box hE
  show f ⁻¹' E ∈ 𝓝[S] (b, zeroJ)
  filter_upwards [nhdsWithin_le_nhds (box_mem_nhds hN hε), self_mem_nhdsWithin]
    with p hp hpS
  exact hNE _ ((hf1 p hpS).symm ▸ hp.1)
    (lt_of_le_of_lt (show ((f p).2 : ℝ) ≤ p.2 from hf2 p hpS) hp.2)

/-- For a map `μ` vanishing at `b`, points `(y, t)` with `y` near `b` and `t ≤ μ(y)` are near
`(b, 0)`. -/
theorem eventually_le_of_continuous {μ : Y → ℝ} (hμ : Continuous μ) {b : Y} (hb : μ b = 0)
    {E : Set (Y × Ico (0 : ℝ) 1)} (hE : E ∈ 𝓝 (b, zeroJ)) :
    ∀ᶠ y in 𝓝 b, ∀ t : Ico (0 : ℝ) 1, (t : ℝ) ≤ μ y → (y, t) ∈ E := by
  obtain ⟨N, hN, ε, hε, hNE⟩ := exists_box hE
  filter_upwards [hN, hμ.continuousAt.eventually (gt_mem_nhds (hb.symm ▸ hε : μ b < ε))]
    with y hyN hyε t ht
  exact hNE _ hyN (ht.trans_lt hyε)

end Box

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-! ### Collars given by maps on `B × J` -/

/-- **A collar of an open subset `A` of `B`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 225), given by a map `H : B × J → X` that is an open embedding on `A × J` with
`H(a, 0) = a`. -/
structure IsCollarOn (A : Set B) (H : B × Ico (0 : ℝ) 1 → X) : Prop
    extends IsOpenEmbOn (A ×ˢ (univ : Set (Ico (0 : ℝ) 1))) H where
  isOpen : IsOpen A
  apply_zero : ∀ a ∈ A, H (a, zeroJ) = a

/-- The collar `H` **preserves the structure** `s : X → S`: `s (H (b, t)) = s b`. -/
def PreservesStructureOn {S : Type*} (s : X → S) (A : Set B) (H : B × Ico (0 : ℝ) 1 → X) :
    Prop :=
  ∀ p ∈ A ×ˢ (univ : Set (Ico (0 : ℝ) 1)), s (H p) = s p.1

/-- **Normal collar** (Bredon, *Introduction to Compact Transformation Groups*, p. 227):
`closure (H(V × J)) ∩ B = closure V` for every open `V ⊆ A`. -/
def IsNormalOn (A : Set B) (H : B × Ico (0 : ℝ) 1 → X) : Prop :=
  ∀ V : Set B, IsOpen V → V ⊆ A →
    closure (H '' (V ×ˢ univ)) ∩ B = closure (Subtype.val '' V)

/-- **Tameness at a point `b` of `B`.** Points of `H(A × J)` near `b` have their vertical segment
below them near `b`, and points of `A × J` near `(b, 0)` are mapped near `b`. -/
def IsTameAt (A : Set B) (H : B × Ico (0 : ℝ) 1 → X) (b : B) : Prop :=
  (∀ Q ∈ 𝓝 (b : X), ∀ᶠ x in 𝓝 (b : X), ∀ p ∈ A ×ˢ (univ : Set (Ico (0 : ℝ) 1)), H p = x →
    ∀ s ≤ p.2, H (p.1, s) ∈ Q) ∧
  Tendsto H (𝓝[A ×ˢ univ] (b, zeroJ)) (𝓝 (b : X))

/-- **Tame collar**: tame at every point of `B`. -/
def IsTameOn (A : Set B) (H : B × Ico (0 : ℝ) 1 → X) : Prop := ∀ b, IsTameAt A H b

namespace IsCollarOn

variable {A : Set B} {H : B × Ico (0 : ℝ) 1 → X} (hH : IsCollarOn A H)
include hH

theorem isOpen_prod : IsOpen (A ×ˢ (univ : Set (Ico (0 : ℝ) 1))) := hH.isOpen_dom

theorem isOpen_range : IsOpen (H '' (A ×ˢ univ)) := hH.isOpen_image_dom

theorem mem_range {a : B} (ha : a ∈ A) : (a : X) ∈ H '' (A ×ˢ univ) :=
  ⟨(a, zeroJ), ⟨ha, trivial⟩, hH.apply_zero a ha⟩

/-- **A collar is tame at the points of its domain.** -/
theorem isTameAt {b : B} (hb : b ∈ A) : IsTameAt A H b := by
  have hb0 : (b, zeroJ) ∈ A ×ˢ (univ : Set (Ico (0 : ℝ) 1)) := ⟨hb, trivial⟩
  have hHb : H (b, zeroJ) = b := hH.apply_zero b hb
  have hcont : ContinuousAt H (b, zeroJ) :=
    hH.continuousOn.continuousAt (hH.isOpen_prod.mem_nhds hb0)
  refine ⟨fun Q hQ => ?_, ?_⟩
  · have hQ' : (A ×ˢ univ) ∩ H ⁻¹' Q ∈ 𝓝 (b, zeroJ) :=
      inter_mem (hH.isOpen_prod.mem_nhds hb0) (hcont.preimage_mem_nhds (hHb ▸ hQ))
    obtain ⟨N, hN, ε, hε, hNE⟩ := exists_box hQ'
    have h := hH.mem_nhds_image hb0 (box_mem_nhds hN hε)
    rw [hHb] at h
    filter_upwards [h] with x hx p hp hpx s hs
    have hp' := hx p hp hpx
    exact (hNE (p.1, s) hp'.1 (lt_of_le_of_lt (show (s : ℝ) ≤ p.2 from hs) hp'.2)).2
  · have := hcont.tendsto
    rw [hHb] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- **Precomposition** with an open embedding of `A' × J` into `A × J` fixing the zero slice. -/
theorem comp {A' : Set B} (hA' : IsOpen A') {φ : B × Ico (0 : ℝ) 1 → B × Ico (0 : ℝ) 1}
    (hφ : IsOpenEmbOn (A' ×ˢ univ) φ) (hφA : MapsTo φ (A' ×ˢ univ) (A ×ˢ univ))
    (hφ0 : ∀ a ∈ A', φ (a, zeroJ) = (a, zeroJ)) : IsCollarOn A' (H ∘ φ) where
  toIsOpenEmbOn := hH.toIsOpenEmbOn.comp hφ hφA
  isOpen := hA'
  apply_zero a ha := by
    have h := hφA (show (a, zeroJ) ∈ A' ×ˢ (univ : Set (Ico (0 : ℝ) 1)) from ⟨ha, trivial⟩)
    rw [hφ0 a ha] at h
    rw [comp_apply, hφ0 a ha]
    exact hH.apply_zero a h.1

/-- **Restriction** of a collar to an open subset. -/
theorem mono {A' : Set B} (hA' : IsOpen A') (hAA : A' ⊆ A) : IsCollarOn A' H :=
  ⟨hH.toIsOpenEmbOn.mono (hA'.prod isOpen_univ) (prod_mono hAA subset_rfl), hA',
    fun a ha => hH.apply_zero a (hAA ha)⟩

/-- Points of `A × J` whose images are near `b` lie over points near `b`. -/
theorem eventually_fst {b : B} (hT : IsTameAt A H b) {N : Set B} (hN : N ∈ 𝓝 b) :
    ∀ᶠ x in 𝓝 (b : X), ∀ p ∈ A ×ˢ (univ : Set (Ico (0 : ℝ) 1)), H p = x → p.1 ∈ N := by
  rw [nhds_subtype, mem_comap] at hN
  obtain ⟨Q, hQ, hQN⟩ := hN
  filter_upwards [hT.1 Q hQ] with x hx p hp hpx
  have h := hx p hp hpx zeroJ (zeroJ_le _)
  rw [hH.apply_zero p.1 hp.1] at h
  exact hQN h

/-- **Tame collars are normal at each point**: a point `b` of `B` outside the closure of `V ⊆ A`
is outside the closure of `H(V × J)`. -/
theorem notMem_closure {b : B} (hT : IsTameAt A H b) {V : Set B} (hVA : V ⊆ A)
    (hb : b ∉ closure V) : (b : X) ∉ closure (H '' (V ×ˢ univ)) := by
  intro hcl
  have h1 := mem_closure_iff_frequently.1 hcl
  have h2 := hH.eventually_fst hT (isClosed_closure.isOpen_compl.mem_nhds hb)
  obtain ⟨x, hxS, hx⟩ := (h1.and_eventually h2).exists
  obtain ⟨p, hp, hpx⟩ := hxS
  exact hx p ⟨hVA hp.1, trivial⟩ hpx (subset_closure hp.1)

/-- **Tame collars are normal** (Bredon, *Introduction to Compact Transformation Groups*,
p. 227). -/
theorem isNormalOn (hB : IsClosed B) (hT : IsTameOn A H) : IsNormalOn A H := by
  intro V hV hVA
  apply Subset.antisymm
  · rintro x ⟨hx, hxB⟩
    by_cases h : (⟨x, hxB⟩ : B) ∈ closure V
    · exact map_mem_closure continuous_subtype_val h fun y hy => mem_image_of_mem _ hy
    · exact absurd hx (hH.notMem_closure (hT ⟨x, hxB⟩) hVA h)
  · refine subset_inter (closure_mono ?_) (closure_minimal (image_subset_iff.2 fun y _ => y.2) hB)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(v, zeroJ), ⟨hv, trivial⟩, hH.apply_zero v (hVA hv)⟩

end IsCollarOn

/-- Tameness passes to smaller domains. -/
theorem IsTameAt.mono {A A' : Set B} {H : B × Ico (0 : ℝ) 1 → X} {b : B} (hT : IsTameAt A H b)
    (hA' : A' ⊆ A) : IsTameAt A' H b :=
  ⟨fun Q hQ => (hT.1 Q hQ).mono fun _ hx p hp => hx p ⟨hA' hp.1, trivial⟩,
    hT.2.mono_left (nhdsWithin_mono _ (prod_mono hA' subset_rfl))⟩

/-! ### Rescaling the depth -/

/-- The depth rescaling `(b, t) ↦ (b, λ(b) t)`. -/
def scale (ℓ : B → ℝ) (p : B × Ico (0 : ℝ) 1) : B × Ico (0 : ℝ) 1 := (p.1, toJ (ℓ p.1 * p.2))

omit [TopologicalSpace X] in
theorem coe_scale_snd {ℓ : B → ℝ} {p : B × Ico (0 : ℝ) 1} (h0 : 0 ≤ ℓ p.1)
    (h1 : ℓ p.1 ≤ 1) : ((scale ℓ p).2 : ℝ) = ℓ p.1 * p.2 :=
  coe_toJ (mul_nonneg h0 p.2.2.1) (lt_of_le_of_lt (mul_le_of_le_one_left p.2.2.1 h1) p.2.2.2)

omit [TopologicalSpace X] in
theorem scale_le {ℓ : B → ℝ} {p : B × Ico (0 : ℝ) 1} (h0 : 0 ≤ ℓ p.1) (h1 : ℓ p.1 ≤ 1) :
    (scale ℓ p).2 ≤ p.2 := by
  change ((scale ℓ p).2 : ℝ) ≤ p.2
  rw [coe_scale_snd h0 h1]
  exact mul_le_of_le_one_left p.2.2.1 h1

omit [TopologicalSpace X] in
theorem scale_mono {ℓ : B → ℝ} {y : B} (h0 : 0 ≤ ℓ y) (h1 : ℓ y ≤ 1)
    {s t : Ico (0 : ℝ) 1} (h : s ≤ t) : (scale ℓ (y, s)).2 ≤ (scale ℓ (y, t)).2 := by
  change ((scale ℓ (y, s)).2 : ℝ) ≤ (scale ℓ (y, t)).2
  rw [coe_scale_snd h0 h1, coe_scale_snd h0 h1]
  exact mul_le_mul_of_nonneg_left h h0

omit [TopologicalSpace X] in
theorem scale_zero (ℓ : B → ℝ) (y : B) : scale ℓ (y, zeroJ) = (y, zeroJ) := by
  refine Prod.ext rfl ?_
  change toJ (ℓ y * 0) = zeroJ
  rw [mul_zero]
  exact Subtype.ext (coe_toJ le_rfl zero_lt_one)

omit [TopologicalSpace X] in
theorem scale_fst (ℓ : B → ℝ) (p : B × Ico (0 : ℝ) 1) : (scale ℓ p).1 = p.1 := rfl

omit [TopologicalSpace X] in
theorem scale_mem_spindle {ℓ : B → ℝ} {p : B × Ico (0 : ℝ) 1} (h0 : 0 < ℓ p.1)
    (h1 : ℓ p.1 ≤ 1) : scale ℓ p ∈ spindle ℓ := by
  rw [mem_spindle, scale_fst, coe_scale_snd h0.le h1]
  exact mul_lt_of_lt_one_right h0 p.2.2.2

omit [TopologicalSpace X] in
theorem scale_one {ℓ : B → ℝ} {p : B × Ico (0 : ℝ) 1} (h : ℓ p.1 = 1) : scale ℓ p = p :=
  Prod.ext rfl (Subtype.ext (by rw [coe_scale_snd (by rw [h]; exact zero_le_one) h.le, h,
    one_mul]))

/-- **The depth rescaling is an open embedding** on `A' × J` when `0 < λ ≤ 1` on `A'` and `λ` is
continuous there. -/
theorem isOpenEmbOn_scale {A' : Set B} (hA' : IsOpen A') {ℓ : B → ℝ} (hℓc : ContinuousOn ℓ A')
    (hℓ0 : ∀ y ∈ A', 0 < ℓ y) (hℓ1 : ∀ y ∈ A', ℓ y ≤ 1) :
    IsOpenEmbOn (A' ×ˢ univ) (scale ℓ) := by
  have hcoe : ∀ p ∈ A' ×ˢ (univ : Set (Ico (0 : ℝ) 1)),
      ((scale ℓ p).2 : ℝ) = ℓ p.1 * p.2 :=
    fun p hp => coe_scale_snd (hℓ0 _ hp.1).le (hℓ1 _ hp.1)
  have hsnd : Continuous fun q : B × Ico (0 : ℝ) 1 => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hℓq : ContinuousOn (fun q : B × Ico (0 : ℝ) 1 => ℓ q.1) (A' ×ˢ univ) :=
    hℓc.comp continuousOn_fst fun p (hp : p ∈ A' ×ˢ (univ : Set (Ico (0 : ℝ) 1))) => hp.1
  refine ⟨hA'.prod isOpen_univ, ?_, ?_, ?_⟩
  · refine continuousOn_fst.prodMk (continuousOn_toJ_comp (hℓq.mul hsnd.continuousOn)
      fun p hp => ?_)
    exact lt_of_le_of_lt (mul_le_of_le_one_left p.2.2.1 (hℓ1 _ hp.1)) p.2.2.2
  · intro p hp q hq hpq
    have h1 : (scale ℓ p).1 = (scale ℓ q).1 := congrArg Prod.fst hpq
    have h2 : ((scale ℓ p).2 : ℝ) = (scale ℓ q).2 := by rw [hpq]
    change p.1 = q.1 at h1
    rw [hcoe p hp, hcoe q hq, h1] at h2
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ (hℓ0 _ hq.1).ne' h2))
  · -- the inverse `(b, s) ↦ (b, s / λ(b))` is continuous on the image
    intro V hV hVo
    set W := (A' ×ˢ (univ : Set (Ico (0 : ℝ) 1))) ∩
      (fun q : B × Ico (0 : ℝ) 1 => ℓ q.1 - q.2) ⁻¹' Ioi 0 with hWdef
    have hWo : IsOpen W :=
      (hℓq.sub hsnd.continuousOn).isOpen_inter_preimage (hA'.prod isOpen_univ) isOpen_Ioi
    have hlt : ∀ q ∈ W, (q.2 : ℝ) < ℓ q.1 := fun q hq => by
      have h := hq.2
      simp only [mem_preimage, mem_Ioi] at h
      linarith
    have hdiv : ∀ q ∈ W, 0 ≤ (q.2 : ℝ) / ℓ q.1 ∧ (q.2 : ℝ) / ℓ q.1 < 1 := fun q hq =>
      ⟨div_nonneg q.2.2.1 (hℓ0 _ hq.1.1).le, (div_lt_one (hℓ0 _ hq.1.1)).2 (hlt q hq)⟩
    set u : B × Ico (0 : ℝ) 1 → B × Ico (0 : ℝ) 1 := fun q => (q.1, toJ (q.2 / ℓ q.1))
    have huc : ContinuousOn u W :=
      continuousOn_fst.prodMk (continuousOn_toJ_comp
        (hsnd.continuousOn.div (hℓq.mono inter_subset_left) fun q hq => (hℓ0 _ hq.1.1).ne')
        fun q hq => (hdiv q hq).2)
    convert huc.isOpen_inter_preimage hWo hVo using 1
    ext q
    constructor
    · rintro ⟨p, hpV, rfl⟩
      have hp := hV hpV
      have hℓp := hℓ0 _ hp.1
      refine ⟨⟨⟨hp.1, trivial⟩, ?_⟩, ?_⟩
      · show 0 < ℓ p.1 - ((scale ℓ p).2 : ℝ)
        rw [coe_scale_snd hℓp.le (hℓ1 _ hp.1)]
        have := p.2.2.2
        nlinarith
      · change (p.1, toJ (((scale ℓ p).2 : ℝ) / ℓ p.1)) ∈ V
        rw [coe_scale_snd hℓp.le (hℓ1 _ hp.1), mul_div_cancel_left₀ _ hℓp.ne', toJ_coe]
        exact hpV
    · rintro ⟨hqW, hqV⟩
      refine ⟨u q, hqV, Prod.ext rfl ?_⟩
      change toJ (ℓ q.1 * (toJ ((q.2 : ℝ) / ℓ q.1) : ℝ)) = q.2
      rw [coe_toJ (hdiv q hqW).1 (hdiv q hqW).2, mul_div_cancel₀ _ (hℓ0 _ hqW.1.1).ne', toJ_coe]

/-- **Rescaled collars.** If `0 < λ ≤ 1` on an open `A' ⊆ A` and `λ` is continuous there, then
`(b, t) ↦ H(b, λ(b) t)` is a collar of `A'`. -/
theorem IsCollarOn.scale {A A' : Set B} {H : B × Ico (0 : ℝ) 1 → X} (hH : IsCollarOn A H)
    (hA' : IsOpen A') (hAA : A' ⊆ A) {ℓ : B → ℝ} (hℓc : ContinuousOn ℓ A')
    (hℓ0 : ∀ y ∈ A', 0 < ℓ y) (hℓ1 : ∀ y ∈ A', ℓ y ≤ 1) :
    IsCollarOn A' (H ∘ Collaring.scale ℓ) :=
  hH.comp hA' (isOpenEmbOn_scale hA' hℓc hℓ0 hℓ1)
    (fun _ hp => ⟨hAA hp.1, trivial⟩) fun a _ => scale_zero ℓ a

/-- **Tameness of rescaled collars.** -/
theorem IsTameAt.comp_scale {A A' : Set B} {H : B × Ico (0 : ℝ) 1 → X} {b : B}
    (hT : IsTameAt A H b) (hAA : A' ⊆ A) {ℓ : B → ℝ} (hℓ0 : ∀ y ∈ A', 0 ≤ ℓ y)
    (hℓ1 : ∀ y ∈ A', ℓ y ≤ 1) : IsTameAt A' (H ∘ Collaring.scale ℓ) b := by
  refine ⟨fun Q hQ => (hT.1 Q hQ).mono fun x hx p hp hpx s hs => ?_, ?_⟩
  · exact hx (Collaring.scale ℓ p) ⟨hAA hp.1, trivial⟩ hpx _
      (scale_mono (hℓ0 _ hp.1) (hℓ1 _ hp.1) hs)
  · refine hT.2.comp (tendsto_of_snd_le (f := Collaring.scale ℓ) (S := A' ×ˢ univ)
      (T := A ×ˢ univ)
      (fun p hp => ⟨hAA hp.1, trivial⟩) (fun p _ => rfl)
      (fun p hp => scale_le (hℓ0 _ hp.1) (hℓ1 _ hp.1)) b)

/-! ### Normal collars (p. 227) -/

/-- Normalizing a collar only requires closed neighbourhoods at the chosen point.
This version also applies in a Hausdorff space near a compact, locally collared subspace. -/
theorem exists_isTameOn_scale_of_shrink [T2Space X] (hB : IsClosed B) [NormalSpace B]
    [ParacompactSpace B] {U : Set B} {k : B × Ico (0 : ℝ) 1 → X} (hk : IsCollarOn U k)
    {b₀ : B} (hb₀ : b₀ ∈ U)
    (hshrink : ∀ D ∈ 𝓝 (b₀ : X), ∃ W ∈ 𝓝 (b₀ : X), IsClosed W ∧ W ⊆ D) :
    ∃ μ : B → ℝ, Continuous μ ∧ (∀ y, 0 ≤ μ y) ∧ (∀ y, μ y ≤ 1) ∧ 0 < μ b₀ ∧
      {y | 0 < μ y} ⊆ U ∧ IsCollarOn {y | 0 < μ y} (k ∘ scale μ) ∧
      IsTameOn {y | 0 < μ y} (k ∘ scale μ) ∧
      ∀ p ∈ {y | 0 < μ y} ×ˢ (univ : Set (Ico (0 : ℝ) 1)), ∀ hx : k (scale μ p) ∈ B,
        0 < μ ⟨k (scale μ p), hx⟩ := by
  classical
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hk.isOpen
  -- the open set `k(U × J) - (B - U)` and a closed neighbourhood `W'` of `b₀` inside it
  set D := k '' (U ×ˢ univ) ∩ (B ∩ Oᶜ)ᶜ with hDdef
  have hD : IsOpen D := hk.isOpen_range.inter (hB.inter hO.isClosed_compl).isOpen_compl
  have hb₀D : (b₀ : X) ∈ D :=
    ⟨hk.mem_range hb₀, fun h => h.2 (show b₀ ∈ Subtype.val ⁻¹' O from hOU ▸ hb₀)⟩
  obtain ⟨W', hW', hW'c, hW'D⟩ := hshrink D (hD.mem_nhds hb₀D)
  set W := interior W'
  have hb₀W : (b₀ : X) ∈ W := mem_interior_iff_mem_nhds.2 hW'
  -- a map `ρ` with `ρ(b₀) = 1` vanishing off `U ∩ W`
  have hUW : IsOpen (U ∩ Subtype.val ⁻¹' W) :=
    hk.isOpen.inter (isOpen_interior.preimage continuous_subtype_val)
  obtain ⟨ρ, hρs, hρt, -⟩ := exists_continuous_zero_one_of_isClosed hUW.isClosed_compl
    (isClosed_singleton (x := b₀)) (disjoint_singleton_right.2 fun h => h ⟨hb₀, hb₀W⟩)
  have hρpos : ∀ y, 0 < ρ y → y ∈ U ∩ Subtype.val ⁻¹' W := fun y hy => by
    by_contra h
    exact hy.ne' (hρs h)
  set N := (U ×ˢ (univ : Set (Ico (0 : ℝ) 1))) ∩ k ⁻¹' W
  have hN : IsOpen N := hk.continuousOn.isOpen_inter_preimage hk.isOpen_prod isOpen_interior
  have hUN : ∀ y, 0 < ρ y → (y, zeroJ) ∈ N := fun y hy =>
    ⟨⟨(hρpos y hy).1, trivial⟩, by
      rw [mem_preimage, hk.apply_zero y (hρpos y hy).1]; exact (hρpos y hy).2⟩
  obtain ⟨μ, hμc, hμ0, hμ1, hμρ, hsub⟩ := exists_spindle_subset ρ.continuous hN hUN
  have hA' : ∀ y, 0 < μ y → y ∈ U ∩ Subtype.val ⁻¹' W := fun y hy => hρpos y ((hμρ y).1 hy)
  have hA'o : IsOpen {y | 0 < μ y} := isOpen_lt continuous_const hμc
  have hcol : IsCollarOn {y | 0 < μ y} (k ∘ scale μ) :=
    hk.scale hA'o (fun y hy => (hA' y hy).1) hμc.continuousOn (fun y hy => hy) fun y _ => hμ1 y
  have himW : ∀ p ∈ {y | 0 < μ y} ×ˢ (univ : Set (Ico (0 : ℝ) 1)), k (scale μ p) ∈ W :=
    fun p hp => (hsub (scale_mem_spindle hp.1 (hμ1 _))).2
  have hclW : closure W ⊆ D :=
    (closure_minimal interior_subset hW'c).trans hW'D
  refine ⟨μ, hμc, hμ0, hμ1, (hμρ b₀).2 (by rw [hρt rfl]; exact one_pos),
    fun y hy => (hA' y hy).1, hcol, fun b => ?_, fun p hp hx => ?_⟩
  · by_cases hb : b ∈ U
    · exact (hk.isTameAt hb).comp_scale (fun y hy => (hA' y hy).1) (fun y _ => hμ0 y)
        fun y _ => hμ1 y
    -- a point of `B - U` lies outside the closure of the image
    have hbW : (b : X) ∉ closure W := fun h =>
      (hclW h).2 ⟨b.2, fun hbO => hb (hOU ▸ (show b ∈ Subtype.val ⁻¹' O from hbO))⟩
    have hnhds : (closure W)ᶜ ∈ 𝓝 (b : X) := isClosed_closure.isOpen_compl.mem_nhds hbW
    refine ⟨fun Q _ => ?_, fun Q _ => ?_⟩
    · filter_upwards [hnhds] with x hx p hp hpx
      exact absurd (hpx ▸ subset_closure (himW p hp)) hx
    · refine mem_nhdsWithin.2 ⟨(Subtype.val ⁻¹' (closure W)ᶜ) ×ˢ univ,
        (isClosed_closure.isOpen_compl.preimage continuous_subtype_val).prod isOpen_univ,
        ⟨hbW, trivial⟩, fun p hp => absurd ?_ hp.1.1⟩
      exact subset_closure (hA' _ hp.2.1).2
  · -- the image meets `B` only in `U_μ`
    have hxD := hclW (subset_closure (himW p hp))
    have hxO : k (scale μ p) ∈ O := by
      by_contra h
      exact hxD.2 ⟨hx, h⟩
    have hxU : (⟨k (scale μ p), hx⟩ : B) ∈ U := hOU ▸ hxO
    have heq := hk.injOn (show ((⟨_, hx⟩ : B), zeroJ) ∈ U ×ˢ univ from ⟨hxU, trivial⟩)
      (show scale μ p ∈ U ×ˢ univ from ⟨(hA' _ hp.1).1, trivial⟩)
      (hk.apply_zero _ hxU)
    rw [show (⟨k (scale μ p), hx⟩ : B) = p.1 from congrArg Prod.fst heq]
    exact hp.1

/-- **Normalizing a collar** (Bredon, *Introduction to Compact Transformation Groups*, p. 227).
Let `k` be a collar of an open set `U ⊆ B` and `b₀ ∈ U`. There is a map `μ : B → [0, 1]` with
`μ(b₀) > 0` and `U_μ = {μ > 0} ⊆ U` such that `h(b, t) = k(b, μ(b) t)` is a tame collar of `U_μ`
whose image meets `B` exactly in `U_μ`. -/
theorem exists_isTameOn_scale [RegularSpace X] [T2Space X] (hB : IsClosed B) [NormalSpace B]
    [ParacompactSpace B] {U : Set B} {k : B × Ico (0 : ℝ) 1 → X} (hk : IsCollarOn U k)
    {b₀ : B} (hb₀ : b₀ ∈ U) :
    ∃ μ : B → ℝ, Continuous μ ∧ (∀ y, 0 ≤ μ y) ∧ (∀ y, μ y ≤ 1) ∧ 0 < μ b₀ ∧
      {y | 0 < μ y} ⊆ U ∧ IsCollarOn {y | 0 < μ y} (k ∘ scale μ) ∧
      IsTameOn {y | 0 < μ y} (k ∘ scale μ) ∧
      ∀ p ∈ {y | 0 < μ y} ×ˢ (univ : Set (Ico (0 : ℝ) 1)), ∀ hx : k (scale μ p) ∈ B,
        0 < μ ⟨k (scale μ p), hx⟩ :=
  exists_isTameOn_scale_of_shrink hB hk hb₀ fun _ h => exists_mem_nhds_isClosed_subset h

/-! ### Comparison with `TauCeti.IsCollar` -/

/-- A collar of `A ⊆ B` in the sense of `IsCollarOn` is a collar of `A` in the sense of
`TauCeti.IsCollar`. -/
theorem IsCollarOn.isCollar {A : Set B} {H : B × Ico (0 : ℝ) 1 → X} (hH : IsCollarOn A H) :
    TauCeti.IsCollar (fun a : A => ((a : B) : X)) (fun p : A × Ico (0 : ℝ) 1 => H (p.1, p.2)) := by
  have he : IsOpenEmbedding (Prod.map (Subtype.val : A → B) (id : Ico (0 : ℝ) 1 → _)) :=
    hH.isOpen.isOpenEmbedding_subtypeVal.prodMap .id
  have hmem : ∀ p : A × Ico (0 : ℝ) 1, Prod.map Subtype.val id p ∈ A ×ˢ (univ : Set _) :=
    fun p => ⟨p.1.2, trivial⟩
  refine ⟨.of_continuous_injective_isOpenMap ?_ ?_ ?_, fun a => hH.apply_zero a a.2⟩
  · exact hH.continuousOn.comp_continuous he.continuous hmem
  · exact fun p q h => he.injective (hH.injOn (hmem p) (hmem q) h)
  · intro V hV
    have : (fun p : A × Ico (0 : ℝ) 1 => H (p.1, p.2)) '' V =
        H '' (Prod.map Subtype.val id '' V) := by rw [image_image]; rfl
    rw [this]
    exact hH.isOpen_image _ (by rintro _ ⟨p, -, rfl⟩; exact hmem p) (he.isOpenMap V hV)

/-- A collar of all of `B`. -/
theorem IsCollarOn.isCollar_univ {H : B × Ico (0 : ℝ) 1 → X}
    (hH : IsCollarOn (univ : Set B) H) : TauCeti.IsCollar (Subtype.val : B → X) H := by
  refine ⟨.of_continuous_injective_isOpenMap ?_ ?_ ?_, fun a => hH.apply_zero a trivial⟩
  · exact continuousOn_univ.1 (by simpa using hH.continuousOn)
  · exact injOn_univ.1 (by simpa using hH.injOn)
  · exact fun V hV => hH.isOpen_image V (by simp) hV

/-- The map `B × J → X` given by a map `c : U × J → X` on `U × J`, and by `(b, t) ↦ b`
elsewhere. -/
def extendCollar (U : Set B) (c : U × Ico (0 : ℝ) 1 → X) (p : B × Ico (0 : ℝ) 1) : X :=
  open scoped Classical in
  if h : p.1 ∈ U then c (⟨p.1, h⟩, p.2) else p.1

omit [TopologicalSpace X] in
theorem extendCollar_apply {U : Set B} (c : U × Ico (0 : ℝ) 1 → X) (p : U × Ico (0 : ℝ) 1) :
    extendCollar U c ((p.1 : B), p.2) = c p := by
  rw [extendCollar, dite_eq_left p.1.2]

/-- A collar of `U ⊆ B` in the sense of `TauCeti.IsCollar` gives a collar in the sense of
`IsCollarOn`. -/
theorem isCollarOn_extendCollar {U : Set B} (hU : IsOpen U) {c : U × Ico (0 : ℝ) 1 → X}
    (hc : TauCeti.IsCollar (fun u : U => ((u : B) : X)) c) :
    IsCollarOn U (extendCollar U c) := by
  have he : IsOpenEmbedding (Prod.map (Subtype.val : U → B) (id : Ico (0 : ℝ) 1 → _)) :=
    hU.isOpenEmbedding_subtypeVal.prodMap .id
  have hcomp : extendCollar U c ∘ Prod.map Subtype.val id = c :=
    funext fun p => extendCollar_apply c p
  have hrange : ∀ p (hp : p ∈ U ×ˢ (univ : Set (Ico (0 : ℝ) 1))),
      p = Prod.map Subtype.val id ((⟨p.1, hp.1⟩ : U), p.2) := fun p hp => rfl
  refine ⟨⟨hU.prod isOpen_univ, fun p hp => ?_, fun p hp q hq hpq => ?_, fun V hV hVo => ?_⟩,
    hU, fun a ha => ?_⟩
  · rw [hrange p hp]
    refine ContinuousAt.continuousWithinAt ?_
    rw [← he.continuousAt_iff, hcomp]
    exact hc.isOpenEmbedding.continuous.continuousAt
  · have h1 := congrFun hcomp ((⟨p.1, hp.1⟩ : U), p.2)
    have h2 := congrFun hcomp ((⟨q.1, hq.1⟩ : U), q.2)
    rw [comp_apply, ← hrange p hp] at h1
    rw [comp_apply, ← hrange q hq] at h2
    rw [hrange p hp, hrange q hq, hc.isOpenEmbedding.injective (h1.symm.trans (hpq.trans h2))]
  · convert hc.isOpenEmbedding.isOpenMap _ (he.continuous.isOpen_preimage V hVo) using 1
    conv_rhs => rw [← hcomp]
    rw [image_comp, image_preimage_eq_inter_range,
      inter_eq_left.2 fun p (hp : p ∈ V) => (⟨((⟨p.1, (hV hp).1⟩ : U), p.2), rfl⟩ :
        p ∈ range (Prod.map (Subtype.val : U → B) (id : Ico (0 : ℝ) 1 → _)))]
  · exact (extendCollar_apply c ((⟨a, ha⟩ : U), zeroJ)).trans (hc.apply_zero _)

end Collaring

end TopComb
