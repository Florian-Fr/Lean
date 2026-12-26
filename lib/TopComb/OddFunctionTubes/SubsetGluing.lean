module

public import TopComb.OddFunctionTubes.SubsetParam

/-!
# Diffeomorphisms between subsets of vector spaces

* `TopComb.OddFunctionTubes.SmoothOnSubset`: smoothness of a map from a subset of a vector space to
  a vector space, on a subset of its domain;
* `TopComb.OddFunctionTubes.IsSubsetDiffeo`: diffeomorphisms of an open subset onto an open subset;
* `TopComb.OddFunctionTubes.exists_isSubsetDiffeo`: a map between subsets of
  vector spaces that is a local diffeomorphism at the points of a compact set `K` and injective on
  `K` is a diffeomorphism of a neighbourhood of `K` onto an open set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff

namespace TopComb.OddFunctionTubes

variable {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup V''] [NormedSpace ℝ V'']

/-- **Smooth maps on subsets**: the map `f` on the subset `S` of a vector space agrees on `O ⊆ S`
with a map that is smooth on `O` in the sense of `ContDiffOn`. -/
def SmoothOnSubset {S : Set V} (f : S → V') (O : Set S) : Prop :=
  ∃ F : V → V', ContDiffOn ℝ ∞ F ((↑) '' O) ∧ ∀ s ∈ O, f s = F s

namespace SmoothOnSubset

variable {S : Set V} {S' : Set V'} {f : S → V'} {O O' : Set S}

theorem mono (h : SmoothOnSubset f O) (hO : O' ⊆ O) : SmoothOnSubset f O' := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1.mono (image_mono hO), fun s hs => h2 s (hO hs)⟩

theorem congr {f' : S → V'} (h : SmoothOnSubset f O) (hf : ∀ s ∈ O, f' s = f s) :
    SmoothOnSubset f' O := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1, fun s hs => (hf s hs).trans (h2 s hs)⟩

theorem continuousOn (h : SmoothOnSubset f O) : ContinuousOn f O := by
  obtain ⟨F, h1, h2⟩ := h
  exact (h1.continuousOn.comp continuous_subtype_val.continuousOn (mapsTo_image _ _)).congr h2

theorem of_contDiffAt {F : V → V'} (hF : ∀ s ∈ O, ContDiffAt ℝ ∞ F s) :
    SmoothOnSubset (fun s : S => F s) O :=
  ⟨F, by rintro _ ⟨s, hs, rfl⟩; exact (hF s hs).contDiffWithinAt, fun _ _ => rfl⟩

/-- Smoothness is a local property. -/
theorem of_local (h : ∀ s ∈ O, ∃ O' : Set S, IsOpen O' ∧ s ∈ O' ∧ SmoothOnSubset f (O ∩ O')) :
    SmoothOnSubset f O := by
  classical
  let F : V → V' := fun v => if hv : v ∈ S then f ⟨v, hv⟩ else 0
  have hF : ∀ s : S, F s = f s := fun s => dite_eq_left s.2
  refine ⟨F, ?_, fun s _ => (hF s).symm⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨O', h1, h2, G, h3, h4⟩ := h s hs
  obtain ⟨W, h5, rfl⟩ := isOpen_induced_iff.1 h1
  have h6 : ((↑) '' (O ∩ (↑) ⁻¹' W) : Set V) = (↑) '' O ∩ W := by
    ext v
    constructor
    · rintro ⟨t, ⟨h7, h8⟩, rfl⟩
      exact ⟨⟨t, h7, rfl⟩, h8⟩
    · rintro ⟨⟨t, h7, rfl⟩, h8⟩
      exact ⟨t, ⟨h7, h8⟩, rfl⟩
  have h7 : ContDiffWithinAt ℝ ∞ F ((↑) '' (O ∩ (↑) ⁻¹' W)) (s : V) :=
    (h3 _ ⟨s, ⟨hs, h2⟩, rfl⟩).congr
      (by rintro _ ⟨t, ht, rfl⟩; exact (hF t).trans (h4 t ht)) ((hF s).trans (h4 s ⟨hs, h2⟩))
  rw [h6] at h7
  exact h7.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (h5.mem_nhds h2))

theorem comp {g : S' → V''} {k : S → S'} {Q : Set S'} (hg : SmoothOnSubset g Q)
    (hk : SmoothOnSubset (fun s => (k s : V')) O) (hm : MapsTo k O Q) :
    SmoothOnSubset (fun s => g (k s)) O := by
  obtain ⟨G, h1, h2⟩ := hg
  obtain ⟨F, h3, h4⟩ := hk
  refine ⟨G ∘ F, h1.comp h3 ?_, fun s hs => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨k s, hm hs, h4 s hs⟩
  · exact (h2 _ (hm hs)).trans (congrArg G (h4 s hs))

theorem comp_left {g : V' → V''} (hg : ContDiff ℝ ∞ g) (hf : SmoothOnSubset f O) :
    SmoothOnSubset (fun s => g (f s)) O := by
  obtain ⟨F, h3, h4⟩ := hf
  exact ⟨g ∘ F, hg.comp_contDiffOn h3, fun s hs => congrArg g (h4 s hs)⟩

end SmoothOnSubset

/-- **Diffeomorphisms between subsets of vector spaces**: the map `g : A → B` restricts to a
homeomorphism of the open set `O` onto an open set, it is smooth on `O`, and the map `H` between the
vector spaces is smooth on the image and restricts to the inverse. -/
structure IsSubsetDiffeo {A : Set V} {B : Set V'} (g : A → B) (O : Set A) (H : V' → V) : Prop where
  isOpen : IsOpen O
  smooth : SmoothOnSubset (fun s => (g s : V')) O
  isOpen_image : ∀ O' ⊆ O, IsOpen O' → IsOpen (g '' O')
  left_inv : ∀ s ∈ O, H (g s) = s
  smooth_inv : ContDiffOn ℝ ∞ H ((↑) '' (g '' O))

namespace IsSubsetDiffeo

variable {A : Set V} {B : Set V'} {C : Set V''} {g : A → B} {O O' : Set A} {H : V' → V}

theorem mono (h : IsSubsetDiffeo g O H) (hO : O' ⊆ O) (hO' : IsOpen O') :
    IsSubsetDiffeo g O' H where
  isOpen := hO'
  smooth := h.smooth.mono hO
  isOpen_image := fun U hU => h.isOpen_image U (hU.trans hO)
  left_inv := fun s hs => h.left_inv s (hO hs)
  smooth_inv := h.smooth_inv.mono (image_mono (image_mono hO))

theorem injOn (h : IsSubsetDiffeo g O H) : InjOn g O := fun a ha b hb hab =>
  Subtype.ext (by rw [← h.left_inv a ha, hab, h.left_inv b hb])

theorem continuousOn (h : IsSubsetDiffeo g O H) : ContinuousOn g O :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2 h.smooth.continuousOn

theorem comp {k : B → C} {Q : Set B} {G : V'' → V'} (hk : IsSubsetDiffeo k Q G)
    (hg : IsSubsetDiffeo g O H) (hm : MapsTo g O Q) :
    IsSubsetDiffeo (fun s => k (g s)) O (H ∘ G) where
  isOpen := hg.isOpen
  smooth := hk.smooth.comp hg.smooth hm
  isOpen_image := fun U hU hUo => by
    have := hk.isOpen_image (g '' U) ((image_mono hU).trans hm.image_subset)
      (hg.isOpen_image U hU hUo)
    rwa [image_image] at this
  left_inv := fun s hs => by rw [Function.comp_apply, hk.left_inv _ (hm hs), hg.left_inv s hs]
  smooth_inv := by
    refine hg.smooth_inv.comp (hk.smooth_inv.mono ?_) ?_
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨_, ⟨g s, hm hs, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨g s, ⟨s, hs, rfl⟩, (hk.left_inv _ (hm hs)).symm⟩

/-- The inverse of a diffeomorphism between open sets of the same space. -/
theorem exists_symm {g : A → A} {H : V → V} (h : IsSubsetDiffeo g O H) :
    ∃ (k : A → A) (G : V → V), (∀ s ∈ O, k (g s) = s) ∧ IsSubsetDiffeo k (g '' O) G := by
  classical
  let k : A → A := fun s => if hs : s ∈ g '' O then hs.choose else s
  have hk : ∀ s ∈ O, k (g s) = s := fun s hs => by
    have h1 : g s ∈ g '' O := mem_image_of_mem g hs
    have h2 : k (g s) = h1.choose := dite_eq_left h1
    rw [h2]
    exact h.injOn h1.choose_spec.1 hs h1.choose_spec.2
  have hki : ∀ U ⊆ g '' O, k '' U = O ∩ g ⁻¹' U := fun U hU => by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hU ht
      rw [hk a ha]
      exact ⟨ha, ht⟩
    · rintro ⟨h1, h2⟩
      exact ⟨g s, h2, hk s h1⟩
  obtain ⟨G, hG, hGs⟩ := h.smooth
  refine ⟨k, G, hk, h.isOpen_image O subset_rfl h.isOpen, ⟨H, h.smooth_inv, ?_⟩,
    fun U hU hUo => ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (congrArg Subtype.val (hk s hs)).trans (h.left_inv s hs).symm
  · rw [hki U hU]
    exact h.continuousOn.isOpen_inter_preimage h.isOpen hUo
  · rintro _ ⟨s, hs, rfl⟩
    rw [hk s hs]
    exact (hGs s hs).symm
  · rw [hki _ subset_rfl]
    exact hG.mono (image_mono inter_subset_left)

end IsSubsetDiffeo

/-- **Diffeomorphisms near a compact set.** The map `g` between subsets of vector spaces is smooth
on the open set `O₀` and injective on the compact set `K ⊆ O₀`, and near every point of `K` it
agrees with a homeomorphism with a smooth inverse. Then it is a diffeomorphism of a neighbourhood of
`K` onto an open set. -/
theorem exists_isSubsetDiffeo {A : Set V} {B : Set V'} {g : A → B} {K O₀ : Set A}
    (hK : IsCompact K) (hi : InjOn g K) (hO₀ : IsOpen O₀) (hKO : K ⊆ O₀)
    (hs : SmoothOnSubset (fun s => (g s : V')) O₀)
    (h : ∀ x ∈ K, ∃ (e : OpenPartialHomeomorph A B) (H : V' → V), x ∈ e.source ∧
      (∀ s ∈ e.source, e s = g s) ∧ (∀ s ∈ e.target, (e.symm s : V) = H s) ∧
      ∀ᶠ s in 𝓝 (g x : V'), ContDiffAt ℝ ∞ H s) :
    ∃ (O : Set A) (H : V' → V), K ⊆ O ∧ O ⊆ O₀ ∧ IsSubsetDiffeo g O H := by
  classical
  obtain ⟨O₁, h1, h2, h3, h4, h5⟩ := exists_isOpenEmbedding_restrict hK hi fun x hx => by
    obtain ⟨e, -, he, heg, -⟩ := h x hx
    exact ⟨e, he, heg⟩
  choose e H he heg hes hH using fun x : K => h x x.2
  let D : K → Set A := fun x =>
    (e x).source ∩ g ⁻¹' {s | ∀ᶠ t in 𝓝 (s : V'), ContDiffAt ℝ ∞ (H x) t}
  have hD : ∀ x, IsOpen (D x) := fun x => by
    refine (((e x).continuousOn.congr fun s hs => (heg x s hs).symm)).isOpen_inter_preimage
      (e x).open_source ?_
    exact (isOpen_setOfPred_eventually_nhds (p := fun t => ContDiffAt ℝ ∞ (H x) t)).preimage
      continuous_subtype_val
  let O := (O₀ ∩ O₁) ∩ ⋃ x, D x
  have hO : IsOpen O := (hO₀.inter h1).inter (isOpen_iUnion hD)
  let F : V' → V := fun v => if hv : ∃ s ∈ O, (g s : V') = v then hv.choose else 0
  have hF : ∀ s ∈ O, F (g s) = s := fun s hs => by
    have h6 : ∃ t ∈ O, (g t : V') = g s := ⟨s, hs, rfl⟩
    have h7 : F (g s) = h6.choose := dite_eq_left h6
    rw [h7]
    exact congrArg Subtype.val
      (h4 h6.choose_spec.1.1.2 hs.1.2 (Subtype.ext h6.choose_spec.2))
  refine ⟨O, F, fun x hx => ⟨⟨hKO hx, h2 hx⟩, mem_iUnion.2 ⟨⟨x, hx⟩, he ⟨x, hx⟩, hH ⟨x, hx⟩⟩⟩,
    fun s hs => hs.1.1, hO, hs.mono fun s hs => hs.1.1, fun U hU => h5 U fun s hs => (hU hs).1.2,
    hF, ?_⟩
  have h6 : SmoothOnSubset (fun b : B => F b) (g '' O) := by
    refine .of_local ?_
    rintro _ ⟨s, hsO, rfl⟩
    obtain ⟨x, hsx⟩ := mem_iUnion.1 hsO.2
    refine ⟨g '' (O ∩ D x), h5 _ (fun t ht => ht.1.1.2) (hO.inter (hD x)), ⟨s, ⟨hsO, hsx⟩, rfl⟩,
      ((SmoothOnSubset.of_contDiffAt (F := H x) (S := B) (O := g '' (O ∩ D x)) ?_).congr
        ?_).mono inter_subset_right⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.2.2.self_of_nhds
    · rintro _ ⟨t, ht, rfl⟩
      rw [hF t ht.1, ← heg x t ht.2.1, ← hes x _ ((e x).map_source ht.2.1),
        (e x).left_inv ht.2.1]
  obtain ⟨G, h7, h8⟩ := h6
  refine h7.congr ?_
  rintro _ ⟨b, hb, rfl⟩
  exact h8 b hb

end TopComb.OddFunctionTubes
