module

public import TopComb.SelectionStructures.LinkCriterion
public import TopComb.Leray.NonContainment
public import TopComb.Leray.TopologicalHelly
public import TopComb.Leray.Wegner

/-!
# Helly's theorem for selection structures

Let `(K, L)` be a `d`-admissible selection structure on the finite set `W`, and let `X` be a complex
on `W`, given as a family of finite sets closed under subsets, with `W' ∉ X` for every `W'` whose
complement is not in `L`.

* `IsSelectionStructure.exists_notMem_of_isLeray`: if `X` is `d`-Leray over a field, then some face
  of `K` is not in `X`. `IsSelectionStructure.exists_notMem_of_isCollapsible` is the statement for
  `d`-collapsible complexes.
* `IsSelectionStructure.exists_iInter_eq_empty_of_convex`, a colorful theorem of Helly type: let
  `F w` be convex sets in a real vector space of dimension `d` such that `⋂ F w`, `w ∈ W'`, is empty
  for every `W'` whose complement is not in `L`. Then `⋂ F w`, `w ∈ I`, is empty for some face `I`
  of `K`. `IsSelectionStructure.exists_iInter_eq_empty_of_contractibleSpace` is the statement for
  open sets whose nonempty intersections are contractible.
* `exists_notMem_of_isAcyclicBelow`: the same conclusion for a complex `K` such that the reduced
  homology of the complex induced on `W \ σ` vanishes in the degrees below `d` for every `σ ∈ X`.
* `IsSelectionStructure.exists_image_mem_notMem`, the common form: the vertices of `X` are the
  elements of a finite set `V` with a map `s : V → W`, for every `σ ∈ X` the sources of the elements
  of `V \ σ` form a member of `L`, and the conclusion is that some set `τ ⊆ V` on which `s` is
  injective and with `s(τ) ∈ K` is not in `X`. For `V = {(w, x) | x ∈ X_w}` this gives
  Carathéodory's theorem (`TopComb.SelectionStructures.Caratheodory`).

The sets `τ` form a parallel expansion of `K`, and those contained in `V \ σ` form the parallel
expansion for the fibers of `s` in `V \ σ`. For `σ ∈ X` it is `(d - 1)`-connected, so that
`Leray.IsLeray.exists_notMem` applies, a case of Theorem 3.2 of P. V. M. Blagojević,
R. N. Karasev and B. Zsigri, arXiv:2607.06172.

The results are Theorems 6, 12, 14 and 15 of P. Soberón, *KKM theorems and discrete geometry beyond
matroids*, arXiv:2606.16832.
-/

@[expose] public section

open Module Set
open TopComb.Leray TopComb.SetChain

namespace TopComb.SelectionStructures

section Expansion

variable {W : Type*} [DecidableEq W] {V : Type*} (K : PreAbstractSimplicialComplex W) (s : V → W)

/-- The complex of the sets `τ ⊆ U` on which `s : V → W` is injective and whose image under `s` is a
face of `K`. For finite `U` it is the parallel expansion of `K` by the fibers of `s` in `U`. -/
def fiberComplex (U : Finset V) : PreAbstractSimplicialComplex V where
  faces := {τ | τ.image s ∈ K ∧ InjOn s (τ : Set V) ∧ τ ⊆ U}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨Finset.image_nonempty.1 (K.isRelLowerSet_faces hσ.1).1, fun _ hτσ hτ =>
      ⟨(K.isRelLowerSet_faces hσ.1).2 (Finset.image_subset_image hτσ) (hτ.image _),
        hσ.2.1.mono (Finset.coe_subset.2 hτσ), hτσ.trans hσ.2.2⟩⟩

variable {K s}

theorem mem_fiberComplex {U τ : Finset V} :
    τ ∈ fiberComplex K s U ↔ τ.image s ∈ K ∧ InjOn s (τ : Set V) ∧ τ ⊆ U := Iff.rfl

/-- The complex of the partial sections of `s : V → W` in `U` is `(d - 1)`-connected, hence
homologically `(d - 1)`-connected, if the image of `U` is a member of `L`. -/
theorem IsSelectionStructure.isAcyclicBelow_fiberComplex [Fintype W] {d : ℕ} {L : Set (Finset W)}
    (h : IsSelectionStructure d K L) [Finite V] (R : Type*) [CommRing R] {U : Finset V}
    (hU : U.image s ∈ L) : IsAcyclicBelow R (fiberComplex K s U) (d + 1) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let D : W → Finset ℕ := fun w => (U.filter fun v => s v = w).image fun v => (e v : ℕ)
  let E : V → W × ℕ := fun v => (s v, (e v : ℕ))
  have hE : Function.Injective E := fun v v' hvv => e.injective (Fin.ext (congrArg Prod.snd hvv))
  have hD : ∀ v, (e v : ℕ) ∈ D (s v) ↔ v ∈ U := by
    intro v
    simp only [D, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v', ⟨hv', -⟩, hvv⟩
      rwa [← e.injective (Fin.ext hvv)]
    · exact fun hv => ⟨v, ⟨hv, rfl⟩, rfl⟩
  have hmap : (fiberComplex K s U).map E = parallelExpansion K D := by
    refine SetLike.ext fun τ => ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff, mem_parallelExpansion]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.image_image]
        exact hσ.1
      · intro a ha b hb hab
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        rw [hσ.2.1 hv hv' hab]
      · intro a ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
        exact (hD v).2 (hσ.2.2 hv)
    · rintro ⟨h1, h2, h3⟩
      have hτ : (U.filter fun v => E v ∈ τ).image E = τ := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact hv.2
        · intro ha
          obtain ⟨v, hv, hva⟩ := Finset.mem_image.1 (h3 a ha)
          obtain ⟨hvU, hvs⟩ := Finset.mem_filter.1 hv
          have hEa : E v = a := Prod.ext hvs hva
          exact ⟨v, ⟨hvU, hEa ▸ ha⟩, hEa⟩
      refine ⟨_, ⟨?_, ?_, Finset.filter_subset _ _⟩, hτ⟩
      · rw [← hτ, Finset.image_image] at h1
        exact h1
      · intro v hv v' hv' hvv
        exact hE (h2 (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hv').2 hvv)
  rw [← isAcyclicBelow_map_iff hE, hmap]
  refine isAcyclicBelow_of_isConnBelow (h.isConnBelow D (h.isUpperSet (fun w hw => ?_) hU))
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, (hD v).2 hv⟩

/-- **Selection structures and Leray complexes, for the expansions of `K`.** Let `(K, L)` be a
`d`-admissible selection structure on `W` and let `s : V → W` be a map from a finite set `V`. Let
`X` be a complex on `V` with a face that is `d`-Leray over a field, such that for every face `σ` of
`X` the set of the images of the elements of `V \ σ` belongs to `L`. Then there is a set `τ ⊆ V` on
which `s` is injective, with `s(τ) ∈ K` and `τ ∉ X`. -/
theorem IsSelectionStructure.exists_image_mem_notMem [Fintype W] {d : ℕ} {L : Set (Finset W)}
    (h : IsSelectionStructure d K L) [Fintype V] [LinearOrder V] (s : V → W) {𝔽 : Type*} [Field 𝔽]
    {X : Set (Finset V)} (hX : IsLowerSet X) (hne : X.Nonempty) (hXd : IsLeray 𝔽 d X)
    (hL : ∀ σ ∈ X, σᶜ.image s ∈ L) : ∃ τ : Finset V, τ.image s ∈ K ∧ InjOn s τ ∧ τ ∉ X := by
  have hind : ∀ U : Finset V, Leray.induced (augFaces (fiberComplex K s Finset.univ)) U =
      augFaces (fiberComplex K s U) := by
    intro U
    ext τ
    constructor
    · rintro ⟨rfl | hτ, hU⟩
      exacts [.inl rfl, .inr ⟨hτ.1, hτ.2.1, hU⟩]
    · rintro (rfl | hτ)
      exacts [⟨.inl rfl, Finset.empty_subset _⟩,
        ⟨.inr ⟨hτ.1, hτ.2.1, Finset.subset_univ _⟩, hτ.2.2⟩]
  obtain ⟨τ, hτ, hτX⟩ := hXd.exists_notMem hX (isLowerSet_iff_forall_subset.2 augFaces_down)
    ⟨∅, empty_mem_augFaces⟩ (X := augFaces (fiberComplex K s Finset.univ)) fun σ hσ m hm => by
      rw [hind, ← Finset.compl_eq_univ_sdiff]
      exact isAcyclicBelow_iff.1 (h.isAcyclicBelow_fiberComplex 𝔽 (hL σ hσ)) m
        (Nat.lt_succ_of_le hm)
  rcases hτ with rfl | hτ
  · obtain ⟨σ, hσ⟩ := hne
    exact absurd (hX (Finset.empty_subset σ) hσ) hτX
  · exact ⟨τ, hτ.1, hτ.2.1, hτX⟩

end Expansion

/-! ### Complexes on `W` -/

variable {W : Type*} [Fintype W] [DecidableEq W] {K : PreAbstractSimplicialComplex W}
  {L : Set (Finset W)} {d : ℕ}

/-- The complex of a selection structure has a face. -/
theorem IsSelectionStructure.exists_mem (h : IsSelectionStructure d K L) : ∃ I, I ∈ K := by
  obtain ⟨τ, hτ⟩ := exists_mem_of_isConnBelow (h.isConnBelow (fun _ => {0}) (by
    simpa using h.univ_mem))
  exact ⟨_, hτ.1⟩

/-- **Highly connected complexes and Leray complexes** (Theorem 15 of P. Soberón, *KKM theorems and
discrete geometry beyond matroids*, arXiv:2606.16832, a case of Theorem 3.2 of P. V. M. Blagojević,
R. N. Karasev and B. Zsigri, arXiv:2607.06172). Let `X` be a nonempty complex on the finite set `W`
that is `d`-Leray over a field, and let `K` be a complex on `W` such that for every `σ ∈ X` the
reduced homology of the complex induced on `W \ σ` vanishes in all degrees at most `d - 1`. Then
some face of `K` is not in `X`. -/
theorem exists_notMem_of_isAcyclicBelow {W : Type*} [Fintype W] [LinearOrder W]
    {K : PreAbstractSimplicialComplex W} {𝔽 : Type*} [Field 𝔽] {X : Set (Finset W)}
    (hX : IsLowerSet X) (hne : X.Nonempty) (hXd : IsLeray 𝔽 d X)
    (hK : ∀ σ ∈ X, IsAcyclicBelow 𝔽 (inducedComplex K σᶜ) (d + 1)) : ∃ I ∈ K, I ∉ X := by
  obtain ⟨τ, hτ, hτX⟩ := hXd.exists_notMem hX (isLowerSet_iff_forall_subset.2 augFaces_down)
    ⟨∅, empty_mem_augFaces⟩ (X := augFaces K) fun σ hσ m hm => by
      have h : Leray.induced (augFaces K) (Finset.univ \ σ) = augFaces (inducedComplex K σᶜ) := by
        rw [← Finset.compl_eq_univ_sdiff]
        ext τ
        constructor
        · rintro ⟨rfl | hτ, hU⟩
          exacts [.inl rfl, .inr ⟨hτ, hU⟩]
        · rintro (rfl | hτ)
          exacts [⟨.inl rfl, Finset.empty_subset _⟩, ⟨.inr hτ.1, hτ.2⟩]
      rw [h]
      exact isAcyclicBelow_iff.1 (hK σ hσ) m (Nat.lt_succ_of_le hm)
  rcases hτ with rfl | hτ
  · obtain ⟨σ, hσ⟩ := hne
    exact absurd (hX (Finset.empty_subset σ) hσ) hτX
  · exact ⟨τ, hτ, hτX⟩

/-- **Helly's theorem for selection structures and Leray complexes** (Theorem 14 of P. Soberón, *KKM
theorems and discrete geometry beyond matroids*, arXiv:2606.16832). Let `(K, L)` be a `d`-admissible
selection structure on the finite set `W`, and let `X` be a complex on `W` that is `d`-Leray over a
field. If `W' ∉ X` for every `W'` whose complement is not in `L`, then some face of `K` is not in
`X`. The linear order of `W`, which gives the signs in the homology of `X`, is arbitrary. -/
theorem IsSelectionStructure.exists_notMem_of_isLeray {W : Type*} [Fintype W] [LinearOrder W]
    {K : PreAbstractSimplicialComplex W} {L : Set (Finset W)} (h : IsSelectionStructure d K L)
    {𝔽 : Type*} [Field 𝔽] {X : Set (Finset W)} (hX : IsLowerSet X) (hXd : IsLeray 𝔽 d X)
    (hL : ∀ W' : Finset W, W'ᶜ ∉ L → W' ∉ X) : ∃ I ∈ K, I ∉ X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨I, hI⟩ := h.exists_mem
    exact ⟨I, hI, fun h => h⟩
  obtain ⟨τ, hτ, -, hτX⟩ := h.exists_image_mem_notMem id hX hne hXd fun σ hσ => by
    rw [Finset.image_id]
    by_contra h'
    exact hL σ h' hσ
  exact ⟨τ, by rwa [Finset.image_id] at hτ, hτX⟩

/-- **Helly's theorem for selection structures and collapsible complexes** (Theorem 12 of P.
Soberón, *KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832). Let `(K, L)` be a
`d`-admissible selection structure on the finite set `W`, and let `X` be a `d`-collapsible complex
on `W`. If `W' ∉ X` for every `W'` whose complement is not in `L`, then some face of `K` is not in
`X`. -/
theorem IsSelectionStructure.exists_notMem_of_isCollapsible (h : IsSelectionStructure d K L)
    {X : Set (Finset W)} (hX : IsLowerSet X) (hXd : IsCollapsible d X)
    (hL : ∀ W' : Finset W, W'ᶜ ∉ L → W' ∉ X) : ∃ I ∈ K, I ∉ X := by
  obtain ⟨o⟩ := exists_linearOrder W
  obtain rfl := Subsingleton.elim ‹DecidableEq W› o.toDecidableEq
  exact h.exists_notMem_of_isLeray (𝔽 := ℚ) hX (hXd.isLeray hX) hL

/-! ### Convex sets and good covers -/

/-- **Helly's theorem for selection structures** (Theorem 6 of P. Soberón, *KKM theorems and
discrete geometry beyond matroids*, arXiv:2606.16832). Let `(K, L)` be a `d`-admissible selection
structure on the finite set `W` and let `F w`, `w ∈ W`, be convex sets in a real vector space of
dimension `d`. If `⋂ F w`, `w ∈ W'`, is empty for every `W'` whose complement is not in `L`, then
`⋂ F w`, `w ∈ I`, is empty for some face `I` of `K`. -/
theorem IsSelectionStructure.exists_iInter_eq_empty_of_convex {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (h : IsSelectionStructure (finrank ℝ E) K L)
    {F : W → Set E} (hF : ∀ w, Convex ℝ (F w))
    (hL : ∀ W' : Finset W, W'ᶜ ∉ L → ⋂ w ∈ W', F w = ∅) : ∃ I ∈ K, ⋂ w ∈ I, F w = ∅ := by
  obtain ⟨I, hI, hIF⟩ := h.exists_notMem_of_isCollapsible (isLowerSet_nerveFaces F)
    (isCollapsible_nerveFaces_of_convex hF) fun W' hW' => by
      rw [mem_nerveFaces, not_nonempty_iff_eq_empty]
      exact hL W' hW'
  exact ⟨I, hI, not_nonempty_iff_eq_empty.1 hIF⟩

/-- **Helly's theorem for selection structures and good covers** (a case of Theorem 14 of P.
Soberón, *KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832). Let `(K, L)` be a
`d`-admissible selection structure on the finite set `W` and let `U w`, `w ∈ W`, be open sets in a
real normed space of dimension `d` whose nonempty intersections are contractible. If `⋂ U w`,
`w ∈ W'`, is empty for every `W'` whose complement is not in `L`, then `⋂ U w`, `w ∈ I`, is empty
for some face `I` of `K`. -/
theorem IsSelectionStructure.exists_iInter_eq_empty_of_contractibleSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : IsSelectionStructure (finrank ℝ E) K L) {U : W → Set E} (hU : ∀ w, IsOpen (U w))
    (hcon : ∀ I : Finset W, I.Nonempty → (⋂ w ∈ I, U w).Nonempty →
      ContractibleSpace ↥(⋂ w ∈ I, U w))
    (hL : ∀ W' : Finset W, W'ᶜ ∉ L → ⋂ w ∈ W', U w = ∅) : ∃ I ∈ K, ⋂ w ∈ I, U w = ∅ := by
  obtain ⟨o⟩ := exists_linearOrder W
  obtain rfl := Subsingleton.elim ‹DecidableEq W› o.toDecidableEq
  obtain ⟨I, hI, hIF⟩ := h.exists_notMem_of_isLeray (𝔽 := ℚ) (isLowerSet_nerveFaces U)
    (isLeray_nerveFaces_of_contractibleSpace ℚ hU hcon) fun W' hW' => by
      rw [mem_nerveFaces, not_nonempty_iff_eq_empty]
      exact hL W' hW'
  exact ⟨I, hI, not_nonempty_iff_eq_empty.1 hIF⟩

end TopComb.SelectionStructures
