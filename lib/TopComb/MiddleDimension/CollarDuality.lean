module

public import TopComb.MiddleDimension.IntegralClasses
public import TopComb.MiddleDimension.CollarPush
public import TopComb.Cohomology.PoincareDuality

@[expose] public section

/-!
# Duality for manifolds with a collar

Let `X` be an oriented manifold of dimension `n` with an open collar, and let `A = {f < δ}` be a
part of the collar. There is a class `w ∈ Hₙ(X, A; ℤ)`, a generator of the local homology at each
point outside `A`, such that `γ ↦ w ⌢ γ` is an isomorphism `Hᵖ(X, A; ℤ) → H_{n-p}(X; ℤ)`
(`TopComb.MiddleDimension.exists_dualityClass`).
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology Module TopologicalSpace
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.MiddleDimension

variable {X S E : Type} [TopologicalSpace X] [TopologicalSpace S] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X] {n : ℕ}
  (c : OpenCollar X S) {δ : ℝ}

/-- **Capping along a part of the collar** is surjective. -/
theorem surjective_capFundamentalClassOn (o : HomologicalOrientation X E n)
    (hn : finrank ℝ E = n) (hδ₀ : 0 < δ) (hδ : δ < c.size) (K : Compacts (TopCat.of X))
    (hK : ∀ x, x ∈ K ↔ δ ≤ c.dist x) (p q : ℕ) (h : p + q = n) :
    Function.Surjective (o.capFundamentalClassOn hn intObj K.isCompact p q h) := by
  intro y
  obtain ⟨η, hη⟩ := (bijective_dualityMap o hn intObj p q h).2 y
  obtain ⟨K₁, -, α₁, hα₁⟩ := TopCat.exists_compactSupportCohomologyι_eq η K
  obtain ⟨t, ht₀, ht₁⟩ : ∃ t, 0 < t ∧ ∀ x ∈ K₁, t ≤ c.dist x := by
    rcases (K₁ : Set X).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx ↦ absurd hx (Set.eq_empty_iff_forall_notMem.1 h0 x)⟩
    · obtain ⟨x, hx, hm⟩ := K₁.isCompact.exists_isMinOn h0 c.continuous_dist.continuousOn
      exact ⟨c.dist x, c.dist_pos x, fun z hz ↦ hm hz⟩
  let K₂ : Compacts (TopCat.of X) := ⟨{x | min t δ ≤ c.dist x}, c.isCompact _ (lt_min ht₀ hδ₀)⟩
  have h12 : K₁ ≤ K₂ := fun x hx ↦ (min_le_left _ _).trans (ht₁ x hx)
  have h02 : K ≤ K₂ := fun x hx ↦ (min_le_right _ _).trans ((hK x).1 hx)
  let α₂ := TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of X))
        (TopCat.mapsTo_id_compl_compacts h12)) p α₁
  have h2 : o.capFundamentalClassOn hn intObj K₂.isCompact p q h α₂ = y := by
    refine (ConcreteCategory.congr_hom
      (o.singularCohomologyMap_comp_capFundamentalClassOn hn intObj h12 p q h) α₁).trans ?_
    rw [← o.compactSupportCohomologyι_dualityMap hn intObj p q h K₁]
    exact (congrArg (o.dualityMap hn intObj p q h) hα₁).trans hη
  obtain ⟨g, H, hH, hg⟩ := c.exists_push_out hδ₀ hδ (lt_min ht₀ hδ₀)
  have hKc (x : X) : x ∈ ((K : Set (TopCat.of X))ᶜ) ↔ c.dist x < δ := by
    rw [mem_compl_iff, SetLike.mem_coe, hK, not_le]
  have hKc₂ (x : X) : x ∈ ((K₂ : Set (TopCat.of X))ᶜ) ↔ c.dist x < min t δ := by
    rw [mem_compl_iff]
    exact (not_le : ¬ min t δ ≤ c.dist x ↔ _)
  have hg' : MapsTo (TopCat.ofHom g) ((K : Set (TopCat.of X))ᶜ) ((K₂ : Set (TopCat.of X))ᶜ) :=
    fun x hx ↦ (hKc₂ _).2 (hg x ((hKc x).1 hx))
  have hH' : ∀ s, ∀ x ∈ ((K₂ : Set (TopCat.of X))ᶜ), H (s, x) ∈ ((K₂ : Set (TopCat.of X))ᶜ) :=
    fun s x hx ↦ (hKc₂ _).2 ((hH s x).trans_lt ((hKc₂ _).1 hx))
  refine ⟨TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg') p α₂, ?_⟩
  rw [← h2]
  have hgK : MapsTo (TopCat.ofHom g) ((K₂ : Set (TopCat.of X))ᶜ) ((K₂ : Set (TopCat.of X))ᶜ) :=
    fun x hx ↦ by
      have := hH' 1 x hx
      rwa [H.apply_one] at this
  have h₄ := (TopPair.ofSubsetHomotopy (g₀ := 𝟙 (TopCat.of X)) (g₁ := TopCat.ofHom g)
    (B := ((K₂ : Set (TopCat.of X))ᶜ)) (B' := ((K₂ : Set (TopCat.of X))ᶜ)) H
      hH').congr_singularCohomologyMap intObj ℤ intObj p
  have h₅ := TopPair.ofSubsetMap_id (X := TopCat.of X) (B := ((K₂ : Set (TopCat.of X))ᶜ))
    (fun _ hx ↦ hx)
  have h₆ := TopPair.ofSubsetMap_comp (𝟙 (TopCat.of X)) (TopCat.ofHom g)
    (TopCat.mapsTo_id_compl_compacts h02) hg' hgK
  have h₇ := ConcreteCategory.congr_hom h₄ α₂
  rw [h₅, TopPair.singularCohomologyMap_id] at h₇
  refine (ConcreteCategory.congr_hom
    (o.singularCohomologyMap_comp_capFundamentalClassOn hn intObj h02 p q h) _).symm.trans
      (congrArg _ (Eq.trans ?_ h₇.symm))
  refine Eq.trans ?_ (congrArg (fun φ ↦ TopPair.singularCohomologyMap φ p α₂) h₆).symm
  rw [TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  rfl

/-- **Duality for manifolds with a collar**: for a part `A = {f < δ}` of the collar there is a class
`w ∈ Hₙ(X, A; ℤ)` that restricts to the generators of the local homology of the points outside `A`,
such that the homomorphisms `γ ↦ w ⌢ γ` are bijective. -/
theorem exists_dualityClass (o : HomologicalOrientation X E n) (hn : finrank ℝ E = n)
    (hδ₀ : 0 < δ) (hδ : δ < c.size) {A : Set X} (hA : ∀ x, x ∈ A ↔ c.dist x < δ) :
    ∃ w : PairHomology X A n, (∀ p q (h : p + q = n), Function.Bijective (capClass h w)) ∧
      ∀ x (hx : MapsTo (ContinuousMap.id X) A {x}ᶜ), pairPush (ContinuousMap.id X) hx n w =
        o.fundamentalClassOn hn isCompact_singleton := by
  let K : Compacts (TopCat.of X) := ⟨{x | δ ≤ c.dist x}, c.isCompact _ hδ₀⟩
  obtain rfl : A = (K : Set (TopCat.of X))ᶜ := by
    ext x
    rw [hA, mem_compl_iff]
    exact not_le.symm
  have h₀ (p q : ℕ) (h : p + q = n) : ⇑(capClass h (o.fundamentalClassOn hn K.isCompact)) =
      o.capFundamentalClassOn hn intObj K.isCompact p q h :=
    funext fun γ ↦ (o.capFundamentalClassOn_apply hn intObj K.isCompact p q h γ).symm
  refine ⟨o.fundamentalClassOn hn K.isCompact, fun p q h ↦ ?_, fun x hx ↦ ?_⟩
  · rw [h₀]
    constructor
    · refine injective_capFundamentalClassOn o hn intObj K (fun K' hK' ↦ ?_) p q h
      obtain ⟨t, ht₀, ht₁⟩ : ∃ t, 0 < t ∧ ∀ x ∈ K', t ≤ c.dist x := by
        rcases K'.eq_empty_or_nonempty with rfl | h0
        · exact ⟨1, one_pos, fun x hx ↦ absurd hx (notMem_empty x)⟩
        · obtain ⟨x, hx, hm⟩ := hK'.exists_isMinOn h0 c.continuous_dist.continuousOn
          exact ⟨c.dist x, c.dist_pos x, fun z hz ↦ hm hz⟩
      obtain ⟨g, H, hH, hg⟩ := c.exists_push_out hδ₀ hδ ht₀
      exact ⟨g, H, fun s x hx ↦ (hA _).2 ((hH s x).trans_lt ((hA x).1 hx)),
        fun x hx hx' ↦ (hg x ((hA x).1 hx)).not_ge (ht₁ _ hx')⟩
    · exact surjective_capFundamentalClassOn c o hn hδ₀ hδ K (fun _ ↦ Iff.rfl) p q h
  · have h1 : ({x} : Set X) ⊆ K := fun z hz ↦ not_not.1 fun hz' ↦ hx hz' hz
    have h2 := o.localHomologyRestriction_fundamentalClassOn_of_subset hn K.isCompact
      isCompact_singleton h1
    rwa [localHomologyRestriction_def] at h2

end TopComb.MiddleDimension
