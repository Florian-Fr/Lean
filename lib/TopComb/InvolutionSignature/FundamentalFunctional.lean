module

public import TopComb.InvolutionSignature.CutIndex
public import TopComb.InvolutionSignature.LocalDuality

@[expose] public section

/-!
# Evaluation on the fundamental class

For an oriented manifold `X` without boundary and a set `F` with compact complement,
`TopComb.InvolutionSignature.endFunctional` is the evaluation of `Hⁿ(X, F; k)` on the
fundamental class of `X` along the complement of `F`.

* `TopComb.InvolutionSignature.pairEval_pairPull`: naturality of the evaluation;
* `TopComb.InvolutionSignature.eq_zero_of_forall_endFunctional`: a class of an open set that is
  orthogonal to all classes with compact support in this set is zero;
* `TopComb.InvolutionSignature.endFunctional_pairPull`: invariance under orientation preserving
  maps;
* `TopComb.InvolutionSignature.Cut.quadIndex_eq`: the form of an orientation preserving involution
  and the form of an invariant part have the same index.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology HomologicalComplex Module
open TopologicalSpace
open TopComb.SimplexCochains TopComb.FramedManifolds

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y} {n : ℕ}

/-- The homomorphism `Hₙ(X, A; ℤ) → Hₙ(Y, B; ℤ)` of a map with `f(A) ⊆ B`. -/
def pairPush (f : C(X, Y)) (hf : MapsTo f A B) (n : ℕ) : PairHomology X A n ⟶ PairHomology Y B n :=
  TopPair.singularHomologyMap (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y)
    (TopCat.ofHom f) hf) intObj n

/-- The image of a relative cycle of `w` is a relative cycle of `f_*w`. -/
theorem isChainOf_push (f : C(X, Y)) (hf : MapsTo f A B) {w : PairHomology X A n}
    {s : (pairChains X A).X₂.X n} (hs : IsChainOf s w) :
    IsChainOf (X := Y) (A := B)
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) intObj).f n s)
      (pairPush f hf n w) := by
  obtain ⟨z, hz, rfl⟩ := hs
  let F := TopPair.singularChainComplexMap (TopPair.ofSubsetMap (X := TopCat.of X)
    (Y := TopCat.of Y) (TopCat.ofHom f) hf) intObj
  refine ⟨cyclesMap F n z, ?_, ?_⟩
  · have h₁ := TopPair.singularChainComplexπ_pair_naturality (TopPair.ofSubsetMap
      (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom f) hf) intObj
    rw [TopPair.ofSubsetMap_fst] at h₁
    have h₂ := ConcreteCategory.congr_hom (congrArg (fun G ↦ HomologicalComplex.Hom.f G n) h₁) s
    have h₃ := ConcreteCategory.congr_hom (cyclesMap_i F n) z
    refine Eq.trans h₂ ((congrArg (F.f n) hz).trans h₃.symm)
  · exact (ConcreteCategory.congr_hom (homologyπ_naturality F n) z).symm

/-- **Naturality of the evaluation**: `⟨f^*a, w⟩ = ⟨a, f_*w⟩`. -/
theorem pairEval_pairPull (f : C(X, Y)) (hf : MapsTo f A B) (w : PairHomology X A (n + 1))
    (a : PairH k Y B (n + 1)) :
    pairEval w (pairPull f hf (n + 1) a) = pairEval (pairPush f hf (n + 1) w) a := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of Y) a
  obtain ⟨s, hs⟩ := exists_isChainOf w
  refine (pairEval_eq (hφ.push (X := TopCat.of X) (TopCat.ofHom f) hf) hs).trans
    (Eq.trans ?_ (pairEval_eq hφ (isChainOf_push f hf hs)).symm)
  exact ConcreteCategory.congr_hom (chainValue_push (TopCat.ofHom f) φ) s

/-- The two orders of the product of a relative and an absolute class. -/
theorem leftCup_eq_cupPull {p q : ℕ} (h : p + q = n) (h' : q + p = n) (a : PairH k X A p)
    (y : AbsH k X q) :
    leftCup A h a y = ((-1 : ℤ) ^ (q * p)) • cupPull A (ContinuousMap.id X) h' a y := by
  have hu : (λ_ (𝟙_ (ModuleCat.{0} k))).inv ≫ (β_ (𝟙_ (ModuleCat.{0} k)) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{0} k))).inv := (leftUnitor_inv_braiding _).trans unitors_inv_equal.symm
  have h₁ := TopPair.singularCup_gradedComm (k := k) (TopPair.ofSubset (X := TopCat.of X) A) hu
    (braiding_leftUnitor (𝟙_ (ModuleCat.{0} k))) h' y a
  have h₂ := TopPair.pullbackCup_apply (M := ModuleCat.of k k)
    (TopPair.ofSubset (X := TopCat.of X) A) (TopCat.ofHom (ContinuousMap.id X)) h' a y
  have h₀ : absPull (ContinuousMap.id X) q y = y := absPull_id q _
  refine h₁.trans (congrArg (((-1 : ℤ) ^ (q * p)) • ·) (Eq.trans ?_ h₂.symm))
  exact congrArg (fun x ↦ (TopPair.ofSubset (X := TopCat.of X) A).singularCup k
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom q p n h' x a) h₀.symm

section Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space X] [ChartedSpace E X] (o : HomologicalOrientation X E (n + 1))
  (hn : finrank ℝ E = n + 1) {F G K : Set X}

/-- **The evaluation on the fundamental class**, for the classes of `X` relative to a subset with
compact complement. -/
def endFunctional (hF : IsCompact Fᶜ) : PairH k X F (n + 1) →ₗ[k] k :=
  pairEval (o.fundamentalClassOn hn hF) ∘ₗ res (compl_compl F).subset (n + 1)

/-- The evaluation of a class with support in the compact set `K`. -/
theorem endFunctional_res (hF : IsCompact Fᶜ) (hK : IsCompact K) (h : F ⊆ Kᶜ)
    (a : PairH k X Kᶜ (n + 1)) :
    endFunctional o hn hF (res h (n + 1) a) = pairEval (o.fundamentalClassOn hn hK) a := by
  have hKF : K ⊆ Fᶜ := subset_compl_comm.1 h
  have h₁ := pairEval_pairPull (ContinuousMap.id X) (mapsTo_id_of_subset
    (compl_subset_compl.2 hKF)) (o.fundamentalClassOn hn hF) a
  refine (congrArg (pairEval _) (res_res _ h _ a)).trans (h₁.trans ?_)
  have h₂ := o.localHomologyRestriction_fundamentalClassOn_of_subset hn hF hK hKF
  rw [localHomologyRestriction_def] at h₂
  exact congrArg (fun w ↦ pairEval w a) h₂

variable {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U] {ι : C(U, X)}

/-- The fundamental class along a compact subset of an open set. -/
theorem pairPush_fundamentalClassOn (hι : IsOpenEmbedding ι) (hK : IsCompact K)
    (hKι : K ⊆ range ι) (hK' : IsCompact (ι ⁻¹' K)) :
    pairPush ι (fun _ hx ↦ hx) (n + 1) ((o.comap hι).fundamentalClassOn hn hK') =
      o.fundamentalClassOn hn hK := by
  have h₁ := (o.comap hι).eq_localHomologyMap_fundamentalClassOn hn hι hK' rfl hK.isClosed hKι
    (γ := o.fundamentalClassOn hn hK) fun x hx ↦ by
      rw [o.localHomologyRestriction_fundamentalClassOn hn hK hx,
        ← o.localOrientationEquiv_comap_apply hι x, IsOpenEmbedding.coe_localOrientationEquiv]
  rw [localHomologyMap_def] at h₁
  exact h₁.symm

/-- **Nondegeneracy** of the product with the classes with compact support in an open set. -/
theorem eq_zero_of_forall_endFunctional {p q : ℕ} (h : q + p = n + 1) (hF : IsCompact Fᶜ)
    (hι : IsOpenEmbedding ι) (hFι : ∀ x, ι x ∉ F) {k : Type} [Field k] (κ : AbsH k U q)
    (hκ : ∀ (K : Compacts X) (_ : (K : Set X) ⊆ range ι) (hFK : F ⊆ (K : Set X)ᶜ)
        (a : PairH k X (K : Set X)ᶜ p),
      ∃ b : PairH k X (K : Set X)ᶜ (n + 1), pairPull ι (fun _ hx ↦ hx) (n + 1) b =
        cupPull (ι ⁻¹' (K : Set X)ᶜ) (ContinuousMap.id U) h (pairPull ι (fun _ hx ↦ hx) p a) κ ∧
          endFunctional o hn hF (res hFK (n + 1) b) = 0) : κ = 0 := by
  have h' : p + q = n + 1 := by omega
  refine eq_zero_of_forall_compact (o.comap hι) hn h' κ fun K a ↦ ?_
  obtain ⟨L, hL⟩ : ∃ L : Compacts X, (L : Set X) = ι '' K :=
    ⟨⟨_, K.isCompact.image ι.continuous⟩, rfl⟩
  have hKL : (K : Set U) = ι ⁻¹' L := by rw [hL, hι.injective.preimage_image]
  have hLι : (L : Set X) ⊆ range ι := hL ▸ image_subset_range _ _
  obtain ⟨S, hS⟩ := K
  subst hKL
  have hb := bijective_pairPull_of_isOpenEmbedding (k := k) hι L.isCompact.isClosed hLι
    (A := (ι ⁻¹' (L : Set X))ᶜ) (fun _ hx ↦ hx) (fun _ hx ↦ hx) p
  obtain ⟨a, rfl⟩ := hb.2 a
  have hFL : F ⊆ (L : Set X)ᶜ := fun x hx hxL ↦ by
    obtain ⟨y, rfl⟩ := hLι hxL
    exact hFι y hx
  obtain ⟨b, hb, hb'⟩ := hκ L hLι hFL a
  have h₁ : pairEval ((o.comap hι).fundamentalClassOn hn hS) (cupPull (ι ⁻¹' (L : Set X)ᶜ)
      (ContinuousMap.id U) h (pairPull ι (fun _ hx ↦ hx) p a) κ) = 0 := by
    rw [endFunctional_res o hn hF L.isCompact hFL, ← pairPush_fundamentalClassOn o hn hι
      L.isCompact hLι hS] at hb'
    have h₂ := (pairEval_pairPull ι (fun _ hx ↦ hx) _ b).trans hb'
    exact (congrArg _ hb.symm).trans h₂
  refine (congrArg _ (leftCup_eq_cupPull h' h _ κ)).trans ((map_zsmul _ _ _).trans ?_)
  exact (congrArg _ h₁).trans (smul_zero _)

/-- An open embedding that preserves the orientation preserves the values on the fundamental
class. -/
theorem endFunctional_pairPull {T : C(X, X)} (hT : IsOpenEmbedding T) (hF : IsCompact Fᶜ)
    (hTF : MapsTo T F F) (hs : T ⁻¹' F ⊆ F) (hsurj : Fᶜ ⊆ range T) (ho : o.comap hT = o)
    (a : PairH k X F (n + 1)) :
    endFunctional o hn hF (pairPull T hTF (n + 1) a) = endFunctional o hn hF a := by
  obtain ⟨K, rfl⟩ : ∃ K, F = Kᶜ := ⟨Fᶜ, (compl_compl F).symm⟩
  have hK : IsCompact K := (compl_compl K) ▸ hF
  have hKT : K ⊆ range T := (compl_compl K) ▸ hsurj
  have hS : T ⁻¹' K = K := by
    refine Subset.antisymm (fun x hx ↦ by_contra fun h ↦ hTF h hx) fun x hx ↦ by_contra fun h ↦ ?_
    exact hs h hx
  have key (S : Set X) (hSK : T ⁻¹' K = S) (hS' : IsCompact S) (h₁ : MapsTo T Sᶜ Kᶜ) :
      pairPush T h₁ (n + 1) (o.fundamentalClassOn hn hS') = o.fundamentalClassOn hn hK := by
    subst hSK
    have h₂ := pairPush_fundamentalClassOn o hn hT hK hKT hS'
    rw [ho] at h₂
    exact h₂
  have h₂ := key K hS hK hTF
  have h₃ (b : PairH k X Kᶜ (n + 1)) :
      endFunctional o hn hF b = pairEval (o.fundamentalClassOn hn hK) b := by
    rw [← endFunctional_res o hn hF hK subset_rfl, res_self]
  rw [h₃, h₃, pairEval_pairPull, h₂]

end Manifold

section CutTheorem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space X] [ChartedSpace E X] {j : ℕ}

/-- **The index of an involution on cut data**, for an oriented manifold: the form
`(x, y) ↦ ⟨x ⌣ T^*y, [X]⟩` on `Hᵐ(X, fin; ℝ)` and the form of the part have the same index. -/
theorem Cut.quadIndex_eq (c : Cut X) (o : HomologicalOrientation X E (n + 1))
    (hn : finrank ℝ E = n + 1) (h : (j + 1) + (j + 1) = n + 1) (hm : Even (j + 1))
    (hF : IsCompact c.finᶜ) (hT : IsOpenEmbedding c.T) (ho : o.comap hT = o)
    (hD : c.Detects ℝ (j + 1))
    [FiniteDimensional ℝ (PairH ℝ X c.fin (j + 1))]
    [FiniteDimensional ℝ (PairH ℝ c.part (trace c.part c.lowFin) (j + 1))] :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (c.totalForm h (endFunctional o hn hF))) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap (c.partForm h (endFunctional o hn hF))) := by
  let : ChartedSpace E c.core := (⟨c.core, c.isOpen_core⟩ : Opens X).instChartedSpace
  refine c.quadIndex_totalForm_eq h hm _ (fun a ↦ ?_) hD fun κ hκ ↦ ?_
  · refine endFunctional_pairPull o hn hT hF c.mapsTo_fin (fun x hx ↦ ?_) (fun x _ ↦ ?_) ho a
    · rw [← c.invol x]
      exact c.mapsTo_fin hx
    · exact ⟨c.T x, c.invol x⟩
  · refine eq_zero_of_forall_endFunctional o hn h hF (ι := inclMap c.core)
      c.isOpen_core.isOpenEmbedding_subtypeVal (fun x ↦ c.core_disj_fin x x.2) κ
      fun K hK hFK a ↦ ?_
    have hKc : (K : Set X) ⊆ c.core := hK.trans Subtype.range_val.subset
    obtain ⟨b, hb⟩ := (bijective_toOpen (k := ℝ) c.isOpen_core K.isCompact.isClosed.isOpen_compl
      ((compl_compl _).subset.trans hKc) (n + 1)).2
        (cupPull _ (ContinuousMap.id _) h (toOpen c.core _ _ a) κ)
    refine ⟨b, hb, ?_⟩
    have h₁ := hκ K hKc a
    rw [← hb, localValue_toOpen] at h₁
    exact h₁

end CutTheorem

end TopComb.InvolutionSignature
