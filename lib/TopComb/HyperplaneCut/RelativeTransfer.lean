module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback

@[expose] public section

/-!
# The transfer of a finite covering of pairs

Let `p : X̃ → X` be a covering map with finite fibres, `A ⊆ X` and `Ã = p⁻¹(A)`. The transfer of
singular chains, which sends a singular simplex to the sum of its lifts, maps the chains of `A` to
the chains of `Ã`. So it induces a map of relative chains and a transfer
`Hⁿ(X̃, Ã) → Hⁿ(X, A)`.

* `IsFinitePairCovering`: finite coverings of pairs.
* `coveringTransfer`, `IsFinitePairCovering.transfer`: the transfers in absolute and in relative
  cohomology; they commute with the maps `Hⁿ(X, A) → Hⁿ(X)` and with pullbacks along cartesian
  squares, and `coveringTransfer_map` is the formula `tr ∘ p^* = d` for a covering of degree `d`.
* `IsFinitePairCovering.transfer_singularCup`: the projection formula `tr(a ⌣ φ^* u) = tr a ⌣ u`.
* `IsFinitePairCovering.transfer_pullbackCup`: its form for a covering that is a pullback of a
  covering of another space, as it is used for Thom isomorphisms.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial HomologicalComplex TauCeti.TopCat

universe w v u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace TopComb.HyperplaneCut

/-! ### Chains -/

section Chains

variable {E B E' B' : TopCat.{w}} {p : E ⟶ B} {p' : E' ⟶ B'}

/-- In a cartesian square of coverings the lifts of a simplex are mapped bijectively to the lifts
of its image. -/
theorem bijOn_lifts (hp : IsCoveringMap p) (hp' : IsCoveringMap p') {g : E ⟶ E'} {f : B ⟶ B'}
    (h : g ≫ p' = p ≫ f) (hb : ∀ b, Set.BijOn g (p ⁻¹' {b}) (p' ⁻¹' {f b}))
    {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj B).obj n) :
    Set.BijOn ((TopCat.toSSet.map g).app n) ((TopCat.toSSet.map p).app n ⁻¹' {σ})
      ((TopCat.toSSet.map p').app n ⁻¹' {(TopCat.toSSet.map f).app n σ}) := by
  let x : SimplexCategory.toTop.{w}.obj n.unop := SimplexCategory.toTopInitialVertex _
  have h₁ := hp.bijOn_simplexMap_apply σ x
  have h₂ := hp'.bijOn_simplexMap_apply ((TopCat.toSSet.map f).app n σ) x
  have h₃ := hb (simplexMap σ x)
  have hm : Set.MapsTo ((TopCat.toSSet.map g).app n) ((TopCat.toSSet.map p).app n ⁻¹' {σ})
      ((TopCat.toSSet.map p').app n ⁻¹' {(TopCat.toSSet.map f).app n σ}) := by
    intro τ hτ
    have hτ' : (TopCat.toSSet.map p).app n τ = σ := hτ
    have := congrArg (fun φ ↦ (TopCat.toSSet.map φ).app n τ) h
    simp only [Functor.map_comp, NatTrans.comp_app_apply, hτ'] at this
    exact this
  have hv (τ : (TopCat.toSSet.obj E).obj n) :
      simplexMap ((TopCat.toSSet.map g).app n τ) x = g (simplexMap τ x) := by simp
  have hs : simplexMap ((TopCat.toSSet.map f).app n σ) x = f (simplexMap σ x) := by simp
  rw [hs] at h₂
  refine ⟨hm, fun τ hτ τ' hτ' he ↦ h₁.injOn hτ hτ' (h₃.injOn (h₁.mapsTo hτ) (h₁.mapsTo hτ') ?_),
    fun υ hυ ↦ ?_⟩
  · have := congrArg (fun τ ↦ simplexMap τ x) he
    simpa only [hv] using this
  · obtain ⟨e, he, he'⟩ := h₃.surjOn (h₂.mapsTo hυ)
    obtain ⟨τ, hτ, rfl⟩ := h₁.surjOn he
    exact ⟨τ, hτ, h₂.injOn (hm hτ) hυ ((hv τ).trans he')⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- The transfer of chains commutes with the maps of a cartesian square of coverings. -/
theorem singularTransfer_comp_chainComplexMap_of_bijOn (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (hp' : IsCoveringMap p')
    (hfin' : ∀ b, Finite ↥(p' ⁻¹' {b})) {g : E ⟶ E'} {f : B ⟶ B'} (h : g ≫ p' = p ≫ f)
    (hb : ∀ b, Set.BijOn g (p ⁻¹' {b}) (p' ⁻¹' {f b})) (R : C) :
    hp.singularTransfer hfin R ≫ SSet.chainComplexMap (TopCat.toSSet.map g) R =
      SSet.chainComplexMap (TopCat.toSSet.map f) R ≫ hp'.singularTransfer hfin' R := by
  ext n σ
  have hbij := bijOn_lifts hp hp' h hb σ
  simp only [HomologicalComplex.comp_f, IsCoveringMap.ιChainComplex_singularTransfer_f_assoc,
    Preadditive.sum_comp, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f_assoc,
    IsCoveringMap.ιChainComplex_singularTransfer_f]
  refine Finset.sum_nbij ((TopCat.toSSet.map g).app _) (fun τ hτ ↦ ?_) (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ ?_)
    (fun τ' hτ' ↦ ?_) fun _ _ ↦ rfl
  · simpa using hbij.mapsTo (by simpa using hτ)
  · exact hbij.injOn (by simpa using hτ₁) (by simpa using hτ₂) h
  · obtain ⟨τ, hτ, rfl⟩ := hbij.surjOn (by simpa using hτ')
    exact ⟨τ, by simpa using hτ, rfl⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] {R S T : C}

/-- The projection formula for chains: the Alexander–Whitney diagonal of the transfer of a simplex,
pushed forward in the second factor, is the transfer in the first factor. -/
theorem singularTransfer_comp_alexanderWhitneyDiagonal (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (a : T ⟶ R ⊗ S) :
    hp.singularTransfer hfin T ≫ E.alexanderWhitneyDiagonal a ≫
        (𝟙 ((TopCat.toSSet.obj E).chainComplex R) ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map p) S) =
      B.alexanderWhitneyDiagonal a ≫
        (hp.singularTransfer hfin R ⊗ₘ 𝟙 ((TopCat.toSSet.obj B).chainComplex S)) := by
  ext n σ
  simp only [HomologicalComplex.comp_f, IsCoveringMap.ιChainComplex_singularTransfer_f_assoc,
    Preadditive.sum_comp, TopCat.ιChainComplex_alexanderWhitneyDiagonal_f_assoc, Category.assoc]
  rw [← Preadditive.comp_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hf := hp.bijOn_toSSet_obj_map (SimplexCategory.subinterval 0 (k : ℕ) (by omega)).op σ
  simp only [tensorHom_eq_mapBifunctorMap, ι_tensorHom, tensorHom_comp_tensorHom_assoc,
    HomologicalComplex.id_f, Category.comp_id, SSet.ι_chainComplexMap_f,
    IsCoveringMap.ιChainComplex_singularTransfer_f]
  rw [sum_tensor, Preadditive.sum_comp]
  refine Finset.sum_nbij
    ((TopCat.toSSet.obj E).map (SimplexCategory.subinterval 0 (k : ℕ) (by omega)).op)
    (fun τ hτ ↦ ?_) (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ ?_) (fun τ' hτ' ↦ ?_) fun τ hτ ↦ ?_
  · simpa using hf.mapsTo (by simpa using hτ)
  · exact hf.injOn (by simpa using hτ₁) (by simpa using hτ₂) h
  · obtain ⟨τ, hτ, rfl⟩ := hf.surjOn (by simpa using hτ')
    exact ⟨τ, by simpa using hτ, rfl⟩
  · have hτ' : (TopCat.toSSet.map p).app _ τ = σ := by simpa using hτ
    rw [← hτ', NatTrans.naturality_apply]

end Chains

/-! ### Coverings of pairs -/

section Pairs

/-- A map of pairs `(X̃, Ã) → (X, A)` is a finite covering of pairs if both maps are coverings, the
fibres are finite and `Ã` contains the whole fibre over every point of `A`. -/
structure IsFinitePairCovering {P Q : TopPair.{w}} (φ : P ⟶ Q) : Prop where
  /-- The map of ambient spaces is a covering. -/
  fst : IsCoveringMap (TopPair.Hom.fst φ)
  /-- The fibres are finite. -/
  finite (b : Q.fst) : Finite ↥(TopPair.Hom.fst φ ⁻¹' {b})
  /-- The map of subspaces is a covering. -/
  snd : IsCoveringMap (TopPair.Hom.snd φ)
  /-- The fibres over the subspace are the fibres of the covering of subspaces. -/
  bijOn (b : Q.snd) : Set.BijOn P.map (TopPair.Hom.snd φ ⁻¹' {b})
    (TopPair.Hom.fst φ ⁻¹' {Q.map b})

namespace IsFinitePairCovering

variable {P Q : TopPair.{w}} {φ : P ⟶ Q} (hφ : IsFinitePairCovering φ)

include hφ in
theorem finite_snd (b : Q.snd) : Finite ↥(TopPair.Hom.snd φ ⁻¹' {b}) :=
  have := hφ.finite (Q.map b)
  Finite.of_equiv _ (Set.BijOn.equiv _ (hφ.bijOn b)).symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- The transfer of relative singular chains of a finite covering of pairs. -/
def chainTransfer (R : C) : Q.singularChainComplex R ⟶ P.singularChainComplex R :=
  (CokernelCofork.IsColimit.desc' (Q.isColimitCokernelCoforkSingularChainComplex R)
    (hφ.fst.singularTransfer hφ.finite R ≫ P.singularChainComplexπ R) (by
      have h := singularTransfer_comp_chainComplexMap_of_bijOn hφ.snd hφ.finite_snd hφ.fst
        hφ.finite (TopPair.Hom.w φ).symm hφ.bijOn R
      refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h.symm).trans <|
        (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
          (TopPair.chainComplexMap_comp_singularChainComplexπ P R)).trans comp_zero)).1

/-- The transfer of relative chains is induced by the transfer of chains. -/
theorem π_chainTransfer (R : C) :
    Q.singularChainComplexπ R ≫ hφ.chainTransfer R =
      hφ.fst.singularTransfer hφ.finite R ≫ P.singularChainComplexπ R :=
  (CokernelCofork.IsColimit.desc' (Q.isColimitCokernelCoforkSingularChainComplex R) _ _).2

/-- The transfer of relative chains commutes with the maps of a cartesian square of finite
coverings of pairs. -/
theorem chainTransfer_comp_singularChainComplexMap {P' Q' : TopPair.{w}} {φ' : P' ⟶ Q'}
    (hφ' : IsFinitePairCovering φ') {g : P ⟶ P'} {f : Q ⟶ Q'} (h : g ≫ φ' = φ ≫ f)
    (hb : ∀ b, Set.BijOn (TopPair.Hom.fst g) (TopPair.Hom.fst φ ⁻¹' {b})
      (TopPair.Hom.fst φ' ⁻¹' {TopPair.Hom.fst f b})) (R : C) :
    hφ.chainTransfer R ≫ TopPair.singularChainComplexMap g R =
      TopPair.singularChainComplexMap f R ≫ hφ'.chainTransfer R := by
  rw [← cancel_epi (Q.singularChainComplexπ R)]
  have h₁ := singularTransfer_comp_chainComplexMap_of_bijOn hφ.fst hφ.finite hφ'.fst hφ'.finite
    (congrArg TopPair.Hom.fst h) hb R
  have e₁ : Q.singularChainComplexπ R ≫ hφ.chainTransfer R ≫ TopPair.singularChainComplexMap g R =
      hφ.fst.singularTransfer hφ.finite R ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst g)) R ≫
          P'.singularChainComplexπ R :=
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (hφ.π_chainTransfer R)).trans <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·)
        (TopPair.singularChainComplexπ_pair_naturality g R).symm
  have e₂ : Q.singularChainComplexπ R ≫ TopPair.singularChainComplexMap f R ≫
      hφ'.chainTransfer R = SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) R ≫
        hφ'.fst.singularTransfer hφ'.finite R ≫ P'.singularChainComplexπ R :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (TopPair.singularChainComplexπ_pair_naturality f R).symm).trans <|
        (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) (hφ'.π_chainTransfer R)
  exact e₁.trans <| (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₁).trans <|
    (Category.assoc _ _ _).trans e₂.symm

variable [MonoidalCategory C] [MonoidalPreadditive C] {R S T : C}

/-- The projection formula for relative chains. -/
theorem chainTransfer_comp_rightAlexanderWhitneyDiagonal (a : T ⟶ R ⊗ S) :
    hφ.chainTransfer T ≫ P.rightAlexanderWhitneyDiagonal a ≫
        (𝟙 ((TopCat.toSSet.obj P.fst).chainComplex R) ⊗ₘ TopPair.singularChainComplexMap φ S) =
      Q.rightAlexanderWhitneyDiagonal a ≫
        (hφ.fst.singularTransfer hφ.finite R ⊗ₘ 𝟙 (Q.singularChainComplex S)) := by
  rw [← cancel_epi (Q.singularChainComplexπ T)]
  have h := singularTransfer_comp_alexanderWhitneyDiagonal hφ.fst hφ.finite a
  have hπ := TopPair.singularChainComplexπ_pair_naturality φ S
  have e₁ : ((TopCat.toSSet.obj P.fst).chainComplex R ◁ P.singularChainComplexπ S) ≫
      (𝟙 ((TopCat.toSSet.obj P.fst).chainComplex R) ⊗ₘ TopPair.singularChainComplexMap φ S) =
      (𝟙 ((TopCat.toSSet.obj P.fst).chainComplex R) ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst φ)) S) ≫
          ((TopCat.toSSet.obj P.fst).chainComplex R ◁ Q.singularChainComplexπ S) :=
    (whiskerLeft_comp_tensorHom _ _ _).trans <| (congrArg (_ ⊗ₘ ·) hπ.symm).trans
      (tensorHom_comp_whiskerLeft _ _ _).symm
  have e₂ : (hφ.fst.singularTransfer hφ.finite R ⊗ₘ
        𝟙 ((TopCat.toSSet.obj Q.fst).chainComplex S)) ≫
          ((TopCat.toSSet.obj P.fst).chainComplex R ◁ Q.singularChainComplexπ S) =
      ((TopCat.toSSet.obj Q.fst).chainComplex R ◁ Q.singularChainComplexπ S) ≫
        (hφ.fst.singularTransfer hφ.finite R ⊗ₘ 𝟙 (Q.singularChainComplex S)) :=
    (tensorHom_comp_whiskerLeft _ _ _).trans <| (congrArg (_ ⊗ₘ ·)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (whiskerLeft_comp_tensorHom _ _ _).symm
  refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (hφ.π_chainTransfer T)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
      (TopPair.singularChainComplexπ_rightAlexanderWhitneyDiagonal_assoc P a _)).trans <|
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁))).trans ?_
  refine Eq.trans ?_ (TopPair.singularChainComplexπ_rightAlexanderWhitneyDiagonal_assoc Q a _).symm
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) e₂).trans (Category.assoc _ _ _).symm)
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h).trans (Category.assoc _ _ _)

end IsFinitePairCovering

/-- A finite covering `p : E → B` is a finite covering of the pairs `(E, p⁻¹(A)) → (B, A)`. -/
theorem isFinitePairCovering_ofSubsetMap {E B : TopCat.{w}} {p : E ⟶ B} (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {A : Set B} {A' : Set E} (hA : ∀ x, x ∈ A' ↔ p x ∈ A) :
    IsFinitePairCovering (TopPair.ofSubsetMap p fun x hx ↦ (hA x).1 hx) := by
  obtain rfl : A' = p ⁻¹' A := Set.ext hA
  have hsnd : ⇑(TopPair.Hom.snd (TopPair.ofSubsetMap p fun x (hx : x ∈ p ⁻¹' A) ↦ hx)) =
      A.restrictPreimage p :=
    funext fun x ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ x)
  have hfst := TopPair.ofSubsetMap_fst p fun x (hx : x ∈ p ⁻¹' A) ↦ hx
  refine ⟨by rw [hfst]; exact hp, fun b ↦ by rw [hfst]; exact hfin b,
    by rw [hsnd]; exact hp.restrictPreimage A, fun b ↦ ?_⟩
  rw [hsnd, hfst]
  refine ⟨fun x hx ↦ congrArg Subtype.val (show A.restrictPreimage p x = b from hx),
    Subtype.val_injective.injOn, fun x hx ↦ ?_⟩
  have hx' : p x = b.1 := hx
  exact ⟨⟨x, show p x ∈ A from hx' ▸ b.2⟩, Subtype.ext hx', rfl⟩

end Pairs

/-! ### Cohomology -/

section Cohomology

variable {K : Type w} [CommRing K] (R M : ModuleCat.{w} K)

/-- The transfer `Hⁿ(E; M) → Hⁿ(B; M)` of a covering map with finite fibres. -/
def coveringTransfer {E B : TopCat.{w}} {p : E ⟶ B} (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) :
    E.singularCohomology R K M n ⟶ B.singularCohomology R K M n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor K M).map
    (hp.singularTransfer hfin R).op) n

/-- The transfer `Hⁿ(X̃, Ã; M) → Hⁿ(X, A; M)` of a finite covering of pairs. -/
def IsFinitePairCovering.transfer {P Q : TopPair.{w}} {φ : P ⟶ Q} (hφ : IsFinitePairCovering φ)
    (n : ℕ) : P.singularCohomology R K M n ⟶ Q.singularCohomology R K M n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor K M).map
    (hφ.chainTransfer R).op) n

/-- Equal composites of chain maps induce equal composites in cohomology. -/
private theorem homologyMap_comp_eq {X Y Y' Z : ChainComplex (ModuleCat.{w} K) ℕ} {a : X ⟶ Y}
    {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z} (h : a ≫ b = c ≫ d) (n : ℕ) :
    HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor K M).map b.op) n ≫
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor K M).map a.op) n =
      HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor K M).map d.op) n ≫
        HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor K M).map c.op) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h]

/-- The transfer commutes with the pullbacks of a cartesian square of finite coverings. -/
theorem coveringTransfer_naturality {E B E' B' : TopCat.{w}} {p : E ⟶ B} {p' : E' ⟶ B'}
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (hp' : IsCoveringMap p')
    (hfin' : ∀ b, Finite ↥(p' ⁻¹' {b})) {g : E ⟶ E'} {f : B ⟶ B'} (h : g ≫ p' = p ≫ f)
    (hb : ∀ b, Set.BijOn g (p ⁻¹' {b}) (p' ⁻¹' {f b})) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := K) (M := M) g n ≫
        coveringTransfer R M hp hfin n =
      coveringTransfer R M hp' hfin' n ≫ TopCat.singularCohomologyMap f n :=
  homologyMap_comp_eq M
    (singularTransfer_comp_chainComplexMap_of_bijOn hp hfin hp' hfin' h hb R) n

/-- The composite of the pullback along a covering with fibres of `d` points and the transfer is
multiplication by `d`. -/
theorem coveringTransfer_map {E B : TopCat.{w}} {p : E ⟶ B} (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) (n : ℕ)
    (x : B.singularCohomology R K M n) :
    coveringTransfer R M hp hfin n (TopCat.singularCohomologyMap p n x) = d • x := by
  let F := TauCeti.ChainComplex.linearYonedaFunctor K M ⋙
    HomologicalComplex.homologyFunctor _ _ n
  have h₁ := hp.singularTransfer_comp_chainComplexMap hfin R hd
  have h₂ : F.map (hp.singularTransfer hfin R ≫ SSet.chainComplexMap (TopCat.toSSet.map p) R).op =
      d • 𝟙 _ := by
    rw [h₁, show (d • 𝟙 ((TopCat.toSSet.obj B).chainComplex R)).op =
        d • (𝟙 ((TopCat.toSSet.obj B).chainComplex R)).op from map_nsmul (opHom _ _) _ _,
      Functor.map_nsmul, op_id, CategoryTheory.Functor.map_id]
  exact ConcreteCategory.congr_hom ((F.map_comp (SSet.chainComplexMap (TopCat.toSSet.map p) R).op
    (hp.singularTransfer hfin R).op).symm.trans h₂) x

open TauCeti.ChainComplex in
/-- The adjunction form of the naturality of cup products: if two diagonals `D : E ⟶ A ⊗ B` and
`D' : E' ⟶ A' ⊗ B'` are related by `e : E' ⟶ E`, `f : A' ⟶ A` and `g : B ⟶ B'`, then
`e^*(x ⌣ g^* u) = f^* x ⌣ u`. -/
private theorem homologyMap_cup_eq {A B E A' B' E' : ChainComplex (ModuleCat.{w} K) ℕ}
    {M N L : ModuleCat.{w} K} (D : E ⟶ HomologicalComplex.tensorObj A B)
    (D' : E' ⟶ HomologicalComplex.tensorObj A' B') (e : E' ⟶ E) (f : A' ⟶ A) (g : B ⟶ B')
    (hD : e ≫ D ≫ HomologicalComplex.tensorHom (𝟙 A) g =
      D' ≫ HomologicalComplex.tensorHom f (𝟙 B')) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (x : (A.linearYonedaObj K M).homology p) (u : (B'.linearYonedaObj K N).homology q) :
    HomologicalComplex.homologyMap (K := E.linearYonedaObj K L) (L := E'.linearYonedaObj K L)
        ((linearYonedaFunctor K L).map e.op) n (cup K D μ p q n h x
          (HomologicalComplex.homologyMap (K := B'.linearYonedaObj K N)
            (L := B.linearYonedaObj K N) ((linearYonedaFunctor K N).map g.op) q u)) =
      cup K D' μ p q n h (HomologicalComplex.homologyMap (K := A.linearYonedaObj K M)
        (L := A'.linearYonedaObj K M) ((linearYonedaFunctor K M).map f.op) p x) u := by
  have h₁ := cup_naturality (k := K) (D ≫ HomologicalComplex.tensorHom (𝟙 A) g) μ D (𝟙 E) (𝟙 A) g
    (Category.id_comp _) p q n h x u
  have h₂ := cup_naturality (k := K) (D' ≫ HomologicalComplex.tensorHom f (𝟙 B')) μ D' (𝟙 E') f
    (𝟙 B') (Category.id_comp _) p q n h x u
  have h₃ := cup_precomp (k := K) (D ≫ HomologicalComplex.tensorHom (𝟙 A) g) μ e p q n h x u
  rw [hD] at h₃
  have hid {X : ChainComplex (ModuleCat.{w} K) ℕ} {V : ModuleCat.{w} K} (i : ℕ)
      (y : (X.linearYonedaObj K V).homology i) :
      HomologicalComplex.homologyMap (K := X.linearYonedaObj K V) (L := X.linearYonedaObj K V)
        ((linearYonedaFunctor K V).map (𝟙 X).op) i y = y := by
    have : HomologicalComplex.homologyMap (K := X.linearYonedaObj K V)
        (L := X.linearYonedaObj K V) ((linearYonedaFunctor K V).map (𝟙 X).op) i = 𝟙 _ := by
      rw [op_id, CategoryTheory.Functor.map_id]
      exact HomologicalComplex.homologyMap_id _ _
    rw [this, ConcreteCategory.id_apply]
  rw [hid, hid] at h₁ h₂
  rw [h₁, h₂, h₃]

variable {P Q : TopPair.{w}} {φ : P ⟶ Q} (hφ : IsFinitePairCovering φ)

/-- The transfer of a covering of pairs is compatible with the maps to absolute cohomology. -/
theorem IsFinitePairCovering.singularCohomologyπ_transfer (n : ℕ)
    (x : P.singularCohomology R K M n) :
    Q.singularCohomologyπ R K M n (hφ.transfer R M n x) =
      coveringTransfer R M hφ.fst hφ.finite n (P.singularCohomologyπ R K M n x) := by
  have h := ConcreteCategory.congr_hom (homologyMap_comp_eq M (hφ.π_chainTransfer R) n) x
  rw [TopPair.singularCohomologyπ, TopPair.singularCohomologyπ,
    TopPair.singularCochainComplexShortComplex_f_eq,
    TopPair.singularCochainComplexShortComplex_f_eq]
  exact h

/-- The transfer commutes with the pullbacks of a cartesian square of finite coverings of
pairs. -/
theorem IsFinitePairCovering.transfer_naturality {P' Q' : TopPair.{w}} {φ' : P' ⟶ Q'}
    (hφ' : IsFinitePairCovering φ') {g : P ⟶ P'} {f : Q ⟶ Q'} (h : g ≫ φ' = φ ≫ f)
    (hb : ∀ b, Set.BijOn (TopPair.Hom.fst g) (TopPair.Hom.fst φ ⁻¹' {b})
      (TopPair.Hom.fst φ' ⁻¹' {TopPair.Hom.fst f b})) (n : ℕ)
    (x : P'.singularCohomology R K M n) :
    hφ.transfer R M n (TopPair.singularCohomologyMap g n x) =
      TopPair.singularCohomologyMap f n (hφ'.transfer R M n x) :=
  ConcreteCategory.congr_hom (homologyMap_comp_eq M
    (hφ.chainTransfer_comp_singularChainComplexMap hφ' h hb R) n) x

variable {R M}

/-- **The projection formula**: `tr(a ⌣ φ^* u) = tr(a) ⌣ u` for a finite covering of pairs `φ`, an
absolute class `a` of the total space and a relative class `u` of the base. -/
theorem IsFinitePairCovering.transfer_singularCup {S T N L : ModuleCat.{w} K} (a : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) (x : P.fst.singularCohomology R K M p)
    (u : Q.singularCohomology S K N q) :
    hφ.transfer T L n (P.singularCup K a μ p q n h x (TopPair.singularCohomologyMap φ q u)) =
      Q.singularCup K a μ p q n h (coveringTransfer R M hφ.fst hφ.finite p x) u := by
  have e₁ := TopPair.singularCup_def (k := K) P a μ p q n h
  have e₂ := TopPair.singularCup_def (k := K) Q a μ p q n h
  refine (congrArg (hφ.transfer T L n) (LinearMap.congr_fun₂ e₁ x _)).trans <|
    Eq.trans ?_ (LinearMap.congr_fun₂ e₂ _ u).symm
  exact homologyMap_cup_eq _ _ _ _ _ (hφ.chainTransfer_comp_rightAlexanderWhitneyDiagonal a)
    μ p q n h x u

/-- **Transfer and products with a relative class.** Let `φ : P → Q` be a finite covering of pairs
that is the pullback of a finite covering `q : Z̃ → Z` along `g : Q → Z`, with projection
`g' : P → Z̃`. Then `tr(g'^* a ⌣ φ^* u) = g^*(tr a) ⌣ u`. -/
theorem IsFinitePairCovering.transfer_pullbackCup {Z' Z : TopCat.{w}} {q : Z' ⟶ Z}
    (hq : IsCoveringMap q) (hfin : ∀ b, Finite ↥(q ⁻¹' {b})) {g' : P.fst ⟶ Z'} {g : Q.fst ⟶ Z}
    (h : g' ≫ q = TopPair.Hom.fst φ ≫ g)
    (hb : ∀ b, Set.BijOn g' (TopPair.Hom.fst φ ⁻¹' {b}) (q ⁻¹' {g b})) {n p m : ℕ} (hm : p + n = m)
    (u : Q.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : Z'.singularCohomology (ModuleCat.of K K) K M p) :
    hφ.transfer (ModuleCat.of K K) M m
        (P.pullbackCup M g' n p m hm (TopPair.singularCohomologyMap φ n u) a) =
      Q.pullbackCup M g n p m hm u (coveringTransfer (ModuleCat.of K K) M hq hfin p a) := by
  rw [TopPair.pullbackCup_apply, TopPair.pullbackCup_apply]
  refine (hφ.transfer_singularCup _ _ p n m hm _ u).trans ?_
  exact congrArg (fun x ↦ Q.singularCup K _ _ p n m hm x u) (ConcreteCategory.congr_hom
    (coveringTransfer_naturality (ModuleCat.of K K) M hφ.fst hφ.finite hq hfin h hb p) a)

end Cohomology

end TopComb.HyperplaneCut
