module

public import TopComb.SerreGeneralGroups.ChartSystem
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Charts over singular simplices

Let `g : E → Y` be a map of topological spaces, `(E, A)` and `(F, D)` pairs and `σ : Δᵖ → Y`. A map
`H : Δᵖ × F → E` over `σ` that maps `Δᵖ × D` to `A` gives a chart `Δ[p] × S(F) → S(E)` over the
singular simplex `σ` (`TopComb.singularChart`), and so a homomorphism from the cochains of `(E, A)`
of filtration `p` to `H^q(F, D)`.

* `TopComb.valueClass_singularChart_comp`: naturality in the fibre;
* `TopComb.valueClass_singularChart_eq_of_homotopy`: the homomorphism depends only on the homotopy
  class of `H` over `σ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity Topology

namespace TopComb

/-- The standard topological `p`-simplex. -/
abbrev TopSimplex (p : ℕ) : Type := StdSimplex ℝ (Fin (p + 1))

/-- The affine map of a simplex of the simplicial set `Δ[p]`. -/
def affineMap {p n : ℕ} (α : (Δ[p] : SSet.{0}) _⦋n⦌) : C(TopSimplex n, TopSimplex p) :=
  ⟨StdSimplex.map (show ⦋n⦌ ⟶ ⦋p⦌ from stdSimplex.objEquiv α), by fun_prop⟩

/-- A singular simplex as a continuous map. -/
abbrev singularSimplex {X : TopCat.{0}} {n : ℕ} :
    (TopCat.toSSet.obj X) _⦋n⦌ ≃ C(TopSimplex n, X) := X.toSSetObjEquiv (op ⦋n⦌)

theorem singularSimplex_map {X : TopCat.{0}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (x : (TopCat.toSSet.obj X) _⦋n⦌) (t : TopSimplex m) :
    singularSimplex ((TopCat.toSSet.obj X).map f.op x) t = singularSimplex x (StdSimplex.map f t) :=
  rfl

theorem singularSimplex_toSSet_map {X Y : TopCat.{0}} (g : X ⟶ Y) {n : ℕ}
    (x : (TopCat.toSSet.obj X) _⦋n⦌) (t : TopSimplex n) :
    singularSimplex ((TopCat.toSSet.map g).app _ x) t = g (singularSimplex x t) := rfl

theorem mem_pairSub_toSSetPair {R : TopPair.{0}} {n : ℕ} {x : (TopCat.toSSet.obj R.fst) _⦋n⦌} :
    x ∈ (pairSub (TopPair.toSSetPair.obj R)).obj (op ⦋n⦌) ↔
      ∀ t, singularSimplex x t ∈ Set.range R.map := by
  refine mem_pairSub.trans ?_
  constructor
  · rintro ⟨a, rfl⟩ t
    exact ⟨singularSimplex (X := R.snd) a t, rfl⟩
  · intro h
    choose a ha using h
    have hR : IsEmbedding R.map := R.prop
    have hc : Continuous a := hR.continuous_iff.2 ((singularSimplex x).continuous.congr
      fun t ↦ (ha t).symm)
    refine ⟨(singularSimplex (X := R.snd)).symm ⟨a, hc⟩, singularSimplex.injective ?_⟩
    exact ContinuousMap.ext ha

/-- The map `Δ[p] × S(Z) → S(X)` of a map `Δᵖ × Z → X`. -/
def productSimplexMap {p : ℕ} {Z X : TopCat.{0}} (H : C(TopSimplex p × Z, X)) :
    (Δ[p] ⊗ TopCat.toSSet.obj Z : SSet.{0}) ⟶ TopCat.toSSet.obj X where
  app m := ↾fun z ↦ (X.toSSetObjEquiv m).symm ⟨fun t ↦ H (StdSimplex.map
    (show m.unop ⟶ ⦋p⦌ from stdSimplex.objEquiv z.1) t, Z.toSSetObjEquiv m z.2 t), by fun_prop⟩
  naturality m m' f := by
    ext z
    refine (X.toSSetObjEquiv m').injective (ContinuousMap.ext fun t ↦ ?_)
    change H (StdSimplex.map _ t, Z.toSSetObjEquiv m z.2 (StdSimplex.map f.unop t)) =
      H (StdSimplex.map _ (StdSimplex.map f.unop t), _)
    exact congrArg (fun s ↦ H (s, _)) (StdSimplex.map_map t f.unop
      (show m.unop ⟶ ⦋p⦌ from stdSimplex.objEquiv z.1)).symm

theorem singularSimplex_productSimplexMap {p n : ℕ} {Z X : TopCat.{0}} (H : C(TopSimplex p × Z, X))
    (z : (Δ[p] ⊗ TopCat.toSSet.obj Z : SSet.{0}) _⦋n⦌) (t : TopSimplex n) :
    singularSimplex ((productSimplexMap H).app _ z) t =
      H (affineMap z.1 t, singularSimplex z.2 t) := rfl

variable {R S : TopPair.{0}} {Y : TopCat.{0}} (g : S.fst ⟶ Y)

/-- **The chart of a map `Δᵖ × F → E`.** -/
def singularChart {p : ℕ} {σ : (TopCat.toSSet.obj Y) _⦋p⦌} (H : C(TopSimplex p × R.fst, S.fst))
    (h : ∀ s y, g (H (s, y)) = singularSimplex σ s)
    (hA : ∀ s a, H (s, R.map a) ∈ Set.range S.map) :
    SimplexChart (P := TopPair.toSSetPair.obj S) (TopPair.toSSetPair.obj R)
      (TopCat.toSSet.map g) σ where
  toHom := productSimplexMap H
  over _ _ := singularSimplex.injective (ContinuousMap.ext fun _ ↦ h _ _)
  mem n z hz := mem_pairSub_toSSetPair.2 fun t ↦ by
    obtain ⟨a, ha⟩ := mem_pairSub_toSSetPair.1 hz t
    have h' := congrArg (fun y ↦ H (affineMap z.1 t, y)) ha
    exact h' ▸ hA _ a

variable {k : Type} [CommRing k] {g} {p : ℕ} {σ : (TopCat.toSSet.obj Y) _⦋p⦌}

/-- **Naturality in the fibre.** -/
theorem valueClass_singularChart_comp {R' : TopPair.{0}} (f : R' ⟶ R)
    {H : C(TopSimplex p × R.fst, S.fst)} (h : ∀ s y, g (H (s, y)) = singularSimplex σ s)
    (hA : ∀ s a, H (s, R.map a) ∈ Set.range S.map) {H' : C(TopSimplex p × R'.fst, S.fst)}
    (h' : ∀ s y, g (H' (s, y)) = singularSimplex σ s)
    (hA' : ∀ s a, H' (s, R'.map a) ∈ Set.range S.map)
    (hf : ∀ s y, H' (s, y) = H (s, TopPair.Hom.fst f y)) {q n : ℕ} (hn : p + q = n)
    (x : filteredCochains (P := TopPair.toSSetPair.obj S) k (TopCat.toSSet.map g) 1 p n) :
    (singularChart g H' h' hA').valueClass hn x =
      relPullback k (TopPair.toSSetPair.map f) q ((singularChart g H h hA).valueClass hn x) := by
  refine Eq.trans ?_ (homologyMap_relClass (TopPair.toSSetPair.map f)
    ⟨_, (singularChart g H h hA).shuffleValue_pull_mem hn x.2⟩).symm
  refine congrArg (relClass k (TopPair.toSSetPair.obj R') q) (Subtype.ext ?_)
  refine Eq.trans ?_ (shuffleValue_comp hn (TopCat.toSSet.map (TopPair.Hom.fst f)) _)
  refine congrArg (shuffleValue p q n hn) (funext fun z ↦ congrArg x.1 ?_)
  exact singularSimplex.injective (ContinuousMap.ext fun t ↦ hf _ _)

/-! ### Homotopies -/

/-- The product of a pair with the unit interval. -/
def intervalProductPair (R : TopPair.{0}) : TopPair.{0} :=
  TopPair.of (X := TopCat.of (unitInterval × R.fst)) (A := TopCat.of (unitInterval × R.snd))
    (TopCat.ofHom ((ContinuousMap.id unitInterval).prodMap R.map.hom))
    (IsEmbedding.id.prodMap R.prop)

/-- The inclusion of a pair at a point of the unit interval. -/
def intervalProductIncl (R : TopPair.{0}) (s : unitInterval) : R ⟶ intervalProductPair R :=
  TopPair.ofHom (Y := intervalProductPair R)
    (TopCat.ofHom (⟨fun y ↦ (s, y), by fun_prop⟩ : C(R.fst, unitInterval × R.fst)))
    (TopCat.ofHom (⟨fun y ↦ (s, y), by fun_prop⟩ : C(R.snd, unitInterval × R.snd))) rfl

theorem singularCohomologyMap_intervalProductIncl (R : TopPair.{0}) (n : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (intervalProductIncl R 0) n = TopPair.singularCohomologyMap (intervalProductIncl R 1) n := by
  let H₁ : TopCat.Homotopy (TopPair.Hom.fst (intervalProductIncl R 0))
      (TopPair.Hom.fst (intervalProductIncl R 1)) :=
    { toFun := fun z : unitInterval × R.fst ↦ z
      continuous_toFun := continuous_id
      map_zero_left := fun f ↦ rfl
      map_one_left := fun f ↦ rfl }
  let H₂ : TopCat.Homotopy (TopPair.Hom.snd (intervalProductIncl R 0))
      (TopPair.Hom.snd (intervalProductIncl R 1)) :=
    { toFun := fun z : unitInterval × R.snd ↦ z
      continuous_toFun := continuous_id
      map_zero_left := fun f ↦ rfl
      map_one_left := fun f ↦ rfl }
  exact TopPair.Homotopy.congr_singularCohomologyMap ⟨H₁, H₂, TopCat.ext fun _ ↦ rfl⟩ _ _ _ n

/-- **Homotopy invariance.** Maps `Δᵖ × (F, D) → (E, A)` over `σ` that are homotopic over `σ` give
the same classes. -/
theorem valueClass_singularChart_eq_of_homotopy {H₀ H₁ : C(TopSimplex p × R.fst, S.fst)}
    (h₀ : ∀ s y, g (H₀ (s, y)) = singularSimplex σ s)
    (hA₀ : ∀ s a, H₀ (s, R.map a) ∈ Set.range S.map)
    (h₁ : ∀ s y, g (H₁ (s, y)) = singularSimplex σ s)
    (hA₁ : ∀ s a, H₁ (s, R.map a) ∈ Set.range S.map)
    (K : C(TopSimplex p × (unitInterval × R.fst), S.fst))
    (h : ∀ s y, g (K (s, y)) = singularSimplex σ s)
    (hA : ∀ s r a, K (s, r, R.map a) ∈ Set.range S.map) (hK₀ : ∀ s y, K (s, 0, y) = H₀ (s, y))
    (hK₁ : ∀ s y, K (s, 1, y) = H₁ (s, y)) {q n : ℕ} (hn : p + q = n)
    (x : filteredCochains (P := TopPair.toSSetPair.obj S) k (TopCat.toSSet.map g) 1 p n) :
    (singularChart g H₀ h₀ hA₀).valueClass hn x = (singularChart g H₁ h₁ hA₁).valueClass hn x := by
  rw [valueClass_singularChart_comp (intervalProductIncl R 0) (R := intervalProductPair R)
      (H := K) h (fun s a ↦ hA s a.1 a.2) h₀ hA₀ (fun s y ↦ (hK₀ s y).symm),
    valueClass_singularChart_comp (intervalProductIncl R 1) (R := intervalProductPair R) (H := K) h
      (fun s a ↦ hA s a.1 a.2) h₁ hA₁ (fun s y ↦ (hK₁ s y).symm)]
  exact ConcreteCategory.congr_hom (singularCohomologyMap_intervalProductIncl (k := k) R q) _

end TopComb
