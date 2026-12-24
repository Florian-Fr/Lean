module

public import TopComb.Cohomology.AnnihilatorLocalization.SimplexCochains
public import TopComb.SerreGeneralGroups.CupProducts
public import TopComb.SerreSecondPageNatural.FilteredProducts

/-!
# Products on the second page

Let `g₁`, `g₂` be maps over the base `B` that define products of cochains of pairs `(E₁, Z₁)`,
`(E₂, Z₂)` with values in the cochains of `(E₃, Z₃)`, and let `f₁`, `f₂` be corresponding maps of
the fibres (`TopComb.PairProduct`).

* `TopComb.SimplexChart.valueClass_filteredProduct`: for `x ∈ F^p` of degree `p + q` and
  `y ∈ F^{p'}` of degree `p' + q'` the class of `x · y` for a chart over a `(p + p')`-simplex `σ` is
  `(-1)^{q p'}` times the product of the class of `x` over the front `p`-face of `σ` and the class
  of `y` over the back `p'`-face of `σ`.
* `TopComb.ChartSystem.moduleSecondPageEquiv_pageProduct`: for trivial action on the cohomology of
  the fibres, the products on the second page correspond to `(-1)^{q p'}` times the cup product
  `Hᵖ(B; H^q(Y₁, D₁)) × H^{p'}(B; H^{q'}(Y₂, D₂)) → H^{p + p'}(B; H^{q + q'}(Y₃, D₃))` for the
  pairing `H^q(Y₁, D₁) ⊗ H^{q'}(Y₂, D₂) → H^{q + q'}(Y₃, D₃)` of the coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### The classes of products for charts -/

section Charts

variable {P₁ P₂ P₃ Q₁ Q₂ Q₃ : SSetPair.{0}} {B : SSet.{0}} {π₁ : P₁.right ⟶ B} {π₂ : P₂.right ⟶ B}
  {π₃ : P₃.right ⟶ B} {m : PairProduct P₁ P₂ P₃} (hm : m.IsOver π₁ π₂ π₃)
  {p p' R : ℕ} {σ : B _⦋R⦌} {σ₁ : B _⦋p⦌} {σ₂ : B _⦋p'⦌}

omit [CommRing k] in
/-- The map given by a face of a simplex `v` is the restriction of the map given by `v`. -/
theorem yonedaEquiv_symm_map_app {K : SSet.{0}} {q Q n : ℕ} (g : ⦋q⦌ ⟶ ⦋Q⦌) (v : K _⦋Q⦌)
    (z : (Δ[q] : SSet.{0}) _⦋n⦌) : (SSet.yonedaEquiv.symm (K.map g.op v)).app _ z =
      (SSet.yonedaEquiv.symm v).app _ ((SSet.stdSimplex.map g).app _ z) := by
  rw [yonedaEquiv_symm_app_eq, yonedaEquiv_symm_app_eq]
  exact map_map_eq_map rfl v

namespace SimplexChart

/-- The chart `T₃` over a `(p + p')`-simplex restricts to the charts `T₁` over the front `p`-face
and `T₂` over the back `p'`-face: `g₁ ∘ T₃ = T₁ ∘ (id × f₁)` on the front face and
`g₂ ∘ T₃ = T₂ ∘ (id × f₂)` on the back face. -/
structure IsProduct (m : PairProduct P₁ P₂ P₃) (f : PairProduct Q₁ Q₂ Q₃) (hR : p + p' = R)
    (T₃ : SimplexChart Q₃ π₃ σ) (T₁ : SimplexChart Q₁ π₁ σ₁) (T₂ : SimplexChart Q₂ π₂ σ₂) :
    Prop where
  front : frontMap p R (by omega) ▷ Q₃.right ≫ T₃.toHom ≫ m.fst = Δ[p] ◁ f.fst ≫ T₁.toHom
  back : backMap p p' R hR.le ▷ Q₃.right ≫ T₃.toHom ≫ m.snd = Δ[p'] ◁ f.snd ≫ T₂.toHom

variable {f : PairProduct Q₁ Q₂ Q₃} {hR : p + p' = R} {T₃ : SimplexChart Q₃ π₃ σ}
  {T₁ : SimplexChart Q₁ π₁ σ₁} {T₂ : SimplexChart Q₂ π₂ σ₂} (hT : IsProduct m f hR T₃ T₁ T₂)

include hm hT

/-- **The shuffle product of a product of cochains** `x ∈ F^p` and `y ∈ F^{p'}`. -/
theorem shuffleValue_pull_cochain {q q' Q n n' N : ℕ} (hn : p + q = n) (hn' : p' + q' = n')
    (hQ : q + q' = Q) (hN : n + n' = N) (hN' : R + Q = N) {x : P₁.right _⦋n⦌ → k}
    (hx : VanishesOn (stageSub π₁ p) x) {y : P₂.right _⦋n'⦌ → k}
    (hy : VanishesOn (stageSub π₂ p') y) :
    shuffleValue R Q N hN' (T₃.pull (m.cochain hN x y)) = (-1 : ℤ) ^ (q * p') •
      f.cochain hQ (shuffleValue p q n hn (T₁.pull x)) (shuffleValue p' q' n' hn' (T₂.pull y)) := by
  funext v
  let F : (Δ[R] ⊗ Δ[Q] : SSet.{0}) ⟶ P₃.right := Δ[R] ◁ SSet.yonedaEquiv.symm v ≫ T₃.toHom
  have hF (n : ℕ) (z : (Δ[R] ⊗ Δ[Q] : SSet.{0}) _⦋n⦌) :
      π₃.app _ (F.app _ z) = (SSet.yonedaEquiv.symm σ).app _ z.1 := T₃.over n _
  let a : (Δ[R] ⊗ Δ[Q] : SSet.{0}) _⦋n⦌ → k := x ∘ (F ≫ m.fst).app _
  let b : (Δ[R] ⊗ Δ[Q] : SSet.{0}) _⦋n'⦌ → k := y ∘ (F ≫ m.snd).app _
  have h₁ : T₃.pull (m.cochain hN x y) ∘ (Δ[R] ◁ SSet.yonedaEquiv.symm v).app (op ⦋N⦌) =
      faceProduct n n' N hN a b := by
    funext z
    refine congrArg₂ (fun s t ↦ x (m.fst.app _ s) * y (m.snd.app _ t)) ?_ ?_
    · exact simplexFront_app F n (by omega) z
    · exact (NatTrans.naturality_apply F (SimplexCategory.subinterval n n' hN.le).op z).symm
  refine (congrArg (shuffleSum R Q N hN') h₁).trans ?_
  refine (shuffleSum_faceProduct n hn hn' hR hQ hN hN' a b (fun z _ hz ↦ ?_)
    (fun z hz ↦ ?_)).trans (congrArg ((-1 : ℤ) ^ (q * p') • ·) (congrArg₂ (· * ·) ?_ ?_))
  · refine hx _ (mem_stageSub.2 (Or.inl ?_))
    refine (congrArg (· ∈ (B.skeleton p).obj (op ⦋n⦌)) ?_).mp (yonedaEquiv_symm_mem_skeleton σ hz)
    rw [← hF, ← hm.fst_comp]
    rfl
  · refine hy _ (mem_stageSub.2 (Or.inl ?_))
    refine (congrArg (· ∈ (B.skeleton p').obj (op ⦋n'⦌)) ?_).mp
      (yonedaEquiv_symm_mem_skeleton σ hz)
    rw [← hF, ← hm.snd_comp]
    rfl
  · refine congrArg (shuffleSum p q n hn) (funext fun z ↦ congrArg x ?_)
    let v₁ : Q₃.right _⦋q⦌ := simplexFront q (by omega) v
    let w : (Δ[p] ⊗ Q₃.right : SSet.{0}) _⦋n⦌ := (z.1, (SSet.yonedaEquiv.symm v₁).app _ z.2)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hT.front (op ⦋n⦌)) w
    refine Eq.trans ?_ (h₂.trans (congrArg (T₁.toHom.app (op ⦋n⦌)) (Prod.ext rfl ?_)))
    · exact congrArg (fun s ↦ m.fst.app _ (T₃.toHom.app (op ⦋n⦌)
        ((frontMap p R (by omega)).app _ z.1, s))) (yonedaEquiv_symm_map_app _ v z.2).symm
    · exact congrArg (fun g : Δ[q] ⟶ Q₁.right ↦ g.app _ z.2)
        (yonedaEquiv_symm_comp v₁ f.fst)
  · refine congrArg (shuffleSum p' q' n' hn') (funext fun z ↦ congrArg y ?_)
    let v₂ : Q₃.right _⦋q'⦌ := simplexBack q q' hQ.le v
    let w : (Δ[p'] ⊗ Q₃.right : SSet.{0}) _⦋n'⦌ := (z.1, (SSet.yonedaEquiv.symm v₂).app _ z.2)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hT.back (op ⦋n'⦌)) w
    refine Eq.trans ?_ (h₂.trans (congrArg (T₂.toHom.app (op ⦋n'⦌)) (Prod.ext rfl ?_)))
    · exact congrArg (fun s ↦ m.snd.app _ (T₃.toHom.app (op ⦋n'⦌)
        ((backMap p p' R hR.le).app _ z.1, s))) (yonedaEquiv_symm_map_app _ v z.2).symm
    · exact congrArg (fun g : Δ[q'] ⟶ Q₂.right ↦ g.app _ z.2)
        (yonedaEquiv_symm_comp v₂ f.snd)

/-- **The class of a product.** For `x ∈ F^p` of degree `p + q` and `y ∈ F^{p'}` of degree
`p' + q'` the class of `x · y` for the chart `T₃` over a `(p + p')`-simplex is `(-1)^{q p'}` times
the product of the class of `x` for the chart `T₁` over the front face and the class of `y` for the
chart `T₂` over the back face. -/
theorem valueClass_filteredProduct {q q' Q n n' N : ℕ} (hn : p + q = n) (hn' : p' + q' = n')
    (hQ : q + q' = Q) (hN : n + n' = N) (hN' : R + Q = N) (x : filteredCochains k π₁ 1 p n)
    (y : filteredCochains k π₂ 1 p' n') :
    T₃.valueClass hN' (PairProduct.filteredProduct hm 1 hR hN x y) = (-1 : ℤ) ^ (q * p') •
      f.relProduct hQ (T₁.valueClass hn x) (T₂.valueClass hn' y) := by
  rw [valueClass_apply, valueClass_apply, valueClass_apply, PairProduct.relProduct_relClass,
    ← map_zsmul]
  exact congrArg _ (Subtype.ext (shuffleValue_pull_cochain hm hT hn hn' hQ hN hN' x.2.1 y.2.1))

end SimplexChart

end Charts

/-! ### Cup products with coefficients by functions on simplices -/

section Cup

variable {Y : TopCat.{0}} {M N L : ModuleCat.{0} k} {p q n : ℕ}

/-- The product of functions on simplices with values in modules, for a pairing `M ⊗ N → L`, by
front and back faces. -/
def moduleProduct {B : SSet.{0}} (μ : M ⊗ N ⟶ L) (h : p + q = n) (a : B _⦋p⦌ → M)
    (b : B _⦋q⦌ → N) : B _⦋n⦌ → L := fun σ ↦
  μ (a (simplexFront p (by omega) σ) ⊗ₜ[k] b (simplexBack p q h.le σ))

theorem isNormalizedValue_moduleProduct {B : SSet.{0}} (μ : M ⊗ N ⟶ L) (h : p + q = n)
    {a : B _⦋p⦌ → M} (ha : IsNormalizedValue a) {b : B _⦋q⦌ → N} (hb : IsNormalizedValue b) :
    IsNormalizedValue (moduleProduct μ h a b) := by
  intro σ hσ
  rcases simplexFront_or_simplexBack_mem_skeleton (p := p) (p' := q) h.ge h
    (mem_skeleton_of_degenerate hσ) with h₁ | h₁
  · rw [moduleProduct, ha _ (degenerate_of_mem_skeleton h₁), TensorProduct.zero_tmul, map_zero]
  · rw [moduleProduct, hb _ (degenerate_of_mem_skeleton h₁), TensorProduct.tmul_zero, map_zero]

theorem moduleValues_cupCochain (μ : M ⊗ N ⟶ L) (h : p + q = n)
    (x : (moduleCochains (TopCat.toSSet.obj Y) M).X p)
    (y : (moduleCochains (TopCat.toSSet.obj Y) N).X q) :
    moduleValues (TopCat.toSSet.obj Y) L n (TauCeti.ChainComplex.cupCochain k
        (Y.alexanderWhitneyDiagonal (λ_ kk).inv) μ p q n h x y) =
      moduleProduct μ h (moduleValues _ M p x) (moduleValues _ N q y) := by
  refine (moduleValues_eq _).trans (Eq.trans ?_
    (congrArg₂ (moduleProduct μ h) (moduleValues_eq x) (moduleValues_eq y)).symm)
  exact funext fun σ ↦ SimplexCochains.values_cupCochain μ h x y σ

theorem exists_moduleProduct_eq (μ : M ⊗ N ⟶ L) (h : p + q = n)
    (a : normalizedCocycles (TopCat.toSSet.obj Y) M p)
    (b : normalizedCocycles (TopCat.toSSet.obj Y) N q) :
    ∃ hc : moduleProduct μ h a.1 b.1 ∈ normalizedCocycles (TopCat.toSSet.obj Y) L n,
      Y.singularCup k (λ_ kk).inv μ p q n h (normalizedClass _ M p a) (normalizedClass _ N q b) =
        normalizedClass _ L n ⟨_, hc⟩ := by
  let K := moduleCochains (TopCat.toSSet.obj Y) M
  let K' := moduleCochains (TopCat.toSSet.obj Y) N
  let K'' := moduleCochains (TopCat.toSSet.obj Y) L
  let x : K.X p := (moduleValues _ M p).symm a.1
  let y : K'.X q := (moduleValues _ N q).symm b.1
  let C : K''.cycles n := TauCeti.ChainComplex.cupCycles k
    (Y.alexanderWhitneyDiagonal (λ_ kk).inv) μ p q n h
      (K.moduleCatCyclesMk x (p + 1) (CochainComplex.next ℕ p) (d_moduleValues_symm a.2.2))
      (K'.moduleCatCyclesMk y (q + 1) (CochainComplex.next ℕ q) (d_moduleValues_symm b.2.2))
  have hC : K''.iCycles n C = TauCeti.ChainComplex.cupCochain k
      (Y.alexanderWhitneyDiagonal (λ_ kk).inv) μ p q n h x y :=
    (TauCeti.ChainComplex.iCycles_cupCycles _ _ _ _ _ _ _ _).trans
      (congrArg₂ (fun v w ↦ TauCeti.ChainComplex.cupCochain k
        (Y.alexanderWhitneyDiagonal (λ_ kk).inv) μ p q n h v w)
          (iCycles_moduleCatCyclesMk _ _ _ _ _ _) (iCycles_moduleCatCyclesMk _ _ _ _ _ _))
  have hv : moduleValues _ L n (K''.iCycles n C) = moduleProduct μ h a.1 b.1 := by
    rw [hC]
    refine (moduleValues_cupCochain μ h x y).trans ?_
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hd : K''.d n (n + 1) (K''.iCycles n C) = 0 :=
    ConcreteCategory.congr_hom (K''.iCycles_d n (n + 1)) C
  refine ⟨⟨isNormalizedValue_moduleProduct μ h a.2.1 b.2.1, ?_⟩, ?_⟩
  · rw [← hv, ← moduleValues_d]
    exact (congrArg _ hd).trans (map_zero _)
  · refine (TopCat.singularCup_homologyπ Y k _ μ p q n h _ _).trans ?_
    refine (homologyπ_eq_kerClass C hd).trans (kerClass_congr ?_ _)
    exact (moduleValues _ L n).injective (hv.trans (LinearEquiv.apply_symm_apply _ _).symm)

/-- The product of normalized cocycles with values in modules. -/
def cocycleCup (μ : M ⊗ N ⟶ L) (h : p + q = n)
    (a : normalizedCocycles (TopCat.toSSet.obj Y) M p)
    (b : normalizedCocycles (TopCat.toSSet.obj Y) N q) :
    normalizedCocycles (TopCat.toSSet.obj Y) L n :=
  ⟨moduleProduct μ h a.1 b.1, (exists_moduleProduct_eq μ h a b).choose⟩

/-- **The cup product** `Hᵖ(Y; M) × H^q(Y; N) → Hⁿ(Y; L)` for a pairing `μ : M ⊗ N → L`: the product
of the classes of the normalized cocycles `a` and `b` is the class of the function
`σ ↦ μ (a (front face of σ) ⊗ b (back face of σ))`. -/
theorem singularCup_normalizedClass (μ : M ⊗ N ⟶ L) (h : p + q = n)
    (a : normalizedCocycles (TopCat.toSSet.obj Y) M p)
    (b : normalizedCocycles (TopCat.toSSet.obj Y) N q) :
    Y.singularCup k (λ_ kk).inv μ p q n h (normalizedClass _ M p a) (normalizedClass _ N q b) =
      normalizedClass _ L n (cocycleCup μ h a b) :=
  (exists_moduleProduct_eq μ h a b).choose_spec

end Cup

/-! ### Products on the second page for trivial action -/

section SecondPage

variable {P₁ P₂ P₃ Q₁ Q₂ Q₃ : SSetPair.{0}}

namespace PairProduct

/-- The pairing `H^q(Y₁, D₁) ⊗ H^{q'}(Y₂, D₂) → H^{q + q'}(Y₃, D₃)` given by the product in
cohomology. -/
def coefficientPairing (f : PairProduct Q₁ Q₂ Q₃) (k : Type) [CommRing k] {q q' Q : ℕ}
    (hQ : q + q' = Q) : (relCochains k Q₁).homology q ⊗ (relCochains k Q₂).homology q' ⟶
      (relCochains k Q₃).homology Q :=
  ModuleCat.ofHom (TensorProduct.lift (f.relProduct hQ))

theorem coefficientPairing_tmul (f : PairProduct Q₁ Q₂ Q₃) {q q' Q : ℕ} (hQ : q + q' = Q)
    (u : (relCochains k Q₁).homology q) (v : (relCochains k Q₂).homology q') :
    f.coefficientPairing k hQ (u ⊗ₜ[k] v) = f.relProduct hQ u v :=
  TensorProduct.lift.tmul (f' := f.relProduct hQ) u v

end PairProduct

namespace ChartSystem

variable {B : SSet.{0}} {π₁ : P₁.right ⟶ B} {π₂ : P₂.right ⟶ B} {π₃ : P₃.right ⟶ B}
  {G₁ G₂ G₃ : Type} {act₁ : G₁ → (Q₁ ⟶ Q₁)} {act₂ : G₂ → (Q₂ ⟶ Q₂)} {act₃ : G₃ → (Q₃ ⟶ Q₃)}

/-- Two chart systems are compatible with the products: for every chart `T₃` of the third system
there are charts `T₁` and `T₂` over the same simplex with `g₁ ∘ T₃ = T₁ ∘ (id × f₁)` and
`g₂ ∘ T₃ = T₂ ∘ (id × f₂)`. -/
structure IsProduct (m : PairProduct P₁ P₂ P₃) (f : PairProduct Q₁ Q₂ Q₃)
    (S₁ : ChartSystem k π₁ act₁) (S₂ : ChartSystem k π₂ act₂) (S₃ : ChartSystem k π₃ act₃) :
    Prop where
  fst : ∀ {R : ℕ} (e : S₃.total _⦋R⦌), ∃ e₁ : S₁.total _⦋R⦌,
    S₁.proj.app _ e₁ = S₃.proj.app _ e ∧
      (S₃.chart e).toHom ≫ m.fst = Δ[R] ◁ f.fst ≫ (S₁.chart e₁).toHom
  snd : ∀ {R : ℕ} (e : S₃.total _⦋R⦌), ∃ e₂ : S₂.total _⦋R⦌,
    S₂.proj.app _ e₂ = S₃.proj.app _ e ∧
      (S₃.chart e).toHom ≫ m.snd = Δ[R] ◁ f.snd ≫ (S₂.chart e₂).toHom

variable {m : PairProduct P₁ P₂ P₃} {f : PairProduct Q₁ Q₂ Q₃} {S₁ : ChartSystem k π₁ act₁}
  {S₂ : ChartSystem k π₂ act₂} {S₃ : ChartSystem k π₃ act₃} (hS : IsProduct m f S₁ S₂ S₃)
  (hm : m.IsOver π₁ π₂ π₃)

include hS hm

/-- **The classes of a product**, as functions on the simplices of the base, for trivial action on
the cohomology of the fibres. -/
theorem valueFunction_filteredProduct {p p' R q q' Q n n' N : ℕ} (hR : p + p' = R)
    (hn : p + q = n) (hn' : p' + q' = n') (hQ : q + q' = Q) (hN : n + n' = N) (hN' : R + Q = N)
    (h₁ : invariants act₁ k q = ⊤) (h₂ : invariants act₂ k q' = ⊤)
    (x : filteredCochains k π₁ 1 p n) (y : filteredCochains k π₂ 1 p' n') :
    S₃.valueFunction hN' (PairProduct.filteredProduct hm 1 hR hN x y) = (-1 : ℤ) ^ (q * p') •
      moduleProduct (f.coefficientPairing k hQ) hR (S₁.valueFunction hn x)
        (S₂.valueFunction hn' y) := by
  funext σ
  obtain ⟨e₁, he₁, hc₁⟩ := hS.fst (S₃.lift σ)
  obtain ⟨e₂, he₂, hc₂⟩ := hS.snd (S₃.lift σ)
  rw [S₃.proj_lift] at he₁ he₂
  have hT : SimplexChart.IsProduct m f hR (S₃.chart (S₃.lift σ))
      (S₁.chart (simplexFront p (by omega) e₁)) (S₂.chart (simplexBack p p' hR.le e₂)) := by
    constructor
    · rw [hc₁, simplexFront, S₁.chart_map, whisker_exchange_assoc]
    · rw [hc₂, simplexBack, S₂.chart_map, whisker_exchange_assoc]
  refine (SimplexChart.valueClass_filteredProduct hm hT hn hn' hQ hN hN' x y).trans ?_
  refine congrArg ((-1 : ℤ) ^ (q * p') • ·) ?_
  refine Eq.trans ?_ (f.coefficientPairing_tmul hQ _ _).symm
  refine congrArg₂ (fun u v ↦ f.relProduct hQ u v) ?_ ?_
  · refine (S₁.valueFunction_proj hn h₁ x _).symm.trans (congrArg _ ?_)
    rw [← simplexFront_app, he₁]
  · refine (S₂.valueFunction_proj hn' h₂ y _).symm.trans (congrArg _ ?_)
    refine (NatTrans.naturality_apply S₂.proj (SimplexCategory.subinterval p p' hR.le).op
      e₂).trans ?_
    rw [he₂]
    rfl

end ChartSystem

namespace ChartSystem

variable {Y : TopCat.{0}} {π₁ : P₁.right ⟶ TopCat.toSSet.obj Y}
  {π₂ : P₂.right ⟶ TopCat.toSSet.obj Y} {π₃ : P₃.right ⟶ TopCat.toSSet.obj Y}
  {G₁ G₂ G₃ : Type} {act₁ : G₁ → (Q₁ ⟶ Q₁)} {act₂ : G₂ → (Q₂ ⟶ Q₂)} {act₃ : G₃ → (Q₃ ⟶ Q₃)}
  {m : PairProduct P₁ P₂ P₃} {f : PairProduct Q₁ Q₂ Q₃} {S₁ : ChartSystem k π₁ act₁}
  {S₂ : ChartSystem k π₂ act₂} {S₃ : ChartSystem k π₃ act₃} (hS : IsProduct m f S₁ S₂ S₃)
  (hm : m.IsOver π₁ π₂ π₃)

include hS in
/-- **Products on the second page for trivial action.** Let the base be the singular simplicial set
of a space `Y`, and let the structure groups act trivially on the cohomology of the fibres in the
degrees `q`, `q'` and `q + q'`. The product `E₂^{p,q} × E₂^{p',q'} → E₂^{p + p',q + q'}` corresponds
to `(-1)^{q p'}` times the cup product
`Hᵖ(Y; H^q(Y₁, D₁)) × H^{p'}(Y; H^{q'}(Y₂, D₂)) → H^{p + p'}(Y; H^{q + q'}(Y₃, D₃))` for the pairing
of the coefficients given by the product in the cohomology of the fibres. -/
theorem moduleSecondPageEquiv_pageProduct {p p' R q q' Q : ℕ} (hR : p + p' = R) (hQ : q + q' = Q)
    (h₁ : invariants act₁ k q = ⊤) (h₂ : invariants act₂ k q' = ⊤) (h₃ : invariants act₃ k Q = ⊤)
    (u : ((skeletalTower k π₁).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((skeletalTower k π₂).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    S₃.moduleSecondPageEquiv R Q h₃ (PairProduct.pageProduct hm 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') • Y.singularCup k (λ_ kk).inv (f.coefficientPairing k hQ) p p' R hR
        (S₁.moduleSecondPageEquiv p q h₁ u) (S₂.moduleSecondPageEquiv p' q' h₂ v) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π₁ 2 one_le_two p q _ rfl u
  obtain ⟨y, rfl⟩ := surjective_filteredPageClass k π₂ 2 one_le_two p' q' _ rfl v
  have h := PairProduct.pageProduct_filteredPageClass hm 2 one_le_two hR hQ rfl rfl rfl
    (by omega : R + Q = p + q + (p' + q')) x y
  refine (congrArg _ h).trans ?_
  rw [moduleSecondPageEquiv_filteredPageClass, moduleSecondPageEquiv_filteredPageClass,
    moduleSecondPageEquiv_filteredPageClass, singularCup_normalizedClass, ← map_zsmul]
  exact congrArg _ (Subtype.ext (valueFunction_filteredProduct hS hm hR rfl rfl hQ rfl _ h₁ h₂
    (toOne one_le_two x) (toOne one_le_two y)))

end ChartSystem

end SecondPage

end TopComb
