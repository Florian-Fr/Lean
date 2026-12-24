module

public import TopComb.SerrePages.PageRepresentatives
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Naturality
public import TauCeti.Algebra.Homology.SpectralSequence.Reindex
import all TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
import all TauCeti.Algebra.Homology.SpectralSequence.Reindex

/-!
# Maps of towers of restrictions and the pages of the spectral sequence

Let `L → L j` and `L' → L' j` be towers of restrictions (`TopComb.RestrictionTower`) and `F^p` the
filtrations by the kernels of `L → L (p - 1)` and `L' → L' (p - 1)`. A cochain map `f : L → L'` with
`f (F^p) ⊆ F^p` for all `p` induces a morphism of the spectral sequences
(`TopComb.RestrictionTower.spectralSequenceMap`), and this is functorial.

For `r ≥ 1` let `Z_r^{p,n} = {x ∈ Lⁿ | x ∈ F^p, d x ∈ F^{p+r}}`. The homomorphism
`TopComb.RestrictionTower.pageClass : Z_r^{p,n} → E_r^{p,n-p}` assigns to `x` the element that it
represents. It is surjective, its kernel consists of the `x` with `x - d w ∈ F^{p+1}` for some
`w ∈ F^{p-r+1}`, and `d_r` is induced by `d`. The morphism of spectral sequences maps the element
represented by `x` to the element represented by `f x`
(`TopComb.RestrictionTower.spectralSequenceMap_pageClass`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComposableArrows

open TauCeti (eIntHomOfLE)

universe v

namespace TopComb

/-! ### Naturality of the elements represented by classes -/

section Functors

variable {C : Type*} [Category* C] [Abelian C] {G G' : EInt ⥤ CochainComplex C ℤ}
  [∀ {a b : EInt} (f : a ⟶ b), Mono (G.map f)] [∀ {a b : EInt} (f : a ⟶ b), Mono (G'.map f)]

omit [∀ {a b : EInt} (f : a ⟶ b), Mono (G.map f)] [∀ {a b : EInt} (f : a ⟶ b), Mono (G'.map f)]
  [Abelian C] in
/-- Three commutative squares, the outer two with inverted isomorphisms. -/
theorem square_paste {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C} {a : A₁ ≅ A₂} {b : B₁ ≅ B₂} {t : A₁ ⟶ A₃}
    {t' : B₁ ⟶ B₃} {c : A₄ ≅ A₃} {c' : B₄ ≅ B₃} {e : A₃ ⟶ B₃} {u : A₄ ⟶ B₄} {w : A₁ ⟶ B₁}
    {v : A₂ ⟶ B₂} (h₁ : e ≫ c'.inv = c.inv ≫ u) (h₃ : t ≫ e = w ≫ t')
    (h₄ : w ≫ b.hom = a.hom ≫ v) :
    (a.inv ≫ t ≫ c.inv) ≫ u = v ≫ b.inv ≫ t' ≫ c'.inv := by
  have h₅ : a.inv ≫ w = v ≫ b.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₄, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, ← h₁, reassoc_of% h₃, reassoc_of% h₅]

omit [∀ {a b : EInt} (f : a ⟶ b), Mono (G.map f)]
  [∀ {a b : EInt} (f : a ⟶ b), Mono (G'.map f)] in
/-- The epimorphism `Hⁿ(f₁ ≫ f₂) → Eⁿ(f₁, f₂, f₃)` of a spectral object is natural. -/
theorem toE_EMap {ι : Type*} [Category* ι] {X Y : Abelian.SpectralObject C ι} (φ : X ⟶ Y)
    {i₀ i₁ i₂ i₃ : ι} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃) (f₁₂ : i₀ ⟶ i₂)
    (h₁₂ : f₁ ≫ f₂ = f₁₂) (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    X.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ ≫
        Abelian.SpectralObject.EMap φ f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ =
      (φ.hom n₁).app (mk₁ f₁₂) ≫ Y.toE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂ := by
  rw [← X.toCycles_πE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂,
    ← Y.toCycles_πE f₁ f₂ f₃ f₁₂ h₁₂ n₀ n₁ n₂ hn₁ hn₂, Category.assoc,
    Abelian.SpectralObject.πE_EMap, ← Category.assoc,
    ← Category.assoc, Abelian.SpectralObject.toCycles_cyclesMapOfHom]

/-- The epimorphism `Hⁿ(G_{q+1}/G_{q-r+2}) → E_r^{p,q}` is natural in the filtration `G`. -/
theorem toSpectralSequencePageX_naturality (α : G ⟶ G') (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (i₀ i₂ : ℤ) (h₀ : i₀ = pq.2 - r + 2) (h₂ : i₂ = pq.2 + 1) (n : ℤ) (hn : n = pq.1 + pq.2) :
    CochainComplex.toSpectralSequencePageX G r hr pq i₀ i₂ h₀ h₂ n hn ≫
        ((Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
          (CochainComplex.spectralObjectMap α)).hom r hr).f pq =
      homologyMap (cokernel.map (G.map (eIntHomOfLE (show i₀ ≤ i₂ by lia)))
          (G'.map (eIntHomOfLE (show i₀ ≤ i₂ by lia))) (α.app _) (α.app _) (α.naturality _)) n ≫
        CochainComplex.toSpectralSequencePageX G' r hr pq i₀ i₂ h₀ h₂ n hn := by
  have h₁ := Abelian.SpectralObject.EMap_comp_spectralSequencePageXIso_inv
    Abelian.SpectralObject.coreE₂Cohomological (CochainComplex.spectralObjectMap α) r hr pq
    (i₀ : EInt) (pq.2 : EInt) (i₂ : EInt) ((pq.2 + r - 1 : ℤ) : EInt)
    (by rw [h₀]; rfl) rfl (by rw [h₂]; rfl) rfl (n - 1) n (n + 1) hn (by lia) rfl
  have h₃ := toE_EMap (CochainComplex.spectralObjectMap α) (eIntHomOfLE (show i₀ ≤ pq.2 by lia))
    (eIntHomOfLE (show pq.2 ≤ i₂ by lia)) (eIntHomOfLE (show i₂ ≤ pq.2 + r - 1 by lia))
    (eIntHomOfLE (show i₀ ≤ i₂ by lia)) rfl (n - 1) n (n + 1) (by lia) rfl
  have h₄ := CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom α
    (eIntHomOfLE (show i₀ ≤ i₂ by lia)) n
  rw [CochainComplex.toSpectralSequencePageX_eq G r hr pq i₀ i₂ h₀ h₂ n hn _ _ rfl rfl _ _ rfl rfl,
    CochainComplex.toSpectralSequencePageX_eq G' r hr pq i₀ i₂ h₀ h₂ n hn _ _ rfl rfl _ _ rfl rfl,
    Abelian.SpectralObject.spectralSequenceMap_hom,
    Abelian.SpectralObject.spectralSequencePageMap_f]
  exact square_paste h₁ h₃ h₄

end Functors

/-! ### Representatives under a map of filtered complexes -/

section Representatives

variable {R : Type*} [Ring R] {K K' : CochainComplex (ModuleCat.{v} R) ℤ}
  {F : ℤ → Subobject K} {hF : Monotone F} {F' : ℤ → Subobject K'} {hF' : Monotone F'}

/-- The restriction of a map of filtered complexes to a stage of the filtration. -/
theorem filtrationFunctorArrow_filtrationFunctorMap (f : K ⟶ K')
    (hf : ∀ n, (F' n).Factors ((F n).arrow ≫ f)) (a : EInt) (n : ℤ)
    (y : ((CochainComplex.filtrationFunctor F hF).obj a).X n) :
    (CochainComplex.filtrationFunctorArrow F' hF' a).f n
        (((CochainComplex.filtrationFunctorMap hF hF' f hf).app a).f n y) =
      f.f n ((CochainComplex.filtrationFunctorArrow F hF a).f n y) := by
  have h : (CochainComplex.filtrationFunctorMap hF hF' f hf).app a ≫
      CochainComplex.filtrationFunctorArrow F' hF' a =
        CochainComplex.filtrationFunctorArrow F hF a ≫ f := by
    rw [CochainComplex.filtrationFunctorArrow, CochainComplex.filtrationFunctorArrow,
      Category.assoc]
    exact CochainComplex.filtrationFunctorMap_app_comp f hf a
  exact ConcreteCategory.congr_hom (congrArg (fun u ↦ HomologicalComplex.Hom.f u n) h) y

/-- A map `f` of filtered complexes maps the element of `E_r^{p,q}` represented by `x` to the
element represented by `f x`. -/
theorem RepresentsPage.map (f : K ⟶ K') (hf : ∀ n, (F' n).Factors ((F n).arrow ≫ f)) {r : ℤ}
    {hr : 2 ≤ r} {p q n : ℤ} {hn : n = p + q} {x : K.X n} {η}
    (h : RepresentsPage F hF r hr p q n hn x η) :
    RepresentsPage F' hF' r hr p q n hn (f.f n x)
      (((Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (CochainComplex.spectralObjectMap
          (CochainComplex.filtrationFunctorMap hF hF' f hf))).hom r hr).f (p, q) η) := by
  obtain ⟨y, rfl, ξ, hξ, rfl⟩ := h
  let α := CochainComplex.filtrationFunctorMap hF hF' f hf
  exact ⟨_, filtrationFunctorArrow_filtrationFunctorMap f hf _ n y, _,
    hξ.map (α.app _) (α.app _) (α.naturality _), (ConcreteCategory.congr_hom
      (toSpectralSequencePageX_naturality α r hr (p, q) (q - r + 2) (q + 1) rfl rfl n hn) ξ).symm⟩

end Representatives

namespace RestrictionTower

variable {R : Type*} [Ring R] {L L' L'' : CochainComplex (ModuleCat.{v} R) ℕ}
  (T : RestrictionTower L) (T' : RestrictionTower L') (T'' : RestrictionTower L'')

/-! ### The element of a page represented by a cochain -/

/-- The cochain `x ∈ Lⁿ` with `x ∈ F^p` and `d x ∈ F^{p+r}` represents the element `η` of
`E_r^{p,q}`, where `n = p + q`. -/
@[no_expose] def Represents (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) (n : ℕ) (hn : (n : ℤ) = p + q)
    (x : L.X n) (η : (T.spectralSequence.page r hr).X (p, q)) : Prop :=
  RepresentsPage T.increasingFiltration T.monotone_increasingFiltration (r + 1) (by lia)
    (2 * p + q + 1) (-p - 1) n (by lia) (toExtend n x) η

theorem toExtend_mem_increasingFiltration {t s : ℤ} (hs : -t - 1 = s) (n : ℕ) (x : L.X n) :
    toExtend n x ∈ subobjectSubmodule (T.increasingFiltration t) (n : ℤ) ↔
      (T.res s).f n x = 0 := by
  subst hs
  exact T.toExtend_mem_filtration _ _ _

theorem d_toExtend_mem_increasingFiltration {t s : ℤ} (hs : -t - 1 = s) (n : ℕ) (x : L.X n) :
    (L.extend ComplexShape.embeddingUpNat).d (n : ℤ) ((n : ℤ) + 1) (toExtend n x) ∈
      subobjectSubmodule (T.increasingFiltration t) ((n : ℤ) + 1) ↔
        (T.res s).f (n + 1) (L.d n (n + 1) x) = 0 := by
  have h := T.toExtend_mem_increasingFiltration hs (n + 1) (L.d n (n + 1) x)
  rw [← d_toExtend] at h
  exact h

variable (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) (n : ℕ) (hn : (n : ℤ) = p + q)

theorem exists_represents (x : T.pageCochains r p n) : ∃ η, T.Represents r hr p q n hn x.1 η :=
  RepresentsPage.exists_class (F := T.increasingFiltration)
    (hF := T.monotone_increasingFiltration) (r := r + 1) (hr := by lia) (p := 2 * p + q + 1)
    (q := -p - 1) (n := (n : ℤ)) (hn := by lia)
    ((T.toExtend_mem_increasingFiltration (s := p - 1) (by lia) n x.1).2 x.2.1)
    ((T.d_toExtend_mem_increasingFiltration (s := p + r - 1) (by lia) n x.1).2 x.2.2)

variable {r hr p q n hn} in
theorem Represents.unique {x : L.X n} {η η'} (h : T.Represents r hr p q n hn x η)
    (h' : T.Represents r hr p q n hn x η') : η = η' :=
  RepresentsPage.unique (F := T.increasingFiltration)
    (hF := T.monotone_increasingFiltration) (r := r + 1) (hr := by lia) (p := 2 * p + q + 1)
    (q := -p - 1) (n := (n : ℤ)) (hn := by lia) h h'

variable {r hr p q n hn} in
theorem Represents.add {x x' : L.X n} {η η'} (h : T.Represents r hr p q n hn x η)
    (h' : T.Represents r hr p q n hn x' η') : T.Represents r hr p q n hn (x + x') (η + η') := by
  have h₁ := RepresentsPage.add (F := T.increasingFiltration)
    (hF := T.monotone_increasingFiltration) (r := r + 1) (hr := by lia) (p := 2 * p + q + 1)
    (q := -p - 1) (n := (n : ℤ)) (hn := by lia) h h'
  rwa [← map_add] at h₁

variable {r hr p q n hn} in
theorem Represents.smul (a : R) {x : L.X n} {η} (h : T.Represents r hr p q n hn x η) :
    T.Represents r hr p q n hn (a • x) (a • η) := by
  have h₁ := RepresentsPage.smul (F := T.increasingFiltration)
    (hF := T.monotone_increasingFiltration) (r := r + 1) (hr := by lia) (p := 2 * p + q + 1)
    (q := -p - 1) (n := (n : ℤ)) (hn := by lia) a h
  rwa [← map_smul] at h₁

/-- **The element of `E_r^{p,q}` represented by a cochain** `x ∈ F^p` of degree `n = p + q` with
`d x ∈ F^{p+r}`, `r ≥ 1`. -/
def pageClass : T.pageCochains r p n →ₗ[R] (T.spectralSequence.page r hr).X (p, q) where
  toFun x := (T.exists_represents r hr p q n hn x).choose
  map_add' x y := (T.exists_represents r hr p q n hn (x + y)).choose_spec.unique T
    ((T.exists_represents r hr p q n hn x).choose_spec.add T
      (T.exists_represents r hr p q n hn y).choose_spec)
  map_smul' a x := (T.exists_represents r hr p q n hn (a • x)).choose_spec.unique T
    ((T.exists_represents r hr p q n hn x).choose_spec.smul T a)

theorem represents_pageClass (x : T.pageCochains r p n) :
    T.Represents r hr p q n hn x.1 (T.pageClass r hr p q n hn x) :=
  (T.exists_represents r hr p q n hn x).choose_spec

variable {r hr p q n hn} in
theorem pageClass_eq_of_represents {x : T.pageCochains r p n} {η}
    (h : T.Represents r hr p q n hn x.1 η) : T.pageClass r hr p q n hn x = η :=
  (T.represents_pageClass r hr p q n hn x).unique T h

/-- Every element of a page is represented by a cochain. -/
theorem surjective_pageClass : Function.Surjective (T.pageClass r hr p q n hn) := by
  intro η
  obtain ⟨x, hx, hx₁, hx₂⟩ := RepresentsPage.exists_rep (F := T.increasingFiltration)
    (hF := T.monotone_increasingFiltration) (r := r + 1) (hr := by lia) (p := 2 * p + q + 1)
    (q := -p - 1) (n := (n : ℤ)) (hn := by lia) η
  obtain ⟨x, rfl⟩ := (toExtend n).surjective x
  exact ⟨⟨x, (T.toExtend_mem_increasingFiltration (by lia) n x).1 hx₁,
    (T.d_toExtend_mem_increasingFiltration (by lia) n x).1 hx₂⟩, T.pageClass_eq_of_represents hx⟩

/-- A cochain `x` represents zero in `E_r^{p,q}` if and only if `x - d w ∈ F^{p+1}` for some
`w ∈ F^{p-r+1}`. -/
theorem pageClass_eq_zero_iff (x : T.pageCochains r p n) : T.pageClass r hr p q n hn x = 0 ↔
    ∃ w : L.X (n - 1), (T.res (p - r)).f (n - 1) w = 0 ∧
      (T.res p).f n (x.1 - L.d (n - 1) n w) = 0 := by
  refine (RepresentsPage.eq_zero_iff (sub_add_cancel (n : ℤ) 1)
    (T.represents_pageClass r hr p q n hn x)).trans ?_
  rcases n with _ | n
  · have hz : IsZero ((L.extend ComplexShape.embeddingUpNat).X (((0 : ℕ) : ℤ) - 1)) :=
      L.isZero_extend_X _ _ fun i hi ↦ by
        rw [ComplexShape.embeddingUpNat_f] at hi
        lia
    have := ModuleCat.subsingleton_of_isZero hz
    have hd (w : L.X (0 - 1)) : L.d (0 - 1) 0 w = 0 := by
      rw [L.shape _ _ (by simp)]
      rfl
    constructor
    · rintro ⟨w, -, hw⟩
      rw [Subsingleton.elim w 0, map_zero, sub_zero] at hw
      exact ⟨0, map_zero _, by
        rw [map_zero, sub_zero]; exact (T.toExtend_mem_increasingFiltration (by lia) 0 x.1).1 hw⟩
    · rintro ⟨w, -, hw⟩
      rw [hd, sub_zero] at hw
      exact ⟨0, zero_mem _, by
        rw [map_zero, sub_zero]; exact (T.toExtend_mem_increasingFiltration (by lia) 0 x.1).2 hw⟩
  · have key (m : ℤ) (hm : m = n) :
        (∃ w ∈ subobjectSubmodule (T.increasingFiltration (-p - 1 + (r + 1) - 1)) m,
          toExtend (n + 1) x.1 -
            (L.extend ComplexShape.embeddingUpNat).d m ((n + 1 : ℕ) : ℤ) w ∈
              subobjectSubmodule (T.increasingFiltration (-p - 1)) ((n + 1 : ℕ) : ℤ)) ↔
          ∃ w : L.X n, (T.res (p - r)).f n w = 0 ∧
            (T.res p).f (n + 1) (x.1 - L.d n (n + 1) w) = 0 := by
      subst hm
      rw [(toExtend n).surjective.exists]
      refine exists_congr fun w ↦ and_congr
        (T.toExtend_mem_increasingFiltration (by lia) n w) ?_
      rw [d_toExtend, ← map_sub]
      exact T.toExtend_mem_increasingFiltration (by lia) (n + 1) _
    exact key _ (by push_cast; lia)

/-- **The differential `d_r` is induced by the coboundary.** -/
theorem page_d_pageClass (x : T.pageCochains r p n) (q' : ℤ)
    (hq' : ((n + 1 : ℕ) : ℤ) = p + r + q') :
    (T.spectralSequence.page r hr).d (p, q) (p + r, q') (T.pageClass r hr p q n hn x) =
      T.pageClass r hr (p + r) q' (n + 1) hq'
        ⟨L.d n (n + 1) x.1, T.d_mem_pageCochains x.2⟩ := by
  refine (T.pageClass_eq_of_represents ?_).symm
  have h := RepresentsPage.page_d' (T.represents_pageClass r hr p q n hn x)
    (2 * (p + r) + q' + 1) (-(p + r) - 1) ((n + 1 : ℕ) : ℤ)
    (by push_cast at hq'; lia) (by lia) (by push_cast; rfl)
    (by
      rw [d_toExtend]
      exact (T.toExtend_mem_increasingFiltration (s := p + r - 1) (by lia) (n + 1) _).2 x.2.2)
  rw [d_toExtend] at h
  exact h

/-! ### Maps of towers -/

variable {T T'} in
/-- A map of cochain complexes that preserves the filtrations `F^p = ker (L → L (p - 1))`. -/
theorem factors_increasingFiltration (f : L ⟶ L')
    (hf : ∀ j n x, (T.res j).f n x = 0 → (T'.res j).f n (f.f n x) = 0) (t : ℤ) :
    (T'.increasingFiltration t).Factors ((T.increasingFiltration t).arrow ≫
      extendMap f ComplexShape.embeddingUpNat) := by
  refine (kernelSubobject_factors_iff _ _).2 ?_
  refine HomologicalComplex.Hom.ext (funext fun m ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_))
  by_cases hm : ∃ n : ℕ, (n : ℤ) = m
  · obtain ⟨n, rfl⟩ := hm
    obtain ⟨x, hx⟩ := (toExtend n).surjective ((T.increasingFiltration t).arrow.f n y)
    have hx' : (T.res (-t - 1)).f n x = 0 :=
      (T.toExtend_mem_increasingFiltration rfl n x).1 ⟨y, hx.symm⟩
    change (extendMap (T'.res (-t - 1)) ComplexShape.embeddingUpNat).f n
      ((extendMap f ComplexShape.embeddingUpNat).f n ((T.increasingFiltration t).arrow.f n y)) = 0
    rw [← hx, extendMap_toExtend, extendMap_toExtend, hf _ n x hx', map_zero]
  · have hz : IsZero (((T'.obj (-t - 1)).extend ComplexShape.embeddingUpNat).X m) :=
      HomologicalComplex.isZero_extend_X _ _ _ fun i hi ↦ hm ⟨i, by
        rwa [ComplexShape.embeddingUpNat_f] at hi⟩
    have := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim _ _

variable {T T'} in
/-- **The morphism of spectral sequences** of two towers of restrictions induced by a cochain map
that preserves the filtrations. -/
@[no_expose] def spectralSequenceMap (f : L ⟶ L')
    (hf : ∀ j n x, (T.res j).f n x = 0 → (T'.res j).f n (f.f n x) = 0) :
    T.spectralSequence ⟶ T'.spectralSequence :=
  SpectralSequence.reindexMap 1 _ _ _
    (Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
      (CochainComplex.spectralObjectMap (CochainComplex.filtrationFunctorMap
        T.monotone_increasingFiltration T'.monotone_increasingFiltration
          (extendMap f ComplexShape.embeddingUpNat) (factors_increasingFiltration f hf))))

variable {T T'} in
theorem map_mem_pageCochains (f : L ⟶ L')
    (hf : ∀ j n x, (T.res j).f n x = 0 → (T'.res j).f n (f.f n x) = 0) {x : L.X n}
    (hx : x ∈ T.pageCochains r p n) : f.f n x ∈ T'.pageCochains r p n := by
  refine ⟨hf _ _ _ hx.1, ?_⟩
  have h : L'.d n (n + 1) (f.f n x) = f.f (n + 1) (L.d n (n + 1) x) :=
    ConcreteCategory.congr_hom (f.comm n (n + 1)) x
  change (T'.res _).f _ (L'.d n (n + 1) (f.f n x)) = 0
  rw [h]
  exact hf _ _ _ hx.2

variable {T T'} in
/-- **The morphism of spectral sequences on representatives**: the element of `E_r^{p,q}`
represented by `x` is mapped to the element represented by `f x`. -/
theorem spectralSequenceMap_pageClass (f : L ⟶ L')
    (hf : ∀ j n x, (T.res j).f n x = 0 → (T'.res j).f n (f.f n x) = 0)
    (x : T.pageCochains r p n) :
    ((spectralSequenceMap f hf).hom r hr).f (p, q) (T.pageClass r hr p q n hn x) =
      T'.pageClass r hr p q n hn ⟨f.f n x.1, map_mem_pageCochains r p n f hf x.2⟩ := by
  refine (T'.pageClass_eq_of_represents ?_).symm
  have h := RepresentsPage.map (hF' := T'.monotone_increasingFiltration)
    (extendMap f ComplexShape.embeddingUpNat) (factors_increasingFiltration f hf)
    (T.represents_pageClass r hr p q n hn x)
  rw [extendMap_toExtend] at h
  exact h

/-- The identity induces the identity of the spectral sequence. -/
theorem spectralSequenceMap_id (h : ∀ j n x, (T.res j).f n x = 0 →
    (T.res j).f n ((𝟙 L : L ⟶ L).f n x) = 0) : spectralSequenceMap (𝟙 L) h = 𝟙 _ := by
  have h₁ : extendMap (𝟙 L) ComplexShape.embeddingUpNat = 𝟙 _ := extendMap_id _ _
  rw [spectralSequenceMap, CochainComplex.filtrationFunctorMap_congr h₁,
    CochainComplex.filtrationFunctorMap_id, CochainComplex.spectralObjectMap_id,
    Abelian.SpectralObject.spectralSequenceMap_id]
  exact (SpectralSequence.reindexFunctor _ _ _ _ _ _ _).map_id _

variable {T T' T''} in
/-- A composite of maps induces the composite of the morphisms of spectral sequences. -/
theorem spectralSequenceMap_comp (f : L ⟶ L') (g : L' ⟶ L'')
    (hf : ∀ j n x, (T.res j).f n x = 0 → (T'.res j).f n (f.f n x) = 0)
    (hg : ∀ j n x, (T'.res j).f n x = 0 → (T''.res j).f n (g.f n x) = 0)
    (hfg : ∀ j n x, (T.res j).f n x = 0 → (T''.res j).f n ((f ≫ g).f n x) = 0) :
    spectralSequenceMap (f ≫ g) hfg = spectralSequenceMap f hf ≫ spectralSequenceMap g hg := by
  have h₁ : extendMap (f ≫ g) ComplexShape.embeddingUpNat =
      extendMap f ComplexShape.embeddingUpNat ≫ extendMap g ComplexShape.embeddingUpNat :=
    extendMap_comp _ _ _
  rw [spectralSequenceMap, CochainComplex.filtrationFunctorMap_congr h₁,
    CochainComplex.filtrationFunctorMap_comp _ _ (factors_increasingFiltration f hf)
      (factors_increasingFiltration g hg), CochainComplex.spectralObjectMap_comp,
    Abelian.SpectralObject.spectralSequenceMap_comp]
  exact (SpectralSequence.reindexFunctor _ _ _ _ _ _ _).map_comp _ _

end RestrictionTower

end TopComb
