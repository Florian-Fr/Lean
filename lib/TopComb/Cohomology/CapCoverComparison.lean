module

public import TopComb.Cohomology.DualityCoverRepresentative

@[expose] public section

/-! # The signed cap comparison for relative representatives on a cover -/

noncomputable section

open CategoryTheory Limits HomologicalComplex MonoidalCategory TopCat

namespace TopComb

private def chainFromElement {k : Type} [CommRing k] {C : ModuleCat.{0} k} (x : C) :
    ModuleCat.of k k ⟶ C :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k C x)

@[simp]
private theorem chainFromElement_apply {k : Type} [CommRing k] {C : ModuleCat.{0} k} (x : C) (t : k) :
    chainFromElement x t = t • x :=
  rfl

/-- The homological connecting map applied to a relative cap class equals the
signed overlap cap class when the cycle and cochain have compatible split
representatives. -/
theorem singular_mayerVietorisδ_relativeCap_of_split
    {k : Type} [CommRing k] {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (A B D C : Set X) (hBU : B ⊆ U) (hDV : D ⊆ V) (hDA : D ⊆ A) (hCA : C ⊆ A)
    (E : (toSSet.obj (of ↥(U ∩ V))).Subcomplex)
    {R S T M N : ModuleCat.{0} k}
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (α β : ((toSSet.obj X).chainComplex R).X p ⟶ M)
    (hα : (SSet.chainComplexMap (singularSubtype A) R).f p ≫ α = 0)
    (hβ : (SSet.chainComplexMap (singularSubtype B) R).f p ≫ β = 0)
    (hdα : (SSet.chainComplexMap (singularSubtype B) R).f (p + 1) ≫
      ((toSSet.obj X).chainComplex R).d (p + 1) p ≫ α = 0)
    (x : ((toSSet.obj (of ↥B)).chainComplex T).X (n + 1))
    (y : ((toSSet.obj (of ↥D)).chainComplex T).X (n + 1))
    (w : ((toSSet.obj (of ↥(U ∩ V))).chainComplex T).X (n + 1))
    (z : ((TopPair.ofSubset C).singularChainComplex T).cycles (n + 1))
    (φ : ((TopPair.ofSubset C).singularCochainComplex R k M).cycles p)
    (s : (E.pair.chainComplex T).cycles (n + 1))
    (ψ : ((E.pair.chainComplex R).linearYonedaObj k M).cycles (p + 1)) :
    let P := TopPair.toSSetPair.obj (TopPair.ofSubset C)
    let c := (SSet.chainComplexMap (singularSubtype B) T).f (n + 1) x +
      (SSet.chainComplexMap (singularSubtype D) T).f (n + 1) y +
      (SSet.chainComplexMap (singularSubtype (U ∩ V)) T).f (n + 1) w
    (P.chainComplexπ T).f (n + 1) c = (P.chainComplex T).iCycles (n + 1) z →
    α + β = (P.chainComplexπ R).f p ≫ ((P.chainComplex R).linearYonedaObj k M).iCycles p φ →
    (E.pair.chainComplexπ T).f (n + 1) w = (E.pair.chainComplex T).iCycles (n + 1) s →
    (E.pair.chainComplexπ R).f (p + 1) ≫ ((E.pair.chainComplex R).linearYonedaObj k M).iCycles (p + 1) ψ =
      (SSet.chainComplexMap (singularSubtype (U ∩ V)) R).f (p + 1) ≫
        ((toSSet.obj X).chainComplex R).d (p + 1) p ≫ α →
    TopCat.mayerVietorisδ N hU hV hUV (q + 1) q rfl
      (simplicialRelativeCap P k u μ p (q + 1) (n + 1) (by omega)
        (((P.chainComplex R).linearYonedaObj k M).homologyπ p φ) ((P.chainComplex T).homologyπ (n + 1) z)) =
    -((-1 : ℤ) ^ p) • (simplicialRelativeCap E.pair k u μ (p + 1) q (n + 1) (by omega)
      (((E.pair.chainComplex R).linearYonedaObj k M).homologyπ (p + 1) ψ)
      ((E.pair.chainComplex T).homologyπ (n + 1) s)) := by
  intro P c hz hφ hs hψ
  obtain ⟨zcap, hzcap, hclass⟩ := exists_cap_cycle_of_chain_lift P u μ p (q + 1) (n + 1)
    (by omega) φ c z hz
  obtain ⟨scap, hscap, hclass'⟩ := exists_cap_cycle_of_chain_lift E.pair u μ (p + 1) q (n + 1)
    (by omega) ψ w s hs
  obtain ⟨dz, hdz⟩ := exists_singular_boundary_lift_of_relative_cycle T C n c z hz
  let j := toSSet.map (ofHom (ContinuousMap.inclusion hCA))
  have hj : j ≫ singularSubtype A = singularSubtype C := by
    rw [← CategoryTheory.Functor.map_comp]
    rfl
  let dzA := (SSet.chainComplexMap j T).f n dz
  have hdA : ((toSSet.obj X).chainComplex T).d (n + 1) n c =
      (SSet.chainComplexMap (singularSubtype A) T).f n dzA := by
    exact hdz.trans ((congrArg (fun f => (SSet.chainComplexMap f T).f n dz) hj).symm.trans
      (ConcreteCategory.congr_hom (SSet.chainComplexMap_f_comp j (singularSubtype A) T n).symm dz))
  let x₀ := chainFromElement x
  let y₀ := chainFromElement y
  let w₀ := chainFromElement w
  let dz₀ := chainFromElement dzA
  let c₀ := x₀ ≫ (SSet.chainComplexMap (singularSubtype B) T).f (n + 1) +
    y₀ ≫ (SSet.chainComplexMap (singularSubtype D) T).f (n + 1) +
    w₀ ≫ (SSet.chainComplexMap (singularSubtype (U ∩ V)) T).f (n + 1)
  have hc₀ (t : k) : c₀ t = t • c := by
    simp only [c₀, x₀, y₀, w₀, ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      chainFromElement, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, map_smul, smul_add, c]
  have hdc₀ : c₀ ≫ ((toSSet.obj X).chainComplex T).d (n + 1) n =
      dz₀ ≫ (SSet.chainComplexMap (singularSubtype A) T).f n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    change ((toSSet.obj X).chainComplex T).d (n + 1) n (c₀ t) =
      (SSet.chainComplexMap (singularSubtype A) T).f n (dz₀ t)
    have hdzValue : dz₀ t = t • dzA := chainFromElement_apply dzA t
    rw [hc₀, hdzValue, map_smul, map_smul, hdA]
  have hzc₀ : (c₀ ≫ simplicialCapChain (k := k) (toSSet.obj X) u μ p (q + 1) (n + 1)
      (by omega) (α + β)) (1 : k) = ((toSSet.obj X).chainComplex N).iCycles (q + 1) zcap := by
    change simplicialCapChain (k := k) (toSSet.obj X) u μ p (q + 1) (n + 1) (by omega)
      (α + β) (c₀ 1) = _
    rw [hc₀, one_smul, hφ]
    exact hzcap
  obtain ⟨zi, hzi, hδ⟩ := singular_mayerVietorisδ_homologyπ_of_cap_split hU hV hUV A B D
    hBU hDV hDA u μ p q n h α β hα hβ hdα x₀ y₀ w₀ dz₀ 1 zcap hdc₀ hzc₀
  have hi : ((toSSet.obj (of ↥(U ∩ V))).chainComplex N).iCycles q zi =
      -((-1 : ℤ) ^ p) • ((toSSet.obj (of ↥(U ∩ V))).chainComplex N).iCycles q scap := by
    have hsc : w₀ (1 : k) = w := (chainFromElement_apply w 1).trans (one_smul _ _)
    change _ = -((-1 : ℤ) ^ p) • (simplicialCapChain (k := k)
      (toSSet.obj (of ↥(U ∩ V))) u μ (p + 1) q (n + 1) (by omega)
      ((SSet.chainComplexMap (singularSubtype (U ∩ V)) R).f (p + 1) ≫
        ((toSSet.obj X).chainComplex R).d (p + 1) p ≫ α) (w₀ 1)) at hzi
    rw [← hψ, hsc] at hzi
    exact hzi.trans (congrArg (-((-1 : ℤ) ^ p) • ·) hscap)
  have hiz : zi = -((-1 : ℤ) ^ p) • scap :=
    ((toSSet.obj (of ↥(U ∩ V))).chainComplex N).moduleCat_iCycles_injective q
      (hi.trans (map_zsmul _ _ _).symm)
  let π := ((toSSet.obj (of ↥(U ∩ V))).chainComplex N).homologyπ q
  exact (congrArg (TopCat.mayerVietorisδ N hU hV hUV (q + 1) q rfl ·) hclass).trans <| hδ.trans <|
    (congrArg (π ·) hiz).trans <| (map_zsmul π.hom _ scap).trans <|
    congrArg (-((-1 : ℤ) ^ p) • ·) hclass'.symm


/-- The signed relative cap comparison for a linear structure equal to the module category instance. -/
theorem singular_mayerVietorisδ_relativeCap_of_split_with_linear
    {k : Type} [CommRing k]
    [I : Linear k (ModuleCat.{0} k)] [MonoidalLinear k (ModuleCat.{0} k)]
    (hI : I = ModuleCat.instLinear) {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (A B D C : Set X) (hBU : B ⊆ U) (hDV : D ⊆ V) (hDA : D ⊆ A) (hCA : C ⊆ A)
    (E : (toSSet.obj (of ↥(U ∩ V))).Subcomplex)
    {R S T M N : ModuleCat.{0} k}
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (α β : ((toSSet.obj X).chainComplex R).X p ⟶ M)
    (hα : (SSet.chainComplexMap (singularSubtype A) R).f p ≫ α = 0)
    (hβ : (SSet.chainComplexMap (singularSubtype B) R).f p ≫ β = 0)
    (hdα : (SSet.chainComplexMap (singularSubtype B) R).f (p + 1) ≫
      ((toSSet.obj X).chainComplex R).d (p + 1) p ≫ α = 0)
    (x : ((toSSet.obj (of ↥B)).chainComplex T).X (n + 1))
    (y : ((toSSet.obj (of ↥D)).chainComplex T).X (n + 1))
    (w : ((toSSet.obj (of ↥(U ∩ V))).chainComplex T).X (n + 1))
    (z : ((TopPair.ofSubset C).singularChainComplex T).cycles (n + 1))
    (φ : ((TopPair.ofSubset C).singularCochainComplex R k M).cycles p)
    (s : (E.pair.chainComplex T).cycles (n + 1))
    (ψ : ((E.pair.chainComplex R).linearYonedaObj k M).cycles (p + 1)) :
    let P := TopPair.toSSetPair.obj (TopPair.ofSubset C)
    let c := (SSet.chainComplexMap (singularSubtype B) T).f (n + 1) x +
      (SSet.chainComplexMap (singularSubtype D) T).f (n + 1) y +
      (SSet.chainComplexMap (singularSubtype (U ∩ V)) T).f (n + 1) w
    (P.chainComplexπ T).f (n + 1) c = (P.chainComplex T).iCycles (n + 1) z →
    α + β = (P.chainComplexπ R).f p ≫ ((P.chainComplex R).linearYonedaObj k M).iCycles p φ →
    (E.pair.chainComplexπ T).f (n + 1) w = (E.pair.chainComplex T).iCycles (n + 1) s →
    (E.pair.chainComplexπ R).f (p + 1) ≫ ((E.pair.chainComplex R).linearYonedaObj k M).iCycles (p + 1) ψ =
      (SSet.chainComplexMap (singularSubtype (U ∩ V)) R).f (p + 1) ≫
        ((toSSet.obj X).chainComplex R).d (p + 1) p ≫ α →
    TopCat.mayerVietorisδ N hU hV hUV (q + 1) q rfl
      (simplicialRelativeCap P k u μ p (q + 1) (n + 1) (by omega)
        (((P.chainComplex R).linearYonedaObj k M).homologyπ p φ) ((P.chainComplex T).homologyπ (n + 1) z)) =
    -((-1 : ℤ) ^ p) • (simplicialRelativeCap E.pair k u μ (p + 1) q (n + 1) (by omega)
      (((E.pair.chainComplex R).linearYonedaObj k M).homologyπ (p + 1) ψ)
      ((E.pair.chainComplex T).homologyπ (n + 1) s)) := by
  subst I
  exact singular_mayerVietorisδ_relativeCap_of_split hU hV hUV A B D C hBU hDV hDA hCA
    E u μ p q n h α β hα hβ hdα x y w z φ s ψ

end TopComb
