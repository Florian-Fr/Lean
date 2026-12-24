module

public import TopComb.AdditiveInvariant.Over.Product
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Index

/-!
# Restriction `U(G; X) → U(Γ; X)` and the product `U(G; X) × U(G; Y) → U(G; X × Y)`

Let `φ : Γ → G` be a continuous homomorphism of compact groups whose image has finite index, for
example any homomorphism into a finite group `G`. By restriction along `φ` a `G`-space becomes a
`Γ`-space, and a cell `G/K × Dⁿ` becomes a finite disjoint union of cells
`Γ/φ⁻¹(g K g⁻¹) × Dⁿ`, one for each double coset `φ(Γ) g K`.

* `TopComb.GSpaceCat.res φ X`, `GSpaceCat.resHom φ f`, `FiniteGComplex.res φ hφ Z`: restriction of
  spaces, maps and finite complexes.
* `UniversalAdditiveGroupOver.restrict φ hφ : U(G; X) → U(Γ; X)`, `[f] ↦ [f]`
  (T. tom Dieck, *Transformation Groups*, IV(1.22)).
* `UniversalAdditiveGroupOver.diagMul`: for a finite group `G`, the bilinear map
  `U(G; X) × U(G; Y) → U(G; X × Y)`, `([f], [g]) ↦ [f × g]`, the restriction of the external product
  along the diagonal (tom Dieck IV(1.24)).
* `UniversalAdditiveGroupOver.pointEquiv_diagMul`: for points `X`, `Y` it is the product of the ring
  `U(G)`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric MulAction

namespace TopComb

universe u v

local notation "I" => unitInterval

variable {Γ G : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (φ : Γ →ₜ* G)

namespace GSpaceCat

/-- The `Γ`-space obtained from a `G`-space by restriction along `φ : Γ → G`. -/
def res (X : GSpaceCat.{u} G) : GSpaceCat.{u} Γ :=
  letI : MulAction Γ X := MulAction.compHom X φ.toMonoidHom
  { carrier := X
    cont := ⟨(φ.continuous_toFun.comp continuous_fst).smul continuous_snd⟩ }

/-- A point of `X`, considered as a point of the restriction. -/
def resPt {X : GSpaceCat.{u} G} (x : X) : res φ X := x

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
theorem smul_resPt {X : GSpaceCat.{u} G} (γ : Γ) (x : X) :
    γ • resPt φ x = resPt φ (φ γ • x) := rfl

/-- The restriction of a `G`-map. -/
def resHom {X Y : GSpaceCat.{u} G} (f : X ⟶ Y) : res φ X ⟶ res φ Y where
  toFun := f.toFun
  map_smul γ x := f.map_smul (φ γ) x

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
theorem GHomotopic.resHom {X Y : GSpaceCat.{u} G} {f g : X ⟶ Y} (h : GHomotopic f g) :
    GHomotopic (resHom φ f) (GSpaceCat.resHom φ g) := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun t γ x ↦ hF t (φ γ) x⟩

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
theorem IsGHomotopyEquiv.resHom {X Y : GSpaceCat.{u} G} {f : X ⟶ Y} (h : IsGHomotopyEquiv f) :
    IsGHomotopyEquiv (resHom φ f) := by
  obtain ⟨k, h₁, h₂⟩ := h
  exact ⟨GSpaceCat.resHom φ k, h₁.resHom φ, h₂.resHom φ⟩

end GSpaceCat

open GSpaceCat

/-! ### The cells of a restriction -/

/-- The subgroup `φ⁻¹(g K g⁻¹)` of `Γ`. -/
def conjComap (K : Subgroup G) (g : G) : Subgroup Γ :=
  (K.comap (MulAut.conj g⁻¹).toMonoidHom).comap φ.toMonoidHom

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
theorem mem_conjComap {K : Subgroup G} {g : G} {γ : Γ} :
    γ ∈ conjComap φ K g ↔ g⁻¹ * φ γ * g ∈ K := by
  change g⁻¹ * φ γ * g⁻¹⁻¹ ∈ K ↔ _
  rw [inv_inv]

omit [IsTopologicalGroup Γ] in
theorem isClosed_conjComap {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) :
    IsClosed (conjComap φ K g : Set Γ) := by
  have h : (conjComap φ K g : Set Γ) = (fun γ ↦ g⁻¹ * φ γ * g) ⁻¹' K :=
    Set.ext fun γ ↦ mem_conjComap φ
  rw [h]
  have := φ.continuous_toFun
  exact hK.preimage ((continuous_const.mul this).mul continuous_const)

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
theorem resPt_smul_mem_fixedSet {K : Subgroup G} {X : GSpaceCat.{u} G} {x : X}
    (hx : x ∈ fixedSet K X) (g : G) :
    resPt φ (g • x) ∈ fixedSet (conjComap φ K g) (res φ X) := fun γ hγ ↦ by
  rw [smul_resPt, smul_smul]
  refine congrArg _ (Eq.trans ?_ (congrArg (g • ·) (hx _ ((mem_conjComap φ).1 hγ))))
  rw [smul_smul]
  group

/-- The double cosets `φ(Γ) g K`. -/
abbrev ResIndex (K : Subgroup G) : Type u :=
  DoubleCoset.Quotient (φ.toMonoidHom.range : Set G) (K : Set G)

omit [IsTopologicalGroup Γ] [IsTopologicalGroup G] in
theorem finite_resIndex (hφ : φ.toMonoidHom.range.FiniteIndex) (K : Subgroup G) :
    Finite (ResIndex φ K) := by
  have : Finite (G ⧸ φ.toMonoidHom.range) := Subgroup.finite_quotient_of_finiteIndex
  refine Finite.of_surjective (fun q : G ⧸ φ.toMonoidHom.range ↦
    (DoubleCoset.mk φ.toMonoidHom.range K q.out⁻¹ : ResIndex φ K)) fun q ↦ ?_
  refine ⟨(q.out⁻¹ : G), Eq.trans ?_ (DoubleCoset.out_eq' q)⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul φ.toMonoidHom.range q.out⁻¹
  refine DoubleCoset.eq.2 ⟨h, h.2, 1, one_mem _, ?_⟩
  rw [hh]
  group

/-- **The cells of the restriction**: the cell `G/K × Dⁿ` gives the cells
`Γ/φ⁻¹(g K g⁻¹) × Dⁿ`, one for each double coset `φ(Γ) g K`. -/
def FiniteCellData.res (hφ : φ.toMonoidHom.range.FiniteIndex) {Z : GSpaceCat.{u} G}
    (D : FiniteCellData Z) : FiniteCellData (GSpaceCat.res φ Z) where
  ι n := Σ i : D.ι n, ResIndex φ (D.isotropy i)
  finite := by
    have := D.finite
    have := fun K ↦ finite_resIndex φ hφ K
    exact Finite.of_equiv (Σ p : Σ n, D.ι n, ResIndex φ (D.isotropy p.2))
      (Equiv.sigmaAssoc fun n (i : D.ι n) ↦ ResIndex φ (D.isotropy i))
  isotropy p := conjComap φ (D.isotropy p.1) p.2.out
  isClosed_isotropy p := isClosed_conjComap φ (D.isClosed_isotropy p.1) _
  charMap p := ⟨fun x ↦ resPt φ (p.2.out • D.charMap p.1 x),
    (D.charMap p.1).continuous.const_smul p.2.out⟩
  smul_charMap p γ hγ x :=
    resPt_smul_mem_fixedSet φ (fun k hk ↦ D.smul_charMap p.1 k hk x) _ γ hγ
  injective := by
    rintro n ⟨i, o⟩ ⟨j, o'⟩ γ δ x y hx hy e
    have e' : (φ γ * o.out) • D.charMap i x = (φ δ * o'.out) • D.charMap j y := by
      rw [mul_smul, mul_smul]
      exact e
    obtain ⟨rfl, h1, h2⟩ := D.injective hx hy e'
    have h3 : o = o' := by
      rw [← DoubleCoset.out_eq' o, ← DoubleCoset.out_eq' o']
      refine DoubleCoset.eq.2 ⟨φ (δ⁻¹ * γ), ⟨δ⁻¹ * γ, rfl⟩, _, h2, ?_⟩
      rw [map_mul, map_inv]
      group
    subst h3
    refine ⟨rfl, h1, (mem_conjComap φ).2 ?_⟩
    rw [map_mul, map_inv]
    convert h2 using 1
    group
  dim_eq := by
    rintro n m ⟨i, o⟩ ⟨j, o'⟩ γ δ x y hx hy e
    have e' : (φ γ * o.out) • D.charMap i x = (φ δ * o'.out) • D.charMap j y := by
      rw [mul_smul, mul_smul]
      exact e
    exact D.dim_eq hx hy e'
  exists_eq z := by
    obtain ⟨n, i, g, x, hx, h⟩ := D.exists_eq z
    let o : ResIndex φ (D.isotropy i) := DoubleCoset.mk _ _ g
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, hg⟩ := DoubleCoset.eq.1 (DoubleCoset.out_eq' o)
    refine ⟨n, ⟨i, o⟩, γ, x, hx, Eq.trans ?_ h⟩
    change φ γ • o.out • D.charMap i x = _
    rw [hg, mul_smul, mul_smul, D.smul_charMap i k hk]
    rfl
  boundary := by
    rintro n ⟨i, o⟩ x hx
    obtain ⟨m, hm, j, g, y, hy, h⟩ := D.boundary i x hx
    let o' : ResIndex φ (D.isotropy j) := DoubleCoset.mk _ _ (o.out * g)
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, hg⟩ := DoubleCoset.eq.1 (DoubleCoset.out_eq' o')
    refine ⟨m, hm, ⟨j, o'⟩, γ, y, hy, ?_⟩
    change φ γ • o'.out • D.charMap j y = o.out • D.charMap i x
    rw [← h, ← mul_smul o.out, hg, mul_smul, mul_smul, D.smul_charMap j k hk]
    rfl

/-- The restriction of a finite `G`-complex along `φ : Γ → G`. -/
def FiniteGComplex.res [CompactSpace Γ] (hφ : φ.toMonoidHom.range.FiniteIndex)
    (Z : FiniteGComplex G) : FiniteGComplex Γ :=
  have := Z.t2Space
  have : T2Space (GSpaceCat.res φ Z.space) := inferInstanceAs (T2Space Z.space)
  (Z.cellData.res φ hφ).toComplex

/-- The orbit `G/K` as a complex with one cell. -/
def FiniteCellData.orbit {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    FiniteCellData (FiniteGComplex.orbit K hK).space where
  ι n := ULift (PLift (n = 0))
  finite := Finite.of_injective (β := Unit) (fun _ ↦ ()) (by
    rintro ⟨n, ⟨⟨rfl⟩⟩⟩ ⟨m, ⟨⟨rfl⟩⟩⟩ _
    rfl)
  isotropy _ := K
  isClosed_isotropy _ := hK
  charMap _ := .const _ (((1 : G) : G ⧸ K))
  smul_charMap _ k hk _ := QuotientGroup.eq.2 (by simpa using hk)
  injective := by
    rintro _ ⟨⟨rfl⟩⟩ ⟨⟨_⟩⟩ g h x y - - e
    refine ⟨rfl, Subsingleton.elim _ _, ?_⟩
    have e' : ((g * 1 : G) : G ⧸ K) = ((h * 1 : G) : G ⧸ K) := e
    simpa using QuotientGroup.eq.1 e'
  dim_eq := by
    rintro _ _ ⟨⟨rfl⟩⟩ ⟨⟨rfl⟩⟩ _ _ _ _ _ _ _
    rfl
  exists_eq z := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨0, ⟨⟨rfl⟩⟩, g, CubeDisk.center 0, by simp, congrArg _ (mul_one g)⟩
  boundary := by
    rintro _ ⟨⟨rfl⟩⟩ x hx
    rw [show (x : Fin 0 → ℝ) = 0 from Subsingleton.elim _ _, norm_zero] at hx
    exact absurd hx zero_ne_one

/-! ### The homomorphism `U(φ)` -/

/-- The type of the cell of the restriction which belongs to a cell `p` and the double coset `o`. -/
def FiniteCellData.resClass {Z X : GSpaceCat.{u} G} (D : FiniteCellData Z) (f : Z ⟶ X)
    (p : Σ n, D.ι n) (o : ResIndex φ (D.isotropy p.2)) : ComponentClass Γ (GSpaceCat.res φ X) :=
  .ofPoint (conjComap φ (D.isotropy p.2) o.out) (isClosed_conjComap φ (D.isClosed_isotropy p.2) _)
    (resPt_smul_mem_fixedSet φ (x := f.toFun (D.charMap p.2 (CubeDisk.center p.1)))
      (fun k hk ↦ by rw [← f.map_smul, D.smul_charMap p.2 k hk]) o.out)

namespace UniversalAdditiveGroupOver

variable [CompactSpace Γ] [T2Space Γ] [FiniteFixedOrbits Γ]

/-- The class of the restriction of `G/K → X`. -/
def resOrbit (hφ : φ.toMonoidHom.range.FiniteIndex) {X : GSpaceCat.{u} G} {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {x : X} (hx : x ∈ fixedSet K X) :
    UniversalAdditiveGroupOver (GSpaceCat.res φ X) :=
  mk (Z := (FiniteGComplex.orbit K hK).res φ hφ) (GSpaceCat.resHom φ (orbitHom hK hx))

/-- The restrictions of isomorphic objects of `π₀(G, X)` have the same class. -/
theorem resOrbit_eq (hφ : φ.toMonoidHom.range.FiniteIndex) {X : GSpaceCat.{u} G}
    {K L : Subgroup G} {hK : IsClosed (K : Set G)} {hL : IsClosed (L : Set G)} {x y : X}
    {hx : x ∈ fixedSet K X} {hy : y ∈ fixedSet L X}
    (h : ComponentClass.ofPoint K hK hx = ComponentClass.ofPoint L hL hy) :
    resOrbit φ hφ hK hx = resOrbit φ hφ hL hy := by
  obtain ⟨σ, hσ, h'⟩ := exists_orbit_equiv h
  exact (of (GSpaceCat.res φ X)).congr' (Z₀ := (FiniteGComplex.orbit K hK).res φ hφ)
    (Z₁ := (FiniteGComplex.orbit L hL).res φ hφ) (GSpaceCat.resHom φ σ) (hσ.resHom φ)
    (h'.resHom φ)

/-- The class of the restriction of `f : Z → X`, for every presentation of the cells of `Z`: each
cell `G/K × Dⁿ` contributes `(-1)ⁿ` times the sum over the double cosets `φ(Γ) g K`. -/
theorem mk_resHom_eq (hφ : φ.toMonoidHom.range.FiniteIndex) {X : GSpaceCat.{u} G}
    (Z : FiniteGComplex G) (D : FiniteCellData Z.space) (f : Z.space ⟶ X) :
    mk (Z := Z.res φ hφ) (GSpaceCat.resHom φ f) = ∑ᶠ p : Σ n, D.ι n, (-1 : ℤ) ^ p.1 •
      ∑ᶠ o : ResIndex φ (D.isotropy p.2), orbitClass (D.resClass φ f p o) := by
  classical
  have := Z.t2Space
  have : T2Space (GSpaceCat.res φ Z.space) := inferInstanceAs (T2Space Z.space)
  have hD := D.finite
  have hR := fun K ↦ finite_resIndex φ hφ K
  have h0 : mk (Z := Z.res φ hφ) (GSpaceCat.resHom φ f) =
      mk (Z := (D.res φ hφ).toComplex) (GSpaceCat.resHom φ f) :=
    (of (GSpaceCat.res φ X)).congr' (Z₀ := Z.res φ hφ) (Z₁ := (D.res φ hφ).toComplex) (𝟙 _)
      (GSpaceCat.isGHomotopyEquiv_id _) (GSpaceCat.gHomotopic_refl _)
  refine h0.trans (((D.res φ hφ).apply_toComplex (of (GSpaceCat.res φ X))
    (GSpaceCat.resHom φ f)).trans ?_)
  have hF : Finite (Σ p : Σ n, D.ι n, ResIndex φ (D.isotropy p.2)) := inferInstance
  have : Fintype (Σ n, D.ι n) := Fintype.ofFinite _
  have : ∀ p : Σ n, D.ι n, Fintype (ResIndex φ (D.isotropy p.2)) := fun p ↦ Fintype.ofFinite _
  refine (finsum_eq_of_bijective (Equiv.sigmaAssoc fun n (i : D.ι n) ↦ ResIndex φ (D.isotropy i))
    (Equiv.bijective _) (f := fun p ↦ (-1 : ℤ) ^ p.1.1 •
      orbitClass (D.resClass φ f p.1 p.2)) fun p ↦ ?_).symm.trans ?_
  · refine congrArg _ (congrArg orbitClass (Eq.symm ?_))
    refine ComponentClass.ofPoint_eq_of_smul 1 (fun h ↦ ?_) ?_
    · rw [inv_one, one_mul, mul_one]
      rfl
    · rw [one_smul]
      exact f.map_smul _ _
  · rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [finsum_eq_sum_of_fintype, Finset.smul_sum]

/-- The class of the restriction of `G/K → X` is the sum over the double cosets `φ(Γ) g K`. -/
theorem resOrbit_eq_finsum (hφ : φ.toMonoidHom.range.FiniteIndex) {X : GSpaceCat.{u} G}
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {x : X} (hx : x ∈ fixedSet K X) :
    resOrbit φ hφ hK hx = ∑ᶠ o : ResIndex φ K, orbitClass (.ofPoint (X := GSpaceCat.res φ X)
      (conjComap φ K o.out) (isClosed_conjComap φ hK _) (resPt_smul_mem_fixedSet φ hx o.out)) := by
  refine (mk_resHom_eq φ hφ (FiniteGComplex.orbit K hK) (.orbit hK) (orbitHom hK hx)).trans ?_
  refine (finsum_eq_single _ (⟨0, ⟨⟨rfl⟩⟩⟩ : Σ n, (FiniteCellData.orbit hK).ι n) (by
    rintro ⟨n, ⟨⟨rfl⟩⟩⟩ h
    exact absurd rfl h)).trans ?_
  refine (one_smul ℤ _).trans (finsum_congr fun o ↦
    congrArg (orbitClass (X := GSpaceCat.res φ X)) ?_)
  refine ComponentClass.ofPoint_eq_of_smul 1 (fun h ↦ ?_) ?_
  · rw [inv_one, one_mul, mul_one]
    rfl
  · rw [one_smul]
    exact congrArg (fun y ↦ resPt φ (o.out • y)) (one_smul G x)

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] {X Y : GSpaceCat.{u} G}

/-- **The homomorphism `U(φ) : U(G; X) → U(Γ; X)`**, `[f] ↦ [f]`, induced by restriction along
`φ : Γ → G` (tom Dieck IV(1.22)), when the image of `φ` has finite index in `G`. -/
def restrict (hφ : φ.toMonoidHom.range.FiniteIndex) :
    UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver (GSpaceCat.res φ X) :=
  ofClasses fun c ↦ resOrbit φ hφ c.exists_eq_ofPoint.choose_spec.choose
    c.exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose

theorem restrict_orbitClass (hφ : φ.toMonoidHom.range.FiniteIndex) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {x : X} (hx : x ∈ fixedSet K X) :
    restrict φ hφ (orbitClass (.ofPoint K hK hx)) = resOrbit φ hφ hK hx := by
  rw [restrict, ofClasses_orbitClass]
  exact resOrbit_eq φ hφ (ComponentClass.ofPoint K hK
    hx).exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose_spec.symm

theorem restrict_mk (hφ : φ.toMonoidHom.range.FiniteIndex) {Z : FiniteGComplex G}
    (f : Z.space ⟶ X) :
    restrict φ hφ (mk f) = mk (Z := Z.res φ hφ) (GSpaceCat.resHom φ f) := by
  rw [mk_eq_cellSumOver, FiniteGComplex.map_cellSumOver]
  refine Eq.trans ?_ (mk_resHom_eq φ hφ Z Z.cellData f).symm
  refine finsum_congr fun p ↦ congrArg _ ?_
  exact (restrict_orbitClass φ hφ _ _).trans (resOrbit_eq_finsum φ hφ _ _)

/-- Restriction is natural in `X`. -/
theorem restrict_map (hφ : φ.toMonoidHom.range.FiniteIndex) (ψ : X ⟶ Y)
    (x : UniversalAdditiveGroupOver X) :
    restrict φ hφ (map ψ x) = map (GSpaceCat.resHom φ ψ) (restrict φ hφ x) := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  rw [map_mk, restrict_mk, restrict_mk]
  exact (map_mk (Z := Z.res φ hφ) (GSpaceCat.resHom φ ψ) (GSpaceCat.resHom φ f)).symm

end UniversalAdditiveGroupOver

/-! ### The product for a finite group -/

section Diagonal

variable (G) in
/-- The diagonal `G → G × G`. -/
def diagHom : G →ₜ* G × G := (ContinuousMonoidHom.id G).prod (ContinuousMonoidHom.id G)

/-- The `G`-space `X × Y` with the diagonal action. -/
def GSpaceCat.diagProd (X Y : GSpaceCat.{u} G) : GSpaceCat.{u} G := res (diagHom G) (X.extProd Y)

omit [IsTopologicalGroup G] in
theorem GSpaceCat.smul_diagProd {X Y : GSpaceCat.{u} G} (g : G) (x : X) (y : Y) :
    g • resPt (diagHom G) (extPt x y) = resPt (diagHom G) (extPt (g • x) (g • y)) := rfl

variable [DiscreteTopology G] [Finite G] {X Y : GSpaceCat.{u} G}

omit [IsTopologicalGroup G] in
/-- The map `f × g : Z × W → X × Y`, for the diagonal actions. -/
def FiniteGComplex.prodHom {Z W : FiniteGComplex G} (f : Z.space ⟶ X) (g : W.space ⟶ Y) :
    (Z.prod W).space ⟶ X.diagProd Y where
  toFun := ⟨fun p : Z.space × W.space ↦ resPt (diagHom G) (extPt (f.toFun p.1) (g.toFun p.2)),
    (f.toFun.continuous.comp continuous_fst).prodMk (g.toFun.continuous.comp continuous_snd)⟩
  map_smul a _ := Prod.ext (f.map_smul a _) (g.map_smul a _)

namespace UniversalAdditiveGroupOver

/-- **The bilinear map `U(G; X) × U(G; Y) → U(G; X × Y)`** for a finite group: the restriction of
the external product along the diagonal (tom Dieck IV(1.24)). -/
def diagMul : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver Y →+
    UniversalAdditiveGroupOver (X.diagProd Y) :=
  (AddMonoidHom.compHom (restrict (diagHom G) inferInstance)).comp extMul

/-- `[f] [g] = [f × g]`. -/
theorem diagMul_mk {Z W : FiniteGComplex G} (f : Z.space ⟶ X) (g : W.space ⟶ Y) :
    diagMul (mk f) (mk g) = mk (FiniteGComplex.prodHom f g) := by
  change restrict (diagHom G) inferInstance (extMul (mk f) (mk g)) = _
  rw [extMul_mk]
  refine (restrict_mk (diagHom G) inferInstance (Z := Z.extProd W) (extProdHom f g)).trans ?_
  let σ : ((Z.extProd W).res (diagHom G) inferInstance).space ⟶ (Z.prod W).space :=
    ⟨⟨fun p ↦ p, continuous_id⟩, fun _ _ ↦ rfl⟩
  exact (of (X.diagProd Y)).congr' σ
    (GSpaceCat.isGHomotopyEquiv_of_homeomorph σ (.refl (Z.space × W.space)) fun _ ↦ rfl)
    (GSpaceCat.gHomotopic_refl _)

section Point

variable [Unique X] [Unique Y]

instance : Unique (X.diagProd Y) :=
  ⟨⟨resPt (diagHom G) (extPt default default)⟩, fun _ ↦
    Prod.ext (Unique.eq_default _) (Unique.eq_default _)⟩

/-- **The product for points is the product of the ring `U(G)`** (tom Dieck IV(1.24)): under the
isomorphisms `U(G; pt) ≅ U(G)` the map `diagMul` becomes the multiplication, `u(Z⁺) u(W⁺) =
u((Z × W)⁺)`. -/
theorem pointEquiv_diagMul (x : UniversalAdditiveGroupOver X) (y : UniversalAdditiveGroupOver Y) :
    pointEquiv (X.diagProd Y) (diagMul x y) = pointEquiv X x * pointEquiv Y y := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  obtain ⟨W, g, rfl⟩ := mk_surjective y
  rw [diagMul_mk, pointEquiv_mk, pointEquiv_mk, pointEquiv_mk]
  refine (UniversalAdditiveGroup.burnsideEquiv G).injective ?_
  rw [UniversalAdditiveGroup.burnsideEquiv_mul, UniversalAdditiveGroup.burnsideEquiv_of,
    UniversalAdditiveGroup.burnsideEquiv_of, UniversalAdditiveGroup.burnsideEquiv_of,
    FiniteGComplex.cellSum_plus, FiniteGComplex.cellSum_plus, FiniteGComplex.cellSum_plus,
    FiniteGComplex.cellSum_prod]

end Point

end UniversalAdditiveGroupOver

end Diagonal

end TopComb
