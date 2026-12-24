module

public import TopComb.TransformationGroups.AdmissiblePairs
public import TopComb.TransformationGroups.AssociatedBundle
public import TopComb.TransformationGroups.OneOrbitType

/-!
# The fibres of `M(X, Y) → X/G`

For `G`-spaces `X` and `Y` let `I(X, Y) = {(x, y) | G_x ⊆ G_y}`, `M(X, Y) = I(X, Y)/G` and
`q : M(X, Y) → X/G`, `G (x, y) ↦ G x` (T. tom Dieck, *Transformation Groups*, Section I.7).

* `TopComb.isotropyPairsFiberHomeomorph`: for a compact group `G` and a `T₁`-space `X`, the fibre
  of `q` over the orbit `G x` is homeomorphic to `Y^H`, `H = G_x`, through `y ↦ G (x, y)`
  (Exercise I.(7.5).2).
* `TopComb.HasEquivariantCharts.exists_isStructureBundle_isotropyPairsProj`: if `p : X → B` is a
  principal `G`-bundle, `M(X, Y) = (X × Y)/G → X/G ≅ B` is a fibre bundle with fibre `Y` and
  structure group `G` (Exercise I.(7.5).3). It is the associated bundle `Y ×_G X → B`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti

namespace TopComb

/-! ### The fibre over an orbit -/

section Fibre

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- For a point `x` of `X` and `y ∈ Y^{G_x}`, the pair `(x, y)` lies in `I(X, Y)`. -/
theorem prodMk_mem_isotropyPairs {x : X} {y : Y} :
    (x, y) ∈ isotropyPairs G X Y ↔ y ∈ fixedPoints (stabilizer G x) Y :=
  ⟨fun h g => h g.2, fun h g hg => h ⟨g, hg⟩⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

variable (G Y) in
/-- The map `Y^H → q⁻¹(G x)`, `y ↦ G (x, y)`, for `H = G_x`, into the fibre over the orbit `G x` of
the map `q : M(X, Y) → X/G`. -/
def isotropyPairsFiberMap (x : X) (y : fixedPoints (stabilizer G x) Y) :
    isotropyPairsProj G X Y ⁻¹' {(Quotient.mk _ x : orbitRel.Quotient G X)} :=
  ⟨Quotient.mk _ (⟨(x, y), prodMk_mem_isotropyPairs.2 y.2⟩ : isotropyPairs G X Y), rfl⟩

/-- The map `y ↦ G (x, y)` of `Y^H`, `H = G_x`, to the fibre of `q` over `G x` is a bijection. -/
theorem bijective_isotropyPairsFiberMap (x : X) : Bijective (isotropyPairsFiberMap G Y x) := by
  constructor
  · intro y y' h
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h)
    have hx : g • x = x := congrArg (fun w : isotropyPairs G X Y => (w : X × Y).1) hg
    have hy : g • (y' : Y) = y := congrArg (fun w : isotropyPairs G X Y => (w : X × Y).2) hg
    exact Subtype.ext (hy.symm.trans (y'.2 ⟨g, hx⟩))
  · rintro ⟨m, hm⟩
    obtain ⟨w, rfl⟩ := Quotient.exists_rep m
    obtain ⟨g, hg⟩ := Quotient.exact (s := orbitRel G X) hm.symm
    have hg' : g • (w : X × Y).1 = x := hg
    have hw : (x, g • (w : X × Y).2) ∈ isotropyPairs G X Y := by
      rw [← hg']
      exact (isotropyPairs G X Y).smul_mem g w.2
    refine ⟨⟨_, prodMk_mem_isotropyPairs.1 hw⟩, Subtype.ext (Quotient.sound ⟨g, ?_⟩)⟩
    exact Subtype.ext (Prod.ext hg' rfl)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]
  [ContinuousSMul G Y] [T1Space X]

variable (G Y) in
/-- **The fibres of `M(X, Y) → X/G`** (tom Dieck, *Transformation Groups*, Exercise I.(7.5).2). For
a compact group `G` and `G`-spaces `X` and `Y`, `X` a `T₁`-space, the fibre of `q : M(X, Y) → X/G`
over the orbit `G x` is homeomorphic to `Y^H`, `H = G_x`, through `y ↦ G (x, y)`. -/
def isotropyPairsFiberHomeomorph (x : X) :
    fixedPoints (stabilizer G x) Y ≃ₜ
      isotropyPairsProj G X Y ⁻¹' {(Quotient.mk _ x : orbitRel.Quotient G X)} := by
  let j : fixedPoints (stabilizer G x) Y → isotropyPairs G X Y :=
    fun y => ⟨(x, y), prodMk_mem_isotropyPairs.2 y.2⟩
  have hj : IsClosedEmbedding j := by
    have h1 : IsEmbedding fun y : fixedPoints (stabilizer G x) Y => (x, (y : Y)) :=
      (isEmbedding_prodMkRight x).comp .subtypeVal
    refine ⟨.of_comp (h1.continuous.subtype_mk _) continuous_subtype_val h1, ?_⟩
    have h2 : range j = {w : isotropyPairs G X Y | (w : X × Y).1 = x} := by
      ext w
      refine ⟨fun ⟨y, hy⟩ => hy ▸ rfl, fun hw => ?_⟩
      obtain ⟨⟨x', y⟩, hxy⟩ := w
      obtain rfl : x' = x := hw
      exact ⟨⟨y, prodMk_mem_isotropyPairs.1 hxy⟩, rfl⟩
    rw [h2]
    exact isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  have hc : IsClosedMap (isotropyPairsFiberMap G Y x) := by
    have h3 : IsClosedMap ((Quotient.mk (orbitRel G (isotropyPairs G X Y))) ∘ j) :=
      isClosedMap_orbitRel_mk.comp hj.isClosedMap
    intro C hC
    have h4 := (h3 C hC).preimage (continuous_subtype_val :
      Continuous fun m : isotropyPairsProj G X Y ⁻¹' {(Quotient.mk _ x : orbitRel.Quotient G X)} =>
        (m : orbitRel.Quotient G (isotropyPairs G X Y)))
    convert h4 using 1
    ext m
    refine ⟨fun ⟨y, hy, hm⟩ => ⟨y, hy, congrArg Subtype.val hm⟩,
      fun ⟨y, hy, hm⟩ => ⟨y, hy, Subtype.ext hm⟩⟩
  exact (Equiv.ofBijective _ (bijective_isotropyPairsFiberMap x)).toHomeomorphOfContinuousClosed
    ((continuous_quotient_mk'.comp hj.continuous).subtype_mk _) hc

/-- The homeomorphism from `Y^H` to the fibre over `G x` sends `y` to `G (x, y)`. -/
theorem isotropyPairsFiberHomeomorph_apply (x : X) (y : fixedPoints (stabilizer G x) Y) :
    (isotropyPairsFiberHomeomorph G Y x y : orbitRel.Quotient G (isotropyPairs G X Y)) =
      Quotient.mk _ (⟨(x, y), prodMk_mem_isotropyPairs.2 y.2⟩ : isotropyPairs G X Y) :=
  rfl

end Fibre

/-! ### Change of the total space of a bundle -/

section CompHomeomorph

variable {F X X' B K : Type*} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace B] [TopologicalSpace K]

/-- The chart `e⁻¹ ∘ φ` of `p ∘ e`, for a chart `φ` of `p : X → B` and a homeomorphism
`e : X' ≅ X`. -/
def BundleChart.compHomeomorph {p : X → B} (φ : BundleChart F p) (e : X' ≃ₜ X) :
    BundleChart F (p ∘ e) where
  base := φ.base
  isOpen_base := φ.isOpen_base
  toHomeomorph := φ.toHomeomorph.trans
    (e.subtype (p := fun x => p (e x) ∈ φ.base) (q := fun x => p x ∈ φ.base) fun _ => Iff.rfl).symm
  proj_toHomeomorph z := (congrArg p (e.apply_symm_apply (φ z))).trans (φ.proj_apply z)

/-- The value of the chart `e⁻¹ ∘ φ`. -/
theorem BundleChart.compHomeomorph_apply {p : X → B} (φ : BundleChart F p) (e : X' ≃ₜ X)
    (z : F × φ.base) : (φ.compHomeomorph e).toFun z = e.symm (φ z) :=
  rfl

/-- If `p : X → B` is a bundle with fibre `F` and structure group `K` and `e : X' ≅ X` is a
homeomorphism, `p ∘ e` is a bundle with fibre `F` and structure group `K`, with the charts
`e⁻¹ ∘ φ`. -/
theorem IsStructureBundle.compHomeomorph {r : F → K → F} {p : X → B} {Φ : Set (BundleChart F p)}
    (hΦ : IsStructureBundle r p Φ) (e : X' ≃ₜ X) :
    IsStructureBundle r (p ∘ e) ((fun φ => φ.compHomeomorph e) '' Φ) where
  continuous_proj := hΦ.continuous_proj.comp e.continuous
  exists_mem b := by
    obtain ⟨φ, hφ, hb⟩ := hΦ.exists_mem b
    exact ⟨_, ⟨φ, hφ, rfl⟩, hb⟩
  restrict_mem := by
    rintro _ ⟨φ, hφ, rfl⟩ V hV hVU
    exact ⟨φ.restrict V hV hVU, hΦ.restrict_mem φ hφ V hV hVU, rfl⟩
  exists_transition := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ h
    obtain ⟨θ, hθ⟩ := hΦ.exists_transition φ hφ ψ hψ h
    exact ⟨θ, fun f u => congrArg e.symm (hθ f u)⟩

end CompHomeomorph

/-! ### The bundle over the orbit space of a principal bundle -/

section Principal

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- If `I(X, Y) = X × Y`, then `M(X, Y) ≅ Y ×_G X`, `G (x, y) ↦ [y, x]`. -/
def isotropyPairsBalancedHomeomorph (h : ∀ z : X × Y, z ∈ isotropyPairs G X Y) :
    orbitRel.Quotient G (isotropyPairs G X Y) ≃ₜ BalancedProduct G Y X :=
  orbitQuotientCongr
    { toFun := fun w => (w : X × Y).swap
      invFun := fun z => ⟨z.swap, h _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun _ _ => rfl

/-- The homeomorphism `M(X, Y) ≅ Y ×_G X` sends `G (x, y)` to `[y, x]`. -/
theorem isotropyPairsBalancedHomeomorph_mk (h : ∀ z : X × Y, z ∈ isotropyPairs G X Y)
    (w : isotropyPairs G X Y) : isotropyPairsBalancedHomeomorph h (Quotient.mk _ w) =
      BalancedProduct.mk G (w : X × Y).2 (w : X × Y).1 :=
  rfl

/-- **The bundle `M(X, Y) → X/G` of a principal bundle** (tom Dieck, *Transformation Groups*,
Exercise I.(7.5).3). Let `p : X → B` be a principal `G`-bundle, so that `X/G ≅ B` and
`M(X, Y) = (X × Y)/G`. The map `q : M(X, Y) → X/G`, followed by `X/G ≅ B`, is a fibre bundle with
fibre `Y` and structure group `G`, acting on `Y` through the given action (`y g = g⁻¹ y`): the
charts are the restrictions of the maps `(y, b) ↦ G (φ(e, b), y)` for equivariant charts `φ` of
`p`. -/
theorem HasEquivariantCharts.exists_isStructureBundle_isotropyPairsProj [TopologicalSpace G]
    [IsTopologicalGroup G] [ContinuousSMul G Y] {B : Type*} [TopologicalSpace B] {p : X → B}
    (hp : HasEquivariantCharts G p) :
    ∃ Φ : Set (BundleChart Y (hp.orbitHomeomorph ∘ isotropyPairsProj G X Y)),
      IsStructureBundle (fun (y : Y) (g : G) => g⁻¹ • y) _ Φ ∧
        ∀ ψ ∈ Φ, ∃ (φ : BundleChart G p) (_ : φ.IsEquivariant) (hb : ψ.base ⊆ φ.base),
          ∀ (y : Y) (b : ψ.base), ψ (y, b) = Quotient.mk _
            (⟨(φ (1, inclusion hb b), y), (hp.isAdmissible (Y := Y)).2 _⟩ :
              isotropyPairs G X Y) := by
  have hI := (hp.isAdmissible (Y := Y)).2
  let e := isotropyPairsBalancedHomeomorph hI
  have h := (hp.isStructureBundle_balanced (F := Y)).compHomeomorph e
  have he : balancedProj G Y p ∘ e = hp.orbitHomeomorph ∘ isotropyPairsProj G X Y := by
    funext m
    obtain ⟨w, rfl⟩ := Quotient.exists_rep m
    exact hp.proj_balancedProj_mk (w : X × Y).2 (w : X × Y).1
  rw [← he]
  refine ⟨_, h, ?_⟩
  rintro _ ⟨ψ, ⟨φ, hφ, hb, hψ⟩, rfl⟩
  refine ⟨φ, hφ, hb, fun y b => ?_⟩
  refine (congrArg e.symm (hψ y b)).trans ?_
  rw [Homeomorph.symm_apply_eq]
  rfl

end Principal

end TopComb
