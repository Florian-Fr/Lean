module

public import TopComb.EquivariantHomotopy.DegreeCongruences.BottCoefficients
public import TopComb.KTheory.EquivariantStable.SelfMapCoefficients

/-!
# K-theory degrees of pointed equivariant maps of representation spheres

Let `V` and `W` be unitary representations of a finite group `G` and let `f : S^V → S^W` be a
pointed `G`-map. The class `f^* b_W ∈ K_G(S^V)` restricts to zero at the base point. Hence there is
a unique element `a(f) ∈ R(G)` with `f^* b_W = a(f) b_V`, where `b_V` and `b_W` are the Bott
classes. This is the element `TopComb.EquivariantThom.pointedBottCoefficient`.

* `pull_pointedBottCoefficient`, `pointedBottCoefficient_eq`: the defining property and the
  uniqueness.
* `pointedBottCoefficient_id`, `pointedBottCoefficient_comp`, `pointedBottCoefficient_homotopic`,
  `pointedBottCoefficient_infty`: the identity, compositions, homotopies, the constant map.
* `pointedBottCoefficient_linSphereHom`: linear isomorphisms have the degree `1`.
* `pointedBottCoefficient_mul_lambda`: if `f(0) = 0`, then `a(f) λ₋₁(V) = λ₋₁(W)`.
* `pointedBottCoefficient_of_smash`: the degree of `f ∧ k` is the product `a(f) a(k)`; the map
  `f ∧ k` on the sphere of a direct sum is `onePointSmash`.
* `pointedBottCoefficient_res`: the compatibility with homomorphisms of groups.
* `pull_complexBottK_pointed`: the statement for complex representations without a chosen inner
  product.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II, Section 5, p. 134.
-/

@[expose] public section

noncomputable section

open TauCeti Topology Module
open scoped OnePoint

universe u u'

namespace TopComb

/-! ### Smash products of maps of spheres -/

section Smash

variable {U V X U' V' X' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U']
  [NormedSpace ℝ U'] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup X']
  [NormedSpace ℝ X']

/-- **The map** `f ∧ k : S^X → S^{X'}` for maps `f : S^U → S^{U'}` and `k : S^V → S^{V'}` and
isomorphisms `φ : U ⊕ V → X` and `ψ : U' ⊕ V' → X'`. It sends `φ(u, v)` to `ψ(f(u), k(v))`. -/
def onePointSmash (φ : (U × V) ≃ₗ[ℝ] X) (ψ : (U' × V') ≃ₗ[ℝ] X')
    (f : OnePoint U → OnePoint U') (k : OnePoint V → OnePoint V') (x : OnePoint X) :
    OnePoint X' := x.elim ∞ fun x ↦ sphereAdd ψ (f (φ.symm x).1, k (φ.symm x).2)

variable (φ : (U × V) ≃ₗ[ℝ] X) (ψ : (U' × V') ≃ₗ[ℝ] X') {f : OnePoint U → OnePoint U'}
  {k : OnePoint V → OnePoint V'}

/-- For pointed maps, `(f ∧ k)(u ∧ v) = f(u) ∧ k(v)`. -/
theorem onePointSmash_sphereAdd (hf : f ∞ = ∞) (hk : k ∞ = ∞) (p : OnePoint U × OnePoint V) :
    onePointSmash φ ψ f k (sphereAdd φ p) = sphereAdd ψ (f p.1, k p.2) := by
  obtain ⟨p, q⟩ := p
  cases p with
  | infty => exact (congrArg (fun z ↦ sphereAdd ψ (z, k q)) hf).symm
  | coe u =>
    cases q with
    | infty =>
      exact ((congrArg (fun z ↦ sphereAdd ψ (f u, z)) hk).trans (sphereAdd_infty_right ψ _)).symm
    | coe v =>
      change sphereAdd ψ (f (φ.symm (φ (u, v))).1, k (φ.symm (φ (u, v))).2) = _
      rw [φ.symm_apply_apply]

/-- The map `f ∧ k` is continuous if `f` and `k` are continuous and pointed. -/
theorem continuous_onePointSmash [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V'] (hf : f ∞ = ∞) (hk : k ∞ = ∞)
    (hfc : Continuous f) (hkc : Continuous k) : Continuous (onePointSmash φ ψ f k) := by
  refine (isCollapse_sphereAdd φ).isQuotientMap.continuous_iff.2 ?_
  exact ((continuous_sphereAdd ψ).comp ((hfc.comp continuous_fst).prodMk
    (hkc.comp continuous_snd))).congr fun p ↦ (onePointSmash_sphereAdd φ ψ hf hk p).symm

end Smash

namespace EquivariantThom

open BurnsideRing ExteriorCharacters EquivariantStable

/-! ### The degree -/

section Degree

variable {G : Type u} [Group G] [Finite G] {U V W X : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U] [IsIsometricSMul G U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] [IsIsometricSMul G V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W] [IsIsometricSMul G W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] [DistribMulAction G X]
  [SMulCommClass G ℂ X] [IsIsometricSMul G X]

/-- The class `f^* b_W` is a multiple of the Bott class `b_V`. -/
theorem exists_pointedBottCoefficient (f : OnePoint V →[G] OnePoint W) (hf : Continuous f)
    (h : f ∞ = ∞) :
    ∃ r : repRing ℂ G, pullContinuousK f hf (repBottK G W) = r • repBottK G V :=
  exists_smul_repBottK_eq ((pull_pull (k := constInfty W _) (hk := continuous_const)
    (fun _ ↦ h) _).trans (pull_infty_repBottK _))

/-- **The K-theory degree** `a(f) ∈ R(G)` of a pointed `G`-map `f : S^V → S^W` of representation
spheres, the element with `f^* b_W = a(f) b_V`. -/
def pointedBottCoefficient (f : OnePoint V →[G] OnePoint W) (hf : Continuous f) (h : f ∞ = ∞) :
    repRing ℂ G := (exists_pointedBottCoefficient f hf h).choose

/-- The defining property `f^* b_W = a(f) b_V`. -/
theorem pull_pointedBottCoefficient (f : OnePoint V →[G] OnePoint W) (hf : Continuous f)
    (h : f ∞ = ∞) : pullContinuousK f hf (repBottK G W) =
      pointedBottCoefficient f hf h • repBottK G V :=
  (exists_pointedBottCoefficient f hf h).choose_spec

/-- The equation `f^* b_W = r b_V` determines `r`. -/
theorem pointedBottCoefficient_eq {f : OnePoint V →[G] OnePoint W} {hf : Continuous f}
    {h : f ∞ = ∞} {r : repRing ℂ G}
    (hr : pullContinuousK f hf (repBottK G W) = r • repBottK G V) :
    pointedBottCoefficient f hf h = r :=
  smul_repBottK_injective ((pull_pointedBottCoefficient f hf h).symm.trans hr)

/-- Maps which are equal have the same degree. -/
theorem pointedBottCoefficient_congr {f k : OnePoint V →[G] OnePoint W} {hf : Continuous f}
    {hk : Continuous k} {h : f ∞ = ∞} {h' : k ∞ = ∞} (e : ∀ x, f x = k x) :
    pointedBottCoefficient f hf h = pointedBottCoefficient k hk h' :=
  pointedBottCoefficient_eq ((pull_congr e _).trans (pull_pointedBottCoefficient k hk h'))

/-- The degree of the identity is `1`. -/
theorem pointedBottCoefficient_id :
    pointedBottCoefficient (MulActionHom.id G : OnePoint V →[G] OnePoint V) continuous_id rfl = 1 :=
  pointedBottCoefficient_eq ((pullContinuousK_id _).trans (one_smul _ _).symm)

/-- The degree of the constant map to the base point is `0`. -/
theorem pointedBottCoefficient_infty :
    pointedBottCoefficient (G := G) (constInfty W (OnePoint V)) continuous_const rfl = 0 :=
  pointedBottCoefficient_eq ((pull_infty_repBottK _).trans (zero_smul _ _).symm)

/-- **Compositions**: `a(k ∘ f) = a(k) a(f)`. -/
theorem pointedBottCoefficient_comp {f : OnePoint V →[G] OnePoint W} {hf : Continuous f}
    {h : f ∞ = ∞} {k : OnePoint W →[G] OnePoint X} {hk : Continuous k} {h' : k ∞ = ∞}
    {l : OnePoint V →[G] OnePoint X} {hl : Continuous l} {h'' : l ∞ = ∞}
    (e : ∀ x, k (f x) = l x) : pointedBottCoefficient l hl h'' =
      pointedBottCoefficient k hk h' * pointedBottCoefficient f hf h := by
  refine pointedBottCoefficient_eq ((pull_pull (hf := hf) (hg := hk) e _).symm.trans ?_)
  rw [pull_pointedBottCoefficient k hk h', pull_smul, pull_pointedBottCoefficient f hf h, mul_smul]

/-- **Homotopy invariance.** The maps of the homotopy need not be pointed, apart from the two
maps at its ends. -/
theorem pointedBottCoefficient_homotopic (h : unitInterval → (OnePoint V →[G] OnePoint W))
    (hc : Continuous fun p : unitInterval × OnePoint V ↦ h p.1 p.2) (h0 : h 0 ∞ = ∞)
    (h1 : h 1 ∞ = ∞) :
    pointedBottCoefficient (h 0) (hc.comp (Continuous.prodMk_right 0)) h0 =
      pointedBottCoefficient (h 1) (hc.comp (Continuous.prodMk_right 1)) h1 :=
  pointedBottCoefficient_eq ((DFunLike.congr_fun (pullContinuousK_homotopy h hc 0 1) _).trans
    (pull_pointedBottCoefficient (h 1) _ h1))

/-- The degree of the map given by a linear isomorphism which commutes with the action is `1`. -/
theorem pointedBottCoefficient_linSphereHom (e : V ≃ₗ[ℂ] W)
    (he : ∀ (g : G) v, e (g • v) = g • e v) :
    pointedBottCoefficient (linSphereHom e he) (continuous_linSphereHom e he) rfl = 1 :=
  pointedBottCoefficient_eq ((pull_linSphereHom_repBottK e he).trans (one_smul _ _).symm)

/-- **Euler classes**: if `f(0) = 0`, then `a(f) λ₋₁(V) = λ₋₁(W)`. -/
theorem pointedBottCoefficient_mul_lambda {f : OnePoint V →[G] OnePoint W} {hf : Continuous f}
    {h : f ∞ = ∞} (h0 : f (0 : V) = (0 : W)) :
    pointedBottCoefficient f hf h * lambda (repObj G V) = lambda (repObj G W) := by
  let Y := TrivialGSpace G PUnit.{1}
  refine productBundleK_injective_of_fixed (X := Y) PUnit.unit (fun _ ↦ rfl) ?_
  have h1 : productBundleK G Y (lambda (repObj G W)) = pointedBottCoefficient f hf h •
      productBundleK G Y (lambda (repObj G V)) :=
    (pull_origin_repBottK (V := W) Y).symm.trans ((pull_pull (f := constZero V Y)
      (hf := continuous_const) (g := f) (hg := hf) (k := constZero W Y)
        (hk := continuous_const) (fun _ ↦ h0) _).symm.trans
        ((congrArg _ (pull_pointedBottCoefficient f hf h)).trans
          ((pull_smul _ _ _ _).trans (congrArg (_ • ·) (pull_origin_repBottK Y)))))
  exact (map_mul _ _ _).trans ((Algebra.smul_def _ _).symm.trans h1.symm)

/-- If `f(0) = ∞`, then `a(f) λ₋₁(V) = 0`. -/
theorem pointedBottCoefficient_mul_lambda_eq_zero {f : OnePoint V →[G] OnePoint W}
    {hf : Continuous f} {h : f ∞ = ∞} (h0 : f (0 : V) = ∞) :
    pointedBottCoefficient f hf h * lambda (repObj G V) = 0 := by
  let Y := TrivialGSpace G PUnit.{1}
  refine productBundleK_injective_of_fixed (X := Y) PUnit.unit (fun _ ↦ rfl) ?_
  have h1 : 0 = pointedBottCoefficient f hf h • productBundleK G Y (lambda (repObj G V)) :=
    (pull_infty_repBottK (V := W) Y).symm.trans ((pull_pull (f := constZero V Y)
      (hf := continuous_const) (g := f) (hg := hf) (k := constInfty W Y)
        (hk := continuous_const) (fun _ ↦ h0) _).symm.trans
        ((congrArg _ (pull_pointedBottCoefficient f hf h)).trans
          ((pull_smul _ _ _ _).trans (congrArg (_ • ·) (pull_origin_repBottK Y)))))
  exact (map_mul _ _ _).trans ((Algebra.smul_def _ _).symm.trans
    (h1.symm.trans (map_zero _).symm))

end Degree

/-! ### Smash products -/

section Smash

variable {G : Type u} [Group G] [Finite G] {U V X U' V' X' : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U] [IsIsometricSMul G U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] [IsIsometricSMul G V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] [DistribMulAction G X]
  [SMulCommClass G ℂ X] [IsIsometricSMul G X]
  [NormedAddCommGroup U'] [InnerProductSpace ℂ U'] [FiniteDimensional ℂ U'] [DistribMulAction G U']
  [SMulCommClass G ℂ U'] [IsIsometricSMul G U']
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction G V']
  [SMulCommClass G ℂ V'] [IsIsometricSMul G V']
  [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [FiniteDimensional ℂ X'] [DistribMulAction G X']
  [SMulCommClass G ℂ X'] [IsIsometricSMul G X']

/-- **Smash products**: `a(f ∧ k) = a(f) a(k)`. Here `f ∧ k` is a map `l : S^X → S^{X'}` with
`l(u ∧ v) = f(u) ∧ k(v)`, for isomorphisms `U ⊕ V ≅ X` and `U' ⊕ V' ≅ X'` of representations. -/
theorem pointedBottCoefficient_of_smash (φ : (U × V) ≃ₗ[ℂ] X)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (ψ : (U' × V') ≃ₗ[ℂ] X')
    (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    {f : OnePoint U →[G] OnePoint U'} {hf : Continuous f} {h : f ∞ = ∞}
    {k : OnePoint V →[G] OnePoint V'} {hk : Continuous k} {h' : k ∞ = ∞}
    {l : OnePoint X →[G] OnePoint X'} {hl : Continuous l} {h'' : l ∞ = ∞}
    (e : ∀ p, l (sphereAdd (φ.restrictScalars ℝ) p) =
      sphereAdd (ψ.restrictScalars ℝ) (f p.1, k p.2)) :
    pointedBottCoefficient l hl h'' =
      pointedBottCoefficient f hf h * pointedBottCoefficient k hk h' := by
  let i : OnePoint V × OnePoint U →[G] OnePoint V' × OnePoint U' :=
    ⟨fun p ↦ (k p.1, f p.2), fun g p ↦ Prod.ext (k.map_smul g p.1) (f.map_smul g p.2)⟩
  have hi : Continuous i := (hk.comp continuous_fst).prodMk (hf.comp continuous_snd)
  have h1 := pull_square (f := sphereSumHom φ hφ) (hf := continuous_sphereSumHom φ hφ) (g := l)
    (hg := hl) (f' := i) (hf' := hi) (g' := sphereSumHom ψ hψ)
    (hg' := continuous_sphereSumHom ψ hψ) (fun p ↦ e p.swap) (repBottK G X')
  rw [pull_pointedBottCoefficient l hl h'', pull_smul, pull_sphereSumHom_repBottK,
    pull_sphereSumHom_repBottK, map_mul,
    pull_square (f := i) (hf := hi) (g := baseFst G (OnePoint V') (OnePoint U'))
      (hg := continuous_baseFst) (f' := baseFst G (OnePoint V) (OnePoint U))
      (hf' := continuous_baseFst) (g' := k) (hg' := hk) (fun _ ↦ rfl),
    pull_square (f := i) (hf := hi) (g := baseSnd G (OnePoint V') (OnePoint U'))
      (hg := continuous_baseSnd) (f' := baseSnd G (OnePoint V) (OnePoint U))
      (hf' := continuous_baseSnd) (g' := f) (hg' := hf) (fun _ ↦ rfl),
    pull_pointedBottCoefficient f hf h, pull_pointedBottCoefficient k hk h', pull_smul,
    pull_smul, smul_mul_smul_comm, mul_comm (pointedBottCoefficient k hk h')] at h1
  exact smul_thomProd_repBottK_injective (U := U) (V := V) h1

variable (φ : (U × V) ≃ₗ[ℂ] X) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (ψ : (U' × V') ≃ₗ[ℂ] X')
  (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)

omit [Finite G] [FiniteDimensional ℂ U] [SMulCommClass G ℂ U] [IsIsometricSMul G U]
  [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] [IsIsometricSMul G V] [FiniteDimensional ℂ X]
  [SMulCommClass G ℂ X] [IsIsometricSMul G X] [FiniteDimensional ℂ U'] [SMulCommClass G ℂ U']
  [IsIsometricSMul G U'] [FiniteDimensional ℂ V'] [SMulCommClass G ℂ V'] [IsIsometricSMul G V']
  [FiniteDimensional ℂ X'] [SMulCommClass G ℂ X'] [IsIsometricSMul G X'] in
include hφ hψ in
/-- The smash product of equivariant maps is equivariant. -/
theorem onePointSmash_smul (f : OnePoint U →[G] OnePoint U') (k : OnePoint V →[G] OnePoint V')
    (g : G) (x : OnePoint X) :
    onePointSmash (φ.restrictScalars ℝ) (ψ.restrictScalars ℝ) f k (g • x) =
      g • onePointSmash (φ.restrictScalars ℝ) (ψ.restrictScalars ℝ) f k x := by
  cases x with
  | infty => rfl
  | coe x =>
    have h1 : φ.symm (g • x) = g • φ.symm x := φ.injective (by
      rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
    change sphereAdd (ψ.restrictScalars ℝ) (f ((φ.symm (g • x)).1 : U),
      k ((φ.symm (g • x)).2 : V)) = _
    rw [h1]
    refine Eq.trans ?_ (sphereAdd_smul (ψ.restrictScalars ℝ) hψ g _)
    exact congrArg _ (Prod.ext (f.map_smul g ((φ.symm x).1 : U)) (k.map_smul g ((φ.symm x).2 : V)))

/-- **The equivariant map** `f ∧ k : S^X → S^{X'}` for `G`-maps `f : S^U → S^{U'}` and
`k : S^V → S^{V'}` and isomorphisms `U ⊕ V ≅ X` and `U' ⊕ V' ≅ X'` of representations. -/
def onePointSmashHom (f : OnePoint U →[G] OnePoint U') (k : OnePoint V →[G] OnePoint V') :
    OnePoint X →[G] OnePoint X' :=
  ⟨onePointSmash (φ.restrictScalars ℝ) (ψ.restrictScalars ℝ) f k,
    onePointSmash_smul φ hφ ψ hψ f k⟩

omit [Finite G] [SMulCommClass G ℂ U] [IsIsometricSMul G U]
  [SMulCommClass G ℂ V] [IsIsometricSMul G V] [FiniteDimensional ℂ X]
  [SMulCommClass G ℂ X] [IsIsometricSMul G X] [SMulCommClass G ℂ U']
  [IsIsometricSMul G U'] [SMulCommClass G ℂ V'] [IsIsometricSMul G V']
  [FiniteDimensional ℂ X'] [SMulCommClass G ℂ X'] [IsIsometricSMul G X'] in
/-- The smash product of continuous pointed maps is continuous. -/
theorem continuous_onePointSmashHom {f : OnePoint U →[G] OnePoint U'} (hf : Continuous f)
    (h : f ∞ = ∞) {k : OnePoint V →[G] OnePoint V'} (hk : Continuous k) (h' : k ∞ = ∞) :
    Continuous (onePointSmashHom φ hφ ψ hψ f k) := by
  have := FiniteDimensional.complexToReal U
  have := FiniteDimensional.complexToReal V
  have := FiniteDimensional.complexToReal U'
  have := FiniteDimensional.complexToReal V'
  exact continuous_onePointSmash _ _ h h' hf hk

/-- **The degree is multiplicative for smash products.** -/
theorem pointedBottCoefficient_smash {f : OnePoint U →[G] OnePoint U'} (hf : Continuous f)
    (h : f ∞ = ∞) {k : OnePoint V →[G] OnePoint V'} (hk : Continuous k) (h' : k ∞ = ∞) :
    pointedBottCoefficient (onePointSmashHom φ hφ ψ hψ f k)
        (continuous_onePointSmashHom φ hφ ψ hψ hf h hk h') rfl =
      pointedBottCoefficient f hf h * pointedBottCoefficient k hk h' :=
  pointedBottCoefficient_of_smash φ hφ ψ hψ (onePointSmash_sphereAdd _ _ h h')

end Smash

/-! ### Homomorphisms of groups -/

section Restriction

variable {G : Type u} [Group G] [Finite G] {H : Type u'} [Group H] [Finite H] (φ : H →* G)
  {V W V' W' : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] [IsIsometricSMul G V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W] [IsIsometricSMul G W]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction H V']
  [SMulCommClass H ℂ V'] [IsIsometricSMul H V']
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] [DistribMulAction H W']
  [SMulCommClass H ℂ W'] [IsIsometricSMul H W']

/-- **Restriction to subgroups and homomorphisms of groups.** Let `φ : H → G` be a homomorphism, let
`V'` and `W'` be the representations `V` and `W` with the action of `H` along `φ`, and let `f'` be
the map `f`, as an `H`-map. Then `a(f')` is the image of `a(f)` under `R(G) → R(H)`. -/
theorem pointedBottCoefficient_res (i : V' ≃ₗᵢ[ℂ] V) (hi : ∀ (h : H) v, i (h • v) = φ h • i v)
    (j : W' ≃ₗᵢ[ℂ] W) (hj : ∀ (h : H) w, j (h • w) = φ h • j w)
    {f : OnePoint V →[G] OnePoint W} {hf : Continuous f} {h : f ∞ = ∞}
    {f' : OnePoint V' →[H] OnePoint W'} {hf' : Continuous f'} {h' : f' ∞ = ∞}
    (e : ∀ x, isoSphereMap j (f' x) = f (isoSphereMap i x)) :
    pointedBottCoefficient f' hf' h' = repRingRes ℂ φ (pointedBottCoefficient f hf h) := by
  refine pointedBottCoefficient_eq ?_
  let k : OnePoint V' →ₑ[φ] OnePoint W := ⟨fun x ↦ f (isoSphereHom i hi x), fun a x ↦ by
    rw [map_smulₛₗ, map_smul]⟩
  have hk : Continuous k := hf.comp (continuous_isoSphereMap i)
  have h1 : resK k hk (repBottK G W) =
      repRingRes ℂ φ (pointedBottCoefficient f hf h) • repBottK H V' :=
    (resK_pullContinuousK (isoSphereHom i hi) (continuous_isoSphereMap i) f hf k hk
      (fun _ ↦ rfl) _).symm.trans ((congrArg _ (pull_pointedBottCoefficient f hf h)).trans
        ((resK_smul _ _ _ _).trans (congrArg (_ • ·) (resK_repBottK i hi))))
  refine Eq.trans ?_ h1
  rw [← resK_repBottK j hj]
  exact pullContinuousK_resK (isoSphereHom j hj) (continuous_isoSphereMap j) f' hf' k hk
    (fun x ↦ (e x).symm) _

end Restriction

/-! ### Complex representations without a chosen inner product -/

section Complex

open PointedGSpace

variable {G : Type u} [Group G] [Finite G]

/-- **The degree for complex representations.** Let `f : S^V → S^W` be a pointed `G`-map, where `V`
and `W` are complex representations. Then `f^* b_W = a(f') b_V`, where `f'` is the map `f` on the
representation spheres of `V` and `W` with invariant inner products. In particular the element
`r ∈ R(G)` with `f^* b_V = r b_V` for a pointed self-map `f` of `S^V` is the K-theory degree. -/
theorem pull_complexBottK_pointed {V W : ComplexRep G} (f : OnePoint V →[G] OnePoint W)
    (hf : Continuous f) {f' : OnePoint (UnitaryModel V) →[G] OnePoint (UnitaryModel W)}
    (hf' : Continuous f') (h' : f' ∞ = ∞)
    (e : ∀ x, f' (linSphereHom (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V) x) =
      linSphereHom (UnitaryModel.equiv W) (UnitaryModel.equiv_smul W) (f x)) :
    pullContinuousK f hf (complexBottK W) =
      pointedBottCoefficient f' hf' h' • complexBottK V := by
  refine (pull_square (hf := hf) (f' := linSphereHom (UnitaryModel.equiv V)
    (UnitaryModel.equiv_smul V)) (hf' := continuous_linSphereHom _ _) (g' := f') (hg' := hf')
    (fun x ↦ (e x).symm) (repBottK G (UnitaryModel W))).trans ?_
  exact (congrArg _ (pull_pointedBottCoefficient f' hf' h')).trans (pull_smul _ _ _ _)

end Complex

end EquivariantThom

/-! ### Radial maps -/

namespace UnitaryRep

open EquivariantThom BurnsideRing

variable {G : Type} [Group G] [Finite G] {V W : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))

/-- **Comparison for radial maps**: for the radial extension `S^V → S^W` of a `G`-map of the unit
spheres the K-theory degree is the coefficient `bottCoefficient`. -/
theorem pointedBottCoefficient_onePointHom (F : RadialMap V W)
    (hF : ∀ g v, F (ρ g v) = σ g (F v)) :
    pointedBottCoefficient (onePointHom ρ σ F hF) (continuous_onePointHom ρ σ F hF) rfl =
      bottCoefficient ρ σ F hF :=
  pointedBottCoefficient_eq (pull_repBottK ρ σ F hF)

end UnitaryRep

end TopComb
