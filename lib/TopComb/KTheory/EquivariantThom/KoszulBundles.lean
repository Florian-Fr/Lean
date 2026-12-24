module

public import TopComb.KTheory.EquivariantPeriodicity.BottClass
public import TopComb.KTheory.EquivariantThom.ContractibleComplexes
public import TopComb.KTheory.EquivariantThom.HomogeneousCharacters

/-!
# The Koszul complex over the projective completion

Let `V` be a unitary representation of `G` of dimension `N`, let `Lᵢ` be the `i`-th line bundle
over `P(V ⊕ ℂ)`, and let `f : X → P(V ⊕ ℂ)` be a `G`-map. If the image of `f` lies in `P(V)`, then
the multiplications with `v` and the contractions with `⟪v, ·⟫`, for the unit vectors `v` of the
line `f(x)`, define a contractible complex of the bundles `Λⁱ V ⊗ f^*Lᵢ`, and therefore
`∑ᵢ (-1)ⁱ [Λⁱ V] [f^*Lᵢ] = 0` in `K_G(X)` (`TopComb.EquivariantThom.sum_koszulBundle`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Filter Module
open scoped Classical MonoidalCategory ComplexConjugate InnerProductSpace OnePoint

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization UnitSphere ExteriorCharacters ExteriorKoszul

universe u v w

theorem square_of_squares {C : Type*} [Category* C] {A B D E : C} {a₁ : A ⟶ A} {a₂ : B ⟶ B}
    {a₃ : D ⟶ D} {a₄ : E ⟶ E} {f f' : A ⟶ B} {k k' : B ⟶ D} {l l' : D ⟶ E}
    (h1 : a₁ ≫ f' = f ≫ a₂) (h2 : a₂ ≫ k' = k ≫ a₃) (h3 : a₃ ≫ l' = l ≫ a₄) :
    a₁ ≫ f' ≫ k' ≫ l' = (f ≫ k ≫ l) ≫ a₄ := by
  rw [reassoc_of% h1, reassoc_of% h2, h3, Category.assoc, Category.assoc]

/-! ### The maps between the line bundles -/

section Shift

variable {G : Type u} [Group G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Nontrivial W] [DistribMulAction G W] [SMulCommClass G ℂ W]
  [IsIsometricSMul G W]

variable (G) in
/-- The map from the fibre of the `i`-th line bundle to the fibre of the `j`-th line bundle given by
a unit vector of the line. -/
def lineShift (i j : ℕ) (s : UnitSphere W) :
    (lineBundle G W i).ambient.V ⟶ (lineBundle G W j).ambient.V :=
  lineIncl G i s ≫ ofOp (lineOp i j s s) ≫ lineProj G j s

theorem lineShift_comp (i j k : ℕ) (s : UnitSphere W) :
    lineShift G i j s ≫ lineShift G j k s = lineShift G i k s := by
  have h : ofOp (lineOp i j s s) ≫ (lineProj G j s ≫ lineIncl G j s) ≫ ofOp (lineOp j k s s) =
      ofOp (lineOp i k s s) := by
    rw [lineProj_comp_lineIncl, ofOp_comp, ofOp_comp]
    congr 1
    rw [lineOp_comp_self, lineOp_comp_self]
  calc _ = lineIncl G i s ≫ (ofOp (lineOp i j s s) ≫ (lineProj G j s ≫ lineIncl G j s) ≫
        ofOp (lineOp j k s s)) ≫ lineProj G k s := by simp only [lineShift, Category.assoc]
    _ = _ := by rw [h, lineShift]

theorem lineShift_self (i : ℕ) (s : UnitSphere W) :
    lineShift G i i s = idemFun (lineBundle G W i) (ProjSpace.mk s) := by
  rw [lineShift, lineOp_comp_lineProj, lineIncl_comp_lineProj]

theorem lineShift_of_eq_smul (i j : ℕ) {s t : UnitSphere W} {c : ℂ}
    (h : (s : W) = c • (t : W)) (hc : ProjSpace.mk s = ProjSpace.mk t) :
    lineShift G i j s = (conj c ^ j * c ^ i) • lineShift G i j t := by
  have h1 : lineIncl G i s = lineIncl G i t := by rw [lineIncl, lineIncl, hc]
  have h2 : lineProj G j s = lineProj G j t := by rw [lineProj, lineProj, hc]
  rw [lineShift, lineShift, lineOp_of_eq_smul h, map_smul, Linear.smul_comp, Linear.comp_smul, h1,
    h2]

theorem actionHom_lineShift (i j : ℕ) (g : G) (s : UnitSphere W) :
    actionHom (lineBundle G W i).ambient g ≫ lineShift G i j (g • s) =
      lineShift G i j s ≫ actionHom (lineBundle G W j).ambient g := by
  have h' := square_of_squares (actionHom_lineIncl (G := G) i g s) (actionHom_lineOp i j g s s)
    (actionHom_lineProj j g s)
  exact h'

theorem continuous_lineShift (i j : ℕ) : MatrixContinuous (lineShift G (W := W) i j) :=
  (continuous_lineIncl i).comp ((matrixContinuous_ofOp ((continuous_lineOp i j).comp
    (continuous_id.prodMk continuous_id))).comp (continuous_lineProj j))

end Shift

/-! ### Tensor products of linear maps -/

section Tensor

variable {G : Type u} [Group G] {V₁ V₂ W₁ W₂ : FDRep ℂ G}

theorem tensorFun_smul_smul (a b : ℂ) (f : V₁.V ⟶ V₂.V) (g : W₁.V ⟶ W₂.V) :
    tensorFun (a • f) (b • g) = (a * b) • tensorFun f g := by
  have h : ((a • f) ⊗ₘ (b • g)) = (a * b) • (f ⊗ₘ g) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      Linear.smul_comp, smul_smul, mul_comm]
  exact h

theorem tensorFun_add_left (f f' : V₁.V ⟶ V₂.V) (g : W₁.V ⟶ W₂.V) :
    tensorFun (f + f') g = tensorFun f g + tensorFun f' g :=
  MonoidalPreadditive.add_tensor _ _ _

theorem tensorFun_zero_left (g : W₁.V ⟶ W₂.V) :
    tensorFun (0 : V₁.V ⟶ V₂.V) g = 0 := by
  have h := tensorFun_smul_smul (V₁ := V₁) (V₂ := V₂) 0 1 0 g
  rwa [zero_mul, zero_smul, zero_smul, one_smul] at h

end Tensor

/-! ### The maps between the exterior powers -/

section Exterior

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The multiplication with `v` as a morphism of vector spaces. -/
def wedgeMap (i : ℕ) (v : V) : FGModuleCat.of ℂ (⋀[ℂ]^i V) ⟶ FGModuleCat.of ℂ (⋀[ℂ]^(i + 1) V) :=
  FGModuleCat.ofHom (wedge V i v)

/-- The contraction with `⟪v, ·⟫` as a morphism of vector spaces. -/
def contractMap (i : ℕ) (v : V) :
    FGModuleCat.of ℂ (⋀[ℂ]^(i + 1) V) ⟶ FGModuleCat.of ℂ (⋀[ℂ]^i V) :=
  FGModuleCat.ofHom (contract V i (innerSL ℂ v).toLinearMap)

theorem wedgeMap_smul (i : ℕ) (c : ℂ) (v : V) : wedgeMap i (c • v) = c • wedgeMap i v :=
  congrArg FGModuleCat.ofHom ((wedge V i).map_smul c v)

theorem contractMap_smul (i : ℕ) (c : ℂ) (v : V) :
    contractMap i (c • v) = conj c • contractMap i v := by
  have h : (innerSL ℂ (c • v)).toLinearMap = conj c • (innerSL ℂ v).toLinearMap :=
    LinearMap.ext fun w ↦ inner_smul_left v w c
  rw [contractMap, h, map_smul]
  rfl

theorem continuous_wedgeMap (i : ℕ) : MatrixContinuous (wedgeMap (V := V) i) := fun l ↦ by
  let L : V →ₗ[ℂ] ℂ :=
    { toFun v := l (wedgeMap i v)
      map_add' v w := by
        rw [← map_add]
        exact congrArg l (congrArg FGModuleCat.ofHom ((wedge V i).map_add v w))
      map_smul' c v := by rw [wedgeMap_smul, map_smul, RingHom.id_apply] }
  exact L.continuous_of_finiteDimensional

theorem continuous_contractMap (i : ℕ) : MatrixContinuous (contractMap (V := V) i) := fun l ↦ by
  let L : (V →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun d := l (FGModuleCat.ofHom (contract V i d.toLinearMap))
      map_add' d d' := by
        rw [← map_add]
        exact congrArg l (congrArg FGModuleCat.ofHom ((contract V i).map_add _ _))
      map_smul' c d := by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg l (congrArg FGModuleCat.ofHom ((contract V i).map_smul c _)) }
  exact L.continuous_of_finiteDimensional.comp (innerSL ℂ).continuous

theorem wedgeMap_comp (i : ℕ) (v : V) : wedgeMap i v ≫ wedgeMap (i + 1) v = 0 :=
  FGModuleCat.hom_ext (LinearMap.ext fun x ↦ wedge_wedge i v x)

theorem wedgeMap_comp_contractMap_zero (v : V) :
    wedgeMap 0 v ≫ contractMap 0 v = ⟪v, v⟫_ℂ • 𝟙 _ :=
  FGModuleCat.hom_ext (LinearMap.ext fun x ↦ contract_wedge_zero _ v x)

theorem contractMap_comp_wedgeMap_add (i : ℕ) (v : V) : contractMap i v ≫ wedgeMap i v +
    wedgeMap (i + 1) v ≫ contractMap (i + 1) v = ⟪v, v⟫_ℂ • 𝟙 _ :=
  FGModuleCat.hom_ext (LinearMap.ext fun x ↦ contract_wedge_add i _ v x)

theorem wedgeMap_finrank (v : V) : wedgeMap (finrank ℂ V) v = 0 := by
  have : Subsingleton (⋀[ℂ]^(finrank ℂ V + 1) V) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (finBasis ℂ V) (finBasis ℂ V).span_eq _
      (by simp)
  exact FGModuleCat.hom_ext (LinearMap.ext fun x ↦
    Subsingleton.elim (α := ⋀[ℂ]^(finrank ℂ V + 1) V) _ _)

variable {G : Type u} [Group G] [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- The action of `g` on the exterior powers. -/
def actionMap (i : ℕ) (g : G) : FGModuleCat.of ℂ (⋀[ℂ]^i V) ⟶ FGModuleCat.of ℂ (⋀[ℂ]^i V) :=
  FGModuleCat.ofHom (exteriorPower.map i (Representation.ofDistribMulAction ℂ G V g))

theorem actionHom_power (i : ℕ) (g : G) :
    actionHom (power (repObj G V) i) g = actionMap (V := V) i g :=
  congrArg FGModuleCat.ofHom (Representation.exteriorPower_apply
    (Representation.ofDistribMulAction ℂ G V) i g)

theorem actionMap_wedgeMap (i : ℕ) (g : G) (v : V) :
    actionMap i g ≫ wedgeMap i (g • v) = wedgeMap i v ≫ actionMap (i + 1) g :=
  congrArg FGModuleCat.ofHom (LinearMap.ext fun x ↦
    (map_wedge i (Representation.ofDistribMulAction ℂ G V g) v x).symm)

theorem actionMap_contractMap [IsIsometricSMul G V] (i : ℕ) (g : G) (v : V) :
    actionMap (i + 1) g ≫ contractMap i (g • v) = contractMap i v ≫ actionMap i g :=
  congrArg FGModuleCat.ofHom (LinearMap.ext fun x ↦
    (map_contract i (Representation.ofDistribMulAction ℂ G V g) _ _
      (fun w ↦ inner_smul_smul g v w) x).symm)

end Exterior

/-! ### The Koszul complex -/

section Koszul

variable {G : Type u} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [IsIsometricSMul G V]

variable (G) in
/-- The multiplication with `v` as a map of representation spaces. -/
def wedgeHom (i : ℕ) (v : V) : (power (repObj G V) i).V ⟶ (power (repObj G V) (i + 1)).V :=
  wedgeMap (V := V) i v

variable (G) in
/-- The contraction with `⟪v, ·⟫` as a map of representation spaces. -/
def contractHom (i : ℕ) (v : V) : (power (repObj G V) (i + 1)).V ⟶ (power (repObj G V) i).V :=
  contractMap (V := V) i v

omit [IsIsometricSMul G V] in
theorem actionHom_wedgeHom (i : ℕ) (g : G) (v : V) :
    actionHom (power (repObj G V) i) g ≫ wedgeHom G i (g • v) =
      wedgeHom G i v ≫ actionHom (power (repObj G V) (i + 1)) g := by
  rw [actionHom_power, actionHom_power]
  exact actionMap_wedgeMap i g v

theorem actionHom_contractHom (i : ℕ) (g : G) (v : V) :
    actionHom (power (repObj G V) (i + 1)) g ≫ contractHom G i (g • v) =
      contractHom G i v ≫ actionHom (power (repObj G V) i) g := by
  rw [actionHom_power, actionHom_power]
  exact actionMap_contractMap i g v

omit [IsIsometricSMul G V] in
theorem wedgeHom_smul (i : ℕ) (c : ℂ) (v : V) : wedgeHom G i (c • v) = c • wedgeHom G i v :=
  wedgeMap_smul i c v

omit [IsIsometricSMul G V] in
theorem contractHom_smul (i : ℕ) (c : ℂ) (v : V) :
    contractHom G i (c • v) = conj c • contractHom G i v := contractMap_smul i c v

omit [IsIsometricSMul G V] in
theorem continuous_wedgeHom (i : ℕ) : MatrixContinuous (wedgeHom G (V := V) i) :=
  continuous_wedgeMap i

omit [IsIsometricSMul G V] in
theorem continuous_contractHom (i : ℕ) : MatrixContinuous (contractHom G (V := V) i) :=
  continuous_contractMap i

omit [IsIsometricSMul G V] in
theorem wedgeHom_comp (i : ℕ) (v : V) : wedgeHom G i v ≫ wedgeHom G (i + 1) v = 0 :=
  wedgeMap_comp i v

omit [IsIsometricSMul G V] in
theorem wedgeHom_comp_contractHom_zero (v : V) :
    wedgeHom G 0 v ≫ contractHom G 0 v = ⟪v, v⟫_ℂ • 𝟙 _ := wedgeMap_comp_contractMap_zero v

omit [IsIsometricSMul G V] in
theorem contractHom_comp_wedgeHom_add (i : ℕ) (v : V) : contractHom G i v ≫ wedgeHom G i v +
    wedgeHom G (i + 1) v ≫ contractHom G (i + 1) v = ⟪v, v⟫_ℂ • 𝟙 _ :=
  contractMap_comp_wedgeMap_add i v

omit [IsIsometricSMul G V] in
theorem wedgeHom_finrank (v : V) : wedgeHom G (finrank ℂ V) v = 0 := wedgeMap_finrank v

/-- The differential of the Koszul complex at a unit vector `(v, a)`. -/
def koszulFun (i : ℕ) (s : UnitSphere (ExtRep V)) :
    (power (repObj G V) i ⊗ (lineBundle G (ExtRep V) i).ambient).V ⟶
      (power (repObj G V) (i + 1) ⊗ (lineBundle G (ExtRep V) (i + 1)).ambient).V :=
  tensorFun (wedgeHom G i (ExtRep.fst V s)) (lineShift G i (i + 1) s)

/-- The contraction of the Koszul complex at a unit vector `(v, a)`. -/
def koszulInv (i : ℕ) (s : UnitSphere (ExtRep V)) :
    (power (repObj G V) (i + 1) ⊗ (lineBundle G (ExtRep V) (i + 1)).ambient).V ⟶
      (power (repObj G V) i ⊗ (lineBundle G (ExtRep V) i).ambient).V :=
  tensorFun (contractHom G i (ExtRep.fst V s)) (lineShift G (i + 1) i s)

theorem koszulFun_congr (i : ℕ) {s t : UnitSphere (ExtRep V)}
    (h : ProjSpace.mk s = ProjSpace.mk t) : koszulFun (G := G) i s = koszulFun i t := by
  obtain ⟨c, hc, h1⟩ := lineProjection_eq_iff_smul.1 (ProjSpace.mk_eq_iff.1 h)
  have h2 : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [koszulFun, koszulFun, h1, map_smul, wedgeHom_smul, lineShift_of_eq_smul _ _ h1 h,
    tensorFun_smul_smul]
  have h3 : c * (conj c ^ (i + 1) * c ^ i) = 1 := by
    rw [mul_left_comm, ← pow_succ', ← mul_pow, h2, one_pow]
  rw [h3, one_smul]

theorem koszulInv_congr (i : ℕ) {s t : UnitSphere (ExtRep V)}
    (h : ProjSpace.mk s = ProjSpace.mk t) : koszulInv (G := G) i s = koszulInv i t := by
  obtain ⟨c, hc, h1⟩ := lineProjection_eq_iff_smul.1 (ProjSpace.mk_eq_iff.1 h)
  have h2 : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [koszulInv, koszulInv, h1, map_smul, contractHom_smul, lineShift_of_eq_smul _ _ h1 h,
    tensorFun_smul_smul]
  have h3 : conj c * (conj c ^ i * c ^ (i + 1)) = 1 := by
    rw [← mul_assoc, ← pow_succ', ← mul_pow, h2, one_pow]
  rw [h3, one_smul]

theorem koszulFun_comp (i : ℕ) (s : UnitSphere (ExtRep V)) :
    koszulFun (G := G) i s ≫ koszulFun (i + 1) s = 0 := by
  rw [koszulFun, koszulFun, tensorFun_comp, wedgeHom_comp, tensorFun_zero_left]

theorem koszulFun_finrank (s : UnitSphere (ExtRep V)) :
    koszulFun (G := G) (finrank ℂ V) s = 0 := by
  rw [koszulFun, wedgeHom_finrank, tensorFun_zero_left]

theorem koszulFun_comp_koszulInv {s : UnitSphere (ExtRep V)}
    (h : ⟪ExtRep.fst V s, ExtRep.fst V s⟫_ℂ = 1) : koszulFun (G := G) 0 s ≫ koszulInv 0 s =
      tensorFun (𝟙 (power (repObj G V) 0).V) (lineShift G 0 0 s) := by
  rw [koszulFun, koszulInv, tensorFun_comp, lineShift_comp, wedgeHom_comp_contractHom_zero, h,
    one_smul]

theorem koszulInv_comp_koszulFun_add (i : ℕ) {s : UnitSphere (ExtRep V)}
    (h : ⟪ExtRep.fst V s, ExtRep.fst V s⟫_ℂ = 1) : koszulInv (G := G) i s ≫ koszulFun i s +
      koszulFun (i + 1) s ≫ koszulInv (i + 1) s =
        tensorFun (𝟙 (power (repObj G V) (i + 1)).V) (lineShift G (i + 1) (i + 1) s) := by
  rw [koszulFun, koszulInv, koszulFun, koszulInv, tensorFun_comp, tensorFun_comp, lineShift_comp,
    lineShift_comp, ← tensorFun_add_left, contractHom_comp_wedgeHom_add, h, one_smul]

theorem idem_comp_koszulFun (i : ℕ) (s : UnitSphere (ExtRep V)) :
    tensorFun (𝟙 (power (repObj G V) i).V) (lineShift G i i s) ≫ koszulFun i s =
      koszulFun i s := by
  rw [koszulFun, tensorFun_comp, lineShift_comp, Category.id_comp]

theorem koszulFun_comp_idem (i : ℕ) (s : UnitSphere (ExtRep V)) : koszulFun i s ≫
    tensorFun (𝟙 (power (repObj G V) (i + 1)).V) (lineShift G (i + 1) (i + 1) s) =
      koszulFun i s := by
  rw [koszulFun, tensorFun_comp, lineShift_comp, Category.comp_id]

theorem idem_comp_koszulInv (i : ℕ) (s : UnitSphere (ExtRep V)) :
    tensorFun (𝟙 (power (repObj G V) (i + 1)).V) (lineShift G (i + 1) (i + 1) s) ≫ koszulInv i s =
      koszulInv i s := by
  rw [koszulInv, tensorFun_comp, lineShift_comp, Category.id_comp]

theorem koszulInv_comp_idem (i : ℕ) (s : UnitSphere (ExtRep V)) : koszulInv i s ≫
    tensorFun (𝟙 (power (repObj G V) i).V) (lineShift G i i s) = koszulInv i s := by
  rw [koszulInv, tensorFun_comp, lineShift_comp, Category.comp_id]

variable {X : Type v} [TopologicalSpace X] [MulAction G X] (f : X →[G] ProjSpace (ExtRep V))
  (hf : Continuous f)

/-- The bundle `Λⁱ V ⊗ Lᵢ` over a space with a map to `P(V ⊕ ℂ)`. -/
def koszulBundle (i : ℕ) : ContinuousBundle G X :=
  (trivial G X).obj (power (repObj G V) i) ⊗ (pull f hf).obj (lineBundle G (ExtRep V) i)

theorem idemFun_koszulBundle (i : ℕ) {x : X} {s : UnitSphere (ExtRep V)}
    (h : f x = ProjSpace.mk s) : idemFun (koszulBundle f hf i) x =
      tensorFun (𝟙 (power (repObj G V) i).V) (lineShift G i i s) := by
  refine (idemFun_tensor _ _ x).trans ?_
  have h1 : idemFun ((pull f hf).obj (lineBundle G (ExtRep V) i)) x =
      idemFun (lineBundle G (ExtRep V) i) (f x) := rfl
  rw [idemFun_trivial, lineShift_self, h1, h]
  rfl

omit [FiniteDimensional ℂ V] in
/-- A morphism of bundles over `X` given by a function of the unit vectors. -/
theorem exists_hom_of_sphere {E F : ContinuousBundle G X}
    (φ : UnitSphere (ExtRep V) → (E.ambient.V ⟶ F.ambient.V))
    (h1 : ∀ s t, ProjSpace.mk s = ProjSpace.mk t → φ s = φ t) (h2 : MatrixContinuous φ)
    (h3 : ∀ (g : G) s, actionHom E.ambient g ≫ φ (g • s) = φ s ≫ actionHom F.ambient g)
    (h4 : ∀ x s, f x = ProjSpace.mk s → idemFun E x ≫ φ s = φ s)
    (h5 : ∀ x s, f x = ProjSpace.mk s → φ s ≫ idemFun F x = φ s) (hf : Continuous f) :
    ∃ u : E ⟶ F, ∀ x s, f x = ProjSpace.mk s → ambientFun u x = φ s := by
  let ψ : ProjSpace (ExtRep V) → (E.ambient.V ⟶ F.ambient.V) :=
    Quotient.lift φ fun s t h ↦ h1 s t (Quotient.sound h)
  have hψ (x : X) (s) (h : f x = ProjSpace.mk s) : ψ (f x) = φ s := by rw [h]; rfl
  have hc : MatrixContinuous fun x ↦ ψ (f x) := fun l ↦ by
    have : Continuous fun y ↦ l (ψ y) :=
      ProjSpace.isQuotientMap_mk.continuous_iff.2 (h2 l)
    exact this.comp hf
  have hsurj (x : X) := ProjSpace.mk_surjective (f x)
  refine ⟨homOfAmbientFun (fun x ↦ ψ (f x)) (fun g x ↦ ?_) hc, fun x s h ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hsurj x
    rw [hψ x s hs.symm, hψ (g • x) (g • s) (by rw [map_smul, ← hs]; rfl), h3]
  · refine (ambientFun_homOfAmbientFun _ _ _ (fun x ↦ ?_) (fun x ↦ ?_) x).trans (hψ x s h)
    all_goals
      obtain ⟨t, ht⟩ := hsurj x
      rw [hψ x t ht.symm]
    exacts [h4 x t ht.symm, h5 x t ht.symm]

theorem exists_koszulHom (i : ℕ) : ∃ u : koszulBundle f hf i ⟶ koszulBundle f hf (i + 1),
    ∀ x s, f x = ProjSpace.mk s → ambientFun u x = koszulFun i s := by
  refine exists_hom_of_sphere f (E := koszulBundle f hf i) (F := koszulBundle f hf (i + 1))
    (koszulFun i) (fun s t h ↦ koszulFun_congr i h) ?_ (fun g s ↦ ?_) (fun x s h ↦ ?_)
    (fun x s h ↦ ?_) hf
  · exact matrixContinuous_tensorFun ((continuous_wedgeHom i).pull
      ((ExtRep.fst V).continuous.comp continuous_coe)) (continuous_lineShift i (i + 1))
  · exact smul_tensorFun (actionHom_wedgeHom i g _) (actionHom_lineShift i (i + 1) g s)
  · exact (congrArg (· ≫ koszulFun i s) (idemFun_koszulBundle f hf i h)).trans
      (idem_comp_koszulFun i s)
  · exact (congrArg (koszulFun i s ≫ ·) (idemFun_koszulBundle f hf (i + 1) h)).trans
      (koszulFun_comp_idem i s)

theorem exists_koszulInv (i : ℕ) : ∃ u : koszulBundle f hf (i + 1) ⟶ koszulBundle f hf i,
    ∀ x s, f x = ProjSpace.mk s → ambientFun u x = koszulInv i s := by
  refine exists_hom_of_sphere f (E := koszulBundle f hf (i + 1)) (F := koszulBundle f hf i)
    (koszulInv i) (fun s t h ↦ koszulInv_congr i h) ?_ (fun g s ↦ ?_) (fun x s h ↦ ?_)
    (fun x s h ↦ ?_) hf
  · exact matrixContinuous_tensorFun ((continuous_contractHom i).pull
      ((ExtRep.fst V).continuous.comp continuous_coe)) (continuous_lineShift (i + 1) i)
  · exact smul_tensorFun (actionHom_contractHom i g _) (actionHom_lineShift (i + 1) i g s)
  · exact (congrArg (· ≫ koszulInv i s) (idemFun_koszulBundle f hf (i + 1) h)).trans
      (idem_comp_koszulInv i s)
  · exact (congrArg (koszulInv i s ≫ ·) (idemFun_koszulBundle f hf i h)).trans
      (koszulInv_comp_idem i s)

/-- **The alternating sum of the classes of the bundles `Λⁱ V ⊗ Lᵢ` is zero over `P(V)`.** -/
theorem sum_koszulBundle (h : ∀ x, f x ∈ horizon V) :
    ∑ i ∈ Finset.range (finrank ℂ V + 1), (-1 : ℤ) ^ i •
      (SplitK0.of (koszulBundle f hf i) : ContinuousK G X) = 0 := by
  choose a ha using exists_koszulHom (G := G) f hf
  choose b hb using exists_koszulInv (G := G) f hf
  have hv {s : UnitSphere (ExtRep V)} {x : X} (hs : ProjSpace.mk s = f x) :
      ⟪ExtRep.fst V s, ExtRep.fst V s⟫_ℂ = 1 := by
    have h1 : ProjSpace.mk s ∈ horizon V := hs ▸ h x
    rw [inner_self_eq_norm_sq_to_K, norm_fst_of_snd_eq (mk_mem_horizon.1 h1)]
    simp
  refine sum_of_contraction _ a b _ ?_ (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · refine ambientFun_injective fun x ↦ ?_
    obtain ⟨s, hs⟩ := ProjSpace.mk_surjective (f x)
    rw [ambientFun_comp_apply, ha 0 x s hs.symm, hb 0 x s hs.symm, ambientFun_id,
      idemFun_koszulBundle f hf 0 hs.symm]
    exact koszulFun_comp_koszulInv (hv hs)
  · refine ambientFun_injective fun x ↦ ?_
    obtain ⟨s, hs⟩ := ProjSpace.mk_surjective (f x)
    rw [ambientFun_add_apply, ambientFun_comp_apply, ambientFun_comp_apply, ha i x s hs.symm,
      hb i x s hs.symm, ha (i + 1) x s hs.symm, hb (i + 1) x s hs.symm, ambientFun_id,
      idemFun_koszulBundle f hf (i + 1) hs.symm]
    exact koszulInv_comp_koszulFun_add i (hv hs)
  · refine ambientFun_injective fun x ↦ ?_
    obtain ⟨s, hs⟩ := ProjSpace.mk_surjective (f x)
    rw [ambientFun_comp_apply, ha i x s hs.symm, ha (i + 1) x s hs.symm, ambientFun_zero_apply]
    exact koszulFun_comp i s
  · refine ambientFun_injective fun x ↦ ?_
    obtain ⟨s, hs⟩ := ProjSpace.mk_surjective (f x)
    rw [ha _ x s hs.symm, ambientFun_zero_apply]
    exact koszulFun_finrank s

end Koszul

end TopComb.EquivariantThom
