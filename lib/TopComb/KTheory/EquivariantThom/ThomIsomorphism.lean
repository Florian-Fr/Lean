module

public import TopComb.EquivariantHomotopy.StableLocalization.ZeroSection
public import TopComb.KTheory.EquivariantThom.RepQuotient
public import TopComb.KTheory.EquivariantThom.ThomClass

/-!
# The Thom isomorphism for unitary representations

Let `G` be a finite group, let `V` be a unitary representation of `G`, and let `Y` be a pointed
compact Hausdorff `G`-space. The external product with the Bott class `b_V ∈ K_G(S^V)` is an
isomorphism `K̃_G(Y) ≅ K̃_G(S^V ∧ Y)` of `R(G)`-modules (`TopComb.EquivariantThom.thomEquiv`).

* The isomorphism is natural in `Y` (`TopComb.EquivariantThom.thomEquiv_natural`).
* It is linear over `K_G(Y)` (`TopComb.EquivariantThom.pull_thomEquiv_mul`).
* The restriction of the image of `y` along the inclusion `Y → S^V ∧ Y`, `y ↦ 0 ∧ y`, is the product
  of `y` with the Euler class `λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]`
  (`TopComb.EquivariantThom.reducedKMap_zeroSection_thomEquiv`).

The proof is the one of the periodicity theorem in
`TopComb.KTheory.EquivariantPeriodicity.ReducedPeriodicity`, with the index homomorphism for the
unit sphere of `V ⊕ ℂ`. It is the formal argument of Atiyah.

Compare M. F. Atiyah, *Bott periodicity and the index of elliptic operators*, Quart. J. Math. 19
(1968), 113–140, and G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Filter

universe u v w

namespace TopComb.EquivariantThom

open BurnsideRing PointedGSpace UnitSphere ExteriorCharacters

variable {G : Type u} [Group G] [Finite G] (V : Type) [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V]

/-! ### The external product with the Bott class -/

section Product

variable (G) (X : Type v) [TopologicalSpace X] [MulAction G X]

/-- The pullback of the Bott class of `V` to `X × S^V`. -/
def repThomClass : ContinuousK G (X × OnePoint V) :=
  pullContinuousK (baseSnd G X (OnePoint V)) continuous_baseSnd (repBottK G V)

/-- The external product `a ↦ a × b_V` with the Bott class, `K_G(X) → K_G(X × S^V)`. -/
def thomProd : ContinuousK G X →ₗ[repRing ℂ G] ContinuousK G (X × OnePoint V) :=
  LinearMap.mulRight (repRing ℂ G) (repThomClass G V X) ∘ₗ
    (pullContinuousKAlg (baseFst G X (OnePoint V)) continuous_baseFst).toLinearMap

variable {G X}

theorem thomProd_apply (a : ContinuousK G X) : thomProd G V X a =
    pullContinuousK (baseFst G X (OnePoint V)) continuous_baseFst a * repThomClass G V X := rfl

/-- The external product with the Bott class is linear over `K_G(X)`. -/
theorem thomProd_mul (a b : ContinuousK G X) : thomProd G V X (a * b) =
    pullContinuousK (baseFst G X (OnePoint V)) continuous_baseFst a * thomProd G V X b := by
  rw [thomProd_apply, thomProd_apply, map_mul, mul_assoc]

section Natural

variable {X' : Type w} [TopologicalSpace X'] [MulAction G X']

theorem pull_prodMap_repThomClass (f : X' →[G] X) (hf : Continuous f) :
    pullContinuousK (prodMap (OnePoint V) f) (continuous_prodMap f hf) (repThomClass G V X) =
      repThomClass G V X' :=
  (pullContinuousK_comp (prodMap (OnePoint V) f) (continuous_prodMap f hf)
    (baseSnd G X (OnePoint V)) continuous_baseSnd _).symm

theorem pull_prodMap_thomProd (f : X' →[G] X) (hf : Continuous f) (a : ContinuousK G X) :
    pullContinuousK (prodMap (OnePoint V) f) (continuous_prodMap f hf) (thomProd G V X a) =
      thomProd G V X' (pullContinuousK f hf a) := by
  rw [thomProd_apply, thomProd_apply, map_mul, pull_prodMap_repThomClass V f hf]
  congr 1
  exact (pullContinuousK_comp (prodMap (OnePoint V) f) (continuous_prodMap f hf)
    (baseFst G X (OnePoint V)) continuous_baseFst a).symm.trans
      (pullContinuousK_comp (baseFst G X' (OnePoint V)) continuous_baseFst f hf a)

end Natural

/-- The restriction of the external product `a × b_V` to `X × ∞` is zero. -/
theorem pull_inftyIncl_thomProd (a : ContinuousK G X) :
    pullContinuousK (inftyIncl V X) (continuous_inftyIncl V X) (thomProd G V X a) = 0 := by
  have h : pullContinuousK (inftyIncl V X) (continuous_inftyIncl V X) (repThomClass G V X) = 0 :=
    (pullContinuousK_comp (inftyIncl V X) (continuous_inftyIncl V X) (baseSnd G X (OnePoint V))
      continuous_baseSnd _).symm.trans (pull_infty_repBottK X)
  rw [thomProd_apply, map_mul, h, mul_zero]

variable (X) in
/-- The inclusion `X → X × S^V`, `x ↦ (x, 0)`. -/
def zeroIncl : X →[G] X × OnePoint V where
  toFun x := (x, ((0 : V) : OnePoint V))
  map_smul' g _ := Prod.ext rfl
    (congrArg (fun v : V ↦ (v : OnePoint V)) (smul_zero g).symm)

omit [Finite G] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V] in
theorem continuous_zeroIncl : Continuous (zeroIncl (G := G) V X) :=
  continuous_id.prodMk continuous_const

/-- The restriction of the external product `a × b_V` to `X × 0` is the product of `a` with the
Euler class `λ₋₁(V)`. -/
theorem pull_zeroIncl_thomProd (a : ContinuousK G X) :
    pullContinuousK (zeroIncl V X) (continuous_zeroIncl V) (thomProd G V X a) =
      lambda (repObj G V) • a := by
  have h : pullContinuousK (zeroIncl V X) (continuous_zeroIncl V) (repThomClass G V X) =
      productBundleK G X (lambda (repObj G V)) :=
    (pullContinuousK_comp (zeroIncl V X) (continuous_zeroIncl V) (baseSnd G X (OnePoint V))
      continuous_baseSnd _).symm.trans (pull_origin_repBottK X)
  have h1 : pullContinuousK (zeroIncl V X) (continuous_zeroIncl V)
      (pullContinuousK (baseFst G X (OnePoint V)) continuous_baseFst a) = a :=
    (pullContinuousK_comp (zeroIncl V X) (continuous_zeroIncl V) (baseFst G X (OnePoint V))
      continuous_baseFst a).symm.trans (pullContinuousK_id a)
  rw [thomProd_apply, map_mul, h, h1, mul_comm]
  exact (Algebra.smul_def _ _).symm

/-! ### The index homomorphism on `X × S^V` -/

/-- The map `X × P(V ⊕ ℂ) → X × S^V`. -/
def idChart (X : Type v) [MulAction G X] : X × ProjSpace (ExtRep V) →[G] X × OnePoint V where
  toFun p := (p.1, chart p.2)
  map_smul' g p := Prod.ext rfl (chart_smul g p.2)

omit [Finite G] [FiniteDimensional ℂ V] in
theorem continuous_idChart : Continuous (idChart (G := G) V X) :=
  continuous_fst.prodMk ((continuous_chartHom (G := G)).comp continuous_snd)

variable [CompactSpace X]

/-- The index homomorphism from `K_G(X × S^V)` to the germs at infinity of sequences in
`K_G(X)`. -/
def thomIndex : ContinuousK G (X × OnePoint V) →+ Germ (atTop : Filter ℕ) (ContinuousK G X) :=
  (indexK (UnitSphere (ExtRep V))).comp
    (pullContinuousK (idChart V X) (continuous_idChart V)).toAddMonoidHom

omit [Finite G] in
theorem thomIndex_mul (a : ContinuousK G X) (b : ContinuousK G (X × OnePoint V)) :
    thomIndex V (pullContinuousK (baseFst G X (OnePoint V)) continuous_baseFst a * b) =
      (a : Germ (atTop : Filter ℕ) (ContinuousK G X)) * thomIndex V b := by
  have h : pullContinuousK (idChart V X) (continuous_idChart V)
      (pullContinuousK (baseFst G X (OnePoint V)) continuous_baseFst a) =
        pullContinuousK (baseFst G X (ProjSpace (ExtRep V))) continuous_baseFst a :=
    (pullContinuousK_comp (idChart V X) (continuous_idChart V) (baseFst G X (OnePoint V))
      continuous_baseFst a).symm
  refine (congrArg (indexK (UnitSphere (ExtRep V))) ((map_mul _ _ b).trans
    (congrArg (· * pullContinuousK (idChart V X) (continuous_idChart V) b) h))).trans ?_
  exact indexK_mul a _

omit [Finite G] in
theorem thomIndex_pull {X' : Type w} [TopologicalSpace X'] [MulAction G X'] [CompactSpace X']
    (f : X' →[G] X) (hf : Continuous f) (b : ContinuousK G (X × OnePoint V)) :
    thomIndex V (pullContinuousK (prodMap (OnePoint V) f) (continuous_prodMap f hf) b) =
      (thomIndex V b).map (pullContinuousK f hf) := by
  refine Eq.trans (congrArg (indexK (UnitSphere (ExtRep V))) ?_) (indexK_pull f hf _)
  exact (pullContinuousK_comp (idChart V X') (continuous_idChart V) (prodMap (OnePoint V) f)
    (continuous_prodMap f hf) b).symm.trans (pullContinuousK_comp
      (prodMap (ProjSpace (ExtRep V)) f) (continuous_prodMap f hf) (idChart V X)
        (continuous_idChart V) b)

/-- The index of the external product `a × b_V` is `a`. -/
theorem thomIndex_thomProd (a : ContinuousK G X) :
    thomIndex V (thomProd G V X a) = (a : Germ (atTop : Filter ℕ) (ContinuousK G X)) := by
  have h : thomIndex V (repThomClass G V X) =
      ((1 : ContinuousK G X) : Germ (atTop : Filter ℕ) (ContinuousK G X)) := by
    refine Eq.trans (congrArg (indexK (UnitSphere (ExtRep V))) ?_) indexK_projThomK
    refine (pullContinuousK_comp (idChart V X) (continuous_idChart V) (baseSnd G X (OnePoint V))
      continuous_baseSnd _).symm.trans ((pullContinuousK_comp (baseSnd G X (ProjSpace (ExtRep V)))
        continuous_baseSnd (chartHom G V) continuous_chartHom _).trans ?_)
    rw [pull_chartHom_repBottK]
  rw [thomProd_apply, thomIndex_mul, h]
  exact mul_one _

theorem thomProd_injective : Function.Injective (thomProd G V X) := fun a a' h ↦
  Germ.const_inj.1 ((thomIndex_thomProd V a).symm.trans
    ((congrArg (thomIndex V) h).trans (thomIndex_thomProd V a')))

end Product

/-! ### The exchange on `Y × S^V × S^V` -/

section Exchange

variable (X : Type v) [MulAction G X]

/-- The exchange of the two spheres on `(X × S^V) × S^V`. -/
def exchangeRepProd : (X × OnePoint V) × OnePoint V →[G] (X × OnePoint V) × OnePoint V :=
  ⟨fun p ↦ ((p.1.1, p.2), p.1.2), fun _ _ ↦ rfl⟩

variable [TopologicalSpace X]

omit [Finite G] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V] in
theorem continuous_exchangeRepProd : Continuous (exchangeRepProd (G := G) V X) :=
  ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)

variable {X}

theorem pull_exchangeRepProd_thomProd (u : ContinuousK G (X × OnePoint V)) :
    pullContinuousK (exchangeRepProd V X) (continuous_exchangeRepProd V X)
      (thomProd G V (X × OnePoint V) u) =
        pullContinuousK (baseFst G (X × OnePoint V) (OnePoint V)) continuous_baseFst
          (repThomClass G V X) *
            pullContinuousK (prodMap (OnePoint V) (baseFst G X (OnePoint V)))
              (continuous_prodMap (baseFst G X (OnePoint V)) continuous_baseFst) u := by
  rw [thomProd_apply, map_mul, mul_comm]
  congr 1
  · exact (pullContinuousK_comp (exchangeRepProd V X) (continuous_exchangeRepProd V X)
      (baseSnd G (X × OnePoint V) (OnePoint V)) continuous_baseSnd _).symm.trans
        (pullContinuousK_comp (baseFst G (X × OnePoint V) (OnePoint V)) continuous_baseFst
          (baseSnd G X (OnePoint V)) continuous_baseSnd _)
  · exact (pullContinuousK_comp (exchangeRepProd V X) (continuous_exchangeRepProd V X)
      (baseFst G (X × OnePoint V) (OnePoint V)) continuous_baseFst u).symm

end Exchange

/-! ### The Thom isomorphism -/

section Thom

variable {V} in
omit [Finite G] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem continuousConstSMul_rep : ContinuousConstSMul G V :=
  ⟨fun g ↦ (isometry_smul V g).continuous⟩

variable {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)

include hY in
omit [Finite G] [SMulCommClass G ℂ V] in
/-- The suspension of a pointed compact Hausdorff `G`-space with a representation sphere is a
compact Hausdorff `G`-space. -/
theorem isCompactT2_suspension : IsCompactT2 ((suspension V).obj Y) :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := continuousConstSMul_rep
  isCompactT2_repSuspension V hY

include hY in
variable {V} in
omit [SMulCommClass G ℂ V] in
theorem eq_of_pull_repQuot {z z' : reducedContinuousK ((suspension V).obj Y)}
    (h : pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z.1 =
      pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z'.1) : z = z' :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := continuousConstSMul_rep
  pull_repQuot_injective hY h

theorem pull_baseMap_thomProd (y : reducedContinuousK Y) :
    pullContinuousK (prodMap (OnePoint V) (baseMap Y)) (continuous_prodMap (baseMap Y)
      continuous_const) (thomProd G V Y y.1) = 0 := by
  rw [pull_prodMap_thomProd V (baseMap Y) continuous_const, mem_reducedContinuousK.1 y.2, map_zero]

include hY in
theorem exists_thom (y : reducedContinuousK Y) :
    ∃ z : reducedContinuousK ((suspension V).obj Y),
      pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z.1 = thomProd G V Y y.1 :=
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : ContinuousConstSMul G V := continuousConstSMul_rep
  exists_pull_repQuot_eq hY (pull_inftyIncl_thomProd V y.1) (pull_baseMap_thomProd V y)

/-- **The Thom homomorphism** `K̃_G(Y) → K̃_G(S^V ∧ Y)`, the external product with the Bott class
`b_V`. It is characterized by the values in `K_G(Y × S^V)`, see
`TopComb.EquivariantThom.pull_thomMap`. -/
def thomMap : reducedContinuousK Y →ₗ[repRing ℂ G] reducedContinuousK ((suspension V).obj Y) where
  toFun y := (exists_thom V hY y).choose
  map_add' y y' := eq_of_pull_repQuot hY (by
    refine (exists_thom V hY (y + y')).choose_spec.trans ((map_add _ _ _).trans ?_)
    refine Eq.trans ?_ (map_add (pullContinuousK (repQuot V Y) (continuous_repQuot V Y)) _ _).symm
    rw [(exists_thom V hY y).choose_spec, (exists_thom V hY y').choose_spec])
  map_smul' r y := eq_of_pull_repQuot hY (by
    refine (exists_thom V hY (r • y)).choose_spec.trans ((map_smul (thomProd G V Y) r y.1).trans ?_)
    refine Eq.trans ?_ (map_smul (pullContinuousKAlg (repQuot V Y) (continuous_repQuot V Y))
      r _).symm
    exact congrArg (r • ·) (exists_thom V hY y).choose_spec.symm)

/-- The pullback of the image of `y` to `Y × S^V` is the external product `y × b_V`. -/
theorem pull_thomMap (y : reducedContinuousK Y) :
    pullContinuousK (repQuot V Y) (continuous_repQuot V Y) (thomMap V hY y).1 =
      thomProd G V Y y.1 := (exists_thom V hY y).choose_spec

theorem thomMap_injective : Function.Injective (thomMap V hY) := fun y y' h ↦ by
  have := hY.compactSpace
  refine Subtype.ext (thomProd_injective V (X := Y) ?_)
  rw [← pull_thomMap V hY, ← pull_thomMap V hY, h]

include hY in
/-- The external product `u × b_V` on `(Y × S^V) × S^V` is invariant under the exchange of the
spheres, for the pullback `u` of an element of `K̃_G(S^V ∧ Y)`. -/
theorem exchange_thomProd_repQuot (w : reducedContinuousK ((suspension V).obj Y)) :
    pullContinuousK (exchangeRepProd V Y) (continuous_exchangeRepProd V Y)
      (thomProd G V (Y × OnePoint V)
        (pullContinuousK (repQuot V Y) (continuous_repQuot V Y) w.1)) =
          thomProd G V (Y × OnePoint V)
            (pullContinuousK (repQuot V Y) (continuous_repQuot V Y) w.1) := by
  let S := (suspension V).obj Y
  have hS : IsCompactT2 S := isCompactT2_suspension V hY
  have hS2 := (isCompactT2_suspension V hS).compactSpace
  -- the quotient map `(Y × S^V) × S^V → S^V ∧ S^V ∧ Y`
  let Q := (repQuot V S).comp (prodMap (OnePoint V) (repQuot V Y))
  have hQ : Continuous Q := (continuous_repQuot V S).comp
    (continuous_prodMap (repQuot V Y) (continuous_repQuot V Y))
  have h1 : thomProd G V (Y × OnePoint V) (pullContinuousK (repQuot V Y) (continuous_repQuot V Y)
      w.1) = pullContinuousK Q hQ (thomMap V hS w).1 := by
    rw [← pull_prodMap_thomProd V (repQuot V Y) (continuous_repQuot V Y), ← pull_thomMap V hS]
    exact (pullContinuousK_comp (prodMap (OnePoint V) (repQuot V Y)) _ (repQuot V S)
      (continuous_repQuot V S) _).symm
  have h2 : pullContinuousK (underlyingHom (exchangeRep V Y)) (continuous_underlyingHom _)
      (thomMap V hS w).1 = (thomMap V hS w).1 := by
    have h3 := LinearMap.congr_fun (reducedKMap_homotopic (homotopic_exchangeRep V Y))
      (thomMap V hS w)
    rw [reducedKMap_id] at h3
    exact congrArg Subtype.val h3
  have h4 : (underlyingHom (exchangeRep V Y)).comp Q = Q.comp (exchangeRepProd V Y) :=
    MulActionHom.ext fun p ↦ exchangeRep_mk V Y _ _ _
  rw [h1, ← pullContinuousK_comp (exchangeRepProd V Y) (continuous_exchangeRepProd V Y) Q hQ]
  conv_rhs => rw [← h2]
  refine Eq.trans ?_ (pullContinuousK_comp Q hQ (underlyingHom (exchangeRep V Y))
    (continuous_underlyingHom _) _)
  simp only [h4]

omit [Finite G] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V]
  [IsIsometricSMul G V] in
theorem pull_baseMap_repQuot (w : reducedContinuousK ((suspension V).obj Y)) :
    pullContinuousK (prodMap (OnePoint V) (baseMap Y)) (continuous_prodMap (baseMap Y)
      continuous_const) (pullContinuousK (repQuot V Y) (continuous_repQuot V Y) w.1) = 0 := by
  let S := (suspension V).obj Y
  let q : PUnit.{1} × OnePoint V →[G] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  have h : (repQuot V Y).comp (prodMap (OnePoint V) (baseMap Y)) = (baseMap S).comp q :=
    MulActionHom.ext fun p ↦ Smash.mk_right _
  refine (pullContinuousK_comp (prodMap (OnePoint V) (baseMap Y)) (continuous_prodMap (baseMap Y)
    continuous_const) (repQuot V Y) (continuous_repQuot V Y) w.1).symm.trans ?_
  refine Eq.trans ?_ ((pullContinuousK_comp q continuous_const (baseMap S) continuous_const
    w.1).trans ?_)
  · simp only [h]
  · rw [mem_reducedContinuousK.1 w.2, map_zero]

theorem thomMap_surjective : Function.Surjective (thomMap V hY) := fun w ↦ by
  have := hY.compactSpace
  let u := pullContinuousK (repQuot V Y) (continuous_repQuot V Y) w.1
  obtain ⟨a, ha⟩ := Quotient.exists_rep (thomIndex V u)
  replace ha : ((a : ℕ → ContinuousK G Y) : Germ (atTop : Filter ℕ) (ContinuousK G Y)) =
    thomIndex V u := ha
  -- the index of `u × b_V` for the two spheres
  have h1 : ((u : ContinuousK G (Y × OnePoint V)) : Germ (atTop : Filter ℕ) _) =
      Germ.ofFun (l := atTop) fun n ↦
        repThomClass G V Y * pullContinuousK (baseFst G Y (OnePoint V)) continuous_baseFst
          (a n) := by
    rw [← thomIndex_thomProd V, ← exchange_thomProd_repQuot V hY w,
      pull_exchangeRepProd_thomProd, thomIndex_mul, thomIndex_pull, ← ha]
    rfl
  have h2 : ∀ᶠ n in atTop, pullContinuousK (baseMap Y) continuous_const (a n) = 0 := by
    have h3 := thomIndex_pull V (baseMap Y) continuous_const u
    rw [pull_baseMap_repQuot V w, map_zero, ← ha] at h3
    exact (Germ.coe_eq.1 h3).mono fun n hn ↦ hn.symm
  obtain ⟨n, h3, h4⟩ := ((Germ.coe_eq.1 h1).and h2).exists
  refine ⟨⟨a n, mem_reducedContinuousK.2 h4⟩, eq_of_pull_repQuot hY ?_⟩
  rw [pull_thomMap, thomProd_apply, mul_comm]
  exact h3.symm

/-- **The Thom isomorphism** for a unitary representation `V` and a pointed compact Hausdorff
`G`-space `Y`: the external product with the Bott class `b_V` is an isomorphism
`K̃_G(Y) ≅ K̃_G(S^V ∧ Y)`. -/
def thomEquiv : reducedContinuousK Y ≃ₗ[repRing ℂ G] reducedContinuousK ((suspension V).obj Y) :=
  .ofBijective (thomMap V hY) ⟨thomMap_injective V hY, thomMap_surjective V hY⟩

theorem pull_thomEquiv (y : reducedContinuousK Y) :
    pullContinuousK (repQuot V Y) (continuous_repQuot V Y) (thomEquiv V hY y).1 =
      thomProd G V Y y.1 := pull_thomMap V hY y

/-- The Thom isomorphism is determined by the external product with the Bott class. -/
theorem thomEquiv_eq_iff (y : reducedContinuousK Y) (z) : thomEquiv V hY y = z ↔
    thomProd G V Y y.1 = pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z.1 :=
  ⟨fun h ↦ by rw [← h, pull_thomEquiv], fun h ↦ eq_of_pull_repQuot hY
    ((pull_thomEquiv V hY y).trans h)⟩

/-- The Thom isomorphism is linear over `K_G(Y)`: on `Y × S^V` the image of `a y` is the product of
`a` and the image of `y`. -/
theorem pull_thomEquiv_mul (a : ContinuousK G Y) (y y' : reducedContinuousK Y)
    (h : y'.1 = a * y.1) :
    pullContinuousK (repQuot V Y) (continuous_repQuot V Y) (thomEquiv V hY y').1 =
      pullContinuousK (baseFst G Y (OnePoint V)) continuous_baseFst a *
        pullContinuousK (repQuot V Y) (continuous_repQuot V Y) (thomEquiv V hY y).1 := by
  rw [pull_thomEquiv, pull_thomEquiv, h, thomProd_mul]

/-- The Thom isomorphisms are natural. -/
theorem thomEquiv_natural {Y' : PointedGSpace.{v} G} (hY' : IsCompactT2 Y') (f : Y ⟶ Y')
    (y : reducedContinuousK Y') : thomEquiv V hY (reducedKMap f y) =
      reducedKMap ((suspension V).map f) (thomEquiv V hY' y) := by
  rw [thomEquiv_eq_iff]
  refine (pull_prodMap_thomProd V (underlyingHom f) (continuous_underlyingHom f) y.1).symm.trans ?_
  rw [← pull_thomEquiv V hY']
  refine (pullContinuousK_comp (prodMap (OnePoint V) (underlyingHom f)) (continuous_prodMap _
    (continuous_underlyingHom f)) (repQuot V Y') (continuous_repQuot V Y') _).symm.trans ?_
  exact pullContinuousK_comp (repQuot V Y) (continuous_repQuot V Y) (underlyingHom
    ((suspension V).map f)) (continuous_underlyingHom _) _

/-- **The Euler class.** The composition of the Thom isomorphism with the restriction along the
inclusion `Y → S^V ∧ Y`, `y ↦ 0 ∧ y`, is the multiplication with `λ₋₁(V) = ∑ᵢ (-1)ⁱ [Λⁱ V]`. -/
theorem reducedKMap_zeroSection_thomEquiv (y : reducedContinuousK Y) :
    reducedKMap (zeroSection V Y) (thomEquiv V hY y) = lambda (repObj G V) • y := by
  have h : underlyingHom (zeroSection V Y) = (repQuot V Y).comp (zeroIncl V Y) :=
    MulActionHom.ext fun _ ↦ rfl
  have h1 : pullContinuousK (underlyingHom (zeroSection V Y)) (continuous_underlyingHom _)
      (thomEquiv V hY y).1 = lambda (repObj G V) • y.1 := by
    simp only [h]
    rw [pullContinuousK_comp (zeroIncl V Y) (continuous_zeroIncl V) (repQuot V Y)
      (continuous_repQuot V Y), pull_thomEquiv, pull_zeroIncl_thomProd]
  exact Subtype.ext h1

end Thom

end TopComb.EquivariantThom
