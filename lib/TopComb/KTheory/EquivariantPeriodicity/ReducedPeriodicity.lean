module

public import TopComb.KTheory.EquivariantPeriodicity.BottClass
public import TopComb.KTheory.EquivariantPeriodicity.SphereExchange

/-!
# Bott periodicity for the reduced equivariant K-groups

Let `G` be a finite group and let `Y` be a pointed compact Hausdorff `G`-space. The external
product with the Bott class of the 2-sphere with trivial action is an isomorphism
`K̃_G(Y) ≅ K̃_G(S² ∧ Y)` of `R(G)`-modules (`TopComb.bottEquiv`). It is natural in `Y`
(`TopComb.bottEquiv_natural`).

The proof follows the formal argument of Atiyah. The index homomorphism
`TopComb.BurnsideRing.indexK` is linear over `K_G(Y)`, natural in `Y`, and has the value one at the
Bott class; this gives the injectivity. For an element `u` of `K̃_G(S² ∧ Y)` the external product
`u × b` on `S² ∧ S² ∧ Y` is invariant under the exchange of the two spheres. The index of `u × b` in
the direction of the second sphere is `u`, and in the direction of the first sphere it is the
external product of the index of `u` with `b`; this gives the surjectivity.

Compare M. F. Atiyah, *Bott periodicity and the index of elliptic operators*, Quart. J. Math. 19
(1968), 113–140.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Filter

universe u v

namespace TopComb

open BurnsideRing PointedGSpace
open KTheory (Sphere2)

variable {G : Type u} [Group G]

/-! ### The exchange on `Y × S² × S²` -/

section Exchange

variable (Y : PointedGSpace.{v} G)

/-- The exchange of the two spheres on `(Y × S²) × S²`. -/
def exchangeProd (X : Type v) [MulAction G X] :
    SphereProd G (SphereProd G X) →[G] SphereProd G (SphereProd G X) :=
  ⟨fun p ↦ ((p.1.1, p.2), p.1.2), fun _ _ ↦ rfl⟩

theorem continuous_exchangeProd (X : Type v) [MulAction G X] [TopologicalSpace X] :
    Continuous (exchangeProd (G := G) X) :=
  ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)

variable {X : Type v} [MulAction G X] [TopologicalSpace X]

theorem pull_exchangeProd_bottProd (u : ContinuousK G (SphereProd G X)) :
    pullContinuousK (exchangeProd X) (continuous_exchangeProd X) (bottProd G (SphereProd G X) u) =
      pullContinuousK (sphereFst G (SphereProd G X)) continuous_sphereFst (bottClass G X) *
        pullContinuousK (sphereMap (sphereFst G X))
          (continuous_sphereMap (sphereFst G X) continuous_sphereFst) u := by
  rw [bottProd_apply, map_mul, mul_comm]
  congr 1
  · let k : SphereProd G (SphereProd G X) →ₑ[MonoidHom.id G] SphereProd G (SphereProd G X) :=
      ⟨exchangeProd X, (exchangeProd X).map_smul⟩
    let k' : SphereProd G (SphereProd G X) →ₑ[MonoidHom.id G] SphereProd G X :=
      ⟨sphereFst G (SphereProd G X), (sphereFst G (SphereProd G X)).map_smul⟩
    let l : SphereProd G (SphereProd G X) →ₑ[(1 : G →* Unit)] TrivialGSpace Unit Sphere2 :=
      ⟨fun p ↦ p.1.2, fun _ _ ↦ rfl⟩
    have hl : Continuous l := continuous_snd.comp continuous_fst
    rw [← resK_id (exchangeProd X) (continuous_exchangeProd X) k (continuous_exchangeProd X)
      fun _ ↦ rfl, ← resK_id (sphereFst G (SphereProd G X)) continuous_sphereFst k'
        continuous_sphereFst fun _ ↦ rfl]
    exact (resK_resK _ _ _ _ l hl (fun _ ↦ rfl) (fun _ ↦ rfl) bottK).trans
      (resK_resK _ _ _ _ l hl (fun _ ↦ rfl) (fun _ ↦ rfl) bottK).symm
  · exact (pullContinuousK_comp (exchangeProd X) (continuous_exchangeProd X)
      (sphereFst G (SphereProd G X)) continuous_sphereFst u).symm

end Exchange

/-! ### The periodicity homomorphism -/

section Periodicity

variable [Finite G] {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)

omit [Finite G] in
theorem pull_baseMap_bottProd (y : reducedContinuousK Y) :
    pullContinuousK (sphereMap (baseMap Y)) (continuous_sphereMap (baseMap Y) continuous_const)
      (bottProd G Y y.1) = 0 := by
  rw [pull_sphereMap_bottProd (baseMap Y) continuous_const, mem_reducedContinuousK.1 y.2, map_zero]

include hY in
theorem exists_bott (y : reducedContinuousK Y) :
    ∃ z : reducedContinuousK ((suspension (TrivialRep G 2)).obj Y),
      pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) z.1 = bottProd G Y y.1 :=
  exists_pull_sphereQuot_eq hY (pull_poleIncl_bottProd y.1) (pull_baseMap_bottProd y)

/-- **The periodicity homomorphism** `K̃_G(Y) → K̃_G(S² ∧ Y)`, the external product with the Bott
class. It is characterized by the values in `K_G(Y × S²)`, see `TopComb.pull_bottMap`. -/
def bottMap : reducedContinuousK Y →ₗ[repRing ℂ G]
    reducedContinuousK ((suspension (TrivialRep G 2)).obj Y) where
  toFun y := (exists_bott hY y).choose
  map_add' y y' := pull_sphereQuot_injective hY (by
    refine (exists_bott hY (y + y')).choose_spec.trans ((map_add _ _ _).trans ?_)
    refine Eq.trans ?_ (map_add (pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y)) _ _).symm
    rw [(exists_bott hY y).choose_spec, (exists_bott hY y').choose_spec])
  map_smul' r y := pull_sphereQuot_injective hY (by
    refine (exists_bott hY (r • y)).choose_spec.trans ((map_smul (bottProd G Y) r y.1).trans ?_)
    refine Eq.trans ?_ (map_smul (pullContinuousKAlg (sphereQuot Y) (continuous_sphereQuot Y))
      r _).symm
    exact congrArg (r • ·) (exists_bott hY y).choose_spec.symm)

/-- The pullback of the image of `y` to `Y × S²` is the external product `y × b`. -/
theorem pull_bottMap (y : reducedContinuousK Y) :
    pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) (bottMap hY y).1 = bottProd G Y y.1 :=
  (exists_bott hY y).choose_spec

theorem bottMap_injective : Function.Injective (bottMap hY) := fun y y' h ↦ by
  have := hY.compactSpace
  refine Subtype.ext (bottProd_injective (G := G) (X := Y) ?_)
  rw [← pull_bottMap hY, ← pull_bottMap hY, h]

include hY in
/-- The external product `u × b` on `(Y × S²) × S²` is invariant under the exchange of the
spheres, for the pullback `u` of an element of `K̃_G(S² ∧ Y)`. -/
theorem exchange_bottProd_sphereQuot
    (w : reducedContinuousK ((suspension (TrivialRep G 2)).obj Y)) :
    pullContinuousK (exchangeProd Y) (continuous_exchangeProd Y) (bottProd G (SphereProd G Y)
      (pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) w.1)) =
        bottProd G (SphereProd G Y)
          (pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) w.1) := by
  let S := (suspension (TrivialRep G 2)).obj Y
  have hS : IsCompactT2 S := hY.suspension 2
  have hS2 := (hS.suspension 2).compactSpace
  -- the quotient map `(Y × S²) × S² → S² ∧ S² ∧ Y`
  let Q := (sphereQuot S).comp (sphereMap (sphereQuot Y))
  have hQ : Continuous Q := (continuous_sphereQuot S).comp
    (continuous_sphereMap (sphereQuot Y) (continuous_sphereQuot Y))
  have h1 : bottProd G (SphereProd G Y) (pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y)
      w.1) = pullContinuousK Q hQ (bottMap hS w).1 := by
    rw [← pull_sphereMap_bottProd (sphereQuot Y) (continuous_sphereQuot Y), ← pull_bottMap hS]
    exact (pullContinuousK_comp (sphereMap (sphereQuot Y)) _ (sphereQuot S)
      (continuous_sphereQuot S) _).symm
  have h2 : pullContinuousK (underlyingHom (exchangeTwo Y)) (continuous_underlyingHom _)
      (bottMap hS w).1 = (bottMap hS w).1 := by
    have h3 := LinearMap.congr_fun (reducedKMap_homotopic (homotopic_exchangeTwo Y)) (bottMap hS w)
    rw [reducedKMap_id] at h3
    exact congrArg Subtype.val h3
  have h4 : (underlyingHom (exchangeTwo Y)).comp Q = Q.comp (exchangeProd Y) :=
    MulActionHom.ext fun p ↦ exchangeTwo_mk Y _ _ _
  rw [h1, ← pullContinuousK_comp (exchangeProd Y) (continuous_exchangeProd Y) Q hQ]
  conv_rhs => rw [← h2]
  refine Eq.trans ?_ (pullContinuousK_comp Q hQ (underlyingHom (exchangeTwo Y))
    (continuous_underlyingHom _) _)
  simp only [h4]

omit [Finite G] in
theorem pull_baseMap_sphereQuot (w : reducedContinuousK ((suspension (TrivialRep G 2)).obj Y)) :
    pullContinuousK (sphereMap (baseMap Y)) (continuous_sphereMap (baseMap Y) continuous_const)
      (pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) w.1) = 0 := by
  let S := (suspension (TrivialRep G 2)).obj Y
  let q : SphereProd G PUnit.{1} →[G] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  have h : (sphereQuot Y).comp (sphereMap (baseMap Y)) = (baseMap S).comp q :=
    MulActionHom.ext fun p ↦ Smash.mk_right _
  refine (pullContinuousK_comp (sphereMap (baseMap Y)) (continuous_sphereMap (baseMap Y)
    continuous_const) (sphereQuot Y) (continuous_sphereQuot Y) w.1).symm.trans ?_
  refine Eq.trans ?_ ((pullContinuousK_comp q continuous_const (baseMap S) continuous_const
    w.1).trans ?_)
  · simp only [h]
  · rw [mem_reducedContinuousK.1 w.2, map_zero]

theorem bottMap_surjective : Function.Surjective (bottMap hY) := fun w ↦ by
  have := hY.compactSpace
  let u := pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) w.1
  obtain ⟨a, ha⟩ := Quotient.exists_rep (indexK u)
  replace ha : ((a : ℕ → ContinuousK G Y) : Germ (atTop : Filter ℕ) (ContinuousK G Y)) = indexK u :=
    ha
  -- the index of `u × b` for the two spheres
  have h1 : ((u : ContinuousK G (SphereProd G Y)) : Germ (atTop : Filter ℕ) _) =
      Germ.ofFun (l := atTop) fun n ↦
        bottClass G Y * pullContinuousK (sphereFst G Y) continuous_sphereFst (a n) := by
    rw [← indexK_bottProd, ← exchange_bottProd_sphereQuot hY w, pull_exchangeProd_bottProd,
      indexK_mul, indexK_pull, ← ha]
    rfl
  have h2 : ∀ᶠ n in atTop, pullContinuousK (baseMap Y) continuous_const (a n) = 0 := by
    have h3 := indexK_pull (baseMap Y) continuous_const u
    rw [pull_baseMap_sphereQuot w, map_zero, ← ha] at h3
    exact (Germ.coe_eq.1 h3).mono fun n hn ↦ hn.symm
  obtain ⟨n, h3, h4⟩ := ((Germ.coe_eq.1 h1).and h2).exists
  refine ⟨⟨a n, mem_reducedContinuousK.2 h4⟩, pull_sphereQuot_injective hY ?_⟩
  rw [pull_bottMap, bottProd_apply, mul_comm]
  exact h3.symm

/-- **Bott periodicity** for the reduced groups of a pointed compact Hausdorff `G`-space `Y`: the
external product with the Bott class is an isomorphism `K̃_G(Y) ≅ K̃_G(S² ∧ Y)`. -/
def bottEquiv : reducedContinuousK Y ≃ₗ[repRing ℂ G]
    reducedContinuousK ((suspension (TrivialRep G 2)).obj Y) :=
  .ofBijective (bottMap hY) ⟨bottMap_injective hY, bottMap_surjective hY⟩

theorem pull_bottEquiv (y : reducedContinuousK Y) :
    pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) (bottEquiv hY y).1 =
      bottProd G Y y.1 := pull_bottMap hY y

/-- The periodicity isomorphism is determined by the external product with the Bott class. -/
theorem bottEquiv_eq_iff (y : reducedContinuousK Y) (z) : bottEquiv hY y = z ↔
    bottProd G Y y.1 = pullContinuousK (sphereQuot Y) (continuous_sphereQuot Y) z.1 :=
  ⟨fun h ↦ by rw [← h, pull_bottEquiv], fun h ↦ pull_sphereQuot_injective hY
    ((pull_bottEquiv hY y).trans h)⟩

/-- The periodicity isomorphisms are natural. -/
theorem bottEquiv_natural {Y' : PointedGSpace.{v} G} (hY' : IsCompactT2 Y') (f : Y ⟶ Y')
    (y : reducedContinuousK Y') : bottEquiv hY (reducedKMap f y) =
      reducedKMap ((suspension (TrivialRep G 2)).map f) (bottEquiv hY' y) := by
  rw [bottEquiv_eq_iff]
  refine (pull_sphereMap_bottProd (underlyingHom f) (continuous_underlyingHom f) y.1).symm.trans ?_
  rw [← pull_bottEquiv hY']
  refine (pullContinuousK_comp (sphereMap (underlyingHom f)) (continuous_sphereMap _
    (continuous_underlyingHom f)) (sphereQuot Y') (continuous_sphereQuot Y') _).symm.trans ?_
  exact pullContinuousK_comp (sphereQuot Y) (continuous_sphereQuot Y) (underlyingHom
    ((suspension (TrivialRep G 2)).map f)) (continuous_underlyingHom _) _

end Periodicity

end TopComb
