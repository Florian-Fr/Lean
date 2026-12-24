module

public import TopComb.KTheory.EquivariantPeriodicity.IndexMap
public import TopComb.KTheory.EquivariantPeriodicity.SphereQuotient

/-!
# Restrictions of the Bott class

The Bott class `b = [H] - 1` of the 2-sphere restricts to zero on each point, since the fibres of
the Hopf bundle are complex lines and the 2-sphere is connected. The pullback of `b` to `X × S²` is
natural in `X`, and its restriction to `X × ∞` is zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped Classical MonoidalCategory

namespace TopComb.BurnsideRing

open _root_.TopComb.SphereKernel ContinuousBundle
open KTheory (Sphere2)

universe u v w

/-- The inclusion of a point of the 2-sphere. -/
def spherePoint (y : Sphere2) :
    MulActionHom (id : Unit → Unit) PUnit.{1} (TrivialGSpace Unit Sphere2) :=
  ⟨fun _ ↦ y, fun _ _ ↦ rfl⟩

theorem continuous_spherePoint (y : Sphere2) : Continuous (spherePoint y) :=
  (continuous_const : Continuous fun _ ↦ (y : TrivialGSpace Unit Sphere2))

theorem ambientFun_id {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
    (E : ContinuousBundle G X) (x : X) : ambientFun (𝟙 E) x = idemFun E x := rfl

/-- The fibre of the Hopf bundle at the point given by a unit vector is a complex line. -/
theorem nonempty_iso_hopf_point (s : Param) :
    Nonempty ((pull (spherePoint (toSphere s)) (continuous_spherePoint _)).obj hopfBundle ≅
      𝟙_ _) := by
  let E := (pull (spherePoint (toSphere s)) (continuous_spherePoint _)).obj hopfBundle
  let T : ContinuousBundle Unit PUnit.{1} := 𝟙_ _
  let f : E.ambient.V ⟶ T.ambient.V := hopfIncl (toSphere s) ≫ ofOp (unitForm s)
  let f' : T.ambient.V ⟶ E.ambient.V := ofOp (conjLine s) ≫ hopfProj (toSphere s)
  have hE (x) : idemFun E x = idemFun hopfBundle (toSphere s) := rfl
  have hT (x) : idemFun T x = 𝟙 _ := idemFun_trivial (𝟙_ _) x
  have hf : ∀ (g : Unit) (_ : PUnit.{1}), actionHom E.ambient g ≫ f = f ≫ actionHom T.ambient g :=
    fun g _ ↦ comp_trivialAction (A := E.ambient) (B := T.ambient)
      (actionHom_one hopfBundle.ambient) rfl f
  have hf' : ∀ (g : Unit) (_ : PUnit.{1}),
      actionHom T.ambient g ≫ f' = f' ≫ actionHom E.ambient g :=
    fun g _ ↦ comp_trivialAction (A := T.ambient) (B := E.ambient) rfl
      (actionHom_one hopfBundle.ambient) f'
  let a : E ⟶ T := homOfAmbientFun (fun _ ↦ f) hf (.const _)
  let a' : T ⟶ E := homOfAmbientFun (fun _ ↦ f') hf' (.const _)
  have ha (x) : ambientFun a x = f := ambientFun_homOfAmbientFun _ hf _
    (fun x ↦ (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ofOp (unitForm s)) (hopfPresentation.idem_incl (toSphere s))))
    (fun x ↦ (congrArg (f ≫ ·) (hT x)).trans (Category.comp_id _)) x
  have ha' (x) : ambientFun a' x = f' := ambientFun_homOfAmbientFun _ hf' _
    (fun x ↦ (congrArg (· ≫ f') (hT x)).trans (Category.id_comp _))
    (fun x ↦ (Category.assoc _ _ _).trans
      (congrArg (ofOp (conjLine s) ≫ ·) (hopfPresentation.proj_idem (toSphere s)))) x
  have h1 : f ≫ f' = idemFun hopfBundle (toSphere s) := by
    have h : f ≫ f' = hopfIncl (toSphere s) ≫ ofOp (conjLine s ∘L unitForm s) ≫
      hopfProj (toSphere s) := rfl
    have h2 := hopf_diagonal (s := s) (t := s) rfl
    rw [pairing_self, one_smul] at h2
    exact h.trans h2
  have h2 : f' ≫ f = 𝟙 _ := by
    have h : f' ≫ f = ofOp (conjLine s) ≫ (hopfProj (toSphere s) ≫ hopfIncl (toSphere s)) ≫
      ofOp (unitForm s) := rfl
    have h3 : hopfProj (toSphere s) ≫ hopfIncl (toSphere s) = ofOp (hopfOp (toSphere s)) :=
      hopfPresentation.proj_incl _
    have h4 : (unitForm s ∘L hopfOp (toSphere s)) ∘L conjLine s = .id ℂ ℂ := by
      rw [hopfOp_toSphere]
      calc _ = (unitForm s ∘L conjLine s) ∘L (unitForm s ∘L conjLine s) := rfl
        _ = _ := by
          rw [unitForm_comp_conjLine, pairing_self, one_smul]
          rfl
    rw [h, h3]
    exact congrArg ofOp h4
  refine ⟨⟨a, a', ambientFun_injective fun x ↦ ?_, ambientFun_injective fun x ↦ ?_⟩⟩
  · rw [ambientFun_comp_apply, ha, ha', h1]
    rfl
  · rw [ambientFun_comp_apply, ha, ha', h2]
    exact (hT x).symm

instance : PreconnectedSpace Sphere2 := by
  refine isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere ?_ _ _)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- The Bott class restricts to zero on each point of the 2-sphere. -/
theorem pull_spherePoint_bottK (y : Sphere2) :
    pullContinuousK (spherePoint y) (continuous_spherePoint y) bottK = 0 := by
  have h := DFunLike.congr_fun (pullContinuousK_homotopy (G := Unit) (T := Sphere2) spherePoint
    (continuous_fst : Continuous fun p : Sphere2 × PUnit.{1} ↦ p.1) y (toSphere (0, 0))) bottK
  refine h.trans ((map_sub (pullContinuousK (spherePoint (toSphere (0, 0)))
    (continuous_spherePoint _)) _ _).trans (sub_eq_zero.2 ?_))
  have h1 : (SplitK0.of ((pull (spherePoint (toSphere (0, 0))) (continuous_spherePoint _)).obj
      hopfBundle) : ContinuousK Unit PUnit.{1}) = 1 :=
    SplitK0.of_congr (nonempty_iso_hopf_point (0, 0)).some
  exact (pullContinuousK_of _ _ _).trans (h1.trans (map_one _).symm)

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {X' : Type w} [TopologicalSpace X'] [MulAction G X']

/-- The homomorphism `K(S²) → K_G(X × S²)` is natural in `X`. -/
theorem pull_sphereMap_sphereK (f : X' →[G] X) (hf : Continuous f) (c : ComplexK Sphere2) :
    pullContinuousK (sphereMap f) (continuous_sphereMap f hf) (sphereK G X c) = sphereK G X' c := by
  let k : SphereProd G X' →ₑ[MonoidHom.id G] SphereProd G X :=
    ⟨sphereMap f, (sphereMap f).map_smul⟩
  rw [← resK_id (sphereMap f) (continuous_sphereMap f hf) k (continuous_sphereMap f hf)
    fun _ ↦ rfl]
  exact resK_resK _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) c

/-- The Bott class of `X × S²` is natural in `X`. -/
theorem pull_sphereMap_bottClass (f : X' →[G] X) (hf : Continuous f) :
    pullContinuousK (sphereMap f) (continuous_sphereMap f hf) (bottClass G X) = bottClass G X' :=
  pull_sphereMap_sphereK f hf bottK

/-- The restriction of the Bott class to `X × ∞` is zero. -/
theorem pull_poleIncl_bottClass :
    pullContinuousK (poleIncl X) (continuous_poleIncl X) (bottClass G X) = 0 := by
  let k : X →ₑ[MonoidHom.id G] SphereProd G X := ⟨poleIncl X, (poleIncl X).map_smul⟩
  let q : X →ₑ[(1 : G →* Unit)] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  let l : X →ₑ[(1 : G →* Unit)] TrivialGSpace Unit Sphere2 :=
    ⟨fun _ ↦ spherePole G, fun _ _ ↦ rfl⟩
  let m : MulActionHom (MonoidHom.id Unit) PUnit.{1} (TrivialGSpace Unit Sphere2) :=
    ⟨spherePoint (spherePole G), fun _ _ ↦ rfl⟩
  have h1 : resK k (continuous_poleIncl X) (sphereK G X bottK) = resK l continuous_const bottK :=
    resK_resK _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) _
  have h2 : resK q continuous_const (resK m continuous_const bottK) =
      resK l continuous_const bottK := resK_resK _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) _
  rw [← resK_id (poleIncl X) (continuous_poleIncl X) k (continuous_poleIncl X) fun _ ↦ rfl]
  refine h1.trans (h2.symm.trans ?_)
  rw [resK_id (spherePoint (spherePole G)) continuous_const m continuous_const fun _ ↦ rfl,
    pull_spherePoint_bottK, map_zero]

theorem pull_poleIncl_sphereFst (a : ContinuousK G X) :
    pullContinuousK (poleIncl X) (continuous_poleIncl X)
      (pullContinuousK (sphereFst G X) continuous_sphereFst a) = a :=
  (pullContinuousK_comp (poleIncl X) (continuous_poleIncl X) (sphereFst G X) continuous_sphereFst
    a).symm.trans (pullContinuousK_id a)

theorem pull_sphereMap_sphereFst (f : X' →[G] X) (hf : Continuous f) (a : ContinuousK G X) :
    pullContinuousK (sphereMap f) (continuous_sphereMap f hf)
      (pullContinuousK (sphereFst G X) continuous_sphereFst a) =
        pullContinuousK (sphereFst G X') continuous_sphereFst (pullContinuousK f hf a) :=
  (pullContinuousK_comp (sphereMap f) (continuous_sphereMap f hf) (sphereFst G X)
    continuous_sphereFst a).symm.trans
      (pullContinuousK_comp (sphereFst G X') continuous_sphereFst f hf a)

/-! ### The external product with the Bott class -/

variable (G X) in
/-- The external product `a ↦ a × b` with the Bott class, `K_G(X) → K_G(X × S²)`. -/
def bottProd : ContinuousK G X →ₗ[repRing ℂ G] ContinuousK G (SphereProd G X) :=
  LinearMap.mulRight (repRing ℂ G) (bottClass G X) ∘ₗ
    (pullContinuousKAlg (sphereFst G X) continuous_sphereFst).toLinearMap

theorem bottProd_apply (a : ContinuousK G X) : bottProd G X a =
    pullContinuousK (sphereFst G X) continuous_sphereFst a * bottClass G X := rfl

theorem pull_sphereMap_bottProd (f : X' →[G] X) (hf : Continuous f) (a : ContinuousK G X) :
    pullContinuousK (sphereMap f) (continuous_sphereMap f hf) (bottProd G X a) =
      bottProd G X' (pullContinuousK f hf a) := by
  rw [bottProd_apply, bottProd_apply, map_mul, pull_sphereMap_bottClass f hf,
    pull_sphereMap_sphereFst f hf]

theorem pull_poleIncl_bottProd (a : ContinuousK G X) :
    pullContinuousK (poleIncl X) (continuous_poleIncl X) (bottProd G X a) = 0 := by
  rw [bottProd_apply, map_mul, pull_poleIncl_bottClass, mul_zero]

theorem indexK_bottProd [CompactSpace X] (a : ContinuousK G X) : indexK (bottProd G X a) =
    (a : Filter.Germ (Filter.atTop : Filter ℕ) (ContinuousK G X)) := indexK_mul_bottClass a

theorem bottProd_injective [CompactSpace X] : Function.Injective (bottProd G X) := fun a a' h ↦
  Filter.Germ.const_inj.1 ((indexK_bottProd a).symm.trans
    ((congrArg indexK h).trans (indexK_bottProd a')))

end TopComb.BurnsideRing
