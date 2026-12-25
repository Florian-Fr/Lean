module

public import TopComb.ConfigurationCells.ConvexLink
public import TopComb.WreathSquare.HomologyClasses

/-!
# Cross products in mod-2 homology

Let `u × v` be the cross product of classes of the total mod-2 homology (`Height.crossSum`).

* `eq_of_crossRing`: the homology classes of `X × Y` are determined by the values of the external
  products of cohomology classes, and `eq_zero_of_crossSum`: the cohomology classes of `X × Y` are
  determined by the values on the cross products, for spaces with finite dimensional cohomology
  groups (Künneth);
* `pushSumEquiv`: a homotopy equivalence induces an isomorphism;
* `pushSum_prodMap_crossSum`, `pushSum_prodSwap_crossSum`, `pushSum_prodAssoc_crossSum`: the cross
  product is natural, symmetric and associative;
* `pointClass`: the generator of `H₀(X; 𝔽₂)` for a nonempty space `X`; it is a unit for the cross
  product (`pushSum_snd_crossSum`), and it generates the homology of a point
  (`eq_smul_pointClass`).
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Postnikov (pull)

namespace TopComb.Height

variable {X Y Z X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace X'] [TopologicalSpace Y']

/-! ### Induced maps -/

theorem pushSum_comp (g : C(Y, Z)) (f : C(X, Y)) (w : HomologySum X) :
    pushSum (g.comp f) w = pushSum g (pushSum f w) :=
  eq_of_evalRing fun n a ↦ by
    rw [evalRing_pushSum, evalRing_pushSum, evalRing_pushSum, pullRing_comp]

@[simp] theorem pushSum_id (w : HomologySum X) : pushSum (.id X) w = w :=
  eq_of_evalRing fun n a ↦ by rw [evalRing_pushSum, pullRing_id]

/-- Homotopic maps induce the same map in homology. -/
theorem pushSum_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : pushSum f = pushSum g :=
  LinearMap.ext fun w ↦ eq_of_evalRing fun n a ↦ by
    rw [evalRing_pushSum, evalRing_pushSum, pullRing_homotopic h]

/-- A homotopy equivalence induces an isomorphism of the total homology. -/
def pushSumEquiv (e : ContinuousMap.HomotopyEquiv X Y) : HomologySum X ≃ₗ[F] HomologySum Y :=
  .ofLinearMap (pushSum e.toFun) (pushSum e.invFun)
    (LinearMap.ext fun w ↦ by
      rw [LinearMap.comp_apply, ← pushSum_comp, pushSum_homotopic e.right_inv, pushSum_id]
      rfl)
    (LinearMap.ext fun w ↦ by
      rw [LinearMap.comp_apply, ← pushSum_comp, pushSum_homotopic e.left_inv, pushSum_id]
      rfl)

@[simp] theorem pushSumEquiv_apply (e : ContinuousMap.HomotopyEquiv X Y) (w : HomologySum X) :
    pushSumEquiv e w = pushSum e.toFun w := rfl

@[simp] theorem pushSumEquiv_symm_apply (e : ContinuousMap.HomotopyEquiv X Y)
    (w : HomologySum Y) : (pushSumEquiv e).symm w = pushSum e.invFun w := rfl

/-! ### The Künneth theorem -/

/-- The homology classes of `X × Y` are determined by the values of the external products. -/
theorem eq_of_crossRing (hY : ∀ p, Module.Finite F (H Y p)) {w w' : HomologySum (X × Y)}
    (h : ∀ x y, evalRing (crossRing x y) w = evalRing (crossRing x y) w') : w = w' :=
  evalRing_flip_injective ((crossBasis hY (Basis.ofVectorSpace F (HRing X))
    (Basis.ofVectorSpace F (HRing Y))).ext fun ⟨i, j⟩ ↦ by
      rw [crossBasis_apply]
      exact h _ _)

/-- The homology classes of `X × (Y × Z)` are determined by the values of the external products. -/
theorem eq_of_crossRing₂ (hY : ∀ p, Module.Finite F (H Y p)) (hZ : ∀ p, Module.Finite F (H Z p))
    {w w' : HomologySum (X × Y × Z)} (h : ∀ x y z, evalRing (crossRing x (crossRing y z)) w =
      evalRing (crossRing x (crossRing y z)) w') : w = w' :=
  evalRing_flip_injective ((crossBasis (finite_prod hY hZ) (Basis.ofVectorSpace F (HRing X))
    (crossBasis hZ (Basis.ofVectorSpace F (HRing Y)) (Basis.ofVectorSpace F (HRing Z)))).ext
      fun ⟨i, j, l⟩ ↦ by
        rw [crossBasis_apply, crossBasis_apply]
        exact h _ _ _)

/-- **The cohomology classes of `X × Y` are determined by the values on the cross products**, for
spaces with finite dimensional cohomology groups. -/
theorem eq_zero_of_crossSum (hX : ∀ p, Module.Finite F (H X p))
    (hY : ∀ p, Module.Finite F (H Y p)) {z : HRing (X × Y)}
    (h : ∀ p q u v, evalRing z (crossSum (hcls p u) (hcls q v)) = 0) : z = 0 := by
  classical
  let b := homogeneousBasis fun p ↦ Basis.ofVectorSpace F (H X p)
  let b' := homogeneousBasis fun p ↦ Basis.ofVectorSpace F (H Y p)
  have hb (i) : ∃ a, b i = cls i.1 a := ⟨_, homogeneousBasis_apply _ i⟩
  have hb' (i) : ∃ a, b' i = cls i.1 a := ⟨_, homogeneousBasis_apply _ i⟩
  have h1 (u : HomologySum X) (v : HomologySum Y) : evalRing z (crossSum u v) = 0 := by
    have h2 : crossSum.compr₂ (evalRing z) = 0 :=
      homologySum_hom_ext fun p u ↦ homologySum_hom_ext fun q v ↦ h p q u v
    exact LinearMap.congr_fun (LinearMap.congr_fun h2 u) v
  have key {A : Type} [TopologicalSpace A] (hA : ∀ p, Module.Finite F (H A p)) {I : Type}
      {d : I → ℕ} (B : Basis I F (HRing A)) (hB : ∀ i, ∃ a, B i = cls (d i) a) (i : I) :
      ∃ w, ∀ x, evalRing x w = B.repr x i := by
    refine exists_homologySum_of_dual hA B hB (Finsupp.lapply i ∘ₗ B.repr.toLinearMap)
      ((Set.finite_singleton i).subset fun j hj ↦ ?_)
    by_contra hij
    refine hj ?_
    change B.repr (B j) i = 0
    rw [B.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij)]
  refine (crossBasis hY b b').repr.map_eq_zero_iff.1 (Finsupp.ext fun ⟨i, j⟩ ↦ ?_)
  obtain ⟨u, hu⟩ := key hX b hb i
  obtain ⟨v, hv⟩ := key hY b' hb' j
  have h2 : evalRing.flip (crossSum u v) =
      Finsupp.lapply (i, j) ∘ₗ (crossBasis hY b b').repr.toLinearMap :=
    (crossBasis hY b b').ext fun ⟨i', j'⟩ ↦ by
      change evalRing (crossBasis hY b b' (i', j')) _ =
        (crossBasis hY b b').repr (crossBasis hY b b' (i', j')) (i, j)
      rw [Basis.repr_self, crossBasis_apply, WreathSquare.evalRing_crossRing, hu, hv,
        Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases h3 : i' = i <;> by_cases h4 : j' = j <;> simp [h3, h4]
  exact (LinearMap.congr_fun h2 z).symm.trans (h1 u v)

/-! ### Properties of the cross product -/

/-- **The cross product is natural.** -/
theorem pushSum_prodMap_crossSum (hY : ∀ p, Module.Finite F (H Y' p)) (f : C(X, X'))
    (g : C(Y, Y')) (u : HomologySum X) (v : HomologySum Y) :
    pushSum (f.prodMap g) (crossSum u v) = crossSum (pushSum f u) (pushSum g v) :=
  eq_of_crossRing hY fun x y ↦ by
    rw [evalRing_pushSum, pullRing_prodMap_crossRing, WreathSquare.evalRing_crossRing,
      WreathSquare.evalRing_crossRing, evalRing_pushSum, evalRing_pushSum]

/-- **The cross product is symmetric.** -/
theorem pushSum_prodSwap_crossSum (hX : ∀ p, Module.Finite F (H X p)) (u : HomologySum X)
    (v : HomologySum Y) : pushSum (.prodSwap : C(X × Y, Y × X)) (crossSum u v) = crossSum v u :=
  eq_of_crossRing hX fun x y ↦ by
    rw [evalRing_pushSum, pullRing_swap_crossRing, WreathSquare.evalRing_crossRing,
      WreathSquare.evalRing_crossRing, mul_comm]

variable (X Y Z) in
/-- The homeomorphism `(X × Y) × Z → X × (Y × Z)`. -/
def prodAssocMap : C((X × Y) × Z, X × Y × Z) := ⟨fun p ↦ (p.1.1, p.1.2, p.2), by fun_prop⟩

theorem pullRing_prodAssocMap_crossRing (x : HRing X) (y : HRing Y) (z : HRing Z) :
    pullRing (prodAssocMap X Y Z) (crossRing x (crossRing y z)) =
      crossRing (crossRing x y) z := by
  simp only [crossRing, map_mul, ← pullRing_comp, mul_assoc]
  rfl

/-- **The cross product is associative.** -/
theorem pushSum_prodAssocMap_crossSum (hY : ∀ p, Module.Finite F (H Y p))
    (hZ : ∀ p, Module.Finite F (H Z p)) (u : HomologySum X) (v : HomologySum Y)
    (w : HomologySum Z) : pushSum (prodAssocMap X Y Z) (crossSum (crossSum u v) w) =
      crossSum u (crossSum v w) :=
  eq_of_crossRing₂ hY hZ fun x y z ↦ by
    rw [evalRing_pushSum, pullRing_prodAssocMap_crossRing, WreathSquare.evalRing_crossRing,
      WreathSquare.evalRing_crossRing, WreathSquare.evalRing_crossRing,
      WreathSquare.evalRing_crossRing, mul_assoc]

/-! ### The class of a point -/

theorem exists_pointClass (X : Type) [TopologicalSpace X] [Nonempty X] :
    ∃ u : HomologyGroup X 0, dualEquiv X 0 (one X) u = 1 := by
  by_contra! h
  refine one_ne_zero (X := X) ((dualEquiv X 0).map_eq_zero_iff.1 (LinearMap.ext fun u ↦ ?_))
  exact (Fin.exists_fin_two.1 ⟨dualEquiv X 0 (one X) u, rfl⟩).elim id fun h1 ↦ absurd h1 (h u)

/-- A class of degree zero with `⟨1, u⟩ = 1`; for a path connected space it is the generator of
`H₀(X; 𝔽₂)`. -/
def pointClass (X : Type) [TopologicalSpace X] [Nonempty X] : HomologyGroup X 0 :=
  (exists_pointClass X).choose

@[simp] theorem evalRing_one_pointClass [Nonempty X] :
    evalRing (1 : HRing X) (hcls 0 (pointClass X)) = 1 :=
  (evalRing_cls_hcls 0 (one X) _).trans (exists_pointClass X).choose_spec

/-- **The class of a point is a unit for the cross product.** -/
theorem pushSum_snd_crossSum [Nonempty X] (v : HomologySum Y) :
    pushSum (.snd : C(X × Y, Y)) (crossSum (hcls 0 (pointClass X)) v) = v :=
  eq_of_evalRing fun n a ↦ by
    have h : pullRing (.snd : C(X × Y, Y)) (cls n a) = crossRing 1 (cls n a) := by
      rw [crossRing, map_one, one_mul]
    rw [evalRing_pushSum, h, WreathSquare.evalRing_crossRing, evalRing_one_pointClass, one_mul]

/-- The homology of a contractible space is generated by the class of a point. -/
theorem eq_smul_pointClass [ContractibleSpace X] (w : HomologySum X) :
    w = evalRing (1 : HRing X) w • hcls 0 (pointClass X) := by
  refine eq_of_evalRing fun n a ↦ ?_
  have h := (ConfigurationCells.finrank_of_contractibleSpace (X := X) n).2
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (h.trans (ite_eq_left rfl))
      (one_ne_zero (X := X)) a
    rw [map_smul, cls_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      evalRing_one_pointClass, smul_eq_mul (evalRing _ w), mul_one]
  · have := (ConfigurationCells.finrank_of_contractibleSpace (X := X) n).1
    have := finrank_zero_iff.1 (h.trans (ite_eq_right hn))
    rw [Subsingleton.elim a 0, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

end TopComb.Height
