module

public import Mathlib.Order.Filter.Germ.Basic
public import TopComb.KTheory.EquivariantPeriodicity.HopfIndex
public import TopComb.KTheory.EquivariantPeriodicity.IndexExistence

/-!
# The index homomorphism `K_G(X × S²) → K_G(X)`

Let `X` be a compact `G`-space. The classes of the bundles of an index sequence of a bundle `E` over
`X × S²` define a germ at infinity of sequences in `K_G(X)`, which depends only on the class of `E`.
This gives a homomorphism `TopComb.BurnsideRing.indexK` from `K_G(X × S²)` to the group of germs of
sequences in `K_G(X)`.

* `TopComb.BurnsideRing.indexK_mul`: the index is linear over `K_G(X)`.
* `TopComb.BurnsideRing.indexK_pull`: the index is natural in `X`.
* `TopComb.BurnsideRing.indexK_bottClass`: the index of the Bott class is one.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Filter
open scoped Classical MonoidalCategory

namespace TopComb.BurnsideRing

open ContinuousBundle
open KTheory (Sphere2)

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### Trivial representations in the representation ring -/

section TrivialClasses

variable (G) in
/-- The decomposition `ℂᵐ⁺¹ ≅ ℂ ⊕ ℂᵐ` of trivial representations. -/
def trivialRepSucc (m : ℕ) : trivialRep G (m + 1) ≅ 𝟙_ (FDRep ℂ G) ⊞ trivialRep G m := by
  let i₁ : 𝟙_ (FDRep ℂ G) ⟶ trivialRep G (m + 1) :=
    ⟨ofOp (ContinuousLinearMap.toSpanSingleton ℂ (Fin.cons 1 0 : Fin (m + 1) → ℂ)),
      fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm⟩
  let i₂ : trivialRep G m ⟶ trivialRep G (m + 1) :=
    trivialRepHom G (.pi (Fin.cons 0 fun j ↦ .proj j))
  let p₁ : trivialRep G (m + 1) ⟶ 𝟙_ (FDRep ℂ G) :=
    ⟨ofOp (.proj (φ := fun _ : Fin (m + 1) ↦ ℂ) 0),
      fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm⟩
  let p₂ : trivialRep G (m + 1) ⟶ trivialRep G m := trivialRepHom G (.pi fun j ↦ .proj j.succ)
  have h0 : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) 0) ∘L
      ContinuousLinearMap.toSpanSingleton ℂ (Fin.cons 1 0 : Fin (m + 1) → ℂ) = .id ℂ ℂ :=
    ContinuousLinearMap.ext fun c ↦ mul_one c
  have h11 : i₁ ≫ p₁ = 𝟙 _ := Action.Hom.ext
    (((ofOp_comp _ _).trans (congrArg ofOp h0)).trans rfl)
  have h1 : (ContinuousLinearMap.pi fun j : Fin m ↦ ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (m + 1) ↦ ℂ) j.succ) ∘L
      ContinuousLinearMap.toSpanSingleton ℂ (Fin.cons 1 0 : Fin (m + 1) → ℂ) = 0 :=
    ContinuousLinearMap.ext fun c ↦ funext fun _ ↦ mul_zero c
  have h12 : i₁ ≫ p₂ = 0 := Action.Hom.ext
    (((ofOp_comp _ _).trans (congrArg ofOp h1)).trans (map_zero ofOp))
  have h21 : i₂ ≫ p₁ = 0 := Action.Hom.ext ((ofOp_comp _ _).trans (congrArg ofOp
    (ContinuousLinearMap.ext fun _ ↦ rfl)))
  have h22 : i₂ ≫ p₂ = 𝟙 _ := Action.Hom.ext ((ofOp_comp _ _).trans (congrArg ofOp
    (ContinuousLinearMap.ext fun _ ↦ rfl)))
  have h2 : ContinuousLinearMap.toSpanSingleton ℂ (Fin.cons 1 0 : Fin (m + 1) → ℂ) ∘L
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) 0) +
      (ContinuousLinearMap.pi (Fin.cons 0 fun j ↦ .proj j) :
        (Fin m → ℂ) →L[ℂ] (Fin (m + 1) → ℂ)) ∘L
      (ContinuousLinearMap.pi fun j : Fin m ↦ ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin (m + 1) ↦ ℂ) j.succ) = .id ℂ _ := by
    refine ContinuousLinearMap.ext fun v ↦ funext fun k ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · exact (add_zero _).trans (mul_one (v 0))
    · exact (congrArg (· + v j.succ) (mul_zero (v 0))).trans (zero_add _)
  have ht : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ :=
    Action.Hom.ext ((congrArg₂ (· + ·) (ofOp_comp _ _) (ofOp_comp _ _)).trans
      (((map_add ofOp _ _).symm.trans (congrArg ofOp h2)).trans rfl))
  refine ⟨biprod.lift p₁ p₂, biprod.desc i₁ i₂, ?_, ?_⟩
  · rw [biprod.lift_desc, ht]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [h11, h12, h21, h22]

theorem of_trivial_succ (m : ℕ) : (SplitK0.of ((trivial G X).obj (trivialRep G (m + 1))) :
    ContinuousK G X) = 1 + SplitK0.of ((trivial G X).obj (trivialRep G m)) := by
  rw [← productBundleK_of, SplitK0.of_congr (trivialRepSucc G m), SplitK0.of_biprod, map_add,
    ← SplitK0.one_def, map_one, productBundleK_of]

end TrivialClasses

/-! ### The index homomorphism -/

section Index

variable [CompactSpace X]

/-- A choice of an index sequence for each bundle over `X × S²`. -/
def indexBundle (E : ContinuousBundle G (SphereProd G X)) : ℕ → ContinuousBundle G X :=
  (exists_isIndex E).choose

theorem isIndex_indexBundle (E : ContinuousBundle G (SphereProd G X)) :
    IsIndex E (indexBundle E) := (exists_isIndex E).choose_spec

/-- The germ of the classes of a sequence of bundles. -/
def bundleGerm (F : ℕ → ContinuousBundle G X) : Germ (atTop : Filter ℕ) (ContinuousK G X) :=
  ((fun n ↦ SplitK0.of (F n) : ℕ → ContinuousK G X) : Germ atTop (ContinuousK G X))

/-- The germs of two index sequences of the same bundle agree. -/
theorem IsIndex.bundleGerm_eq {E : ContinuousBundle G (SphereProd G X)}
    {F F' : ℕ → ContinuousBundle G X} (h : IsIndex E F) (h' : IsIndex E F') :
    bundleGerm F = bundleGerm F' :=
  Germ.coe_eq.2 ((h.eventually_nonempty_iso h').mono fun _ ⟨e⟩ ↦ SplitK0.of_congr e)

/-- The germ of the classes of an index sequence, as an additive invariant. -/
def indexInvariant : SplitK0.AdditiveInvariant (ContinuousBundle G (SphereProd G X))
    (Germ (atTop : Filter ℕ) (ContinuousK G X)) where
  obj E := bundleGerm (indexBundle E)
  map_iso E E' e := ((isIndex_indexBundle E).of_iso e).bundleGerm_eq (isIndex_indexBundle E')
  map_biprod E E' := by
    refine ((isIndex_indexBundle (E ⊞ E')).bundleGerm_eq
      ((isIndex_indexBundle E).biprod (isIndex_indexBundle E'))).trans ?_
    exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
      (funext fun n ↦ SplitK0.of_biprod _ _)

/-- **The index homomorphism** from `K_G(X × S²)` to the germs at infinity of sequences in
`K_G(X)`. -/
def indexK : ContinuousK G (SphereProd G X) →+ Germ (atTop : Filter ℕ) (ContinuousK G X) :=
  SplitK0.lift indexInvariant

theorem indexK_of {E : ContinuousBundle G (SphereProd G X)} {F : ℕ → ContinuousBundle G X}
    (h : IsIndex E F) : indexK (SplitK0.of E) = bundleGerm F :=
  (SplitK0.lift_of indexInvariant E).trans ((isIndex_indexBundle E).bundleGerm_eq h)

/-- The index is linear over `K_G(X)`. -/
theorem indexK_mul (a : ContinuousK G X) (b : ContinuousK G (SphereProd G X)) :
    indexK (pullContinuousK (sphereFst G X) continuous_sphereFst a * b) =
      (a : Germ (atTop : Filter ℕ) (ContinuousK G X)) * indexK b := by
  let L : ContinuousK G X →+ ContinuousK G (SphereProd G X) →+
      Germ (atTop : Filter ℕ) (ContinuousK G X) :=
    ((AddMonoidHom.compHom indexK).comp AddMonoidHom.mul).comp
      (pullContinuousK (sphereFst G X) continuous_sphereFst).toAddMonoidHom
  let c : ContinuousK G X →+ Germ (atTop : Filter ℕ) (ContinuousK G X) :=
    { toFun a := (a : Germ (atTop : Filter ℕ) (ContinuousK G X))
      map_zero' := rfl
      map_add' _ _ := rfl }
  let R : ContinuousK G X →+ ContinuousK G (SphereProd G X) →+
      Germ (atTop : Filter ℕ) (ContinuousK G X) :=
    (AddMonoidHom.compl₂ AddMonoidHom.mul indexK).comp c
  have h : L = R := by
    refine SplitK0.hom_ext fun M ↦ SplitK0.hom_ext fun E ↦ ?_
    change indexK (pullContinuousK (sphereFst G X) continuous_sphereFst (SplitK0.of M) *
      SplitK0.of E) = (SplitK0.of M : ContinuousK G X) * indexK (SplitK0.of E)
    rw [pullContinuousK_of, SplitK0.of_mul_of, indexK_of ((isIndex_indexBundle E).tensor M),
      indexK_of (isIndex_indexBundle E)]
    exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
      (funext fun n ↦ (SplitK0.of_mul_of _ _).symm)
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

variable {X' : Type w} [TopologicalSpace X'] [MulAction G X'] [CompactSpace X']

/-- The index is natural in `X`. -/
theorem indexK_pull (f : X' →[G] X) (hf : Continuous f) (b : ContinuousK G (SphereProd G X)) :
    indexK (pullContinuousK (sphereMap f) (continuous_sphereMap f hf) b) =
      (indexK b).map (pullContinuousK f hf) := by
  let m : Germ (atTop : Filter ℕ) (ContinuousK G X) →+ Germ (atTop : Filter ℕ) (ContinuousK G X') :=
    { toFun := Germ.map (pullContinuousK f hf)
      map_zero' := congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
        (funext fun _ ↦ map_zero (pullContinuousK f hf))
      map_add' a b := by
        induction a using Germ.inductionOn with | _ a
        induction b using Germ.inductionOn with | _ b
        exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
          (funext fun n ↦ map_add (pullContinuousK f hf) (a n) (b n)) }
  have h : indexK.comp (pullContinuousK (sphereMap f)
      (continuous_sphereMap f hf)).toAddMonoidHom = m.comp indexK := by
    refine SplitK0.hom_ext fun E ↦ ?_
    change indexK (pullContinuousK (sphereMap f) (continuous_sphereMap f hf) (SplitK0.of E)) =
      (indexK (SplitK0.of E)).map (pullContinuousK f hf)
    rw [pullContinuousK_of, indexK_of ((isIndex_indexBundle E).pull f hf),
      indexK_of (isIndex_indexBundle E)]
    exact congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
      (funext fun n ↦ (pullContinuousK_of f hf _).symm)
  exact DFunLike.congr_fun h b

end Index

/-! ### The Bott class -/

section Bott

/-- The **Bott class** `[H] - 1` of the 2-sphere, for the Hopf bundle `H`. -/
def bottK : ComplexK Sphere2 := (SplitK0.of hopfBundle : ComplexK Sphere2) - 1

variable (G X) in
/-- The homomorphism `K(S²) → K_G(X × S²)` given by the projection. -/
def sphereK : ComplexK Sphere2 →+* ContinuousK G (SphereProd G X) :=
  resK (sphereSnd G X) (continuous_sphereSnd G X)

variable (G X) in
/-- The Bott class of `X × S²`, the pullback of the Bott class of the 2-sphere. -/
def bottClass : ContinuousK G (SphereProd G X) := sphereK G X bottK

theorem bottClass_eq : bottClass G X = SplitK0.of (hopfPull G X) - 1 := by
  rw [bottClass, bottK, map_sub, map_one, sphereK, resK_of]
  rfl

theorem indexK_one [CompactSpace X] : indexK (1 : ContinuousK G (SphereProd G X)) =
    bundleGerm fun n ↦ (trivial G X).obj (trivialRep G (n + 1)) := by
  rw [SplitK0.one_def]
  exact indexK_of isIndex_unit

/-- **The index of the Bott class is one.** -/
theorem indexK_bottClass [CompactSpace X] : indexK (bottClass G X) = 1 := by
  rw [bottClass_eq, map_sub, indexK_of isIndex_hopf, indexK_one]
  refine congrArg (Germ.ofFun (l := (atTop : Filter ℕ)))
    (funext fun n ↦ ?_)
  change SplitK0.of _ - SplitK0.of _ = 1
  rw [of_trivial_succ (n + 1), add_sub_cancel_right]

/-- The index of the external product with the Bott class. -/
theorem indexK_mul_bottClass [CompactSpace X] (a : ContinuousK G X) :
    indexK (pullContinuousK (sphereFst G X) continuous_sphereFst a * bottClass G X) =
      (a : Germ (atTop : Filter ℕ) (ContinuousK G X)) := by
  rw [indexK_mul, indexK_bottClass, mul_one]

end Bott

end TopComb.BurnsideRing
