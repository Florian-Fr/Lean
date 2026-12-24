module

public import TopComb.EquivariantHomotopy.StableTheories.TransferRelations

/-!
# The product with a finite `G`-set, suspensions and mapping cones

Let `S` be a `G`-set. The functor `X ↦ S⁺ ∧ X` commutes with suspensions and with mapping cones:

* `SetSmash.exchange`, `SetSmash.exchangeInv`: the homeomorphism
  `S^V ∧ (S⁺ ∧ X) ≅ S⁺ ∧ (S^V ∧ X)` and its inverse.
* `SetSmash.toCone`, `SetSmash.ofCone`: the homeomorphism `C(S⁺ ∧ f) ≅ S⁺ ∧ C(f)`.
* `CollapseData.sumHom_comp_prodLeft_exchange`, `CollapseData.suspensionTwist_comp_exchange`: the
  suspension of a transfer map is a transfer map.

These statements show that `X ↦ h(S⁺ ∧ X)` is again a stable equivariant theory, for a stable
equivariant theory `h`, and that the transfers are transformations of theories; see T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, II.9, p. 163.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set unitInterval Topology TauCeti

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

namespace SetSmash

/-! ### Suspensions -/

section Suspension

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] (S : Type u) [MulAction G S] (X : PointedGSpace.{u} G)

/-- **The homeomorphism `S^V ∧ (S⁺ ∧ X) ≅ S⁺ ∧ (S^V ∧ X)`**, `v ∧ s ∧ x ↦ s ∧ v ∧ x`. -/
def exchange : (suspension V).obj (setSmash S X) ⟶ setSmash S ((suspension V).obj X) :=
  SetSuspension.desc V (fun v s x ↦ mk ((suspension V).obj X) s (Smash.mk v x))
    (fun s ↦ (continuous_mk s).comp Collapse.continuous_mk) (fun _ _ _ _ ↦ rfl)
    (fun s _ ↦ (congrArg (mk _ s) (Smash.mk_left _)).trans (mk_pt s))
    fun _ s ↦ (congrArg (mk _ s) (Smash.mk_right _)).trans (mk_pt s)

theorem exchange_mk (v : OnePoint V) (s : S) (x : X) :
    (PointedGSpace.map (exchange V S X)).1 (SetSuspension.mk V X v s x) =
      mk ((suspension V).obj X) s (Smash.mk v x) := SetSuspension.desc_mk V _ _ _ _ _ v s x

/-- The function `S^V ∧ X → S^V ∧ (S⁺ ∧ X)`, `v ∧ x ↦ v ∧ s ∧ x`, for `s ∈ S`. -/
def exchangeFun (s : S) : (suspension V).obj X → (suspension V).obj (setSmash S X) :=
  (Smash.isCollapse_mk onePoint_smul_infty X.smul_pt).desc fun p ↦ SetSuspension.mk V X p.1 s p.2

variable {S X} in
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem exchangeFun_wedge (s : S) (p : OnePoint V × X) (hp : p.1 = ∞ ∨ p.2 = X.pt) :
    SetSuspension.mk V X p.1 s p.2 = ((suspension V).obj (setSmash S X)).pt := by
  obtain ⟨v, x⟩ := p
  obtain h | h := hp
  · obtain rfl : v = ∞ := h
    exact SetSuspension.mk_infty V s x
  · obtain rfl : x = X.pt := h
    exact SetSuspension.mk_pt V v s

variable {S X} in
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem exchangeFun_mk (s : S) (v : OnePoint V) (x : X) :
    exchangeFun V S X s (Smash.mk v x) = SetSuspension.mk V X v s x :=
  IsCollapse.desc_apply _ (exchangeFun_wedge V s) (v, x)

/-- **The homeomorphism `S⁺ ∧ (S^V ∧ X) ≅ S^V ∧ (S⁺ ∧ X)`**, `s ∧ v ∧ x ↦ v ∧ s ∧ x`. -/
def exchangeInv : setSmash S ((suspension V).obj X) ⟶ (suspension V).obj (setSmash S X) :=
  desc (exchangeFun V S X)
    (fun s ↦ (IsCollapse.continuous_desc (T := PUnit.{1})
      (f := fun _ (p : OnePoint V × X) ↦ SetSuspension.mk V X p.1 s p.2) _
        (fun _ ↦ exchangeFun_wedge V s) ((SetSuspension.continuous_mk_comp V continuous_fst s
          continuous_snd).comp continuous_snd)).comp (Continuous.prodMk_right PUnit.unit))
    (fun g s z ↦ by
      induction z using Smash.mk_induction with
      | h v x =>
        exact (exchangeFun_mk V (g • s) (g • v) (g • x)).trans
          (congrArg (g • ·) (exchangeFun_mk V s v x)).symm)
    fun s ↦ IsCollapse.desc_base _ (exchangeFun_wedge V s) ⟨(∞, X.pt), Or.inl rfl⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem exchangeInv_mk (v : OnePoint V) (s : S) (x : X) :
    (PointedGSpace.map (exchangeInv V S X)).1 (mk ((suspension V).obj X) s (Smash.mk v x)) =
      SetSuspension.mk V X v s x :=
  exchangeFun_mk V s v x

variable {V S X} in
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Two morphisms on `S⁺ ∧ (S^V ∧ X)` which agree on the points `s ∧ v ∧ x` are equal. -/
theorem hom_ext_suspension {B : PointedGSpace.{u} G} {f₀ f₁ : setSmash S ((suspension V).obj X) ⟶ B}
    (h : ∀ s v x, (PointedGSpace.map f₀).1 (mk ((suspension V).obj X) s (Smash.mk v x)) =
      (PointedGSpace.map f₁).1 (mk ((suspension V).obj X) s (Smash.mk v x))) : f₀ = f₁ :=
  hom_ext fun s z ↦ by
    induction z using Smash.mk_induction with
    | h v x => exact h s v x

theorem exchange_comp_exchangeInv : exchange V S X ≫ exchangeInv V S X = 𝟙 _ :=
  SetSuspension.hom_ext V fun v s x ↦ (congrArg (PointedGSpace.map (exchangeInv V S X)).1
    (exchange_mk V S X v s x)).trans (exchangeInv_mk V S X v s x)

theorem exchangeInv_comp_exchange : exchangeInv V S X ≫ exchange V S X = 𝟙 _ :=
  hom_ext_suspension fun s v x ↦ (congrArg (PointedGSpace.map (exchange V S X)).1
    (exchangeInv_mk V S X v s x)).trans (exchange_mk V S X v s x)

variable {X} in
theorem exchange_naturality {Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    (suspension V).map (mapRight S f) ≫ exchange V S Y =
      exchange V S X ≫ mapRight S ((suspension V).map f) :=
  SetSuspension.hom_ext V fun v s x ↦ (exchange_mk V S Y v s ((PointedGSpace.map f).1 x)).trans
    (congrArg (PointedGSpace.map (mapRight S ((suspension V).map f))).1
      (exchange_mk V S X v s x)).symm

end Suspension

section Relations

variable (S : Type u) [MulAction G S] (X : PointedGSpace.{u} G)

/-- The homeomorphisms `exchange` and the sum of representations. -/
theorem exchange_prod (U V : ComplexRep G) :
    (suspension U).map (exchange V S X) ≫ exchange U S ((suspension V).obj X) ≫
        mapRight S (suspensionProd U V X) =
      suspensionProd U V (setSmash S X) ≫ exchange (U.prod V) S X := by
  refine SetSuspension.hom_ext₂ U V fun u v s x ↦ ?_
  refine (congrArg (fun z ↦ (PointedGSpace.map (exchange U S ((suspension V).obj X) ≫
    mapRight S (suspensionProd U V X))).1 (Smash.mk u z)) (exchange_mk V S X v s x)).trans ?_
  refine (congrArg (PointedGSpace.map (mapRight S (suspensionProd U V X))).1
    (exchange_mk U S ((suspension V).obj X) u s (Smash.mk v x))).trans ?_
  refine (congrArg (mk ((suspension (U.prod V)).obj X) s)
    (sphereSumHomeomorph_mk X.smul_pt (LinearEquiv.refl ℝ (U × V)) u v x)).trans (Eq.symm ?_)
  exact (congrArg (PointedGSpace.map (exchange (U.prod V) S X)).1 (sphereSumHomeomorph_mk
    (setSmash S X).smul_pt (LinearEquiv.refl ℝ (U × V)) u v (mk X s x))).trans
      (exchange_mk (U.prod V) S X (sphereAdd (LinearEquiv.refl ℝ (U × V)) (u, v)) s x)

/-- The homeomorphisms `exchange` and isomorphisms of representations. -/
theorem exchange_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) :
    exchange U S X ≫ mapRight S (suspensionCongr e he X) =
      suspensionCongr e he (setSmash S X) ≫ exchange V S X :=
  SetSuspension.hom_ext U fun u s x ↦ (congrArg
    (PointedGSpace.map (mapRight S (suspensionCongr e he X))).1 (exchange_mk U S X u s x)).trans
      (exchange_mk V S X (OnePoint.map e u) s x).symm

/-- The homeomorphisms `exchange` and the interchange map `S¹ ∧ S^V ∧ X ≅ S^V ∧ S¹ ∧ X`. -/
theorem exchange_twist (V : ComplexRep G) :
    (suspension (TrivialRep G 1)).map (exchange V S X) ≫
        exchange (TrivialRep G 1) S ((suspension V).obj X) ≫ mapRight S (suspensionTwist V X) =
      suspensionTwist V (setSmash S X) ≫ (suspension V).map (exchange (TrivialRep G 1) S X) ≫
        exchange V S ((suspension (TrivialRep G 1)).obj X) := by
  refine Smash.map_ext fun t z ↦ ?_
  induction z using SetSuspension.induction with
  | h v s x =>
    refine (congrArg (fun z ↦ (PointedGSpace.map (exchange (TrivialRep G 1) S
      ((suspension V).obj X) ≫ mapRight S (suspensionTwist V X))).1 (Smash.mk t z))
        (exchange_mk V S X v s x)).trans ?_
    refine (congrArg (PointedGSpace.map (mapRight S (suspensionTwist V X))).1
      (exchange_mk (TrivialRep G 1) S ((suspension V).obj X) t s (Smash.mk v x))).trans ?_
    refine (congrArg (mk ((suspension V).obj ((suspension (TrivialRep G 1)).obj X)) s)
      (twistMap_mk X.smul_pt t v x)).trans (Eq.symm ?_)
    refine (congrArg (PointedGSpace.map ((suspension V).map (exchange (TrivialRep G 1) S X) ≫
      exchange V S ((suspension (TrivialRep G 1)).obj X))).1
        (twistMap_mk (setSmash S X).smul_pt t v (mk X s x))).trans ?_
    refine (congrArg (fun z ↦ (PointedGSpace.map (exchange V S
      ((suspension (TrivialRep G 1)).obj X))).1 (Smash.mk v z))
        (exchange_mk (TrivialRep G 1) S X t s x)).trans ?_
    exact exchange_mk V S ((suspension (TrivialRep G 1)).obj X) v s (Smash.mk t x)
  | hpt => exact (Smash.map_mk_right _ t).trans (Smash.map_mk_right _ t).symm

/-- The homeomorphism `S^V ∧ (S⁺ ∧ X) ≅ S⁺ ∧ (S^V ∧ X)` as an isomorphism. -/
@[simps]
def exchangeIso (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] :
    (suspension V).obj (setSmash S X) ≅ setSmash S ((suspension V).obj X) where
  hom := exchange V S X
  inv := exchangeInv V S X
  hom_inv_id := exchange_comp_exchangeInv V S X
  inv_hom_id := exchangeInv_comp_exchange V S X

variable {X} in
theorem exchangeInv_naturality (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] {Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    exchangeInv V S X ≫ (suspension V).map (mapRight S f) =
      mapRight S ((suspension V).map f) ≫ exchangeInv V S Y :=
  (exchangeIso S X V).inv_comp_eq.2 (((exchangeIso S Y V).eq_comp_inv.2
    (exchange_naturality V S f)).trans (Category.assoc _ _ _))

theorem exchangeInv_prod (U V : ComplexRep G) :
    exchangeInv U S ((suspension V).obj X) ≫ (suspension U).map (exchangeInv V S X) ≫
        suspensionProd U V (setSmash S X) =
      mapRight S (suspensionProd U V X) ≫ exchangeInv (U.prod V) S X := by
  have h := exchange_prod S X U V
  refine (exchangeIso S X (U.prod V)).eq_comp_inv.2 ?_
  change (_ ≫ _ ≫ _) ≫ exchange (U.prod V) S X = _
  rw [Category.assoc, Category.assoc, ← h, ← Functor.map_comp_assoc, exchangeInv_comp_exchange,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% exchangeInv_comp_exchange U]

theorem exchangeInv_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) :
    exchangeInv U S X ≫ suspensionCongr e he (setSmash S X) =
      mapRight S (suspensionCongr e he X) ≫ exchangeInv V S X := by
  refine (exchangeIso S X V).eq_comp_inv.2 ?_
  change (_ ≫ _) ≫ exchange V S X = _
  rw [Category.assoc, ← exchange_congr, reassoc_of% exchangeInv_comp_exchange U]

theorem exchangeInv_twist (V : ComplexRep G) :
    exchangeInv (TrivialRep G 1) S ((suspension V).obj X) ≫
        (suspension (TrivialRep G 1)).map (exchangeInv V S X) ≫ suspensionTwist V (setSmash S X) =
      mapRight S (suspensionTwist V X) ≫ exchangeInv V S ((suspension (TrivialRep G 1)).obj X) ≫
        (suspension V).map (exchangeInv (TrivialRep G 1) S X) := by
  have h := congrArg (fun k ↦ exchangeInv (TrivialRep G 1) S ((suspension V).obj X) ≫
    (suspension (TrivialRep G 1)).map (exchangeInv V S X) ≫ k ≫
      exchangeInv V S ((suspension (TrivialRep G 1)).obj X) ≫
        (suspension V).map (exchangeInv (TrivialRep G 1) S X)) (exchange_twist S X V)
  simp only [Category.assoc] at h
  rw [← Functor.map_comp_assoc, exchangeInv_comp_exchange, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% exchangeInv_comp_exchange (TrivialRep G 1),
    reassoc_of% exchange_comp_exchangeInv V S ((suspension (TrivialRep G 1)).obj X),
    ← Functor.map_comp, exchange_comp_exchangeInv, CategoryTheory.Functor.map_id,
    Category.comp_id] at h
  exact h.symm

end Relations

/-! ### Mapping cones -/

section Cone

variable (S : Type u) [MulAction G S] {X Y : PointedGSpace.{u} G} (f : X ⟶ Y)

/-- The map `X → C(f)`, `x ↦ [x, t]`, for `t ∈ [0, 1]`. -/
def conePath (t : I) : X ⟶ cone f :=
  ⟨⟨⟨fun x ↦ conePoint f x t, (continuous_conePoint f).comp (Continuous.prodMk_left t)⟩,
    fun g x ↦ (smul_conePoint f g x t).symm⟩, conePoint_pt f t⟩

/-- **The map `C(S⁺ ∧ f) → S⁺ ∧ C(f)`.** -/
def ofCone : cone (mapRight S f) ⟶ setSmash S (cone f) :=
  MappingCone.desc (setSmash S X).smul_pt (PointedGSpace.map (mapRight S f))
    (fun z t ↦ (PointedGSpace.map (mapRight S (conePath f t))).1 z)
    (PointedGSpace.map (mapRight S (coneIncl f))).1
    (fun z ↦ by
      refine Eq.trans ?_ (PointedGSpace.map (mapRight S (coneIncl f))).2.symm
      induction z using RelSmash.induction with
      | h s x => exact (congrArg (mk (cone f) s) (conePoint_zero f x)).trans (mk_pt (S := S) s)
      | hpt => exact (PointedGSpace.map (mapRight S (conePath f 0))).2)
    (fun t ↦ (PointedGSpace.map (mapRight S (conePath f t))).2.trans
      (PointedGSpace.map (mapRight S (coneIncl f))).2.symm)
    (fun z ↦ by
      induction z using RelSmash.induction with
      | h s x => exact congrArg (mk (cone f) s) (conePoint_one f x)
      | hpt =>
        exact (PointedGSpace.map (mapRight S (conePath f 1))).2.trans
          (PointedGSpace.map (mapRight S f ≫ mapRight S (coneIncl f))).2.symm)
    (by
      have h1 : Continuous fun p : I × setSmash S X ↦
          (PointedGSpace.map (mapRight S (conePath f p.1))).1 p.2 := by
        refine RelSmash.continuous_prod_iff.2 ⟨?_, ?_⟩
        · exact (by fun_prop : Continuous fun p : I × (DiscreteSet S × X) ↦ p.2.1).relSmash_mk
            ((continuous_conePoint f).comp (by fun_prop :
              Continuous fun p : I × (DiscreteSet S × X) ↦ (p.2.2, p.1)))
        · exact continuous_const.congr fun t ↦
            (PointedGSpace.map (mapRight S (conePath f t))).2.symm
      exact h1.comp continuous_swap)
    (PointedGSpace.map (mapRight S (coneIncl f))).1.continuous
    (fun g z t ↦ (PointedGSpace.map (mapRight S (conePath f t))).1.map_smul g z)
    (PointedGSpace.map (mapRight S (coneIncl f))).1.map_smul
    (PointedGSpace.map (mapRight S (coneIncl f))).2

theorem coneIncl_comp_ofCone :
    coneIncl (mapRight S f) ≫ ofCone S f = mapRight S (coneIncl f) :=
  hom_ext_apply fun _ ↦ rfl

/-- The function `C(f) → C(S⁺ ∧ f)` for `s ∈ S`. -/
def coneFun (s : S) : cone f → cone (mapRight S f) :=
  MappingCone.lift X.smul_pt (PointedGSpace.map f) (fun x t ↦ conePoint (mapRight S f) (mk X s x) t)
    (fun y ↦ (PointedGSpace.map (coneIncl (mapRight S f))).1 (mk Y s y))
    (fun x ↦ by rw [mk_pt, conePoint_zero]; exact (PointedGSpace.map (coneIncl _)).2.symm)
    (fun t ↦ by
      rw [mk_pt, mk_pt, conePoint_pt]
      exact (PointedGSpace.map (coneIncl _)).2.symm)
    fun x ↦ conePoint_one (mapRight S f) (mk X s x)

theorem continuous_coneFun (s : S) : Continuous (coneFun S f s) :=
  MappingCone.continuous_lift X.smul_pt (PointedGSpace.map f) _ _ _
    ((continuous_conePoint (mapRight S f)).comp (((continuous_mk s).comp continuous_fst).prodMk
      continuous_snd))
    ((PointedGSpace.map (coneIncl (mapRight S f))).1.continuous.comp (continuous_mk s))

theorem coneFun_smul (g : G) (s : S) (z : cone f) :
    coneFun S f (g • s) (g • z) = g • coneFun S f s z :=
  MappingCone.induction (hx₀ := X.smul_pt) (f := PointedGSpace.map f)
    (p := fun z ↦ coneFun S f (g • s) (g • (z : cone f)) = g • coneFun S f s z)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) z

/-- **The map `S⁺ ∧ C(f) → C(S⁺ ∧ f)`.** -/
def toCone : setSmash S (cone f) ⟶ cone (mapRight S f) :=
  desc (coneFun S f) (continuous_coneFun S f) (coneFun_smul S f) fun s ↦
    (congrArg (PointedGSpace.map (coneIncl (mapRight S f))).1 (mk_pt s)).trans
      (PointedGSpace.map (coneIncl (mapRight S f))).2

theorem mapRight_coneIncl_comp_toCone :
    mapRight S (coneIncl f) ≫ toCone S f = coneIncl (mapRight S f) :=
  hom_ext fun s y ↦ by rfl

end Cone

end SetSmash

/-! ### Suspensions of transfer maps -/

namespace CollapseData

variable {S T : Type u} [MulAction G S] [MulAction G T] [Finite S] [Finite T]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C) {U V W : ComplexRep G}
  {f : S →[G] T}

/-- The homeomorphism `S^V ∧ (S⁺ ∧ X) ≅ S⁺ ∧ (S^V ∧ X)` as a morphism of `C`. -/
abbrev exchangeHom (S : Type u) [MulAction G S] [Finite S] (V : ComplexRep G)
    (X : C.FullSubcategory) :
    hC.suspension.obj V (hC.obj S X) ⟶ hC.obj S (hC.suspension.obj V X) :=
  ObjectProperty.homMk (SetSmash.exchange V S X.obj)

/-- The homeomorphism `S⁺ ∧ (S^V ∧ X) ≅ S^V ∧ (S⁺ ∧ X)` as a morphism of `C`. -/
abbrev exchangeInvHom (S : Type u) [MulAction G S] [Finite S] (V : ComplexRep G)
    (X : C.FullSubcategory) :
    hC.obj S (hC.suspension.obj V X) ⟶ hC.suspension.obj V (hC.obj S X) :=
  ObjectProperty.homMk (SetSmash.exchangeInv V S X.obj)

/-- **The transfer map of the family `c_s ∧ id` on `S^V ∧ S^U`** is the transfer map of `(c_s)` for
the space `S^U ∧ X`. -/
theorem sumHom_comp_prodLeft_exchange (φ : (V × U) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (c : CollapseData V f) (X : C.FullSubcategory) :
    sumHom hC.suspension φ hφ (hC.obj T X) ≫
        (c.prodLeft (φ.restrictScalars ℝ) hφ).transferHom hC X =
      (suspHom hC.suspension V (exchangeHom hC T U X) ≫
        c.transferHom hC (hC.suspension.obj U X) ≫
          suspHom hC.suspension V (exchangeInvHom hC S U X)) ≫
        sumHom hC.suspension φ hφ (hC.obj S X) := by
  refine ObjectProperty.hom_ext _ (SetSuspension.hom_ext₂ V U fun v u t x ↦ ?_)
  let d := c.prodLeft (φ.restrictScalars ℝ) hφ
  have hd : ∀ s, d.toFun s (sphereAdd (φ.restrictScalars ℝ) (v, u)) =
      sphereAdd (φ.restrictScalars ℝ) (c.toFun s v, u) :=
    fun s ↦ sphereProd_sphereAdd (b := fun v ↦ v) (c.map_infty s) rfl (v, u)
  refine (congrArg (map (d.transferMap X.obj)).1 (sphereSumHomeomorph_mk
    (setSmash T X.obj).smul_pt (φ.restrictScalars ℝ) v u (SetSmash.mk X.obj t x))).trans ?_
  refine (d.transferMap_mk _ t x).trans (Eq.symm ?_)
  let k := suspHom hC.suspension V (exchangeInvHom hC S U X) ≫
    sumHom hC.suspension φ hφ (hC.obj S X)
  refine (congrArg (fun z ↦ (map (c.transferHom hC (hC.suspension.obj U X) ≫ k).hom).1
    (Smash.mk v z)) (SetSmash.exchange_mk U T X.obj u t x)).trans ?_
  refine (congrArg (map k.hom).1 (c.transferMap_mk v t _)).trans ?_
  obtain ⟨s, h1, h2⟩ | h1 := exists_or_forall_ne c.disjoint v t
  · rw [transferFun_eq (c := d.toFun) h1 fun s' h3 h4 ↦ by
      rw [hd, h2 s' h3 h4, sphereAdd_infty_left], hd]
    refine (congrArg (map k.hom).1 (transferFun_eq h1 h2 _)).trans ?_
    refine (congrArg (fun z ↦ (map (sumHom hC.suspension φ hφ (hC.obj S X)).hom).1
      (Smash.mk (c.toFun s v) z)) (SetSmash.exchangeInv_mk U S X.obj u s x)).trans ?_
    exact sphereSumHomeomorph_mk (setSmash S X.obj).smul_pt (φ.restrictScalars ℝ) (c.toFun s v) u
      (SetSmash.mk X.obj s x)
  · rw [transferFun_of_forall_ne (c := d.toFun) h1]
    exact (congrArg (map k.hom).1 (transferFun_of_forall_ne h1 v _)).trans (map k.hom).2

omit [Finite T] in
/-- **The suspension of a transfer map with the line** is the transfer map for `S¹ ∧ X`. -/
theorem suspensionTwist_comp_exchange (c : CollapseData V f) (X : PointedGSpace.{u} G) :
    suspensionTwist V (setSmash T X) ≫
        (suspension V).map (SetSmash.exchange (TrivialRep G 1) T X) ≫
          c.transferMap ((suspension (TrivialRep G 1)).obj X) ≫
            (suspension V).map (SetSmash.exchangeInv (TrivialRep G 1) S X) =
      (suspension (TrivialRep G 1)).map (c.transferMap X) ≫ suspensionTwist V (setSmash S X) := by
  refine Smash.map_ext fun r z ↦ ?_
  induction z using SetSuspension.induction with
  | hpt => exact (Smash.map_mk_right _ r).trans (Smash.map_mk_right _ r).symm
  | h v t x =>
    let k := (suspension V).map (SetSmash.exchangeInv (TrivialRep G 1) S X)
    refine (congrArg (map ((suspension V).map (SetSmash.exchange (TrivialRep G 1) T X) ≫
      c.transferMap ((suspension (TrivialRep G 1)).obj X) ≫ k)).1
        (twistMap_mk (setSmash T X).smul_pt r v (SetSmash.mk X t x))).trans ?_
    refine (congrArg (fun z ↦ (map (c.transferMap ((suspension (TrivialRep G 1)).obj X) ≫ k)).1
      (Smash.mk v z)) (SetSmash.exchange_mk (TrivialRep G 1) T X r t x)).trans ?_
    refine (congrArg (map k).1 (c.transferMap_mk v t _)).trans (Eq.symm ?_)
    refine (congrArg (fun z ↦ (map (suspensionTwist V (setSmash S X))).1 (Smash.mk r z))
      (c.transferMap_mk v t x)).trans ?_
    obtain ⟨s, h1, h2⟩ | h1 := exists_or_forall_ne c.disjoint v t
    · refine Eq.trans ?_ (congrArg (map k).1 (transferFun_eq h1 h2 _)).symm
      rw [transferFun_eq h1 h2]
      refine (twistMap_mk (setSmash S X).smul_pt r (c.toFun s v) (SetSmash.mk X s x)).trans ?_
      exact (congrArg (fun z ↦ (Smash.mk (c.toFun s v) z :
        (suspension V).obj ((suspension (TrivialRep G 1)).obj (setSmash S X))))
          (SetSmash.exchangeInv_mk (TrivialRep G 1) S X r s x)).symm
    · refine Eq.trans ?_ (congrArg (map k).1 (transferFun_of_forall_ne h1 v _)).symm
      rw [transferFun_of_forall_ne h1]
      exact (Smash.map_mk_right (suspensionTwist V (setSmash S X)) r).trans (map k).2.symm

end CollapseData

end TopComb
