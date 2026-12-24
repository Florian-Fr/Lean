module

public import TopComb.EquivariantHomotopy.StableTheories.TransferRelations
public import TopComb.Mackey.BredonHomology.MackeyStructure

/-!
# Transfer homomorphisms in stable equivariant theories

Let `G` be a finite group and let `F` be a functor on pointed `G`-spaces with an extension to stable
maps, for example a group of a stable equivariant (co-)homology theory. For a map `f : S → T` of
finite `G`-sets the transfer map `S^V ∧ T⁺ ∧ X → S^V ∧ S⁺ ∧ X` of an embedding of `S` in a
representation gives a homomorphism `F(T⁺ ∧ X) → F(S⁺ ∧ X)` (`StableExtension.transfer`).

* `transfer_eq`: the transfer does not depend on the embedding.
* `transfer_id`, `transfer_comp`: it is a functor in `f`.
* `transfer_naturality`: it is natural in `X`.
* `map_comp_transfer`: the double coset formula for pullback squares.
* `transfer_of_injective`: for an injective map it is given by the projection.
* `StableHomologyTheory.mackeyFunctor`, `StableCohomologyTheory.mackeyFunctor`: the resulting Mackey
  functors `S ↦ h_a(S⁺ ∧ X)` and `S ↦ h^a(S⁺ ∧ X)`.

This is the construction of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(9.16),
Exercise 5, p. 168, for the axioms (9.2) and (9.3), p. 162.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TauCeti Limits

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C)

namespace StableExtension

section Transfer

variable {𝒟 : Type*} [Category 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (E : StableExtension hC.suspension F) {S T U : Type u} [MulAction G S] [MulAction G T]
  [MulAction G U] [Finite S] [Finite T] [Finite U]

/-- **The transfer** `F(T⁺ ∧ X) → F(S⁺ ∧ X)` of a map `f : S → T` of finite `G`-sets, defined by the
embedding of `S` in the permutation representation `ℂ^S`. -/
def transfer (f : S →[G] T) (X : C.FullSubcategory) : F.obj (hC.obj T X) ⟶ F.obj (hC.obj S X) :=
  E.act (CollapseData.permRep G S)
    ((CollapseData.ofPoints (CollapseData.permPoints G S) f).transferHom hC X)

/-- **The transfer does not depend on the embedding**: it is given by each family of collapse maps
which is homotopic to the family of identity maps. -/
theorem transfer_eq {f : S →[G] T} {V : ComplexRep G} (c : CollapseData V f)
    (hc : c.IsHomotopicId) (X : C.FullSubcategory) :
    E.transfer hC f X = E.act V (c.transferHom hC X) := by
  let V' := CollapseData.permRep G S
  let c' := CollapseData.ofPoints (CollapseData.permPoints G S) f
  have hc' : c'.IsHomotopicId := CollapseData.isHomotopicId_ofPoints _ f
  let φ : (V' × V) ≃ₗ[ℂ] (V'.prod V) := LinearEquiv.refl ℂ (V' × V)
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  have h1 := E.act_sum _ _ _ _ (CollapseData.sumHom_comp_prodLeft hC φ hφ c' X)
  have h2 := E.act_sum _ _ _ _ (CollapseData.sumHom_comp_prodRight hC φ hφ c X)
  exact h1.symm.trans ((E.act_congr _ _ _
    (CollapseData.transferMap_prodLeft_homotopic _ hφ hc' hc X.obj)).trans h2)

/-- For an injective map the transfer is given by the projection `T⁺ ∧ X → S⁺ ∧ X`. -/
theorem transfer_of_injective {f : S →[G] T} (hf : Function.Injective f) (X : C.FullSubcategory) :
    E.transfer hC f X = F.map (hC.projHom hf X) := by
  rw [E.transfer_eq hC (CollapseData.idData (.zero G) hf) (CollapseData.isHomotopicId_idData hf),
    ← E.act_suspHom (.zero G)]
  exact congrArg (E.act _) (ObjectProperty.hom_ext _ (CollapseData.transferMap_idData hf X.obj))

theorem transfer_id (S : Type u) [MulAction G S] [Finite S] (X : C.FullSubcategory) :
    E.transfer hC (MulActionHom.id G (X := S)) X = 𝟙 _ := by
  rw [E.transfer_of_injective hC (f := MulActionHom.id G (X := S)) fun _ _ h ↦ h, ← F.map_id]
  have h := SetSmash.map_comp_proj (f := MulActionHom.id G (X := S)) (fun _ _ h ↦ h) X.obj
  rw [SetSmash.map_id, Category.id_comp] at h
  exact congrArg F.map (ObjectProperty.hom_ext _ h)

omit [TopologicalSpace G] [DiscreteTopology G] [Finite T] in
/-- Two maps of finite `G`-sets have families of collapse maps in the same representation. -/
theorem _root_.TopComb.CollapseData.exists_common {S' T' : Type u} [MulAction G S'] [MulAction G T']
    [Finite S'] (f : S →[G] T) (f' : S' →[G] T') :
    ∃ (V : ComplexRep G) (c : CollapseData V f) (c' : CollapseData V f'),
      c.IsHomotopicId ∧ c'.IsHomotopicId := by
  let U₁ := CollapseData.permRep G S
  let V := CollapseData.permRep G S'
  let φ : (U₁ × V) ≃ₗ[ℝ] (U₁.prod V) := LinearEquiv.refl ℝ (U₁ × V)
  let φ' : (V × U₁) ≃ₗ[ℝ] (U₁.prod V) := LinearEquiv.prodComm ℝ V U₁
  exact ⟨U₁.prod V, (CollapseData.ofPoints (CollapseData.permPoints G S) f).prodRight φ'
      fun _ _ ↦ rfl, (CollapseData.ofPoints (CollapseData.permPoints G S') f').prodRight φ
        fun _ _ ↦ rfl, (CollapseData.isHomotopicId_ofPoints _ f).prodRight φ' _,
    (CollapseData.isHomotopicId_ofPoints _ f').prodRight φ _⟩

/-- **The transfer of a composite.** -/
theorem transfer_comp (f : S →[G] T) (f' : T →[G] U) (X : C.FullSubcategory) :
    E.transfer hC (f'.comp f) X = E.transfer hC f' X ≫ E.transfer hC f X := by
  obtain ⟨V, d, c, hd, hc⟩ := CollapseData.exists_common f' f
  rw [E.transfer_eq hC d hd, E.transfer_eq hC c hc, E.transfer_eq hC (d.comp c) (hd.comp hc),
    ← E.act_comp]
  exact congrArg (E.act V) (ObjectProperty.hom_ext _ (CollapseData.transferMap_comp d c X.obj))

/-- **The transfer is natural** in the space `X`. -/
theorem transfer_naturality (f : S →[G] T) {X Y : C.FullSubcategory} (k : X ⟶ Y) :
    E.transfer hC f X ≫ F.map (hC.mapRightHom S k) =
      F.map (hC.mapRightHom T k) ≫ E.transfer hC f Y := by
  rw [transfer, transfer, ← E.act_suspHom (CollapseData.permRep G S), ← E.act_comp,
    ← E.act_suspHom (CollapseData.permRep G S), ← E.act_comp]
  exact congrArg (E.act _) (ObjectProperty.hom_ext _
    (CollapseData.transferMap_naturality _ k.hom))

/-- **The double coset formula**: for a pullback square `h ∘ F = f ∘ H` of finite `G`-sets the
transfer of `h` after the map induced by `f` is the map induced by `F` after the transfer of `H`. -/
theorem map_comp_transfer {S' : Type u} [MulAction G S'] [Finite S'] {k : S' →[G] S}
    {H : S' →[G] T} {h : S →[G] U} {f : T →[G] U} (hc : ∀ u, h (k u) = f (H u))
    (hi : ∀ u u', k u = k u' → H u = H u' → u = u') (hs : ∀ s t, h s = f t → ∃ u, k u = s ∧ H u = t)
    (X : C.FullSubcategory) :
    F.map (hC.mapHom f X) ≫ E.transfer hC h X = E.transfer hC H X ≫ F.map (hC.mapHom k X) := by
  let V := CollapseData.permRep G S
  let c := CollapseData.ofPoints (CollapseData.permPoints G S) h
  have h1 : c.IsHomotopicId := CollapseData.isHomotopicId_ofPoints _ h
  rw [E.transfer_eq hC c h1, E.transfer_eq hC (c.pullback hc hi) (h1.pullback hc hi),
    ← E.act_suspHom V, ← E.act_comp, ← E.act_suspHom V, ← E.act_comp]
  exact congrArg (E.act V) (ObjectProperty.hom_ext _ (c.map_comp_transferMap hc hi hs X.obj))

end Transfer

section Additive

variable {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] {F : C.FullSubcategory ⥤ 𝒟}
  (E : StableExtension hC.suspension F) {S T U : Type u} [MulAction G S] [MulAction G T]
  [MulAction G U] [Finite S] [Finite T] [Finite U]

omit [Preadditive 𝒟] in
/-- The maps induced by an injective map `f` and its transfer: `f^! f_* = id`. -/
theorem map_comp_transfer_of_injective {f : S →[G] T} (hf : Function.Injective f)
    (X : C.FullSubcategory) : F.map (hC.mapHom f X) ≫ E.transfer hC f X = 𝟙 _ := by
  rw [E.transfer_of_injective hC hf, ← F.map_comp, ← F.map_id]
  exact congrArg F.map (ObjectProperty.hom_ext _ (SetSmash.map_comp_proj hf X.obj))

/-- The composite of an induced map and the transfer of an injective map with disjoint image is
zero. -/
theorem map_comp_transfer_of_disjoint (hF : IsHalfExact F) {f : S →[G] T}
    (hf : Function.Injective f) {f' : U →[G] T} (h : ∀ s u, f s ≠ f' u) (X : C.FullSubcategory) :
    F.map (hC.mapHom f' X) ≫ E.transfer hC f X = 0 := by
  rw [E.transfer_of_injective hC hf, ← F.map_comp]
  exact hF.map_const _ (.of_eq (SetSmash.map_comp_proj_of_ne hf h X.obj))

/-- For a disjoint union `T = f(S) ⨆ f'(U)` the identity is the sum of the composites of transfers
and induced maps. -/
theorem transfer_comp_map_add (hF : IsHalfExact F) {f : S →[G] T} {f' : U →[G] T}
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (h : IsCompl (range f) (range f')) (X : C.FullSubcategory) :
    E.transfer hC f X ≫ F.map (hC.mapHom f X) + E.transfer hC f' X ≫ F.map (hC.mapHom f' X) =
      𝟙 _ := by
  rw [E.transfer_of_injective hC hf, E.transfer_of_injective hC hf', ← F.map_comp, ← F.map_comp]
  exact hF.map_proj_add_map_proj hC hf hf' h X

end Additive

end StableExtension

/-! ### The Mackey functors -/

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The elementary form of a pullback square of finite `G`-sets. -/
theorem elementary_of_isPullback {U S T V : Action FintypeCat.{u} G} {k : U ⟶ S} {H : U ⟶ T}
    {h : S ⟶ V} {f : T ⟶ V} (hpb : IsPullback k H h f) :
    (∀ u, BurnsideCat.toHom h (BurnsideCat.toHom k u) =
        BurnsideCat.toHom f (BurnsideCat.toHom H u)) ∧
      (∀ u u', BurnsideCat.toHom k u = BurnsideCat.toHom k u' →
        BurnsideCat.toHom H u = BurnsideCat.toHom H u' → u = u') ∧
      ∀ s t, BurnsideCat.toHom h s = BurnsideCat.toHom f t →
        ∃ u, BurnsideCat.toHom k u = s ∧ BurnsideCat.toHom H u = t := by
  obtain ⟨hw, huniq, hex⟩ :=
    (Types.isPullback_iff _ _ _ _).1 (hpb.map (forget (Action FintypeCat.{u} G)))
  exact ⟨fun u ↦ ConcreteCategory.congr_hom hw u, fun u u' h1 h2 ↦ huniq u u' ⟨h1, h2⟩,
    fun s t hst ↦ hex s t hst⟩

/-- The relations of a direct sum decomposition of abelian groups. -/
theorem bijective_prod_of_relations {X A B : AddCommGrpCat.{w}} (a : X ⟶ A) (b : X ⟶ B)
    (a' : A ⟶ X) (b' : B ⟶ X) (h₁ : a' ≫ a = 𝟙 A) (h₂ : b' ≫ b = 𝟙 B) (h₃ : a' ≫ b = 0)
    (h₄ : b' ≫ a = 0) (h₅ : a ≫ a' + b ≫ b' = 𝟙 X) :
    Function.Bijective fun x : X ↦ (a x, b x) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun y ↦ a' y.1 + b' y.2,
    fun x ↦ ConcreteCategory.congr_hom h₅ x, fun y ↦ Prod.ext ?_ ?_⟩
  · refine (map_add a.hom _ _).trans ((congrArg₂ (· + ·) (ConcreteCategory.congr_hom h₁ y.1)
      (ConcreteCategory.congr_hom h₄ y.2)).trans (add_zero _))
  · refine (map_add b.hom _ _).trans ((congrArg₂ (· + ·) (ConcreteCategory.congr_hom h₃ y.1)
      (ConcreteCategory.congr_hom h₂ y.2)).trans (zero_add _))

variable [Finite G] {A : Type*} [AddCommGroup A]

/-- **The Mackey functor `S ↦ h_a(S⁺ ∧ X)`** of a stable equivariant homology theory `h` and a
pointed `G`-space `X` (T. tom Dieck, *Transformation Groups*, II.(9.16), Exercise 5, p. 168). The
covariant part is given by the induced maps and the contravariant part by the transfers. -/
def StableHomologyTheory.mackeyFunctor (T : StableHomologyTheory.{u, u, w} C A) (a : A)
    (X : C.FullSubcategory) : MackeyFunctor.{u, w, u} G where
  obj S := (T.h a).obj (hC.obj S.V X)
  push f := ((T.h a).map (hC.mapHom (BurnsideCat.toHom f) X)).hom
  pull f := ((T.extension hC.suspension a).transfer hC (BurnsideCat.toHom f) X).hom
  push_id S := congrArg AddCommGrpCat.Hom.hom ((congrArg (T.h a).map
    (ObjectProperty.hom_ext _ (SetSmash.map_id S.V X.obj))).trans ((T.h a).map_id _))
  push_comp f g := congrArg AddCommGrpCat.Hom.hom ((congrArg (T.h a).map
    (ObjectProperty.hom_ext _ (SetSmash.map_comp (BurnsideCat.toHom f) (BurnsideCat.toHom g)
      X.obj))).trans ((T.h a).map_comp _ _))
  pull_id S := congrArg AddCommGrpCat.Hom.hom
    ((T.extension hC.suspension a).transfer_id hC S.V X)
  pull_comp f g := congrArg AddCommGrpCat.Hom.hom
    ((T.extension hC.suspension a).transfer_comp hC (BurnsideCat.toHom f) (BurnsideCat.toHom g) X)
  mackey hpb := by
    obtain ⟨h1, h2, h3⟩ := elementary_of_isPullback hpb
    exact congrArg AddCommGrpCat.Hom.hom
      ((T.extension hC.suspension a).map_comp_transfer hC h1 h2 h3 X).symm
  additive c hc := by
    obtain ⟨hi, hj, h⟩ := injective_isCompl_of_isColimit c hc
    have hF := T.isHalfExact hC.point a
    exact bijective_prod_of_relations _ _ _ _
      ((T.extension hC.suspension a).map_comp_transfer_of_injective hC hi X)
      ((T.extension hC.suspension a).map_comp_transfer_of_injective hC hj X)
      ((T.extension hC.suspension a).map_comp_transfer_of_disjoint hC hF hj
        (fun s u ↦ (disjoint_iff_forall_ne.1 h.disjoint ⟨u, rfl⟩ ⟨s, rfl⟩).symm) X)
      ((T.extension hC.suspension a).map_comp_transfer_of_disjoint hC hF hi
        (fun s u ↦ disjoint_iff_forall_ne.1 h.disjoint ⟨s, rfl⟩ ⟨u, rfl⟩) X)
      ((T.extension hC.suspension a).transfer_comp_map_add hC hF hi hj h X)

/-- **The Mackey functor `S ↦ h^a(S⁺ ∧ X)`** of a stable equivariant cohomology theory `h` and a
pointed `G`-space `X` (T. tom Dieck, *Transformation Groups*, II.(9.16), Exercise 5, p. 168). The
contravariant part is given by the induced maps and the covariant part by the transfers. -/
def StableCohomologyTheory.mackeyFunctor (T : StableCohomologyTheory.{u, u, w} C A) (a : A)
    (X : C.FullSubcategory) : MackeyFunctor.{u, w, u} G where
  obj S := (T.h a).obj (.op (hC.obj S.V X))
  push f := ((T.extension hC.suspension a).transfer hC (BurnsideCat.toHom f) X).unop.hom
  pull f := ((T.h a).map (hC.mapHom (BurnsideCat.toHom f) X).op).hom
  pull_id S := congrArg AddCommGrpCat.Hom.hom ((congrArg (fun f ↦ (T.h a).map (Quiver.Hom.op f))
    (ObjectProperty.hom_ext _ (SetSmash.map_id S.V X.obj))).trans ((T.h a).map_id _))
  pull_comp f g := congrArg AddCommGrpCat.Hom.hom ((congrArg (fun f ↦ (T.h a).map (Quiver.Hom.op f))
    (ObjectProperty.hom_ext _ (SetSmash.map_comp (BurnsideCat.toHom f) (BurnsideCat.toHom g)
      X.obj))).trans ((T.h a).map_comp _ _))
  push_id S := congrArg (fun f ↦ AddCommGrpCat.Hom.hom f.unop)
    ((T.extension hC.suspension a).transfer_id hC S.V X)
  push_comp f g := congrArg (fun f ↦ AddCommGrpCat.Hom.hom f.unop)
    ((T.extension hC.suspension a).transfer_comp hC (BurnsideCat.toHom f) (BurnsideCat.toHom g) X)
  mackey hpb := by
    obtain ⟨h1, h2, h3⟩ := elementary_of_isPullback hpb.flip
    exact congrArg (fun f ↦ AddCommGrpCat.Hom.hom f.unop)
      ((T.extension hC.suspension a).map_comp_transfer hC h1 h2 h3 X).symm
  additive c hc := by
    obtain ⟨hi, hj, h⟩ := injective_isCompl_of_isColimit c hc
    have hF := T.isHalfExact hC.point a
    exact bijective_prod_of_relations _ _ _ _
      (congrArg Quiver.Hom.unop
        ((T.extension hC.suspension a).map_comp_transfer_of_injective hC hi X))
      (congrArg Quiver.Hom.unop
        ((T.extension hC.suspension a).map_comp_transfer_of_injective hC hj X))
      (congrArg Quiver.Hom.unop
        ((T.extension hC.suspension a).map_comp_transfer_of_disjoint hC hF hi
          (fun s u ↦ disjoint_iff_forall_ne.1 h.disjoint ⟨s, rfl⟩ ⟨u, rfl⟩) X))
      (congrArg Quiver.Hom.unop
        ((T.extension hC.suspension a).map_comp_transfer_of_disjoint hC hF hj
          (fun s u ↦ (disjoint_iff_forall_ne.1 h.disjoint ⟨u, rfl⟩ ⟨s, rfl⟩).symm) X))
      (congrArg Quiver.Hom.unop
        ((T.extension hC.suspension a).transfer_comp_map_add hC hF hi hj h X))

end TopComb
