module

public import TopComb.Cech.Excision
public import TopComb.Cech.Spheres

/-!
# The Mayer–Vietoris sequence of two closed subsets

Let `Y` be a paracompact Hausdorff space, `A ⊆ Y` closed and `P`, `Q ⊆ Y` closed. With every
subset `S ⊆ Y` carrying the trace `A ∩ S` of `A`, the sequence

`⋯ → Ȟⁱ(P ∪ Q) → Ȟⁱ(P) × Ȟⁱ(Q) → Ȟⁱ(P ∩ Q) → Ȟⁱ⁺¹(P ∪ Q) → ⋯`

of the subspaces of `Y` is exact and natural for inclusions (`Cech.exact_unionToProd_prodToInter`,
`Cech.exact_prodToInter_unionConnecting`, `Cech.exact_unionConnecting_unionToProd`,
`Cech.unionConnecting_naturality`). It is the Mayer–Vietoris sequence of the closed triad
`(P ∪ Q; P, Q)` (`Cech.mvToProd`, `Cech.mvConnecting`), read on the subspaces `P`, `Q`, `P ∩ Q` of
`Y` instead of the subspaces of `P ∪ Q`. The maps are the restrictions along inclusions of
subsets, `Cech.subsetRestrict`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory

universe u v

namespace TopComb.Cech

section Restrict

variable {Y : Type u} [TopologicalSpace Y] (A : Set Y) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **The restriction to a smaller subset**: `Ȟⁱ(C, A ∩ C; M) → Ȟⁱ(C', A ∩ C'; M)` for
`C' ⊆ C`, the map of the inclusion `C' → C`. -/
abbrev subsetRestrict {C' C : Set Y} (h : C' ⊆ C) :
    cohomology PUnit.{1} ↥C (Subtype.val ⁻¹' A) M i ⟶
      cohomology PUnit.{1} ↥C' (Subtype.val ⁻¹' A) M i :=
  cohomologyMap .rel M i (continuous_inclusion h) (fun _ _ => rfl) (fun _ hx => hx)

variable {A M i}

/-- **Maps of composites, on elements**: `f^* g^* = h^*` when `g ∘ f = h`. -/
theorem cohomologyMap_apply_comp {X₁ Z Z' : Type u} [TopologicalSpace X₁] [TopologicalSpace Z]
    [TopologicalSpace Z'] {B : Set Z} {B₁ : Set X₁} {B' : Set Z'} {f : Z' → X₁} {g : X₁ → Z}
    {h : Z' → Z} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hgf : ∀ z, g (f z) = h z) (hB₁ : B₁ ⊆ g ⁻¹' B) (hB' : B' ⊆ f ⁻¹' B₁) (hB : B' ⊆ h ⁻¹' B)
    (y : cohomology PUnit.{1} Z B M i) :
    (cohomologyMap .rel M i hf (fun _ _ => rfl) hB').hom
        ((cohomologyMap .rel M i hg (fun _ _ => rfl) hB₁).hom y) =
      (cohomologyMap .rel M i hh (fun _ _ => rfl) hB).hom y := by
  have e := cohomologyMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := i) (h := h) hf
    (fun _ _ => rfl) hg (fun _ _ => rfl) hh (fun _ _ => rfl) hgf hB' hB₁ hB
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) y).symm

/-- **Maps of composites, on elements**: `f₁^* g₁^* = f₂^* g₂^*` when `g₁ ∘ f₁ = g₂ ∘ f₂`. -/
theorem cohomologyMap_apply_eq_apply {X₁ X₂ Z Z' : Type u} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Z] [TopologicalSpace Z'] {B : Set Z} {B₁ : Set X₁}
    {B₂ : Set X₂} {B' : Set Z'} {f₁ : Z' → X₁} {g₁ : X₁ → Z} {f₂ : Z' → X₂} {g₂ : X₂ → Z}
    (hf₁ : Continuous f₁) (hg₁ : Continuous g₁) (hf₂ : Continuous f₂) (hg₂ : Continuous g₂)
    (h : ∀ z, g₁ (f₁ z) = g₂ (f₂ z)) (hB₁ : B₁ ⊆ g₁ ⁻¹' B) (hB'₁ : B' ⊆ f₁ ⁻¹' B₁)
    (hB₂ : B₂ ⊆ g₂ ⁻¹' B) (hB'₂ : B' ⊆ f₂ ⁻¹' B₂) (y : cohomology PUnit.{1} Z B M i) :
    (cohomologyMap .rel M i hf₁ (fun _ _ => rfl) hB'₁).hom
        ((cohomologyMap .rel M i hg₁ (fun _ _ => rfl) hB₁).hom y) =
      (cohomologyMap .rel M i hf₂ (fun _ _ => rfl) hB'₂).hom
        ((cohomologyMap .rel M i hg₂ (fun _ _ => rfl) hB₂).hom y) :=
  (cohomologyMap_apply_comp hf₁ hg₁ (hg₁.comp hf₁) (fun _ => rfl) hB₁ hB'₁
    (fun _ hz => hB₁ (hB'₁ hz)) y).trans
    (cohomologyMap_apply_comp hf₂ hg₂ (hg₁.comp hf₁) (fun z => (h z).symm) hB₂ hB'₂
      (fun _ hz => hB₁ (hB'₁ hz)) y).symm

/-- Restrictions compose. -/
theorem subsetRestrict_apply_apply {C'' C' C : Set Y} (h₁ : C'' ⊆ C') (h₂ : C' ⊆ C)
    (x : cohomology PUnit.{1} ↥C (Subtype.val ⁻¹' A) M i) :
    (subsetRestrict A M i h₁).hom ((subsetRestrict A M i h₂).hom x) =
      (subsetRestrict A M i (h₁.trans h₂)).hom x :=
  cohomologyMap_apply_comp (continuous_inclusion h₁) (continuous_inclusion h₂)
    (continuous_inclusion (h₁.trans h₂)) (fun _ => rfl) (fun _ hx => hx) (fun _ hx => hx)
    (fun _ hx => hx) x

/-- The restriction to the same subset is the identity. -/
theorem subsetRestrict_self_apply {C : Set Y}
    (x : cohomology PUnit.{1} ↥C (Subtype.val ⁻¹' A) M i) :
    (subsetRestrict A M i (subset_refl C)).hom x = x := by
  have e : subsetRestrict A M i (subset_refl C) = 𝟙 _ :=
    cohomologyMap_eq_id .rel M i _ _ (funext fun _ => rfl) _
  rw [e]
  rfl

/-- **Shrinking keeps a vanishing restriction zero**: if `Ȟⁱ(C) → Ȟⁱ(C')` vanishes and
`C'' ⊆ C'`, then `Ȟⁱ(C) → Ȟⁱ(C'')` vanishes. -/
theorem subsetRestrict_eq_zero_of_subset {C'' C' C : Set Y} (h₁ : C'' ⊆ C') (h₂ : C' ⊆ C)
    (h : subsetRestrict A M i h₂ = 0) : subsetRestrict A M i (h₁.trans h₂) = 0 := by
  ext x
  rw [← subsetRestrict_apply_apply h₁ h₂, h]
  exact map_zero _

end Restrict

section Sequence

variable {Y : Type u} [TopologicalSpace Y] (A : Set Y) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (i : ℕ) (P Q : Set Y)

/-- **The first map of the Mayer–Vietoris sequence of two subsets**:
`Ȟⁱ(P ∪ Q) → Ȟⁱ(P) × Ȟⁱ(Q)`, the pair of restrictions. -/
def unionToProd : cohomology PUnit.{1} ↥(P ∪ Q) (Subtype.val ⁻¹' A) M i →ₗ[R]
    cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' A) M i ×
      cohomology PUnit.{1} ↥Q (Subtype.val ⁻¹' A) M i :=
  (subsetRestrict A M i (subset_union_left : P ⊆ P ∪ Q)).hom.prod
    (subsetRestrict A M i (subset_union_right : Q ⊆ P ∪ Q)).hom

/-- **The second map of the Mayer–Vietoris sequence of two subsets**:
`(a, b) ↦ a|_{P ∩ Q} - b|_{P ∩ Q}`. -/
def prodToInter : cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' A) M i ×
      cohomology PUnit.{1} ↥Q (Subtype.val ⁻¹' A) M i →ₗ[R]
    cohomology PUnit.{1} ↥(P ∩ Q) (Subtype.val ⁻¹' A) M i :=
  (subsetRestrict A M i (inter_subset_left : P ∩ Q ⊆ P)).hom.coprod
    (-(subsetRestrict A M i (inter_subset_right : P ∩ Q ⊆ Q)).hom)

/-- The subset `P` of `Y` as the subset `P` of the subspace `P ∪ Q`. -/
def unionLeftHomeomorph : ↥P ≃ₜ ↥(Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) where
  toFun p := ⟨⟨p.1, Or.inl p.2⟩, p.2⟩
  invFun c := ⟨c.1.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The subset `Q` of `Y` as the subset `Q` of the subspace `P ∪ Q`. -/
def unionRightHomeomorph : ↥Q ≃ₜ ↥(Subtype.val ⁻¹' Q : Set ↥(P ∪ Q)) where
  toFun p := ⟨⟨p.1, Or.inr p.2⟩, p.2⟩
  invFun c := ⟨c.1.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The subset `P ∩ Q` of `Y` as the intersection of the subsets `P`, `Q` of `P ∪ Q`. -/
def unionInterHomeomorph :
    ↥(P ∩ Q) ≃ₜ ↥((Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) ∩ Subtype.val ⁻¹' Q) where
  toFun p := ⟨⟨p.1, Or.inl p.2.1⟩, p.2⟩
  invFun c := ⟨c.1.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The isomorphism `Ȟⁱ(P) ≅ Ȟⁱ(P ⊆ P ∪ Q)`. -/
abbrev unionLeftEquiv :
    cohomology PUnit.{1} ↥(Subtype.val ⁻¹' P : Set ↥(P ∪ Q))
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) M i ≃ₗ[R]
      cohomology PUnit.{1} ↥P (Subtype.val ⁻¹' A) M i :=
  (cohomologyIsoOfHomeomorph .rel M i (unionLeftHomeomorph P Q) rfl).toLinearEquiv

/-- The isomorphism `Ȟⁱ(Q) ≅ Ȟⁱ(Q ⊆ P ∪ Q)`. -/
abbrev unionRightEquiv :
    cohomology PUnit.{1} ↥(Subtype.val ⁻¹' Q : Set ↥(P ∪ Q))
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) M i ≃ₗ[R]
      cohomology PUnit.{1} ↥Q (Subtype.val ⁻¹' A) M i :=
  (cohomologyIsoOfHomeomorph .rel M i (unionRightHomeomorph P Q) rfl).toLinearEquiv

/-- The isomorphism `Ȟⁱ(P ∩ Q) ≅ Ȟⁱ(P ∩ Q ⊆ P ∪ Q)`. -/
abbrev unionInterEquiv :
    cohomology PUnit.{1} ↥((Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) ∩ Subtype.val ⁻¹' Q)
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) M i ≃ₗ[R]
      cohomology PUnit.{1} ↥(P ∩ Q) (Subtype.val ⁻¹' A) M i :=
  (cohomologyIsoOfHomeomorph .rel M i (unionInterHomeomorph P Q) rfl).toLinearEquiv

theorem unionToProd_eq (x : cohomology PUnit.{1} ↥(P ∪ Q) (Subtype.val ⁻¹' A) M i) :
    unionToProd A M i P Q x =
      (unionLeftEquiv A M i P Q).prodCongr (unionRightEquiv A M i P Q)
        (mvToProd (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' P) (Subtype.val ⁻¹' Q) M i x) := by
  refine Prod.ext ?_ ?_
  · exact (cohomologyMap_apply_comp (unionLeftHomeomorph P Q).continuous continuous_subtype_val
      (continuous_inclusion subset_union_left) (fun _ => rfl) (fun _ hx => hx) (fun _ hx => hx)
      (fun _ hx => hx) x).symm
  · exact (cohomologyMap_apply_comp (unionRightHomeomorph P Q).continuous continuous_subtype_val
      (continuous_inclusion subset_union_right) (fun _ => rfl) (fun _ hx => hx) (fun _ hx => hx)
      (fun _ hx => hx) x).symm

theorem prodToInter_eq
    (y : cohomology PUnit.{1} ↥(Subtype.val ⁻¹' P : Set ↥(P ∪ Q))
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) M i ×
      cohomology PUnit.{1} ↥(Subtype.val ⁻¹' Q : Set ↥(P ∪ Q))
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' A)) M i) :
    prodToInter A M i P Q ((unionLeftEquiv A M i P Q).prodCongr (unionRightEquiv A M i P Q) y) =
      unionInterEquiv A M i P Q
        (mvFromProd (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' P) (Subtype.val ⁻¹' Q) M i y) := by
  obtain ⟨y₁, y₂⟩ := y
  simp only [prodToInter, mvFromProd, LinearEquiv.prodCongr_apply, LinearMap.coprod_apply,
    LinearMap.neg_apply, map_add, map_neg]
  congr 1
  · exact cohomologyMap_apply_eq_apply (continuous_inclusion inter_subset_left)
      (unionLeftHomeomorph P Q).continuous (unionInterHomeomorph P Q).continuous
      (continuous_inclusion inter_subset_left) (fun _ => rfl)
      (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) y₁
  · congr 1
    exact cohomologyMap_apply_eq_apply (continuous_inclusion inter_subset_right)
      (unionRightHomeomorph P Q).continuous (unionInterHomeomorph P Q).continuous
      (continuous_inclusion inter_subset_right) (fun _ => rfl)
      (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) y₂

end Sequence

section Exact

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {A P Q : Set Y}
  (hA : IsClosed A) (hP : IsClosed P) (hQ : IsClosed Q) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (i : ℕ)

include hA hP hQ in
/-- **The Mayer–Vietoris sequence of two closed subsets, exactness at `Ȟⁱ(P) × Ȟⁱ(Q)`.** -/
theorem exact_unionToProd_prodToInter :
    Function.Exact (unionToProd A M i P Q) (prodToInter A M i P Q) := by
  have : ParacompactSpace ↥(P ∪ Q) := (hP.union hQ).isClosedEmbedding_subtypeVal.paracompactSpace
  refine exact_of_linearEquiv (LinearEquiv.refl R _)
    ((unionLeftEquiv A M i P Q).prodCongr (unionRightEquiv A M i P Q))
    (unionInterEquiv A M i P Q) (fun x => unionToProd_eq A M i P Q x)
    (fun y => prodToInter_eq A M i P Q y)
    (exact_mvToProd_mvFromProd (hA.preimage continuous_subtype_val)
      (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => x.2) M i)

include hA hP hQ in
/-- **The Mayer–Vietoris sequence of two closed subsets starts with an injection**:
`Ȟ⁰(P ∪ Q) → Ȟ⁰(P) × Ȟ⁰(Q)` is injective. -/
theorem injective_unionToProd_zero : Function.Injective (unionToProd A M 0 P Q) := by
  have : ParacompactSpace ↥(P ∪ Q) := (hP.union hQ).isClosedEmbedding_subtypeVal.paracompactSpace
  intro x y hxy
  rw [unionToProd_eq, unionToProd_eq] at hxy
  exact injective_mvToProd_zero (hA.preimage continuous_subtype_val)
    (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => x.2) M (LinearEquiv.injective _ hxy)

/-- **The Mayer–Vietoris connecting map of two closed subsets**
`Ȟⁱ(P ∩ Q) → Ȟⁱ⁺¹(P ∪ Q)`. -/
def unionConnecting :
    cohomology PUnit.{1} ↥(P ∩ Q) (Subtype.val ⁻¹' A) M i ⟶
      cohomology PUnit.{1} ↥(P ∪ Q) (Subtype.val ⁻¹' A) M (i + 1) :=
  have : ParacompactSpace ↥(P ∪ Q) := (hP.union hQ).isClosedEmbedding_subtypeVal.paracompactSpace
  (unionInterEquiv A M i P Q).symm.toModuleIso.hom ≫
    mvConnecting (hA.preimage continuous_subtype_val) (hP.preimage continuous_subtype_val)
      (hQ.preimage continuous_subtype_val) (eq_univ_of_forall fun x => x.2) M i

/-- **Exactness at `Ȟⁱ(P ∩ Q)`.** -/
theorem exact_prodToInter_unionConnecting :
    Function.Exact (prodToInter A M i P Q) (unionConnecting hA hP hQ M i).hom := by
  have : ParacompactSpace ↥(P ∪ Q) := (hP.union hQ).isClosedEmbedding_subtypeVal.paracompactSpace
  refine exact_of_linearEquiv
    ((unionLeftEquiv A M i P Q).prodCongr (unionRightEquiv A M i P Q))
    (unionInterEquiv A M i P Q) (LinearEquiv.refl R _) (fun y => prodToInter_eq A M i P Q y)
    (fun z => ?_)
    (exact_mvFromProd_mvConnecting (hA.preimage continuous_subtype_val)
      (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => x.2) M i)
  change (mvConnecting _ _ _ _ M i).hom ((unionInterEquiv A M i P Q).symm
    (unionInterEquiv A M i P Q z)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- **Exactness at `Ȟⁱ⁺¹(P ∪ Q)`.** -/
theorem exact_unionConnecting_unionToProd :
    Function.Exact (unionConnecting hA hP hQ M i).hom (unionToProd A M (i + 1) P Q) := by
  have : ParacompactSpace ↥(P ∪ Q) := (hP.union hQ).isClosedEmbedding_subtypeVal.paracompactSpace
  refine exact_of_linearEquiv (unionInterEquiv A M i P Q) (LinearEquiv.refl R _)
    ((unionLeftEquiv A M (i + 1) P Q).prodCongr (unionRightEquiv A M (i + 1) P Q))
    (fun z => ?_) (fun x => unionToProd_eq A M (i + 1) P Q x)
    (exact_mvConnecting_mvToProd (hA.preimage continuous_subtype_val)
      (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => x.2) M i)
  change (mvConnecting _ _ _ _ M i).hom ((unionInterEquiv A M i P Q).symm
    (unionInterEquiv A M i P Q z)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable {P' Q' : Set Y} (hP' : IsClosed P') (hQ' : IsClosed Q')

/-- **Naturality of the connecting map** for smaller closed subsets `P' ⊆ P`, `Q' ⊆ Q`: the
connecting map commutes with the restrictions. -/
theorem unionConnecting_naturality (hPP : P' ⊆ P) (hQQ : Q' ⊆ Q)
    (z : cohomology PUnit.{1} ↥(P ∩ Q) (Subtype.val ⁻¹' A) M i) :
    (subsetRestrict A M (i + 1) (union_subset_union hPP hQQ)).hom
        ((unionConnecting hA hP hQ M i).hom z) =
      (unionConnecting hA hP' hQ' M i).hom
        ((subsetRestrict A M i (inter_subset_inter hPP hQQ)).hom z) := by
  have : ParacompactSpace ↥(P ∪ Q) := (hP.union hQ).isClosedEmbedding_subtypeVal.paracompactSpace
  have : ParacompactSpace ↥(P' ∪ Q') :=
    (hP'.union hQ').isClosedEmbedding_subtypeVal.paracompactSpace
  have key := mvConnecting_naturality (hA.preimage continuous_subtype_val)
    (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
    (hA.preimage continuous_subtype_val) (hP'.preimage continuous_subtype_val)
    (hQ'.preimage continuous_subtype_val) M i
    (f := inclusion (union_subset_union hPP hQQ)) (continuous_inclusion _) (fun _ hx => hx)
    (eq_univ_of_forall fun x => x.2) (eq_univ_of_forall fun x => x.2)
    (fun _ hx => hPP hx) (fun _ hx => hQQ hx)
  have hk := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key)
    ((unionInterEquiv A M i P Q).symm z)
  refine hk.trans ?_
  change (mvConnecting _ _ _ _ M i).hom _ = (mvConnecting _ _ _ _ M i).hom
    ((unionInterEquiv A M i P' Q').symm _)
  congr 1
  exact cohomologyMap_apply_eq_apply
    ((continuous_inclusion (union_subset_union hPP hQQ)).restrict _)
    (unionInterHomeomorph P Q).symm.continuous (unionInterHomeomorph P' Q').symm.continuous
    (continuous_inclusion (inter_subset_inter hPP hQQ)) (fun _ => rfl) _ _ _ _ z

end Exact

end TopComb.Cech
