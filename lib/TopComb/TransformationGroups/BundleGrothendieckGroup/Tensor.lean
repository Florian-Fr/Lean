module

public import TopComb.TransformationGroups.BundleGrothendieckGroup.FreeAction
public import TopComb.TransformationGroups.VectorBundle.Isotypic
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Tensor products of vector bundles with representations and Grothendieck groups

Let `G` act trivially on `X`. For a vector bundle `F` over `X` and a finite-dimensional continuous
representation `V` of `G` there is the `G`-vector bundle `F ⊗ V`, `tensorRep`. It is additive in `F`
and in `V` and compatible with pull-backs. A representation is a `G`-vector bundle over a point, and
`R(G) = K_G(point)` is the representation group. Hence `[V] ⊗ [F] ↦ [F ⊗ V]` is a homomorphism
`R(G) ⊗ K(X) → K_G(X)`.

* `tensorClasses`: the biadditive map `([V], [F]) ↦ [F ⊗ V]` on isomorphism classes;
* `tensorGroup`: the biadditive map `R(G) × K(X) → K_G(X)`;
* `tensorGroup_natural`: its naturality in `X`.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function Algebra
open scoped TensorProduct

namespace TopComb

universe u u' v v₁ v₂ w t

open LinearBundle

section BiMapGroup

variable {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

/-- The biadditive map of Grothendieck groups which is induced by a biadditive map of commutative
monoids. -/
def biMapGroup (β : M →+ N →+ P) :
    GrothendieckAddGroup M →+ GrothendieckAddGroup N →+ GrothendieckAddGroup P :=
  GrothendieckAddGroup.lift
    { toFun m := mapGroup (β m)
      map_zero' := groupHom_ext fun n => by
        rw [mapGroup_of, map_zero, AddMonoidHom.zero_apply, map_zero, AddMonoidHom.zero_apply]
      map_add' m m' := groupHom_ext fun n => by
        rw [AddMonoidHom.add_apply, mapGroup_of, mapGroup_of, mapGroup_of, map_add,
          AddMonoidHom.add_apply, map_add] }

/-- The value of `biMapGroup` on the elements of the monoids. -/
theorem biMapGroup_of (β : M →+ N →+ P) (m : M) (n : N) :
    biMapGroup β (GrothendieckAddGroup.of m) (GrothendieckAddGroup.of n) =
      GrothendieckAddGroup.of (β m n) :=
  (DFunLike.congr_fun (DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply _) m) _).trans
    (mapGroup_of (β m) n)

/-- Two homomorphisms on a tensor product of Grothendieck groups are equal if they agree on the
tensors `a ⊗ b` of elements of the monoids. -/
theorem tensor_groupHom_ext {A : Type*} [AddCommGroup A]
    {f g : GrothendieckAddGroup M ⊗[ℤ] GrothendieckAddGroup N →+ A}
    (h : ∀ (a : M) (b : N), f (GrothendieckAddGroup.of a ⊗ₜ GrothendieckAddGroup.of b) =
      g (GrothendieckAddGroup.of a ⊗ₜ GrothendieckAddGroup.of b)) : f = g := by
  have h1 (a : M) : f.comp (TensorProduct.mk ℤ _ (GrothendieckAddGroup N)
      (GrothendieckAddGroup.of a)).toAddMonoidHom = g.comp (TensorProduct.mk ℤ _ _
      (GrothendieckAddGroup.of a)).toAddMonoidHom := groupHom_ext fun b => h a b
  have h2 (y) : f.comp ((TensorProduct.mk ℤ (GrothendieckAddGroup M) _).flip y).toAddMonoidHom =
      g.comp ((TensorProduct.mk ℤ (GrothendieckAddGroup M) _).flip y).toAddMonoidHom :=
    groupHom_ext fun a => DFunLike.congr_fun (h1 a) y
  ext t
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact DFunLike.congr_fun (h2 y) x
  | add s t hs ht => rw [map_add, map_add, hs, ht]

end BiMapGroup

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜]

section Algebra

variable {M M' V V' : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup M'] [Module 𝕜 M']
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup V'] [Module 𝕜 V']

/-- The maps `id ⊗ ℓ` are natural: `(id ⊗ ℓ) ∘ (a ⊗ L) = a ∘ (id ⊗ (ℓ ∘ L))`. -/
theorem tensorForm_map (a : M →ₗ[𝕜] M') (L : V →ₗ[𝕜] V') (ℓ : Module.Dual 𝕜 V') (t : M ⊗[𝕜] V) :
    tensorForm ℓ (TensorProduct.map a L t) = a (tensorForm (ℓ ∘ₗ L) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m v => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Maps `a ⊗ L` and `id ⊗ S` commute if `L` intertwines `S` and `S'`. -/
theorem map_lTensor_apply (a : M →ₗ[𝕜] M') (L : V →ₗ[𝕜] V') (S : V →ₗ[𝕜] V) (S' : V' →ₗ[𝕜] V')
    (h : ∀ v, L (S v) = S' (L v)) (t : M ⊗[𝕜] V) :
    TensorProduct.map a L (LinearMap.lTensor M S t) =
      LinearMap.lTensor M' S' (TensorProduct.map a L t) := by
  induction t using TensorProduct.inductionOn with
  | tmul m v => simp [h]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A tensor product with a zero module is zero. -/
theorem subsingleton_tensor_left [Subsingleton M] : Subsingleton (M ⊗[𝕜] V) :=
  subsingleton_of_forall_eq 0 fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul m v => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
    | add s t hs ht => rw [hs, ht, add_zero]

/-- A tensor product with a zero module is zero. -/
theorem subsingleton_tensor_right [Subsingleton V] : Subsingleton (M ⊗[𝕜] V) :=
  (TensorProduct.comm 𝕜 M V).toEquiv.subsingleton_congr.2 subsingleton_tensor_left

/-- The first component of `(M ⊕ M') ⊗ V ≅ (M ⊗ V) ⊕ (M' ⊗ V)`. -/
theorem fst_prodLeft (t : (M × M') ⊗[𝕜] V) : (TensorProduct.prodLeft 𝕜 𝕜 M M' V t).1 =
    TensorProduct.map (LinearMap.fst 𝕜 M M') .id t := by
  induction t using TensorProduct.inductionOn with
  | tmul m v => rfl
  | add s t hs ht => simp only [map_add, Prod.fst_add, hs, ht]

/-- The second component of `(M ⊕ M') ⊗ V ≅ (M ⊗ V) ⊕ (M' ⊗ V)`. -/
theorem snd_prodLeft (t : (M × M') ⊗[𝕜] V) : (TensorProduct.prodLeft 𝕜 𝕜 M M' V t).2 =
    TensorProduct.map (LinearMap.snd 𝕜 M M') .id t := by
  induction t using TensorProduct.inductionOn with
  | tmul m v => rfl
  | add s t hs ht => simp only [map_add, Prod.snd_add, hs, ht]

/-- The first component of `M ⊗ (V ⊕ V') ≅ (M ⊗ V) ⊕ (M ⊗ V')`. -/
theorem fst_prodRight (t : M ⊗[𝕜] (V × V')) : (TensorProduct.prodRight 𝕜 𝕜 M V V' t).1 =
    TensorProduct.map .id (LinearMap.fst 𝕜 V V') t := by
  induction t using TensorProduct.inductionOn with
  | tmul m v => rfl
  | add s t hs ht => simp only [map_add, Prod.fst_add, hs, ht]

/-- The second component of `M ⊗ (V ⊕ V') ≅ (M ⊗ V) ⊕ (M ⊗ V')`. -/
theorem snd_prodRight (t : M ⊗[𝕜] (V × V')) : (TensorProduct.prodRight 𝕜 𝕜 M V V' t).2 =
    TensorProduct.map .id (LinearMap.snd 𝕜 V V') t := by
  induction t using TensorProduct.inductionOn with
  | tmul m v => rfl
  | add s t hs ht => simp only [map_add, Prod.snd_add, hs, ht]

end Algebra

variable [CompleteSpace 𝕜] {X : Type u} [TopologicalSpace X]
  {V : Type v₁} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  {V' : Type v₂} [AddCommGroup V'] [Module 𝕜 V'] [FiniteDimensional 𝕜 V']

/-- For `v ∈ V` the map `F → F ⊗ V`, `w ↦ w ⊗ v`, is continuous. -/
theorem continuous_tmul (F : TopVectorBundle.{u, v, w} 𝕜 X) (v : V) :
    Continuous fun e : F.Total => (⟨e.proj, (e.2 : F.Fiber e.proj) ⊗ₜ[𝕜] v⟩ : (F.tensor V).Total) :=
  continuous_tensor_iff.2 ⟨F.continuous_proj, fun ℓ => by
    refine (F.continuous_sum (Z := F.Total) {()} (r := fun e => e.proj) F.continuous_proj
      (fun _ _ => ℓ v) (fun _ _ => continuous_const) (fun _ e => e.2)
      fun _ _ => continuous_id).congr fun e => congrArg (TotalSpace.mk e.proj) ?_
    simp⟩

/-- A morphism `a : F → F'` of vector bundles and a linear map `L : V → V'` induce a continuous map
`F ⊗ V → F' ⊗ V'`. -/
theorem continuous_tensorMap {F : TopVectorBundle.{u, v, w} 𝕜 X}
    {F' : TopVectorBundle.{u, u', w} 𝕜 X} (a : ∀ x, F.Fiber x →ₗ[𝕜] F'.Fiber x)
    (ha : Continuous fun e : F.Total => (⟨e.proj, a e.proj e.2⟩ : F'.Total)) (L : V →ₗ[𝕜] V') :
    Continuous fun e : (F.tensor V).Total =>
      (⟨e.proj, TensorProduct.map (a e.proj) L e.2⟩ : (F'.tensor V').Total) :=
  continuous_tensor_iff.2 ⟨(F.tensor V).continuous_proj, fun ℓ =>
    (ha.comp (continuous_tensorProbe (ℓ ∘ₗ L))).congr fun e =>
      congrArg (TotalSpace.mk e.proj) (tensorForm_map (a e.proj) L ℓ e.2).symm⟩

end TopVectorBundle

namespace EquivariantVectorBundle

open TopVectorBundle

section Tensor

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  (hX : ∀ (g : G) (x : X), g • x = x)
  {V : Type v₁} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  {V' : Type v₂} [AddCommGroup V'] [Module 𝕜 V'] [FiniteDimensional 𝕜 V']
  {σ : Representation 𝕜 G V} (hσ : ∀ (ℓ : Module.Dual 𝕜 V) (v : V), Continuous fun g => ℓ (σ g v))
  {σ' : Representation 𝕜 G V'}
  (hσ' : ∀ (ℓ : Module.Dual 𝕜 V') (v : V'), Continuous fun g => ℓ (σ' g v))

/-- The map `F ⊗ V → F' ⊗ V'` of a morphism `F → F'` and an intertwining map `V → V'` is
equivariant. -/
theorem tensorRep_map_smul {F : TopVectorBundle.{u, v, w} 𝕜 X} {F' : TopVectorBundle.{u, u', w} 𝕜 X}
    (a : ∀ x, F.Fiber x →ₗ[𝕜] F'.Fiber x) (L : V →ₗ[𝕜] V') (hL : ∀ g v, L (σ g v) = σ' g (L v))
    (g : G) (e : (tensorRep hX F σ hσ).Total) :
    (⟨(g • e).proj, TensorProduct.map (a _) L (g • e).2⟩ : (tensorRep hX F' σ' hσ').Total) =
      g • (⟨e.proj, TensorProduct.map (a _) L e.2⟩ : (tensorRep hX F' σ' hσ').Total) := by
  obtain ⟨x, t⟩ := e
  exact congrArg (TotalSpace.mk x) (map_lTensor_apply (a x) L (σ g) (σ' g) (hL g) t)

/-- Isomorphisms `F ≅ F'` of vector bundles and `V ≅ V'` of representations induce an isomorphism
`F ⊗ V ≅ F' ⊗ V'`. -/
def tensorRepCongr {F F' : TopVectorBundle.{u, max v v₁ v₂, w} 𝕜 X} (i : F ≅ F') (L : V ≃ₗ[𝕜] V')
    (hL : ∀ g v, L (σ g v) = σ' g (L v)) :
    tensorRep.{u, max v v₁ v₂, v₁} hX F σ hσ ≅ tensorRep.{u, max v v₁ v₂, v₂} hX F' σ' hσ' :=
  isoMk (fun e => ⟨e.proj, TensorProduct.map (Hom.app i.hom e.proj) L.toLinearMap e.2⟩)
    (continuous_tensorMap (fun x => Hom.app i.hom x) (Hom.continuous i.hom) L.toLinearMap)
    (fun x => ⟨TensorProduct.congr
      (.ofBijective (Hom.app i.hom x) (bijective_app_of_isIso i.hom x)) L, fun _ => rfl⟩)
    (tensorRep_map_smul hX hσ hσ' (fun x => Hom.app i.hom x) L.toLinearMap hL)

/-- `(F ⊕ F') ⊗ V ≅ (F ⊗ V) ⊕ (F' ⊗ V)`. -/
def tensorRepSumLeft [ContinuousSMul G X] (F F' : TopVectorBundle.{u, max v v₁, w} 𝕜 X) :
    tensorRep.{u, max v v₁, v₁} hX (F.whitneySum F') σ hσ ≅
      (tensorRep.{u, max v v₁, v₁} hX F σ hσ).whitneySum
        (tensorRep.{u, max v v₁, v₁} hX F' σ hσ) :=
  isoMk (fun e => ⟨e.proj, TensorProduct.prodLeft 𝕜 𝕜 (F.Fiber e.proj) (F'.Fiber e.proj) V e.2⟩)
    (continuous_sum_iff.2 ⟨((F.whitneySum F').tensor V).continuous_proj,
      (continuous_tensorMap (V := V) (F := F.whitneySum F') (F' := F)
        (fun x => LinearMap.fst 𝕜 (F.Fiber x) (F'.Fiber x)) (F.continuous_whitneyFst F')
        .id).congr fun e => congrArg (TotalSpace.mk e.proj) (fst_prodLeft _).symm,
      (continuous_tensorMap (V := V) (F := F.whitneySum F') (F' := F')
        (fun x => LinearMap.snd 𝕜 (F.Fiber x) (F'.Fiber x)) (F.continuous_whitneySnd F')
        .id).congr fun e => congrArg (TotalSpace.mk e.proj) (snd_prodLeft _).symm⟩)
    (fun x => ⟨TensorProduct.prodLeft 𝕜 𝕜 (F.Fiber x) (F'.Fiber x) V, fun _ => rfl⟩)
    fun g e => by
      refine sum_ext (hX g e.proj).symm ?_ ?_
      · refine Eq.trans ?_ (sumFst_smul _ _ g _).symm
        refine (congrArg (TotalSpace.mk (g • e).proj) (fst_prodLeft _)).trans ?_
        refine (tensorRep_map_smul (F := F.whitneySum F') hX hσ hσ
          (fun x => LinearMap.fst 𝕜 (F.Fiber x) (F'.Fiber x)) .id (fun _ _ => rfl) g e).trans ?_
        exact congrArg (fun t => g • (⟨e.proj, t⟩ : (tensorRep hX F σ hσ).Total))
          (fst_prodLeft _).symm
      · refine Eq.trans ?_ (sumSnd_smul _ _ g _).symm
        refine (congrArg (TotalSpace.mk (g • e).proj) (snd_prodLeft _)).trans ?_
        refine (tensorRep_map_smul (F := F.whitneySum F') hX hσ hσ
          (fun x => LinearMap.snd 𝕜 (F.Fiber x) (F'.Fiber x)) .id (fun _ _ => rfl) g e).trans ?_
        exact congrArg (fun t => g • (⟨e.proj, t⟩ : (tensorRep hX F' σ hσ).Total))
          (snd_prodLeft _).symm

/-- `F ⊗ (V ⊕ V') ≅ (F ⊗ V) ⊕ (F ⊗ V')`, for a representation `τ` on `V ⊕ V'` which is the direct
sum of `σ` and `σ'`. -/
def tensorRepSumRight [ContinuousSMul G X] {V' : Type v₁} [AddCommGroup V'] [Module 𝕜 V']
    [FiniteDimensional 𝕜 V'] {σ' : Representation 𝕜 G V'}
    (hσ' : ∀ (ℓ : Module.Dual 𝕜 V') (v : V'), Continuous fun g => ℓ (σ' g v))
    {τ : Representation 𝕜 G (V × V')}
    (hτ : ∀ (ℓ : Module.Dual 𝕜 (V × V')) (v : V × V'), Continuous fun g => ℓ (τ g v))
    (h1 : ∀ g v, (τ g v).1 = σ g v.1) (h2 : ∀ g v, (τ g v).2 = σ' g v.2)
    (F : TopVectorBundle.{u, max v v₁, w} 𝕜 X) :
    tensorRep.{u, max v v₁, v₁} hX F τ hτ ≅
      (tensorRep.{u, max v v₁, v₁} hX F σ hσ).whitneySum
        (tensorRep.{u, max v v₁, v₁} hX F σ' hσ') :=
  isoMk (fun e => ⟨e.proj, TensorProduct.prodRight 𝕜 𝕜 (F.Fiber e.proj) V V' e.2⟩)
    (continuous_sum_iff.2 ⟨(F.tensor (V × V')).continuous_proj,
      (continuous_tensorMap (F := F) (F' := F) (fun _ => .id) continuous_id
        (LinearMap.fst 𝕜 V V')).congr fun e =>
          congrArg (TotalSpace.mk e.proj) (fst_prodRight _).symm,
      (continuous_tensorMap (F := F) (F' := F) (fun _ => .id) continuous_id
        (LinearMap.snd 𝕜 V V')).congr fun e =>
          congrArg (TotalSpace.mk e.proj) (snd_prodRight _).symm⟩)
    (fun x => ⟨TensorProduct.prodRight 𝕜 𝕜 (F.Fiber x) V V', fun _ => rfl⟩)
    fun g e => by
      refine sum_ext (hX g e.proj).symm ?_ ?_
      · refine Eq.trans ?_ (sumFst_smul _ _ g _).symm
        refine (congrArg (TotalSpace.mk (g • e).proj) (fst_prodRight _)).trans ?_
        refine (tensorRep_map_smul (F := F) hX hτ hσ (fun _ => .id) (LinearMap.fst 𝕜 V V')
          h1 g e).trans ?_
        exact congrArg (fun t => g • (⟨e.proj, t⟩ : (tensorRep hX F σ hσ).Total))
          (fst_prodRight _).symm
      · refine Eq.trans ?_ (sumSnd_smul _ _ g _).symm
        refine (congrArg (TotalSpace.mk (g • e).proj) (snd_prodRight _)).trans ?_
        refine (tensorRep_map_smul (F := F) hX hτ hσ' (fun _ => .id) (LinearMap.snd 𝕜 V V')
          h2 g e).trans ?_
        exact congrArg (fun t => g • (⟨e.proj, t⟩ : (tensorRep hX F σ' hσ').Total))
          (snd_prodRight _).symm

/-- `f*(F ⊗ V) ≅ f*F ⊗ V`. -/
def tensorRepPullback {Y : Type u'} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (hY : ∀ (g : G) (y : Y), g • y = y) (f : C(Y, X)) (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (F : TopVectorBundle.{u, v, w} 𝕜 X) :
    (tensorRep hX F σ hσ).pullback (.id G) continuous_id f hf ≅ tensorRep hY (F.pullback f) σ hσ :=
  isoMk (fun e => ⟨e.proj, e.2⟩)
    (continuous_tensor_iff.2
      ⟨((tensorRep hX F σ hσ).pullback (.id G) continuous_id f hf).continuous_proj, fun ℓ =>
        TopVectorBundle.continuous_pullback_iff.2
          ⟨((tensorRep hX F σ hσ).pullback (.id G) continuous_id f hf).continuous_proj,
            (continuous_tensorProbe ℓ).comp
              ((tensorRep hX F σ hσ).continuous_pullbackTo (.id G) continuous_id f hf)⟩⟩)
    (fun y => ⟨.refl 𝕜 (F.Fiber (f y) ⊗[𝕜] V), fun _ => rfl⟩)
    fun g e => by
      have h : g • e = (⟨e.proj, LinearMap.lTensor _ (σ g) e.2⟩ :
          ((tensorRep hX F σ hσ).pullback (.id G) continuous_id f hf).Total) :=
        pullback_ext (E := tensorRep hX F σ hσ) (φ := .id G) continuous_id hf (hY g e.proj)
          ((tensorRep hX F σ hσ).pullbackTo_smul (.id G) continuous_id f hf g e)
      exact congrArg (fun a : ((tensorRep hX F σ hσ).pullback (.id G) continuous_id f hf).Total =>
          (⟨a.proj, a.2⟩ : (tensorRep hY (F.pullback f) σ hσ).Total)) h

end Tensor

section Group

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]

/-- The representation of `G` on the fibre of a `G`-vector bundle over a point. -/
def pointRep (V : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit) :
    Representation 𝕜 G (V.Fiber PUnit.unit) :=
  V.trivialRep (fun _ _ => rfl) PUnit.unit

/-- The representation on the fibre of a `G`-vector bundle over a point is continuous. -/
theorem continuous_pointRep (V : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit)
    (ℓ : Module.Dual 𝕜 (V.Fiber PUnit.unit)) (v : V.Fiber PUnit.unit) :
    Continuous fun g => ℓ (V.pointRep g v) :=
  V.continuous_trivialRep _ _ ℓ v

/-- The defining property of `pointRep`. -/
theorem mk_pointRep (V : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit) (g : G)
    (v : V.Fiber PUnit.unit) :
    (⟨PUnit.unit, V.pointRep g v⟩ : V.Total) = g • (⟨PUnit.unit, v⟩ : V.Total) :=
  V.mk_trivialRep _ _ g v

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (hX : ∀ (g : G) (x : X), g • x = x)

/-- The `G`-vector bundle `F ⊗ V` over the trivial `G`-space `X`, for a vector bundle `F` over `X`
and a `G`-vector bundle `V` over a point, that is, a representation of `G`. -/
def tensorPoint (F : TopVectorBundle.{u, v, w} 𝕜 X)
    (V : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit) :
    EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  tensorRep.{u, v, v} hX F V.pointRep V.continuous_pointRep

omit [ContinuousSMul G X] in
/-- `F ⊗ V` is compatible with isomorphisms in both variables. -/
theorem tensorPoint_congr {F F' : TopVectorBundle.{u, v, w} 𝕜 X} (i : F ≅ F')
    {V V' : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit} (j : V ≅ V') :
    (tensorPoint hX F V).cls = (tensorPoint hX F' V').cls := by
  obtain ⟨L, hL⟩ := linearEquivAt_iso j PUnit.unit
  refine cls_eq_cls_iff.2 ⟨tensorRepCongr.{u, v, v, v} hX _ _ i L fun g v => ?_⟩
  refine TotalSpace.mk_injective (F := Unit) (E := V'.Fiber) PUnit.unit ?_
  rw [← hL, mk_pointRep, mk_pointRep, ← hL, total_smul]

/-- The action of `G` on a one-point space is continuous. -/
instance : ContinuousSMul G PUnit := ⟨continuous_const⟩

/-- The homomorphism `[F] ↦ [F ⊗ V]` for a representation `V` of `G`. -/
def tensorRepClasses {V : Type v₁} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (σ : Representation 𝕜 G V)
    (hσ : ∀ (ℓ : Module.Dual 𝕜 V) (v : V), Continuous fun g => ℓ (σ g v)) :
    TopVectorBundle.IsoClasses.{u, max v v₁, w} 𝕜 X →+ IsoClasses.{u, max v v₁, w, t} 𝕜 G X where
  toFun := Quotient.map (fun F => tensorRep.{u, max v v₁, v₁} hX F σ hσ) fun _ _ ⟨i⟩ =>
    ⟨tensorRepCongr.{u, v, v₁, v₁} hX hσ hσ i (.refl 𝕜 V) fun _ _ => rfl⟩
  map_zero' := cls_eq_zero _ fun x =>
    haveI : Subsingleton ((TopVectorBundle.product 𝕜 X PUnit.{max v v₁ + 1}).Fiber x) :=
      inferInstanceAs (Subsingleton PUnit)
    subsingleton_tensor_left
  map_add' := by
    rintro ⟨F⟩ ⟨F'⟩
    exact cls_eq_cls_iff.2 ⟨tensorRepSumLeft.{u, v, v₁} hX hσ F F'⟩

/-- The biadditive map `([V], [F]) ↦ [F ⊗ V]` on isomorphism classes. -/
def tensorClasses : IsoClasses.{0, v, w, t} 𝕜 G PUnit →+ TopVectorBundle.IsoClasses.{u, v, w} 𝕜 X →+
    IsoClasses.{u, v, w, t} 𝕜 G X where
  toFun := Quotient.lift
    (fun V => tensorRepClasses.{u, v, v} hX V.pointRep V.continuous_pointRep) fun V V' ⟨j⟩ =>
      AddMonoidHom.ext fun a => by
        obtain ⟨F, rfl⟩ := TopVectorBundle.cls_surjective a
        exact tensorPoint_congr hX (.refl F) j
  map_zero' := AddMonoidHom.ext fun a => by
    obtain ⟨F, rfl⟩ := TopVectorBundle.cls_surjective a
    exact cls_eq_zero _ fun _ =>
      haveI : Subsingleton ((zeroBundle.{0, v, w, t} 𝕜 G PUnit).Fiber PUnit.unit) :=
        inferInstanceAs (Subsingleton PUnit)
      subsingleton_tensor_right
  map_add' := by
    rintro ⟨V⟩ ⟨V'⟩
    refine AddMonoidHom.ext fun a => ?_
    obtain ⟨F, rfl⟩ := TopVectorBundle.cls_surjective a
    refine cls_eq_cls_iff.2 ⟨tensorRepSumRight.{u, v, v} hX V.continuous_pointRep
      V'.continuous_pointRep (V.whitneySum V').continuous_pointRep (fun g v => ?_)
      (fun g v => ?_) F⟩
    · refine TotalSpace.mk_injective (F := Unit) (E := V.Fiber) PUnit.unit ?_
      exact (congrArg (V.sumFst V') (mk_pointRep _ g v)).trans
        ((sumFst_smul V V' g ⟨PUnit.unit, v⟩).trans (V.mk_pointRep g v.1).symm)
    · refine TotalSpace.mk_injective (F := Unit) (E := V'.Fiber) PUnit.unit ?_
      exact (congrArg (V.sumSnd V') (mk_pointRep _ g v)).trans
        ((sumSnd_smul V V' g ⟨PUnit.unit, v⟩).trans (V'.mk_pointRep g v.2).symm)

/-- The value of `tensorClasses` is the class of `F ⊗ V`. -/
theorem tensorClasses_cls (V : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit)
    (F : TopVectorBundle.{u, v, w} 𝕜 X) :
    tensorClasses hX V.cls F.cls = (tensorPoint hX F V).cls :=
  rfl

/-- **The homomorphism `R(G) ⊗ K(X) → K_G(X)`, `[V] ⊗ [F] ↦ [F ⊗ V]`**, for a trivial `G`-space `X`.
Here `R(G) = K_G(point)`. -/
def tensorGroup : KGroup.{0, v, w, t} 𝕜 G PUnit ⊗[ℤ] TopVectorBundle.KGroup.{u, v, w} 𝕜 X →+
    KGroup.{u, v, w, t} 𝕜 G X :=
  TensorProduct.liftAddHom (biMapGroup (tensorClasses hX)) fun n a b => by
    rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply]

/-- The value of `tensorGroup` on classes of bundles. -/
theorem tensorGroup_tmul_of (a : IsoClasses.{0, v, w, t} 𝕜 G PUnit)
    (b : TopVectorBundle.IsoClasses.{u, v, w} 𝕜 X) :
    tensorGroup hX (GrothendieckAddGroup.of a ⊗ₜ GrothendieckAddGroup.of b) =
      GrothendieckAddGroup.of (tensorClasses hX a b) :=
  biMapGroup_of _ a b

/-- The value of `tensorGroup` on `[V] ⊗ [F]`. -/
theorem tensorGroup_tmul_cls (V : EquivariantVectorBundle.{0, v, w, t} 𝕜 G PUnit)
    (F : TopVectorBundle.{u, v, w} 𝕜 X) :
    tensorGroup hX (GrothendieckAddGroup.of V.cls ⊗ₜ GrothendieckAddGroup.of F.cls) =
      GrothendieckAddGroup.of (tensorPoint hX F V).cls :=
  biMapGroup_of _ _ _

/-- **Naturality.** For a map `f : Y → X` of trivial `G`-spaces the homomorphisms
`R(G) ⊗ K(X) → K_G(X)` and `R(G) ⊗ K(Y) → K_G(Y)` are compatible with pull-backs along `f`. -/
theorem tensorGroup_natural {Y : Type u'} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (hY : ∀ (g : G) (y : Y), g • y = y) (f : C(Y, X)) (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (a : KGroup.{0, v, w, t} 𝕜 G PUnit ⊗[ℤ] TopVectorBundle.KGroup.{u, v, w} 𝕜 X) :
    mapGroup (pullbackClasses f hf) (tensorGroup hX a) =
      tensorGroup hY (TensorProduct.map .id
        (mapGroup (TopVectorBundle.pullbackClasses f)).toIntLinearMap a) := by
  refine DFunLike.congr_fun (f := (mapGroup (pullbackClasses f hf)).comp (tensorGroup hX))
    (g := (tensorGroup hY).comp (TensorProduct.map .id
      (mapGroup (TopVectorBundle.pullbackClasses f)).toIntLinearMap).toAddMonoidHom)
    (tensor_groupHom_ext fun a b => ?_) a
  obtain ⟨V, rfl⟩ := cls_surjective a
  obtain ⟨F, rfl⟩ := TopVectorBundle.cls_surjective b
  refine (congrArg _ (tensorGroup_tmul_cls hX V F)).trans ((mapGroup_of _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun c => tensorGroup hY (GrothendieckAddGroup.of V.cls ⊗ₜ c))
    (mapGroup_of _ _)).symm
  refine Eq.trans ?_ (tensorGroup_tmul_cls hY V (F.pullback f)).symm
  exact congrArg _ (cls_eq_cls_iff.2
    ⟨tensorRepPullback.{u, u', v, v} hX V.continuous_pointRep hY f hf F⟩)

end Group

end EquivariantVectorBundle

end TopComb
