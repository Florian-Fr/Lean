module

public import TopComb.KTheory.EquivariantPairs.PointClasses

/-!
# Equivariant K-theory of `G/C × X`

Let `S` be a finite transitive discrete `G`-set and let `C` be the isotropy group of a point `s₀`.
For a `G`-space `X` the restriction of bundles along `X → S × X`, `x ↦ (s₀, x)`, is an equivalence
from the category of `G`-bundles on `S × X` to the category of `C`-bundles on `X`
(`TopComb.BurnsideRing.isEquivalence_sliceFunctor`). It gives the isomorphism
`K_G(G/C × X) ≅ K_C(X)` (`TopComb.BurnsideRing.sliceK_bijective`).

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MulAction
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

universe u v w

variable {G : Type u} [Group G]

/-! ### Representations of a subgroup -/

/-- A vector space with the trivial action. -/
def constRep (G : Type u) [Group G] (V : FGModuleCat ℂ) : FDRep ℂ G := ⟨V, 1⟩

/-- Each representation of a subgroup of a finite group is a direct summand of the restriction of a
representation of the group. -/
theorem exists_retract_res [Finite G] (C : Subgroup G) (W : FDRep ℂ C) :
    ∃ (V : FDRep ℂ G) (j : W ⟶ (Action.res _ C.subtype).obj V)
      (q : (Action.res _ C.subtype).obj V ⟶ W), j ≫ q = 𝟙 W := by
  have : Small.{0} G := Countable.toSmall G
  let T := Shrink.{0} G
  have : Finite T := .of_equiv _ (equivShrink G)
  let e : T ≃ G := (equivShrink G).symm
  have he (g : G) (t : T) : e (g • t) = g * e t := equivShrink_symm_smul g t
  let V : FDRep ℂ G := pushRep T (constRep G W.V)
  let F : W.V →ₗ[ℂ] (T → W.V) := LinearMap.pi fun t ↦
    if h : e t ∈ C then (actionHom W ⟨e t, h⟩⁻¹).hom.hom else 0
  have hF1 (w : W.V) (t : T) (h : e t ∈ C) : F w t = (actionHom W ⟨e t, h⟩⁻¹).hom.hom w := by
    change (dite _ _ _ : W.V →ₗ[ℂ] W.V) w = _
    rw [dite_eq_left h]
  have hF0 (w : W.V) (t : T) (h : e t ∉ C) : F w t = 0 := by
    change (dite _ _ _ : W.V →ₗ[ℂ] W.V) w = _
    rw [dite_eq_right h]
    rfl
  let j : W ⟶ (Action.res _ C.subtype).obj V := ⟨FGModuleCat.ofHom F, fun c ↦ by
    refine FGModuleCat.hom_ext (LinearMap.ext fun w ↦ funext fun t ↦ ?_)
    change F ((actionHom W c).hom.hom w) t = F w ((c : G)⁻¹ • t)
    have h1 : e ((c : G)⁻¹ • t) = (c : G)⁻¹ * e t := he _ t
    by_cases h : e t ∈ C
    · have h2 : e ((c : G)⁻¹ • t) ∈ C := h1 ▸ C.mul_mem (C.inv_mem c.2) h
      rw [hF1 _ _ h, hF1 _ _ h2]
      have h3 : (⟨e ((c : G)⁻¹ • t), h2⟩ : C)⁻¹ = ⟨e t, h⟩⁻¹ * c := by
        refine Subtype.ext ?_
        change (e ((c : G)⁻¹ • t))⁻¹ = (e t)⁻¹ * (c : G)
        rw [h1, mul_inv_rev, inv_inv]
      rw [h3, actionHom_mul]
      rfl
    · have h2 : e ((c : G)⁻¹ • t) ∉ C := fun h' ↦ h <| by
        rw [h1] at h'
        exact (C.mul_mem_cancel_left (C.inv_mem c.2)).1 h'
      rw [hF0 _ _ h, hF0 _ _ h2]⟩
  have hj : Mono j := by
    refine ConcreteCategory.mono_of_injective j fun w w' hw ↦ ?_
    have h1 := congrFun hw (e.symm 1)
    have h2 (w : W.V) : F w (e.symm 1) = w := by
      have h : e (e.symm 1) ∈ C := by rw [e.apply_symm_apply]; exact C.one_mem
      rw [hF1 _ _ h]
      have h3 : (⟨e (e.symm 1), h⟩ : C)⁻¹ = 1 := by
        rw [inv_eq_one]
        exact Subtype.ext (e.apply_symm_apply 1)
      rw [h3, actionHom_one]
      rfl
    exact (h2 w).symm.trans (h1.trans (h2 w'))
  have := IsFiniteSemisimpleCategory.splitMonoCategory (C := FDRep ℂ C)
  have := isSplitMono_of_mono j
  exact ⟨V, j, retraction j, IsSplitMono.id j⟩

/-! ### Restriction to a slice -/

section Slice

open ContinuousBundle

variable {X : Type v} [TopologicalSpace X] [MulAction G X]
variable {S : Type} [MulAction G S] [TopologicalSpace S] {s₀ : S} {C : Subgroup G}

variable (X) in
/-- The inclusion `X → S × X`, `x ↦ (s₀, x)`, as a map which is equivariant for the isotropy
group. -/
def sliceMap (hC : ∀ g : G, g • s₀ = s₀ ↔ g ∈ C) : X →ₑ[C.subtype] S × X where
  toFun x := (s₀, x)
  map_smul' c _ := Prod.ext ((hC c).2 c.2).symm rfl

theorem continuous_sliceMap (hC : ∀ g : G, g • s₀ = s₀ ↔ g ∈ C) :
    Continuous (sliceMap X hC) := Continuous.prodMk_right s₀

variable (X) in
/-- The restriction of bundles along `X → S × X`, `x ↦ (s₀, x)`. -/
def sliceFunctor (hC : ∀ g : G, g • s₀ = s₀ ↔ g ∈ C) :
    ContinuousBundle G (S × X) ⥤ ContinuousBundle C X :=
  resPull (sliceMap X hC) (continuous_sliceMap hC)

variable (hC : ∀ g : G, g • s₀ = s₀ ↔ g ∈ C)

instance : (sliceFunctor X hC).Additive where
  map_add := hom_ext_onFibre fun _ ↦ rfl

/-- The morphism from `z` to `gz` of the action category. -/
def translation {Z : Type w} [MulAction G Z] (g : G) {z z' : Z} (h : g • z = z') :
    ActionCategory.objEquiv G Z z ⟶ ActionCategory.objEquiv G Z z' := Functor.Elements.homMk g h

/-- The value of a morphism of bundles at `gz` is the conjugate of the value at `z`. -/
theorem onFibre_eq_conj {Z : Type w} [TopologicalSpace Z] [MulAction G Z]
    {E F : ContinuousBundle G Z}
    (a : E ⟶ F) (g : G) {z z' : Z} (h : g • z' = z) (h' : g⁻¹ • z = z') :
    onFibre a z = E.family.map (translation g⁻¹ h') ≫ onFibre a z' ≫
      F.family.map (translation g h) := by
  let m := translation g h
  let m' := translation g⁻¹ h'
  have h1 : m' ≫ m = 𝟙 _ := Functor.Elements.Hom.ext (mul_inv_cancel g)
  have h2 : E.family.map m ≫ onFibre a z = onFibre a z' ≫ F.family.map m := a.val.naturality m
  change onFibre a z = E.family.map m' ≫ onFibre a z' ≫ F.family.map m
  rw [← h2, ← Category.assoc, ← E.family.map_comp, h1, E.family.map_id]
  exact (Category.id_comp _).symm

instance faithful_sliceFunctor [IsPretransitive G S] : (sliceFunctor X hC).Faithful where
  map_injective {E F} a b h := by
    refine hom_ext_onFibre fun z ↦ ?_
    obtain ⟨g, hg⟩ := exists_smul_eq G s₀ z.1
    let z' : S × X := (s₀, g⁻¹ • z.2)
    have h1 : g • z' = z := Prod.ext hg (smul_inv_smul g z.2)
    have h2 : g⁻¹ • z = z' := inv_smul_eq_iff.2 h1.symm
    have h3 : onFibre a z' = onFibre b z' := congrArg (fun m ↦ onFibre (X := X) m (g⁻¹ • z.2)) h
    rw [onFibre_eq_conj a g h1 h2, onFibre_eq_conj b g h1 h2, h3]

instance full_sliceFunctor [IsPretransitive G S] [DiscreteTopology S] [ContinuousConstSMul G X] :
    (sliceFunctor X hC).Full where
  map_surjective {E F} a := by
    let E' := (sliceFunctor X hC).obj E
    let F' := (sliceFunctor X hC).obj F
    let A : (fromPointBundle ℂ C X).obj E'.ambient ⟶ (fromPointBundle ℂ C X).obj F'.ambient :=
      ambientHom (E := E') (F := F') a
    let U' (x : X) : E'.ambient.V ⟶ F'.ambient.V := fibreMap A x
    let U (x : X) : E.ambient.V ⟶ F.ambient.V := U' x
    have hU (c : C) (x : X) : actionHom E.ambient c ≫ U ((c : G) • x) =
        U x ≫ actionHom F.ambient c := fibreMap_naturality A c x
    have hc : MatrixContinuous U := regular_ambientHom (E := E') (F := F') a
    choose γ hγ using fun s : S ↦ exists_smul_eq G s₀ s
    let W (z : S × X) : E.ambient.V ⟶ F.ambient.V :=
      actionHom E.ambient (γ z.1)⁻¹ ≫ U ((γ z.1)⁻¹ • z.2) ≫ actionHom F.ambient (γ z.1)
    -- the definition does not depend on the choice of the translations
    have hW (g : G) (x : X) : W (g • s₀, x) =
        actionHom E.ambient g⁻¹ ≫ U (g⁻¹ • x) ≫ actionHom F.ambient g := by
      let c : C := ⟨(γ (g • s₀))⁻¹ * g, (hC _).1 (by rw [mul_smul, inv_smul_eq_iff, hγ])⟩
      have h1 : γ (g • s₀) * (c : G) = g := mul_inv_cancel_left _ _
      have h2 : (γ (g • s₀))⁻¹ • x = (c : G) • g⁻¹ • x := by
        rw [← mul_smul]
        congr 1
        exact (mul_inv_cancel_right _ g).symm
      have h3 : (γ (g • s₀))⁻¹ = (c : G) * g⁻¹ := (mul_inv_cancel_right _ g).symm
      change actionHom E.ambient (γ (g • s₀))⁻¹ ≫ U ((γ (g • s₀))⁻¹ • x) ≫
        actionHom F.ambient (γ (g • s₀)) = _
      rw [h2, h3, actionHom_mul, Category.assoc]
      refine congrArg (actionHom E.ambient g⁻¹ ≫ ·) ?_
      rw [← Category.assoc, hU, Category.assoc, ← actionHom_mul, h1]
    have hW' (g : G) (z : S × X) : actionHom E.ambient g ≫ W (g • z) =
        W z ≫ actionHom F.ambient g := by
      obtain ⟨s, x⟩ := z
      obtain ⟨t, rfl⟩ := exists_smul_eq G s₀ s
      have h1 : W (g • (t • s₀, x)) = W ((g * t) • s₀, g • x) := by rw [mul_smul]; rfl
      rw [h1, hW, hW, ← Category.assoc, ← actionHom_mul, ← mul_smul, mul_inv_rev,
        inv_mul_cancel_right, actionHom_mul F.ambient g t]
      simp only [Category.assoc]
    have hWc : MatrixContinuous W := by
      intro l
      refine continuous_prod_of_discrete_left.2 fun s ↦ ?_
      exact MatrixContinuous.comp (.const (actionHom E.ambient (γ s)⁻¹)) (MatrixContinuous.comp
        (hc.pull (continuous_const_smul (γ s)⁻¹)) (.const (actionHom F.ambient (γ s)))) l
    refine ⟨liftHom E F (homOfFun W hW') hWc, hom_ext_onFibre fun x ↦ ?_⟩
    have h1 : W (s₀, x) = U x := by
      have h2 := hW 1 x
      rw [one_smul, inv_one, one_smul, actionHom_one, actionHom_one, Category.comp_id,
        Category.id_comp] at h2
      exact h2
    refine Eq.trans ?_ (congrArg (fun m ↦ m.app (ActionCategory.objEquiv C X x))
      (incl_ambientHom_proj (E := E') (F := F') a))
    exact congrArg (fun m : E.ambient.V ⟶ F.ambient.V ↦
      E.incl.app (ActionCategory.objEquiv G (S × X) (s₀, x)) ≫ m ≫
      F.proj.app (ActionCategory.objEquiv G (S × X) (s₀, x))) h1

instance essSurj_sliceFunctor [Finite G] [IsPretransitive G S] [DiscreteTopology S]
    [ContinuousConstSMul G X] : (sliceFunctor X hC).EssSurj where
  mem_essImage Q := by
    obtain ⟨V, j, q, hjq⟩ := exists_retract_res C Q.ambient
    let P := sliceFunctor X hC
    let T := trivial G (S × X)
    let T' := trivial C X
    let a : Q ⟶ P.obj (T.obj V) := Q.inclusion ≫ T'.map j
    let b : P.obj (T.obj V) ⟶ Q := T'.map q ≫ Q.projection
    have hab : a ≫ b = 𝟙 Q := by
      have h1 : T'.map j ≫ T'.map q = 𝟙 _ :=
        (T'.map_comp j q).symm.trans ((congrArg T'.map hjq).trans (T'.map_id _))
      have h2 : a ≫ b = Q.inclusion ≫ (T'.map j ≫ T'.map q) ≫ Q.projection := by
        simp only [Category.assoc]
        rfl
      rw [h2, h1, Category.id_comp, Q.inclusion_projection]
    obtain ⟨e, he⟩ := P.map_surjective (b ≫ a)
    have he2 : e ≫ e = e := P.map_injective (by
      rw [P.map_comp, he, Category.assoc, reassoc_of% hab])
    obtain ⟨E, i, p, h1, h2⟩ := IsIdempotentComplete.idempotents_split _ e he2
    have h3 : P.map i ≫ P.map p = 𝟙 _ := by rw [← P.map_comp, h1, P.map_id]
    have h4 : P.map p ≫ P.map i = b ≫ a := by rw [← P.map_comp, h2, he]
    refine ⟨E, ⟨P.map i ≫ b, a ≫ P.map p, ?_, ?_⟩⟩
    · rw [Category.assoc, ← Category.assoc b a, ← h4, Category.assoc, h3, Category.comp_id, h3]
    · rw [Category.assoc, ← Category.assoc (P.map p), h4, Category.assoc, hab, Category.comp_id,
        hab]

theorem isEquivalence_sliceFunctor [Finite G] [IsPretransitive G S] [DiscreteTopology S]
    [ContinuousConstSMul G X] : (sliceFunctor X hC).IsEquivalence where

variable (X) in
/-- The restriction `K_G(S × X) → K_C(X)`. -/
def sliceK : ContinuousK G (S × X) →+* ContinuousK C X :=
  resK (sliceMap X hC) (continuous_sliceMap hC)

/-- For a transitive finite `G`-set `S` with the isotropy group `C` the restriction
`K_G(S × X) → K_C(X)` is an isomorphism. -/
theorem sliceK_bijective [Finite G] [IsPretransitive G S] [DiscreteTopology S]
    [ContinuousConstSMul G X] : Function.Bijective (sliceK X hC) := by
  have := isEquivalence_sliceFunctor (X := X) hC
  have h : (sliceK X hC).toAddMonoidHom =
      (SplitK0.mapEquiv (sliceFunctor X hC).asEquivalence).toAddMonoidHom := by
    refine SplitK0.hom_ext fun E ↦ ?_
    exact (resK_of _ _ E).trans
      (SplitK0.mapEquiv_of (sliceFunctor X hC).asEquivalence E).symm
  have h1 : ⇑(sliceK X hC) = ⇑(SplitK0.mapEquiv (sliceFunctor X hC).asEquivalence) :=
    congrArg DFunLike.coe h
  rw [h1]
  exact AddEquiv.bijective _

end Slice

end TopComb.BurnsideRing
