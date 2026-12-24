module

public import TopComb.BurnsideRing.FamilyHomology.RelativeRestriction

/-!
# The relative groups of a pair of families

Let `E = (E₁, E₂)` be a pair of classifying spaces for the families `𝔉₁` and `𝔉₂` of subgroups of
the finite group `G`, and `h` an additive stable equivariant homology theory.

* `eq_zero_of_forall_fiberContractible`: if `F` is `𝔉`-numerable and `Y` is contractible over
  the orbits `G/K`, `K ∈ 𝔉`, then `h_*(F⁺ ∧ Y) = 0`; in particular `h_*(F⁺ ∧ (E ∧ X)) = 0` for
  `𝔉₂`-numerable `F`.
* `surjective_and_exact_map_toPairHom`: let `F` be the classifying
  space of `𝔉₂` in the cone `(F * pt, F)`. If `h_a(S¹ ∧ (F⁺ ∧ Y)) → h_a(S¹ ∧ Y)`, `Y = E₁⁺ ∧ X`, is
  injective, then `h_a(E₁⁺ ∧ X) → h_a(E ∧ X)` is surjective, and its kernel consists of the elements
  which come from `h_a(F⁺ ∧ (E₁⁺ ∧ X))`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti

universe u

namespace TopComb.StableHomologyTheory

open PointedGSpace BurnsideCat MackeyFunctor FinGSet BurnsideRing

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, u} C A} (hC : IsFamilyStable C) (hT : T.IsAdditive)

include hT

/-- **Vanishing.** If `Y` is contractible over the orbits `G/K`, `K ∈ 𝔉`, then `h_*(F⁺ ∧ Y) = 0` for
each `𝔉`-numerable `G`-space `F`. -/
theorem eq_zero_of_forall_fiberContractible {𝔉 : Set (Subgroup G)}
    (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉) {F : Type u}
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (hF : IsFamilyNumerable 𝔉 F)
    (Y : C.FullSubcategory) (hY : ∀ K ∈ 𝔉, SetSmash.FiberContractible (G ⧸ K) Y.obj) (a : A)
    (x : (T.h a).obj (hC.halfObj F Y)) : x = 0 := by
  have h1 : T.IsBurnsideTorsion hC ⊥ (hC.halfObj F Y) := by
    refine .of_isFamilyNumerable hC Y hT hF fun Z _ _ _ u a S x ↦ ?_
    let S₀ := Σ H : 𝔉, G ⧸ H.1
    let u' : EquivariantMap G Z (DiscreteSet S₀) :=
      ⟨⟨fun z ↦ u z, (continuous_of_discreteTopology (α := S₀) (β := DiscreteSet S₀)
        (f := fun s ↦ s)).comp u.continuous⟩, u.map_smul⟩
    let S' : Action FintypeCat.{u} G := finObj G (S.V × S₀)
    let p : S' ⟶ S := homOf (MulActionHom.fst G S.V S₀)
    let l : hC.isTransferStable.obj S.V (hC.halfObj Z Y) ⟶
        hC.isTransferStable.obj S'.V (hC.halfObj Z Y) :=
      ObjectProperty.homMk (labelMap Z S.V u' Y.obj)
    let M := T.mackeyFunctor hC.isTransferStable a (hC.halfObj Z Y)
    have h2 : M.push p ((T.h a).map l x) = x := by
      refine (map_comp_apply a l (hC.isTransferStable.mapHom (toHom p) (hC.halfObj Z Y))
        x).symm.trans ?_
      rw [show l ≫ hC.isTransferStable.mapHom (toHom p) (hC.halfObj Z Y) = 𝟙 _ from
        ObjectProperty.hom_ext _ (labelMap_comp_map Z S.V u' Y.obj)]
      exact map_id_apply a _ x
    have h3 : M.IsTorsionAt ⊥ S' := by
      refine isTorsionAt_of_family h𝔉 (fun K hK ↦ .inl fun x ↦ ?_) fun s ↦ ?_
      · have h4 : SetSmash.FiberContractible (G ⧸ K) (hC.halfObj Z Y).obj := (hY K hK).relSmash _
        exact eq_zero_of_fiberContractible hC a (quotObj G K) h4 x ▸ Submodule.zero_mem _
      · refine h𝔉 (mk_le_mk_of_le fun g hg ↦ ?_) (stabilizer_quotient_mem h𝔉 s.2.1.2 s.2.2)
        have h4 : g • s.2 = s.2 := congrArg Prod.snd (MulAction.mem_stabilizer_iff.1 hg)
        rw [MulAction.mem_stabilizer_iff]
        exact eq_of_heq (Sigma.mk.inj_iff.1 h4).2
    exact h2 ▸ push_mem_torsionPart p (h3 _)
  obtain ⟨y, rfl⟩ := (bijective_map_fold hC (hC.halfObj F Y) a).2 x
  obtain ⟨d, hd, h2⟩ := mem_torsionPart.1 (h1 a (MackeyFunctor.point G) y)
  rw [Submonoid.mem_bot.1 hd] at h2
  exact (congrArg _ ((one_smul _ _).symm.trans h2)).trans (map_zero _)

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
  (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)
  (X : C.FullSubcategory) (a : A)
  (hinj : Function.Injective ((T.h a).map (lineHom hC
    (projHom hC (conePair (G := G) E.sub).sub (hC.halfObj E.carrier X)))))

include hE h𝔉₂ hinj

/-- **The relative groups.** If `h_a(S¹ ∧ (F⁺ ∧ Y)) → h_a(S¹ ∧ Y)` is injective for `Y = E₁⁺ ∧ X`
and the classifying space `F` of `𝔉₂`, then `h_a(E₁⁺ ∧ X) → h_a(E ∧ X)` is surjective with kernel
the image of `h_a(F⁺ ∧ (E₁⁺ ∧ X))`. -/
theorem surjective_and_exact_map_toPairHom :
    Function.Surjective ((T.h a).map (toPairHom hC hcof X)) ∧
      Function.Exact ((T.h a).map (projHom hC (conePair (G := G) E.sub).sub
        (hC.halfObj E.carrier X))) ((T.h a).map (toPairHom hC hcof X)) := by
  let W := conePair (G := G) E.sub
  have hW : IsFamilyPair univ 𝔉₂ W := isFamilyPair_conePair hE.sub
  have hWc := isGCofibration_conePair G E.sub
  let e := conePair.apex (G := G) E.sub
  have he := conePair.smul_apex (G := G) E.sub
  obtain ⟨φ⟩ : Nonempty (E ⟶ W) := hW.nonempty_hom
    (hE.space.isFamilyNumerable.mono (subset_univ _)) hE.sub.isFamilyNumerable hE.halo
  let j := (T.h a).map (toPairHom hC hcof X)
  let Y₁ := hC.halfObj E.carrier X
  let Y := hC.smashObj E hcof X
  let q (Y : C.FullSubcategory) := (T.h a).map (pointHom hC hWc e he Y)
  let θ : Y ⟶ hC.smashObj W hWc Y₁ := ObjectProperty.homMk (coneGraph X.obj φ)
  let i := (T.h a).map (smashHom hC hWc (toPairHom hC hcof X))
  -- the group `h_a(F⁺ ∧ Y)` vanishes
  have hY (x : (T.h a).obj (hC.halfObj W.sub Y)) : x = 0 :=
    eq_zero_of_forall_fiberContractible hC hT h𝔉₂ hW.sub.isFamilyNumerable Y
      (fun K hK ↦ hE.fiberContractible X.obj (stabilizer_quotient_mem h𝔉₂ hK)) a x
  have hq (y : (T.h a).obj Y) (hy : q Y y = 0) : y = 0 := by
    obtain ⟨z, hz⟩ := (T.exact_proj_point hC hWc hW e he Y a y).1 hy
    rw [← hz, hY z]
    exact map_zero _
  have h1 (x) : (T.h a).map θ (j x) = q Y₁ x := (map_comp_apply a _ θ x).symm.trans
    (map_apply_congr a (toPair_comp_coneGraph X.obj φ) x)
  have h2 (y) : i ((T.h a).map θ y) = q Y y := (map_comp_apply a θ _ y).symm.trans
    (map_apply_congr a (coneGraph_comp_map X.obj φ) y)
  have hθ (y) (hy : (T.h a).map θ y = 0) : y = 0 := hq y (by
    rw [← h2, hy]
    exact map_zero _)
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (T.exact_point_familyBoundary hC hWc hW e he Y₁ a ((T.h a).map θ y)).1
      (hinj (((T.exact_familyBoundary_lineProj hC hWc hW Y₁ a _).2 ⟨_, rfl⟩).trans
        (map_zero _).symm))
    refine ⟨x, sub_eq_zero.1 (hθ _ ?_)⟩
    rw [map_sub, sub_eq_zero]
    exact (h1 x).trans hx
  · refine Iff.trans ?_ (T.exact_proj_point hC hWc hW e he Y₁ a x)
    refine ⟨fun h ↦ (h1 x).symm.trans ((congrArg _ h).trans (map_zero _)), fun h ↦ hθ _ ?_⟩
    exact (h1 x).trans h

end TopComb.StableHomologyTheory
