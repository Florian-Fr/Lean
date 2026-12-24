/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.SmoothBundles.AssociatedVectorBundle

/-!
# Maps and numerability of associated vector bundles

Let `p : X → B` and `p' : X' → B'` be `(Γ, K)`-bundles and `ρ` a finite-dimensional representation
of `K` on `V`. A `Γ × K`-equivariant map of the total spaces, defined over an open `Γ`-subspace of
`B`, induces a map of the associated vector bundles which is an isomorphism on the fibres
(`IsTwistedBundle.exists_vectorBundleMap`). It follows that the vector bundle associated with a
numerable bundle is numerable (`IsTwistedBundle.IsNumerable.vectorBundle`); compare T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), (8.8), (8.9) and (9.1).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle CategoryTheory

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe u u' v v' w t

namespace IsTwistedBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {Γ : Type t} [Group Γ]
  [TopologicalSpace Γ] {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {X : Type u} [TopologicalSpace X] [MulAction K X] [MulAction Γ X] {B : Type v}
  [TopologicalSpace B] [MulAction Γ B] {p : X → B}
  {X' : Type u'} [TopologicalSpace X'] [MulAction K X'] [MulAction Γ X'] {B' : Type v'}
  [TopologicalSpace B'] [MulAction Γ B'] {p' : X' → B'} {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V] (h : IsTwistedBundle (1 : Γ →* MulAut K) p)
  (h' : IsTwistedBundle (1 : Γ →* MulAut K) p') (ρ : Representation 𝕜 K V)
  (hρ : Continuous fun q : K × V => ρ q.1 q.2)

/-- **Maps of associated bundles.** Let `S` be an open `Γ`-subspace of `B` and `φ : p⁻¹(S) → X'` a
continuous map which commutes with `K` and `Γ` and lies over the `Γ`-map `f : S → B'`. Then
`[x, v] ↦ [φ x, v]` is a map of the associated vector bundles which is an isomorphism on the
fibres. -/
theorem exists_vectorBundleMap (S : SubMulAction Γ B) (hS : IsOpen (S : Set B))
    (φ : C({x : X // p x ∈ S}, X')) (f : EquivariantMap Γ S B')
    (hφK : ∀ (k : K) (x y : {x : X // p x ∈ S}), y.1 = k • x.1 → φ y = k • φ x)
    (hφΓ : ∀ (γ : Γ) (x y : {x : X // p x ∈ S}), y.1 = γ • x.1 → φ y = γ • φ x)
    (hf : ∀ x, p' (φ x) = f ⟨p x.1, x.2⟩) :
    ∃ T : C({e : (h.vectorBundle ρ hρ).Total // e.proj ∈ S}, (h'.vectorBundle ρ hρ).Total),
      (∀ (x : {x : X // p x ∈ S}) (v : V),
        T ⟨h.vectorPoint ρ hρ x.1 v, x.2⟩ = h'.vectorPoint ρ hρ (φ x) v) ∧
      (∀ b : S, ∃ L : (h.vectorBundle ρ hρ).Fiber b ≃ₗ[𝕜] (h'.vectorBundle ρ hρ).Fiber (f b),
        ∀ v, T ⟨⟨b, v⟩, b.2⟩ = ⟨f b, L v⟩) ∧
      ∀ (γ : Γ) (e e' : {e : (h.vectorBundle ρ hρ).Total // e.proj ∈ S}), e'.1 = γ • e.1 →
        T e' = γ • T e := by
  let q : C({z : X × V // p z.1 ∈ S}, {e : (h.vectorBundle ρ hρ).Total // e.proj ∈ S}) :=
    ⟨fun z => ⟨h.vectorPoint ρ hρ z.1.1 z.1.2, z.2⟩,
      ((h.isOpenQuotientMap_vectorPoint ρ hρ).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hq : IsQuotientMap q := (h.isOpenQuotientMap_vectorPoint ρ hρ).isQuotientMap
    |>.restrictPreimage_isOpen (s := {e | e.proj ∈ S})
      (hS.preimage (h.vectorBundle ρ hρ).continuous_proj)
  let g : C({z : X × V // p z.1 ∈ S}, (h'.vectorBundle ρ hρ).Total) :=
    ⟨fun z => h'.vectorPoint ρ hρ (φ ⟨z.1.1, z.2⟩) z.1.2,
      (h'.isOpenQuotientMap_vectorPoint ρ hρ).continuous.comp ((φ.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
          (continuous_snd.comp continuous_subtype_val))⟩
  have hg : Function.FactorsThrough g q := by
    rintro ⟨⟨x, v⟩, hx⟩ ⟨⟨y, w⟩, hy⟩ he
    obtain ⟨k, rfl, rfl⟩ := (h.principal.associatedPoint_eq_iff ρ).1 (congrArg Subtype.val he)
    change h'.vectorPoint ρ hρ (φ ⟨x, hx⟩) v = h'.vectorPoint ρ hρ (φ ⟨k • x, hy⟩) (ρ k v)
    rw [hφK k ⟨x, hx⟩ ⟨k • x, hy⟩ rfl, h'.vectorPoint_smul]
  let T := hq.lift g hg
  have hT (x : {x : X // p x ∈ S}) (v : V) :
      T ⟨h.vectorPoint ρ hρ x.1 v, x.2⟩ = h'.vectorPoint ρ hρ (φ x) v :=
    ContinuousMap.congr_fun (hq.lift_comp g hg) ⟨(x.1, v), x.2⟩
  refine ⟨T, hT, fun ⟨b, hb⟩ => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := h.principal.surjective b
    obtain ⟨L, hL⟩ := h.exists_vectorPoint_equiv ρ hρ x
    have h1 : ∃ L' : V ≃ₗ[𝕜] (h'.vectorBundle ρ hρ).Fiber (f ⟨p x, hb⟩),
        ∀ v, h'.vectorPoint ρ hρ (φ ⟨x, hb⟩) v = ⟨f ⟨p x, hb⟩, L' v⟩ := by
      rw [← hf ⟨x, hb⟩]
      exact h'.exists_vectorPoint_equiv ρ hρ _
    obtain ⟨L', hL'⟩ := h1
    refine ⟨L.symm.trans L', fun v => ?_⟩
    refine Eq.trans (congrArg T (Subtype.ext ?_)) ((hT ⟨x, hb⟩ (L.symm v)).trans (hL' _))
    exact ((hL (L.symm v)).trans (congrArg (TotalSpace.mk (p x)) (L.apply_symm_apply v))).symm
  · rintro γ ⟨e, he⟩ ⟨e', he'⟩ rfl
    obtain ⟨⟨x, v⟩, rfl⟩ := (h.isOpenQuotientMap_vectorPoint ρ hρ).surjective e
    have h2 : p (γ • x) ∈ S := by
      rw [h.proj_smul]
      exact S.smul_mem γ he
    refine (congrArg T (Subtype.ext (h.smul_vectorPoint ρ hρ γ x v))).trans
      ((hT ⟨γ • x, h2⟩ v).trans ?_)
    rw [hφΓ γ ⟨x, he⟩ ⟨γ • x, h2⟩ rfl, ← h'.smul_vectorPoint]
    exact congrArg (γ • ·) (hT ⟨x, he⟩ v).symm

end IsTwistedBundle

section Numerable

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {Γ : Type t} [Group Γ]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] {X B : Type t} [TopologicalSpace X] [MulAction K X] [MulAction Γ X]
  [TopologicalSpace B] [MulAction Γ B] [ContinuousSMul Γ B] {p : X → B} {V : Type}
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  {h : IsTwistedBundle (1 : Γ →* MulAut K) p} (ρ : Representation 𝕜 K V)
  (hρ : Continuous fun q : K × V => ρ q.1 q.2)

/-- **The vector bundle associated with a numerable `(Γ, K)`-bundle is numerable.** -/
theorem IsTwistedBundle.IsNumerable.vectorBundle (hn : h.IsNumerable) :
    (h.vectorBundle ρ hρ).IsNumerable := by
  let := h.action
  have hopen := h.principal.isOpenQuotientMap
  obtain ⟨J, U, H, f, s, hU, hH, hfc, hfe, hsU, hinv⟩ := h.isNumerable_iff_isFamilyNumerable.1 hn
  have hinl (k : K) (x : X) : (SemidirectProduct.inl k : K ⋊[(1 : Γ →* MulAut K)] Γ) • x = k • x :=
    h.action_inl k x
  have hinr (γ : Γ) (x : X) : (SemidirectProduct.inr γ : K ⋊[(1 : Γ →* MulAut K)] Γ) • x = γ • x :=
    h.action_inr γ x
  -- the open sets and the partition of unity on the base
  let W (j : J) : SubMulAction Γ B :=
    { carrier := p '' (U j)
      smul_mem' := by
        rintro γ _ ⟨x, hx, rfl⟩
        refine ⟨γ • x, ?_, h.proj_smul γ x⟩
        rw [← hinr]
        exact (U j).smul_mem _ hx }
  have hW (j : J) (x : X) : p x ∈ W j ↔ x ∈ U j := by
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    obtain ⟨k, rfl⟩ := h.principal.exists_smul_eq hyx
    rw [← hinl]
    exact (U j).smul_mem _ hy
  have hsf (j : J) : Function.FactorsThrough (s j) p := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := h.principal.exists_smul_eq hxy
    rw [← hinl, hinv]
  let P : C(X, B) := ⟨p, h.principal.continuous_proj⟩
  have hP : IsQuotientMap P := hopen.isQuotientMap
  let s' (j : J) : C(B, ℝ) := hP.lift (s j) (hsf j)
  have hs' (j : J) (x : X) : s' j (p x) = s j x :=
    ContinuousMap.congr_fun (hP.lift_comp (s j) (hsf j)) x
  let σ : PartitionOfUnity J B :=
    { toFun := s'
      locallyFinite' := fun b => by
        obtain ⟨x, rfl⟩ := h.principal.surjective b
        obtain ⟨N, hN, hfin⟩ := s.locallyFinite x
        refine ⟨p '' N, hopen.isOpenMap.image_mem_nhds hN, hfin.subset ?_⟩
        rintro j ⟨_, hj, y, hy, rfl⟩
        refine ⟨y, ?_, hy⟩
        change s j y ≠ 0
        rw [← hs']
        exact hj
      nonneg' := fun j b => by
        obtain ⟨x, rfl⟩ := h.principal.surjective b
        exact (s.nonneg j x).trans_eq (hs' j x).symm
      sum_eq_one' := fun b _ => by
        obtain ⟨x, rfl⟩ := h.principal.surjective b
        exact (finsum_congr fun j => hs' j x).trans (s.sum_eq_one (mem_univ x))
      sum_le_one' := fun b => by
        obtain ⟨x, rfl⟩ := h.principal.surjective b
        exact (finsum_congr fun j => hs' j x).trans_le (s.sum_le_one x) }
  refine ⟨J, W, σ, fun j => hopen.isOpenMap _ (hU j), fun j b hb => ?_, fun j γ b => ?_,
    fun j => ?_⟩
  · obtain ⟨x, rfl⟩ := h.principal.surjective b
    refine (hW j x).2 (hsU j ?_)
    change s j x ≠ 0
    rw [← hs']
    exact hb
  · obtain ⟨x, rfl⟩ := h.principal.surjective b
    change s' j (γ • p x) = s' j (p x)
    rw [← h.proj_smul, hs', hs', ← hinr, hinv]
  · obtain ⟨i, hi⟩ := hH j
    let := leftAction (1 : Γ →* MulAut K) ((K ⋊[(1 : Γ →* MulAut K)] Γ) ⧸ i.t.graph)
    let := rightAction (1 : Γ →* MulAut K) ((K ⋊[(1 : Γ →* MulAut K)] Γ) ⧸ i.t.graph)
    have hloc : IsTwistedBundle (1 : Γ →* MulAut K) i.t.proj := i.localObject.2
    have key : ∃ F : C(↥(p ⁻¹' (W j : Set B)), (K ⋊[(1 : Γ →* MulAut K)] Γ) ⧸ i.t.graph),
        ∀ (a : K ⋊[(1 : Γ →* MulAut K)] Γ) (z : ↥(p ⁻¹' (W j : Set B)))
          (hz : p (a • z.val) ∈ W j), F ⟨a • z.val, hz⟩ = a • F z := by
      rw [show i.t.graph = H j from hi]
      exact ⟨⟨fun x => f j ⟨x.1, (hW j x.1).1 x.2⟩,
        (hfc j).comp (continuous_subtype_val.subtype_mk _)⟩,
          fun a z _ => hfe j a ⟨z.1, (hW j z.1).1 z.2⟩⟩
    obtain ⟨F, hF⟩ := key
    obtain ⟨g, hg, hFg⟩ := h.exists_baseMap i.t (W j) F hF
    have hmap (a : K ⋊[(1 : Γ →* MulAut K)] Γ) (x y : {x : X // p x ∈ W j}) (hy : y.1 = a • x.1) :
        F y = a • F x := by
      obtain ⟨y, hy'⟩ := y
      obtain rfl : y = a • x.1 := hy
      exact hF a x hy'
    obtain ⟨T, -, hT, hTs⟩ := h.exists_vectorBundleMap hloc ρ hρ (W j) (hopen.isOpenMap _ (hU j)) F
      ⟨g, hg⟩ (fun k x y hy => hmap (SemidirectProduct.inl k) x y (hy.trans (hinl k _).symm))
      (fun γ x y hy => hmap (SemidirectProduct.inr γ) x y (hy.trans (hinr γ _).symm)) hFg
    let E := h.vectorBundle ρ hρ
    let r (e : (E.restrict (W j)).Total) : {e : E.Total // e.proj ∈ W j} :=
      ⟨E.inducedTo (subspaceInclusion (W j)) e, e.proj.2⟩
    refine ⟨i.Λ, i.closed, inferInstance, hloc.vectorBundle ρ hρ, ⟨g, hg⟩,
      ⟨isoInduced ⟨g, hg⟩ (fun e => T (r e)) ?_ (fun b => ?_) fun γ e => ?_⟩⟩
    · exact T.continuous.comp ((E.continuous_inducedTo _).subtype_mk _)
    · obtain ⟨L, hL⟩ := hT b
      obtain ⟨M, hM⟩ := E.linearEquivAt_inducedTo (subspaceInclusion (W j)) b
      refine ⟨M.trans L, fun v => ?_⟩
      exact (congrArg T (Subtype.ext (hM v))).trans (hL (M v))
    · exact hTs γ (r e) (r (γ • e)) (inducedTo_smul (subspaceInclusion (W j)) E γ e)

end Numerable

end TopComb
