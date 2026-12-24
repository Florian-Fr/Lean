/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.SmoothBundles.ExternalSum
public import TopComb.TransformationGroups.SmoothBundles.InvariantSplitting
public import TopComb.TransformationGroups.SmoothBundles.RepresentationClasses

/-!
# Splitting off the trivial representation in the fixed points of a classifying space

Let `Λ` be a closed normal subgroup of the compact Lie group `Γ` and `B_n = B(Γ, U(n))`. Let `τ` be
an `n`-dimensional complex representation of `Λ` with a `k`-dimensional space of fixed vectors,
`n = k + l`. The points of `B_n^Λ` over which the fibre of the universal bundle is isomorphic to a
`Γ`-conjugate of `τ` form a `Γ`-subspace `X_τ`. Following T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), p. 70, the splitting of the universal bundle over `X_τ` into the vectors fixed
by `Λ` and a complement gives a `Γ`-homotopy equivalence `X_τ ≃ Z × Y`
(`IsTwistedBundle.IsUniversal.nonempty_classSubspace_equiv_prod`). Here `Z ⊆ B_k^Λ` is the subspace
over which `Λ` acts trivially on the fibres, and `Y ⊆ B_l^Λ` belongs to the complements of the
trivial summand in the representations of the class of `τ`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle Matrix CategoryTheory

namespace TopComb

open LinearBundle TwistedBundle EquivariantVectorBundle

universe u t

/-! ### The fibres of the summands -/

section Fibers

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Λ : Subgroup Γ}
  [CompactSpace Λ] [Λ.Normal] {X : Type u} [TopologicalSpace X] [MulAction Γ X]
  [ContinuousSMul Γ X] {E : EquivariantVectorBundle.{u, t, 0, t} ℂ Γ X}
  {hX : ∀ (a : Λ) (x : X), Λ.subtype a • x = x}

theorem total_splitHom_splitIncl (s : Bool) (e : (splitPart E hX s).Total) :
    total (fixedSplitHom E hX s) (total (splitIncl E hX s) e) = total (splitIncl E hX s) e :=
  (Hom.toHom (fixedSplitHom E hX s)).total_rangeIncl
    (fiberMap_idempotent _ (splitHom_idempotent E hX s)) e

theorem total_splitIncl_splitProj (s : Bool) (e : E.Total) :
    total (splitIncl E hX s) (total (splitProj E hX s) e) = total (fixedSplitHom E hX s) e :=
  rfl

theorem injective_splitIncl (s : Bool) : Function.Injective (total (splitIncl E hX s)) :=
  (isEmbedding_rangeBundleIncl _ (splitHom_idempotent E hX s)).injective

theorem injective_fiberMap_splitIncl (s : Bool) (x : X) :
    Function.Injective (fiberMap (splitIncl E hX s) x) :=
  injective_fiberMap_rangeBundleIncl _ (splitHom_idempotent E hX s) x

/-- `Λ` acts trivially on the bundle of the fixed vectors. -/
theorem smul_splitPart_true (a : Λ) (e : (splitPart E hX true).Total) : (a : Γ) • e = e := by
  refine injective_splitIncl true ?_
  rw [total_smul]
  exact (splitHom_true_eq_self_iff _).1 (total_splitHom_splitIncl true e) a

/-- A fixed vector is in the image of the bundle of the fixed vectors. -/
theorem exists_splitIncl_true {x : X} {v : E.Fiber x}
    (h : ∀ a : Λ, (a : Γ) • (⟨x, v⟩ : E.Total) = ⟨x, v⟩) :
    ∃ w, fiberMap (splitIncl E hX true) x w = v :=
  ⟨fiberMap (splitProj E hX true) x v,
    TotalSpace.mk_injective (F := Unit) x ((splitHom_true_eq_self_iff ⟨x, v⟩).2 h)⟩

/-- The complement contains no fixed vectors except zero. -/
theorem eq_zero_of_smul_splitPart_false {x : X} {v : (splitPart E hX false).Fiber x}
    (h : ∀ a : Λ, (a : Γ) • (⟨x, v⟩ : (splitPart E hX false).Total) = ⟨x, v⟩) : v = 0 := by
  let w := fiberMap (splitIncl E hX false) x v
  have h1 : fiberMap (fixedSplitHom E hX true) x w = w := by
    refine TotalSpace.mk_injective (F := Unit) x ((splitHom_true_eq_self_iff ⟨x, w⟩).2 fun a => ?_)
    exact (total_smul (splitIncl E hX false) (a : Γ) ⟨x, v⟩).symm.trans (congrArg _ (h a))
  have h2 : fiberMap (fixedSplitHom E hX false) x w = w :=
    TotalSpace.mk_injective (F := Unit) x (total_splitHom_splitIncl false ⟨x, v⟩)
  rw [fiberMap_splitHom_false, h1, sub_self] at h2
  refine injective_fiberMap_splitIncl (hX := hX) false x ?_
  exact h2.symm.trans (map_zero _).symm

theorem fiberMap_splitProj_splitIncl (s s' : Bool) (x : X) (v : (splitPart E hX s').Fiber x) :
    fiberMap (splitProj E hX s) x (fiberMap (splitIncl E hX s') x v) =
      if h : s' = s then h ▸ v else 0 := by
  have hs (s) (v : (splitPart E hX s).Fiber x) : fiberMap (fixedSplitHom E hX s) x
      (fiberMap (splitIncl E hX s) x v) = fiberMap (splitIncl E hX s) x v :=
    TotalSpace.mk_injective (F := Unit) x (total_splitHom_splitIncl s ⟨x, v⟩)
  have h0 (v : (splitPart E hX false).Fiber x) : fiberMap (fixedSplitHom E hX true) x
      (fiberMap (splitIncl E hX false) x v) = 0 := by
    have h1 := hs false v
    rwa [fiberMap_splitHom_false, sub_eq_self] at h1
  have h1 (v : (splitPart E hX true).Fiber x) : fiberMap (fixedSplitHom E hX false) x
      (fiberMap (splitIncl E hX true) x v) = 0 := by
    rw [fiberMap_splitHom_false, hs, sub_self]
  refine injective_fiberMap_splitIncl (hX := hX) s x ?_
  change fiberMap (fixedSplitHom E hX s) x (fiberMap (splitIncl E hX s') x v) =
    fiberMap (splitIncl E hX s) x _
  cases s <;> cases s'
  · exact hs _ v
  · exact (h1 v).trans (map_zero _).symm
  · exact (h0 v).trans (map_zero _).symm
  · exact hs _ v

variable (E hX) in
/-- A fibre is the sum of the fibres of the two summands. -/
def splitFiberEquiv (x : X) : E.Fiber x ≃ₗ[ℂ]
    ((splitPart E hX true).Fiber x × (splitPart E hX false).Fiber x) :=
  LinearEquiv.ofLinearMap
    ((fiberMap (splitProj E hX true) x).prod (fiberMap (splitProj E hX false) x))
    ((fiberMap (splitIncl E hX true) x).coprod (fiberMap (splitIncl E hX false) x))
    (LinearMap.ext fun v => by
      refine Prod.ext ?_ ?_
      · change fiberMap (splitProj E hX true) x (fiberMap (splitIncl E hX true) x v.1 +
          fiberMap (splitIncl E hX false) x v.2) = v.1
        rw [map_add, fiberMap_splitProj_splitIncl, fiberMap_splitProj_splitIncl]
        simp
      · change fiberMap (splitProj E hX false) x (fiberMap (splitIncl E hX true) x v.1 +
          fiberMap (splitIncl E hX false) x v.2) = v.2
        rw [map_add, fiberMap_splitProj_splitIncl, fiberMap_splitProj_splitIncl]
        simp)
    (LinearMap.ext fun v => by
      change fiberMap (fixedSplitHom E hX true) x v + fiberMap (fixedSplitHom E hX false) x v = v
      rw [fiberMap_splitHom_false, add_sub_cancel])

theorem splitFiberEquiv_apply (x : X) (v : E.Fiber x) : splitFiberEquiv E hX x v =
    (fiberMap (splitProj E hX true) x v, fiberMap (splitProj E hX false) x v) :=
  rfl

omit [IsTopologicalGroup Γ] [CompactSpace ↥Λ] [Λ.Normal] [ContinuousSMul Γ X] in
/-- The projection to a summand is equivariant on the fibres. -/
theorem fiberMap_fiberRep {E' : EquivariantVectorBundle.{u, t, 0, t} ℂ Γ X} (f : E ⟶ E') (x : X)
    (a : Λ) (v : E.Fiber x) : fiberMap f x (E.fiberRep Λ.subtype x (hX · x) a v) =
      E'.fiberRep Λ.subtype x (hX · x) a (fiberMap f x v) := by
  refine TotalSpace.mk_injective (F := Unit) x ?_
  rw [mk_fiberRep]
  change total f ⟨x, _⟩ = _ • total f ⟨x, v⟩
  rw [mk_fiberRep, total_smul]

end Fibers

/-! ### Dimensions -/

section Dimensions

variable {K : Type*} [Group K] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

/-- Isomorphic representations have spaces of fixed vectors of the same dimension. -/
theorem finrank_invariants_eq_of_equiv {σ : Representation ℂ K V} {σ' : Representation ℂ K W}
    (e : σ.Equiv σ') : Module.finrank ℂ σ.invariants = Module.finrank ℂ σ'.invariants := by
  have he (a) (v : V) : e.toLinearEquiv (σ a v) = σ' a (e.toLinearEquiv v) :=
    LinearMap.congr_fun (e.isIntertwining' a) v
  have h : σ.invariants.map e.toLinearEquiv.toLinearMap = σ'.invariants := by
    ext w
    rw [Submodule.mem_map, Representation.mem_invariants]
    constructor
    · rintro ⟨v, hv, rfl⟩ a
      exact (he a v).symm.trans (congrArg _ ((Representation.mem_invariants _ _).1 hv a))
    · intro hw
      obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
      exact ⟨v, (Representation.mem_invariants _ _).2 fun a =>
        e.toLinearEquiv.injective ((he a v).trans (hw a)), rfl⟩
  rw [← h]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Λ : Subgroup Γ}
  [CompactSpace Λ] [Λ.Normal] {X : Type u} [TopologicalSpace X] [MulAction Γ X]
  [ContinuousSMul Γ X] {E : EquivariantVectorBundle.{u, t, 0, t} ℂ Γ X}
  {hX : ∀ (a : Λ) (x : X), Λ.subtype a • x = x} {τ : Representation ℂ Λ V}

/-- The fibres of the bundle of the fixed vectors, for a fibre in the class of `τ`. -/
theorem finrank_splitPart_true {x : X}
    (h : (conjugateClass τ).Mem (E.fiberRep Λ.subtype x (hX · x))) :
    Module.finrank ℂ ((splitPart E hX true).Fiber x) = Module.finrank ℂ τ.invariants := by
  obtain ⟨γ, ⟨e⟩⟩ := h
  rw [← invariants_conjRep τ γ, ← finrank_invariants_eq_of_equiv e,
    ← LinearMap.finrank_range_of_inj (injective_fiberMap_splitIncl (hX := hX) true x)]
  refine congrArg (fun S : Submodule ℂ (E.Fiber x) => Module.finrank ℂ S) ?_
  ext v
  have h1 : v ∈ (E.fiberRep Λ.subtype x (hX · x)).invariants ↔
      ∀ a : Λ, (a : Γ) • (⟨x, v⟩ : E.Total) = ⟨x, v⟩ := by
    rw [Representation.mem_invariants]
    refine forall_congr' fun a => ?_
    rw [← show _ = (a : Γ) • (⟨x, v⟩ : E.Total) from E.mk_fiberRep Λ.subtype x (hX · x) a v]
    exact ⟨congrArg _, fun h => TotalSpace.mk_injective (F := Unit) x h⟩
  rw [h1]
  constructor
  · rintro ⟨w, rfl⟩ a
    exact (total_smul (splitIncl E hX true) (a : Γ) ⟨x, w⟩).symm.trans
      (congrArg _ (smul_splitPart_true a ⟨x, w⟩))
  · exact fun h => exists_splitIncl_true h

theorem finrank_splitPart_add (x : X) : Module.finrank ℂ ((splitPart E hX true).Fiber x) +
    Module.finrank ℂ ((splitPart E hX false).Fiber x) = Module.finrank ℂ (E.Fiber x) := by
  rw [(splitFiberEquiv E hX x).finrank_eq, Module.finrank_prod]

/-- The fibres of the bundle of the fixed vectors are trivial representations. -/
theorem trivialClass_splitPart_true (x : X) :
    (trivialClass Λ).Mem ((splitPart E hX true).fiberRep Λ.subtype x (hX · x)) := fun a =>
  LinearMap.ext fun v => TotalSpace.mk_injective (F := Unit) x
    ((mk_fiberRep _ _ _ _ a v).trans (smul_splitPart_true a ⟨x, v⟩))

/-- The fibres of the complement, for a fibre in the class of `τ`. -/
theorem complementClass_splitPart_false {k : ℕ} (hk : Module.finrank ℂ τ.invariants = k) {x : X}
    (h : (conjugateClass τ).Mem (E.fiberRep Λ.subtype x (hX · x))) :
    (complementClass k τ).Mem ((splitPart E hX false).fiberRep Λ.subtype x (hX · x)) := by
  constructor
  · refine (Submodule.eq_bot_iff _).2 fun v hv => eq_zero_of_smul_splitPart_false fun a => ?_
    refine (mk_fiberRep _ Λ.subtype x (hX · x) a v).symm.trans ?_
    exact congrArg _ ((Representation.mem_invariants _ _).1 hv a)
  · have h1 := finrank_splitPart_true h
    obtain ⟨γ, ⟨e⟩⟩ := h
    let i : (Fin k → ℂ) ≃ₗ[ℂ] (splitPart E hX true).Fiber x :=
      LinearEquiv.ofFinrankEq _ _ (by rw [h1, hk, Module.finrank_fin_fun])
    refine ⟨γ, ⟨Representation.Equiv.trans (.symm (.mk ((splitFiberEquiv E hX x).trans
      (i.symm.prodCongr (LinearEquiv.refl ℂ _))) fun a => LinearMap.ext fun v => ?_)) e⟩⟩
    refine Prod.ext (congrArg i.symm ?_) (fiberMap_fiberRep (hX := hX) (splitProj E hX false) x a v)
    refine (fiberMap_fiberRep (hX := hX) (splitProj E hX true) x a v).trans ?_
    rw [trivialClass_splitPart_true]
    rfl

end Dimensions

/-! ### Bundle maps to an external sum -/

section External

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Λ : Subgroup Γ}
  [CompactSpace Λ] [Λ.Normal] {C : Type t} [TopologicalSpace C] [MulAction Γ C]
  [ContinuousSMul Γ C] {F : EquivariantVectorBundle.{t, t, 0, t} ℂ Γ C}
  {hC : ∀ (a : Λ) (c : C), Λ.subtype a • c = c} {B₁ B₂ : Type t} [TopologicalSpace B₁]
  [TopologicalSpace B₂] [MulAction Γ B₁] [MulAction Γ B₂]
  {E₁ : EquivariantVectorBundle.{t, t, 0, t} ℂ Γ B₁}
  {E₂ : EquivariantVectorBundle.{t, t, 0, t} ℂ Γ B₂}
  {Q : EquivariantVectorBundle.{t, t, 0, t} ℂ Γ (B₁ × B₂)} (Θ : Q.Total ≃ₜ E₁.Total × E₂.Total)
  (hΘ : ∀ (γ : Γ) e, Θ (γ • e) = γ • Θ e)
  (hL : ∀ b, ∃ L : Q.Fiber b ≃ₗ[ℂ] E₁.Fiber b.1 × E₂.Fiber b.2,
    ∀ v, Θ ⟨b, v⟩ = (⟨b.1, (L v).1⟩, ⟨b.2, (L v).2⟩))

/-- The first component of a `Γ`-map to a product. -/
def equivariantFst (f : EquivariantMap Γ C (B₁ × B₂)) : EquivariantMap Γ C B₁ :=
  ⟨⟨fun c => (f c).1, continuous_fst.comp f.continuous⟩, fun γ c =>
    congrArg Prod.fst (f.map_smul γ c)⟩

/-- The second component of a `Γ`-map to a product. -/
def equivariantSnd (f : EquivariantMap Γ C (B₁ × B₂)) : EquivariantMap Γ C B₂ :=
  ⟨⟨fun c => (f c).2, continuous_snd.comp f.continuous⟩, fun γ c =>
    congrArg Prod.snd (f.map_smul γ c)⟩

/-- The `Γ`-map to a product with given components. -/
def equivariantPair (f₁ : EquivariantMap Γ C B₁) (f₂ : EquivariantMap Γ C B₂) :
    EquivariantMap Γ C (B₁ × B₂) :=
  ⟨⟨fun c => (f₁ c, f₂ c), f₁.continuous.prodMk f₂.continuous⟩, fun γ c =>
    Prod.ext (f₁.map_smul γ c) (f₂.map_smul γ c)⟩

include hΘ hL

/-- Bundle maps of the two summands of `F` define a bundle map of `F` to the external sum. -/
theorem exists_isBundleMap_externalSum {f₁ : EquivariantMap Γ C B₁} {f₂ : EquivariantMap Γ C B₂}
    {S₁ : (splitPart F hC true).Total → E₁.Total} {S₂ : (splitPart F hC false).Total → E₂.Total}
    (h₁ : IsBundleMap S₁ f₁) (h₂ : IsBundleMap S₂ f₂) :
    ∃ T : F.Total → Q.Total, IsBundleMap T (equivariantPair f₁ f₂) := by
  let R (e : F.Total) : E₁.Total × E₂.Total :=
    (S₁ (total (splitProj F hC true) e), S₂ (total (splitProj F hC false) e))
  refine ⟨fun e => Θ.symm (R e), ⟨?_, fun c => ?_, fun γ e => Θ.injective ?_⟩⟩
  · exact Θ.symm.continuous.comp ((h₁.continuous.comp (continuous_total _)).prodMk
      (h₂.continuous.comp (continuous_total _)))
  · obtain ⟨L₁, hL₁⟩ := h₁.linearEquivAt c
    obtain ⟨L₂, hL₂⟩ := h₂.linearEquivAt c
    obtain ⟨M, hM⟩ := hL (f₁ c, f₂ c)
    refine ⟨((splitFiberEquiv F hC c).trans (L₁.prodCongr L₂)).trans M.symm, fun v => ?_⟩
    refine Θ.injective ((Θ.apply_symm_apply _).trans (Eq.trans ?_ (hM _).symm))
    refine Eq.trans (b := ((⟨f₁ c, L₁ (fiberMap (splitProj F hC true) c v)⟩,
      ⟨f₂ c, L₂ (fiberMap (splitProj F hC false) c v)⟩) : E₁.Total × E₂.Total))
      (Prod.ext (hL₁ _) (hL₂ _)) ?_
    change _ = ((⟨f₁ c, (M (M.symm _)).1⟩, ⟨f₂ c, (M (M.symm _)).2⟩) : E₁.Total × E₂.Total)
    rw [M.apply_symm_apply]
    rfl
  · rw [hΘ, Θ.apply_symm_apply, Θ.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · exact (congrArg S₁ (total_smul _ γ e)).trans (h₁.map_smul γ _)
    · exact (congrArg S₂ (total_smul _ γ e)).trans (h₂.map_smul γ _)

/-- Let `T` be a bundle map of `F` to the external sum of `E₁` and `E₂`, over points for which
`Λ` acts trivially on the fibres of `E₁` and without fixed vectors on the fibres of `E₂`. Then `T`
consists of bundle maps of the two summands of `F` to `E₁` and `E₂`. -/
theorem IsBundleMap.exists_components {T : F.Total → Q.Total} {f : EquivariantMap Γ C (B₁ × B₂)}
    (hT : IsBundleMap T f)
    (h₁ : ∀ c (a : Λ) (v : E₁.Fiber (f c).1), (a : Γ) • (⟨_, v⟩ : E₁.Total) = ⟨_, v⟩)
    (h₂ : ∀ c (v : E₂.Fiber (f c).2), (∀ a : Λ, (a : Γ) • (⟨_, v⟩ : E₂.Total) = ⟨_, v⟩) → v = 0) :
    (∃ S : (splitPart F hC true).Total → E₁.Total, IsBundleMap S (equivariantFst f)) ∧
      ∃ S : (splitPart F hC false).Total → E₂.Total, IsBundleMap S (equivariantSnd f) := by
  have key (c : C) : ∃ N : F.Fiber c ≃ₗ[ℂ] E₁.Fiber (f c).1 × E₂.Fiber (f c).2,
      (∀ v, Θ (T ⟨c, v⟩) = (⟨(f c).1, (N v).1⟩, ⟨(f c).2, (N v).2⟩)) ∧
      ∀ v, (∀ a : Λ, (a : Γ) • (⟨c, v⟩ : F.Total) = ⟨c, v⟩) ↔ (N v).2 = 0 := by
    obtain ⟨L, hL'⟩ := hT.linearEquivAt c
    obtain ⟨M, hM⟩ := hL (f c)
    have hN (v) : Θ (T ⟨c, v⟩) = (⟨(f c).1, (M (L v)).1⟩, ⟨(f c).2, (M (L v)).2⟩) := by
      rw [hL', hM]
    refine ⟨L.trans M, hN, fun v => ⟨fun h => h₂ c _ fun a => ?_, fun h a => ?_⟩⟩
    · have h3 := congrArg (fun e => (Θ (T e)).2) (h a)
      beta_reduce at h3
      rw [hT.map_smul, hΘ, hN] at h3
      exact h3
    · have h3 := F.mk_fiberRep Λ.subtype c (hC · c) a v
      refine h3.symm.trans (congrArg (TotalSpace.mk c) ((L.trans M).injective ?_))
      have h4 := congrArg (fun e => Θ (T e)) h3
      beta_reduce at h4
      rw [show Λ.subtype a • (⟨c, v⟩ : F.Total) = (a : Γ) • ⟨c, v⟩ from rfl, hT.map_smul, hΘ, hN,
        hN] at h4
      have h5 := congrArg Prod.fst h4
      have h6 := congrArg Prod.snd h4
      have h0 : (M (L v)).2 = 0 := h
      refine Prod.ext ?_ ?_
      · exact TotalSpace.mk_injective (F := Unit) (f c).1 (h5.trans (h₁ c a _))
      · refine TotalSpace.mk_injective (F := Unit) (f c).2 (h6.trans ?_)
        change (a : Γ) • (⟨(f c).2, (M (L v)).2⟩ : E₂.Total) = ⟨(f c).2, (M (L v)).2⟩
        rw [h0, ← show _ = (a : Γ) • (⟨(f c).2, 0⟩ : E₂.Total) from
          E₂.mk_fiberRep Λ.subtype (f c).2 (fun a => ?_) a 0, map_zero]
        exact (congrArg Prod.snd (f.map_smul (Λ.subtype a) c)).symm.trans (by rw [hC])
  constructor
  · refine ⟨fun e => (Θ (T (total (splitIncl F hC true) e))).1, ⟨?_, fun c => ?_, fun γ e => ?_⟩⟩
    · exact continuous_fst.comp (Θ.continuous.comp (hT.continuous.comp (continuous_total _)))
    · obtain ⟨N, hN, hfix⟩ := key c
      let A : (splitPart F hC true).Fiber c →ₗ[ℂ] E₁.Fiber (f c).1 :=
        (LinearMap.fst ℂ _ _).comp (N.toLinearMap.comp (fiberMap (splitIncl F hC true) c))
      have h0 (w) : (N (fiberMap (splitIncl F hC true) c w)).2 = 0 := (hfix _).1 fun a =>
        (total_smul (splitIncl F hC true) (a : Γ) ⟨c, w⟩).symm.trans
          (congrArg _ (smul_splitPart_true a ⟨c, w⟩))
      refine ⟨.ofBijective A ⟨fun w w' hw => ?_, fun z => ?_⟩, fun v => congrArg Prod.fst (hN _)⟩
      · refine injective_fiberMap_splitIncl (hX := hC) true c (N.injective ?_)
        exact Prod.ext hw ((h0 w).trans (h0 w').symm)
      · have h3 : (N (N.symm (z, 0))).2 = 0 := by rw [N.apply_symm_apply]
        obtain ⟨w, hw⟩ := exists_splitIncl_true (hX := hC) ((hfix _).2 h3)
        refine ⟨w, ?_⟩
        change (N (fiberMap (splitIncl F hC true) c w)).1 = z
        rw [hw, N.apply_symm_apply]
    · rw [total_smul, hT.map_smul, hΘ]
      rfl
  · refine ⟨fun e => (Θ (T (total (splitIncl F hC false) e))).2, ⟨?_, fun c => ?_, fun γ e => ?_⟩⟩
    · exact continuous_snd.comp (Θ.continuous.comp (hT.continuous.comp (continuous_total _)))
    · obtain ⟨N, hN, hfix⟩ := key c
      let A : (splitPart F hC false).Fiber c →ₗ[ℂ] E₂.Fiber (f c).2 :=
        (LinearMap.snd ℂ _ _).comp (N.toLinearMap.comp (fiberMap (splitIncl F hC false) c))
      have h0 (w) : (N (fiberMap (splitIncl F hC true) c w)).2 = 0 := (hfix _).1 fun a =>
        (total_smul (splitIncl F hC true) (a : Γ) ⟨c, w⟩).symm.trans
          (congrArg _ (smul_splitPart_true a ⟨c, w⟩))
      refine ⟨.ofBijective A ⟨?_, fun z => ?_⟩, fun v => congrArg Prod.snd (hN _)⟩
      · refine (injective_iff_map_eq_zero A).2 fun w hw => ?_
        refine eq_zero_of_smul_splitPart_false (hX := hC) fun a => injective_splitIncl false ?_
        exact (total_smul (splitIncl F hC false) (a : Γ) ⟨c, w⟩).trans ((hfix _).2 hw a)
      · let v := splitFiberEquiv F hC c (N.symm (0, z))
        have h3 : fiberMap (splitIncl F hC true) c v.1 + fiberMap (splitIncl F hC false) c v.2 =
            N.symm (0, z) := (splitFiberEquiv F hC c).symm_apply_apply _
        refine ⟨v.2, ?_⟩
        have h4 := congrArg (fun v => (N v).2) h3
        beta_reduce at h4
        rw [map_add, N.apply_symm_apply, Prod.snd_add, h0, zero_add] at h4
        exact h4
    · rw [total_smul, hT.map_smul, hΘ]
      rfl

end External

/-! ### The homotopy equivalence -/

namespace IsTwistedBundle.IsUniversal

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {Λ : Subgroup Γ} [Λ.Normal] {n k l : ℕ} {X B X₁ B₁ X₂ B₂ : Type t} [TopologicalSpace X]
  [MulAction (unitaryGroup (Fin n) ℂ) X] [MulAction Γ X] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousSMul Γ B] {p : X → B}
  {h : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin n) ℂ)) p} [TopologicalSpace X₁]
  [MulAction (unitaryGroup (Fin k) ℂ) X₁] [MulAction Γ X₁] [TopologicalSpace B₁] [MulAction Γ B₁]
  [ContinuousSMul Γ B₁] {p₁ : X₁ → B₁}
  {h₁ : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin k) ℂ)) p₁} [TopologicalSpace X₂]
  [MulAction (unitaryGroup (Fin l) ℂ) X₂] [MulAction Γ X₂] [TopologicalSpace B₂] [MulAction Γ B₂]
  [ContinuousSMul Γ B₂] {p₂ : X₂ → B₂}
  {h₂ : IsTwistedBundle (1 : Γ →* MulAut (unitaryGroup (Fin l) ℂ)) p₂}

/-- **The splitting of the fixed point set of a classifying space** (compare tom Dieck,
*Transformation Groups*, p. 70). Let `X → B`, `X₁ → B₁`, `X₂ → B₂` be universal `(Γ, U(n))`-,
`(Γ, U(k))`- and `(Γ, U(l))`-bundles, `Λ` a closed normal subgroup of `Γ`, and `τ` an
`n`-dimensional representation of `Λ` with a `k`-dimensional space of fixed vectors, `k + l = n`.
The subspace of `B^Λ` which belongs to the `Γ`-conjugates of `τ` is `Γ`-homotopy equivalent to the
product of the subspace of `B₁^Λ` over which `Λ` acts trivially on the fibres and the subspace of
`B₂^Λ` which belongs to the complements of the trivial summand. -/
theorem nonempty_classSubspace_equiv_prod (hu : h.IsUniversal) (hu₁ : h₁.IsUniversal)
    (hu₂ : h₂.IsUniversal) (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hΛ : IsClosed (Λ : Set Γ)) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ Λ V) (hk : Module.finrank ℂ τ.invariants = k) (hkl : k + l = n) :
    Nonempty (EquivariantHomotopyEquiv Γ (classSubspace h.unitaryBundle (conjugateClass τ))
      (classSubspace h₁.unitaryBundle (trivialClass Λ) ×
        classSubspace h₂.unitaryBundle (complementClass k τ))) := by
  have : T2Space Γ := hΓ.1
  have : CompactSpace Λ := isCompact_iff_compactSpace.1 hΛ.isCompact
  let S := classSubspace h.unitaryBundle (conjugateClass τ)
  let Z := classSubspace h₁.unitaryBundle (trivialClass Λ)
  let Y := classSubspace h₂.unitaryBundle (complementClass k τ)
  have hS (a : Λ) (x : S) : Λ.subtype a • x = x := subtype_smul_classSubspace a x
  have hZY (a : Λ) (x : Z × Y) : Λ.subtype a • x = x :=
    Prod.ext (subtype_smul_classSubspace a x.1) (subtype_smul_classSubspace a x.2)
  obtain ⟨Q, Θ, hQ, hΘ, hL⟩ := hu₁.isNumerable.exists_externalSum hΓ hu₂.isNumerable
  let j : EquivariantMap Γ (Z × Y) (B₁ × B₂) :=
    ⟨⟨fun x => (x.1, x.2), (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩, fun _ _ => rfl⟩
  let P := h.unitaryBundle.restrict S
  let R := Q.induced j
  have hP : P.IsNumerable := (hu.isNumerable.vectorBundle _ _).induced _
  have hR : R.IsNumerable := hQ.induced _
  -- the fibres of `P`
  have hPτ (x : S) : (conjugateClass τ).Mem (P.fiberRep Λ.subtype x (hS · x)) := by
    obtain ⟨e⟩ := (isBundleMap_inducedTo (E' := h.unitaryBundle)
      (subspaceInclusion S)).nonempty_fiberRep_equiv (hS · x) x.2.choose
    exact (conjugateClass τ).of_equiv ⟨e.symm⟩ x.2.choose_spec
  have hPk (x) : Module.finrank ℂ ((splitPart P hS true).Fiber x) = k :=
    (finrank_splitPart_true (hPτ x)).trans hk
  have hPl (x) : Module.finrank ℂ ((splitPart P hS false).Fiber x) = l := by
    have h3 := finrank_splitPart_add (E := P) (hX := hS) x
    obtain ⟨L, -⟩ := h.unitaryBundle.linearEquivAt_inducedTo (subspaceInclusion S) x
    rw [hPk, L.finrank_eq, h.finrank_unitaryBundle] at h3
    omega
  -- the fibres of `R`
  have hZ (z : Z) (a : Λ) (v : h₁.unitaryBundle.Fiber z) :
      (a : Γ) • (⟨z, v⟩ : h₁.unitaryBundle.Total) = ⟨z, v⟩ := by
    refine (h₁.unitaryBundle.mk_fiberRep Λ.subtype _ z.2.choose a v).symm.trans ?_
    rw [z.2.choose_spec]
    rfl
  have hY (y : Y) (v : h₂.unitaryBundle.Fiber y)
      (hv : ∀ a : Λ, (a : Γ) • (⟨y, v⟩ : h₂.unitaryBundle.Total) = ⟨y, v⟩) : v = 0 := by
    have h3 := y.2.choose_spec.1
    refine (Submodule.eq_bot_iff _).1 h3 v ((Representation.mem_invariants _ _).2 fun a => ?_)
    exact TotalSpace.mk_injective (F := Unit) _ ((mk_fiberRep ..).trans (hv a))
  have hRn (x) : Module.finrank ℂ (R.Fiber x) = n := by
    obtain ⟨L, -⟩ := Q.linearEquivAt_inducedTo j x
    obtain ⟨M, -⟩ := hL (j x)
    rw [(L.trans M).finrank_eq, Module.finrank_prod, h₁.finrank_unitaryBundle,
      h₂.finrank_unitaryBundle, hkl]
  have hRτ (x : Z × Y) : (conjugateClass τ).Mem (R.fiberRep Λ.subtype x (hZY · x)) := by
    obtain ⟨L, hL₀⟩ := Q.linearEquivAt_inducedTo j x
    obtain ⟨M, hM⟩ := hL (j x)
    have hN (v) : Θ (Q.inducedTo j ⟨x, v⟩) = (⟨x.1, (M (L v)).1⟩, ⟨x.2, (M (L v)).2⟩) :=
      (congrArg Θ (hL₀ v)).trans (hM _)
    obtain ⟨-, γ, ⟨e⟩⟩ := x.2.2.choose_spec
    let i : h₁.unitaryBundle.Fiber x.1 ≃ₗ[ℂ] (Fin k → ℂ) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [h₁.finrank_unitaryBundle, Module.finrank_fin_fun])
    refine ⟨γ, ⟨.trans (.mk ((L.trans M).trans (i.prodCongr (LinearEquiv.refl ℂ _)))
      fun a => LinearMap.ext fun v => ?_) e⟩⟩
    have h3 := hN (R.fiberRep Λ.subtype x (hZY · x) a v)
    rw [mk_fiberRep, show Q.inducedTo j (Λ.subtype a • ⟨x, v⟩) = _ from inducedTo_smul .., hΘ,
      hN] at h3
    refine Prod.ext (congrArg i ?_) ?_
    · refine TotalSpace.mk_injective (F := Unit) (x.1 : B₁) ?_
      exact (congrArg Prod.fst h3).symm.trans (hZ x.1 a _)
    · refine TotalSpace.mk_injective (F := Unit) (x.2 : B₂) ?_
      exact (congrArg Prod.snd h3).symm.trans (mk_fiberRep ..).symm
  -- the map `S → Z × Y`
  obtain ⟨f₁, S₁, hS₁⟩ := hu₁.exists_isBundleMap hΓ (hP.splitPart (hX := hS) true) hPk
  obtain ⟨f₂, S₂, hS₂⟩ := hu₂.exists_isBundleMap hΓ (hP.splitPart (hX := hS) false) hPl
  obtain ⟨f₁', hf₁⟩ := hS₁.exists_lift_classSubspace hS trivialClass_splitPart_true
  obtain ⟨f₂', hf₂⟩ := hS₂.exists_lift_classSubspace hS
    fun x => complementClass_splitPart_false hk (hPτ x)
  let f : EquivariantMap Γ S (Z × Y) := equivariantPair f₁' f₂'
  obtain ⟨T, hT⟩ := exists_isBundleMap_externalSum Θ hΘ hL hS₁ hS₂
  have hT' : IsBundleMap T (j.comp f) := by
    convert hT using 1
    refine DFunLike.ext _ _ fun x => ?_
    change ((f₁' x : B₁), (f₂' x : B₂)) = (f₁ x, f₂ x)
    rw [hf₁, hf₂]
  obtain ⟨T₁, hT₁, -⟩ := hT'.exists_factor
  -- the map `Z × Y → S`
  obtain ⟨g₀, U, hU⟩ := hu.exists_isBundleMap hΓ hR hRn
  obtain ⟨g, hg⟩ := hU.exists_lift_classSubspace hZY hRτ
  have hU' : IsBundleMap U ((subspaceInclusion S).comp g) := by
    convert hU using 1
    exact DFunLike.ext _ _ fun x => hg x
  obtain ⟨U₁, hU₁, -⟩ := hU'.exists_factor
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · exact hu.homotopic_classSubspace hΓ hΛ hS hP (hU'.comp hT₁)
      (isBundleMap_inducedTo (E' := h.unitaryBundle) (subspaceInclusion S))
  · have h3 := (hT'.comp hU₁).exists_components (hC := hZY) Θ hΘ hL
      (fun c a v => hZ ((f.comp g) c).1 a v) fun c v hv => hY ((f.comp g) c).2 v hv
    have h4 := (isBundleMap_inducedTo (E' := Q) j).exists_components (hC := hZY) Θ hΘ hL
      (fun c a v => hZ c.1 a v) fun c v hv => hY c.2 v hv
    obtain ⟨⟨W₁, hW₁⟩, W₂, hW₂⟩ := h3
    obtain ⟨⟨W₁', hW₁'⟩, W₂', hW₂'⟩ := h4
    obtain ⟨H₁⟩ := hu₁.homotopic_classSubspace hΓ hΛ hZY (hR.splitPart (hX := hZY) true)
      (f₀ := equivariantFst (f.comp g)) (f₁ := equivariantFst (.id Γ (Z × Y))) hW₁ hW₁'
    obtain ⟨H₂⟩ := hu₂.homotopic_classSubspace hΓ hΛ hZY (hR.splitPart (hX := hZY) false)
      (f₀ := equivariantSnd (f.comp g)) (f₁ := equivariantSnd (.id Γ (Z × Y))) hW₂ hW₂'
    exact ⟨⟨H₁.toHomotopy.prodMk H₂.toHomotopy, fun t γ c =>
      Prod.ext (H₁.prop' t γ c) (H₂.prop' t γ c)⟩⟩

end IsTwistedBundle.IsUniversal

end TopComb
