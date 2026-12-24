/-
Copyright (c) 2026 TopComb contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TopComb.TransformationGroups.SmoothBundles.ClassifyingFixedPoints
public import TopComb.TransformationGroups.VectorBundleSum.FixedPoints

/-!
# Bundles over spaces with trivial action of a normal subgroup

Let `Λ` be a closed normal subgroup of the compact group `Γ` and `E` a complex `Γ`-vector bundle
over a `Γ`-space on which `Λ` acts trivially. Then `E` is the Whitney sum of the bundle of the
vectors fixed by `Λ` and a complementary `Γ`-vector bundle (T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, p. 70). Both summands are written as `splitPart E hX s`, `s : Bool`, the image of
the idempotent `fixedSplitHom E hX s`.

* `IsBundleMap.exists_splitPart`: a bundle map induces bundle maps of the summands;
* `IsNumerable.splitPart`: the summands of a numerable bundle are numerable.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Bundle CategoryTheory

namespace TopComb

open LinearBundle EquivariantVectorBundle

universe u u' v v' t

/-! ### Images of idempotents and bundle maps -/

section Range

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] {X : Type u} [TopologicalSpace X]
  [MulAction Γ X] {X' : Type u'} [TopologicalSpace X'] [MulAction Γ X']
  {E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X}
  {E' : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ X'}

/-- A bundle map which is compatible with idempotents of the bundles induces a bundle map of the
images of the idempotents. -/
theorem IsBundleMap.exists_rangeBundle {T : E.Total → E'.Total} {f : EquivariantMap Γ X X'}
    (hT : IsBundleMap T f) {e : E ⟶ E} (he : e ≫ e = e) {e' : E' ⟶ E'} (he' : e' ≫ e' = e')
    (hc : ∀ x, T (total e x) = total e' (T x)) :
    ∃ T' : (rangeBundle e he).Total → (rangeBundle e' he').Total, IsBundleMap T' f ∧
      ∀ x, total (rangeBundleIncl e' he') (T' x) = T (total (rangeBundleIncl e he) x) := by
  have h1 (x) : total e (total (rangeBundleIncl e he) x) = total (rangeBundleIncl e he) x :=
    (Hom.toHom e).total_rangeIncl (fiberMap_idempotent e he) x
  have h1' (x) : total e' (total (rangeBundleIncl e' he') x) = total (rangeBundleIncl e' he') x :=
    (Hom.toHom e').total_rangeIncl (fiberMap_idempotent e' he') x
  let T' (x : (rangeBundle e he).Total) : (rangeBundle e' he').Total :=
    total (rangeBundleRestrict e' he') (T (total (rangeBundleIncl e he) x))
  have hT' (x) : total (rangeBundleIncl e' he') (T' x) = T (total (rangeBundleIncl e he) x) := by
    change total e' _ = _
    rw [← hc, h1]
  refine ⟨T', ⟨?_, fun x => ?_, fun γ x => ?_⟩, hT'⟩
  · exact (continuous_total _).comp (hT.continuous.comp (continuous_total _))
  · obtain ⟨L, hL⟩ := hT.linearEquivAt x
    let M : (rangeBundle e he).Fiber x →ₗ[ℂ] (rangeBundle e' he').Fiber (f x) :=
      (fiberMap (rangeBundleRestrict e' he') (f x)).comp
        (L.toLinearMap.comp (fiberMap (rangeBundleIncl e he) x))
    have hM (v) : T' ⟨x, v⟩ = ⟨f x, M v⟩ := congrArg (total (rangeBundleRestrict e' he')) (hL _)
    have hinj : Function.Injective M := by
      intro v w hvw
      have h2 : T' ⟨x, v⟩ = T' ⟨x, w⟩ := by rw [hM, hM, hvw]
      have h3 := (hT' _).symm.trans ((congrArg _ h2).trans (hT' _))
      have h4 := TotalSpace.mk_injective (F := Unit) (f x) ((hL _).symm.trans (h3.trans (hL _)))
      exact injective_fiberMap_rangeBundleIncl e he x (L.injective h4)
    have hsurj : Function.Surjective M := by
      intro w
      let v := L.symm (fiberMap (rangeBundleIncl e' he') (f x) w)
      refine ⟨fiberMap (rangeBundleRestrict e he) x v, TotalSpace.mk_injective (F := Unit) (f x) ?_⟩
      refine (hM _).symm.trans ((isEmbedding_rangeBundleIncl e' he').injective ?_)
      refine (hT' _).trans ?_
      change T (total e ⟨x, v⟩) = _
      rw [hc, hL, L.apply_symm_apply]
      exact h1' ⟨f x, w⟩
    exact ⟨.ofBijective M ⟨hinj, hsurj⟩, hM⟩
  · refine (isEmbedding_rangeBundleIncl e' he').injective ?_
    rw [hT', total_smul, hT.map_smul, total_smul, hT']

end Range

/-! ### The splitting -/

section Split

variable {Γ : Type t} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Λ : Subgroup Γ}
  [CompactSpace Λ] [hΛn : Λ.Normal]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Λ] in
theorem exists_subtype_conj (g : Γ) (a : Λ) : ∃ a' : Λ, Λ.subtype a' = g * Λ.subtype a * g⁻¹ :=
  ⟨⟨_, hΛn.conj_mem a a.2 g⟩, rfl⟩

variable {X : Type u} [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X]
  (E : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X) (hX : ∀ (a : Λ) (x : X), Λ.subtype a • x = x)

/-- The projection of `E` to the vectors fixed by `Λ` (`s = true`) or to the complement
(`s = false`). -/
def fixedSplitHom (s : Bool) : E ⟶ E :=
  cond s (E.invariantHom continuous_subtype_val hX exists_subtype_conj)
    (subHom (𝟙 E) (E.invariantHom continuous_subtype_val hX exists_subtype_conj))

theorem splitHom_idempotent (s : Bool) :
    fixedSplitHom E hX s ≫ fixedSplitHom E hX s = fixedSplitHom E hX s := by
  have h := E.invariantHom_idempotent continuous_subtype_val hX exists_subtype_conj
  cases s
  · exact subHom_idempotent _ h
  · exact h

/-- **The summands**: `splitPart E hX true` is the bundle of the vectors fixed by `Λ`, and
`splitPart E hX false` is its complement. -/
def splitPart (s : Bool) : EquivariantVectorBundle.{u, v, 0, t} ℂ Γ X :=
  rangeBundle (fixedSplitHom E hX s) (splitHom_idempotent E hX s)

/-- The inclusion of a summand. -/
def splitIncl (s : Bool) : splitPart E hX s ⟶ E :=
  rangeBundleIncl _ _

/-- The projection to a summand. -/
def splitProj (s : Bool) : E ⟶ splitPart E hX s :=
  rangeBundleRestrict _ _

variable {E hX}

theorem fiberMap_splitHom_true (x : X) (v : E.Fiber x) :
    fiberMap (fixedSplitHom E hX true) x v = Representation.invariantProjection
      (E.fiberRep Λ.subtype x (hX · x))
      (E.continuous_dual_fiberRep continuous_subtype_val hX x) v :=
  TotalSpace.mk_injective (F := Unit) x
    (total_invariantHom E continuous_subtype_val hX exists_subtype_conj ⟨x, v⟩)

theorem fiberMap_splitHom_false (x : X) (v : E.Fiber x) :
    fiberMap (fixedSplitHom E hX false) x v = v - fiberMap (fixedSplitHom E hX true) x v := by
  refine (fiberMap_subHom ..).trans ?_
  rw [fiberMap_id]
  rfl

theorem splitHom_true_eq_self_iff (e : E.Total) :
    total (fixedSplitHom E hX true) e = e ↔ ∀ a : Λ, (a : Γ) • e = e := by
  rw [show total (fixedSplitHom E hX true) e = E.invariantTotal continuous_subtype_val hX e from
    total_invariantHom E continuous_subtype_val hX exists_subtype_conj e]
  exact E.invariantTotal_eq_self_iff continuous_subtype_val hX e

variable {X' : Type u'} [TopologicalSpace X'] [MulAction Γ X'] [ContinuousSMul Γ X']
  {E' : EquivariantVectorBundle.{u', v', 0, t} ℂ Γ X'}
  {hX' : ∀ (a : Λ) (x : X'), Λ.subtype a • x = x}

/-- Bundle maps are compatible with the splitting. -/
theorem IsBundleMap.total_splitHom {T : E.Total → E'.Total} {f : EquivariantMap Γ X X'}
    (hT : IsBundleMap T f) (s : Bool) (e : E.Total) :
    T (total (fixedSplitHom E hX s) e) = total (fixedSplitHom E' hX' s) (T e) := by
  obtain ⟨x, v⟩ := e
  obtain ⟨L, hL⟩ := hT.linearEquivAt x
  have hrep (a : Λ) (v) : L (E.fiberRep Λ.subtype x (hX · x) a v) =
      E'.fiberRep Λ.subtype (f x) (hX' · (f x)) a (L v) := by
    refine TotalSpace.mk_injective (F := Unit) (f x) ?_
    rw [mk_fiberRep, ← hL, ← hL, mk_fiberRep, hT.map_smul]
  have h1 (v) : L (fiberMap (fixedSplitHom E hX true) x v) =
      fiberMap (fixedSplitHom E' hX' true) (f x) (L v) := by
    rw [fiberMap_splitHom_true, fiberMap_splitHom_true]
    refine Representation.map_invariantProjection _ _ _ _ L.toLinearMap (fun v hv => ?_)
      (fun a v => ⟨a, hrep a v⟩) v
    refine (Representation.mem_invariants _ _).2 fun a => ?_
    exact (hrep a v).symm.trans (congrArg L ((Representation.mem_invariants _ _).1 hv a))
  have h2 : L (fiberMap (fixedSplitHom E hX s) x v) =
      fiberMap (fixedSplitHom E' hX' s) (f x) (L v) := by
    cases s
    · rw [fiberMap_splitHom_false, fiberMap_splitHom_false, map_sub, h1]
    · exact h1 v
  refine (hL _).trans ?_
  rw [hL]
  exact congrArg (TotalSpace.mk (f x)) h2

/-- **Bundle maps of the summands.** -/
theorem IsBundleMap.exists_splitPart {T : E.Total → E'.Total} {f : EquivariantMap Γ X X'}
    (hT : IsBundleMap T f) (hX : ∀ (a : Λ) (x : X), Λ.subtype a • x = x)
    (hX' : ∀ (a : Λ) (x : X'), Λ.subtype a • x = x) (s : Bool) :
    ∃ T' : (splitPart E hX s).Total → (splitPart E' hX' s).Total, IsBundleMap T' f ∧
      ∀ x, total (splitIncl E' hX' s) (T' x) = T (total (splitIncl E hX s) x) :=
  hT.exists_rangeBundle _ _ (hT.total_splitHom s)

/-- **The summands of a numerable bundle are numerable.** -/
theorem EquivariantVectorBundle.IsNumerable.splitPart (hE : E.IsNumerable) (s : Bool) :
    (splitPart E hX s).IsNumerable := by
  obtain ⟨J, U, t, hU, ht, hinv, hloc⟩ := hE
  refine ⟨J, U, t, hU, ht, hinv, fun j => ?_⟩
  obtain ⟨H, hH, hc, E₀, f, ⟨i⟩⟩ := hloc j
  refine ⟨H, hH, hc, ?_⟩
  rcases isEmpty_or_nonempty (U j) with hemp | ⟨⟨u⟩⟩
  · have : IsEmpty ((TopComb.splitPart E hX s).restrict (U j)).Total := ⟨fun e => hemp.elim e.proj⟩
    exact ⟨E₀, f, ⟨isoInduced f (fun e => isEmptyElim e)
      (continuous_of_const fun e => isEmptyElim e)
      (fun x => hemp.elim x) fun _ e => isEmptyElim e⟩⟩
  · have h0 (a : Λ) (z : Γ ⧸ H) : Λ.subtype a • z = z := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f u)
      obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective z
      have h1 (a : Λ) : (a : Γ) • (g : Γ ⧸ H) = g := by
        rw [hg, ← f.map_smul]
        exact congrArg f (Subtype.ext (hX a u))
      have h2 (a : Λ) : (a : Γ) ∈ H := by
        have h3 := QuotientGroup.eq.1 (h1 ⟨_, hΛn.conj_mem a a.2 g⟩).symm
        convert h3 using 1
        simp [mul_assoc]
      refine (QuotientGroup.eq.2 ?_).symm
      have h3 := h2 ⟨_, hΛn.conj_mem a a.2 g'⁻¹⟩
      convert h3 using 1
      simp [mul_assoc]
    have hUt (a : Λ) (x : U j) : Λ.subtype a • x = x := Subtype.ext (hX a x)
    obtain ⟨T₁, hT₁, -⟩ := (isBundleMap_inducedTo (E' := E)
      (subspaceInclusion (U j))).exists_splitPart hUt hX s
    obtain ⟨T₂, hT₂, -⟩ := (isBundleMap_of_iso i).exists_splitPart hUt h0 s
    obtain ⟨i₁⟩ := hT₁.nonempty_iso
    obtain ⟨i₂⟩ := hT₂.nonempty_iso
    exact ⟨TopComb.splitPart E₀ h0 s, f, ⟨i₁.symm ≪≫ i₂⟩⟩

end Split

end TopComb
