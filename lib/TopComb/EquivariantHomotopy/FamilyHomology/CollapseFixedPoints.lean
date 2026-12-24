module

public import TopComb.EquivariantHomotopy.FamilyHomology.WeylModels
public import TopComb.EquivariantHomotopy.FamilyHomology.SmashContraction

/-!
# The fixed points of the quotient of a pair of classifying spaces

Let `E = (E₁, E₂)` be a pair of `G`-spaces with `E₂` closed and without points fixed by the subgroup
`H`. Then `(E₁/E₂)^H` is the disjoint union of `E₁^H` and the base point
(`exists_collapse_fixedPoints_homeomorph`). If `E₁^H` is `W`-homotopy equivalent to `B`, `W = NH/H`,
it follows that `(E₁/E₂)^H` is pointed `W`-homotopy equivalent to `B⁺`, the disjoint union of `B`
and a point (`pointedEquivalent_collapse_fixedPoints`). Compare T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), (II.7.2).
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology MulAction

namespace TopComb

universe u v

section Pointed

variable {W : Type*} [Group W]

/-- The pointed `W`-spaces `(A, a)` and `(B, b)` are pointed `W`-homotopy equivalent: there are
pointed `W`-maps `f : A → B` and `f' : B → A` whose composites are homotopic to the identities by
homotopies through `W`-maps which fix the base points. -/
def PointedEquivalent (W : Type*) [Group W] {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MulAction W A] [MulAction W B] (a : A) (b : B) : Prop :=
  ∃ (f : EquivariantMap W A B) (f' : EquivariantMap W B A), f a = b ∧ f' b = a ∧
    (∃ F : C(I × A, A), (∀ t (w : W) x, F (t, w • x) = w • F (t, x)) ∧
      (∀ x, F (0, x) = f' (f x)) ∧ (∀ x, F (1, x) = x) ∧ ∀ t, F (t, a) = a) ∧
    ∃ F : C(I × B, B), (∀ t (w : W) x, F (t, w • x) = w • F (t, x)) ∧
      (∀ x, F (0, x) = f (f' x)) ∧ (∀ x, F (1, x) = x) ∧ ∀ t, F (t, b) = b

/-- A homotopy on `A` extended to the disjoint union of `A` and a point. -/
def addPointHomotopy {A : Type*} [TopologicalSpace A] (F : C(I × A, A)) :
    C(I × (A ⊕ PUnit.{v + 1}), A ⊕ PUnit.{v + 1}) where
  toFun p := Sum.map (fun a => F (p.1, a)) id p.2
  continuous_toFun := by
    refine (Homeomorph.prodSumDistrib (X := I) (Y := A)
      (Z := PUnit)).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · exact continuous_inl.comp F.continuous
    · exact continuous_inr.comp continuous_snd

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [MulAction W A] [MulAction W B] [MulAction W C]

/-- If `C` is the disjoint union of the `W`-space `A` and a fixed base point `c`, and if `A` is
`W`-homotopy equivalent to `B`, then `C` is pointed `W`-homotopy equivalent to the disjoint union of
`B` and a point. -/
theorem pointedEquivalent_addPoint (e : EquivariantHomotopyEquiv W A B)
    (h : (A ⊕ PUnit.{v + 1}) ≃ₜ C) (hh : ∀ (w : W) z, h (w • z) = w • h z) :
    PointedEquivalent W (h (.inr .unit)) (.inr .unit : B ⊕ PUnit.{v + 1}) := by
  have hs (w : W) (z : C) : h.symm (w • z) = w • h.symm z := by
    rw [Homeomorph.symm_apply_eq, hh, Homeomorph.apply_symm_apply]
  let f : EquivariantMap W C (B ⊕ PUnit.{v + 1}) :=
    ⟨⟨fun z => Sum.map e.toFun id (h.symm z),
      (e.toFun.continuous.sumMap continuous_id).comp h.symm.continuous⟩, fun w z => by
        change Sum.map e.toFun id (h.symm (w • z)) = w • Sum.map e.toFun id (h.symm z)
        rw [hs]
        rcases h.symm z with x | x
        · exact congrArg Sum.inl (e.toFun.map_smul w x)
        · rfl⟩
  let f' : EquivariantMap W (B ⊕ PUnit.{v + 1}) C :=
    ⟨⟨fun z => h (Sum.map e.invFun id z),
      h.continuous.comp (e.invFun.continuous.sumMap continuous_id)⟩, fun w z => by
        change h (Sum.map e.invFun id (w • z)) = w • h (Sum.map e.invFun id z)
        rw [← hh]
        rcases z with x | x
        · exact congrArg (fun y => h (Sum.inl y)) (e.invFun.map_smul w x)
        · rfl⟩
  obtain ⟨F⟩ := e.left_inv
  obtain ⟨F'⟩ := e.right_inv
  refine ⟨f, f', ?_, rfl, ⟨⟨fun p => h (addPointHomotopy F.toContinuousMap (p.1, h.symm p.2)),
    by fun_prop⟩, fun t w z => ?_, fun z => ?_, fun z => ?_, fun t => ?_⟩,
    addPointHomotopy F'.toContinuousMap, fun t w z => ?_, fun z => ?_, fun z => ?_, fun t => rfl⟩
  · change Sum.map e.toFun id (h.symm (h _)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  · change h (addPointHomotopy F.toContinuousMap (t, h.symm (w • z))) =
      w • h (addPointHomotopy F.toContinuousMap (t, h.symm z))
    rw [hs, ← hh]
    rcases h.symm z with x | x
    · exact congrArg (fun y => h (Sum.inl y)) (F.map_smul t w x)
    · rfl
  · change h (addPointHomotopy F.toContinuousMap (0, h.symm z)) =
      h (Sum.map e.invFun id (Sum.map e.toFun id (h.symm z)))
    rcases h.symm z with x | x
    · exact congrArg (fun y => h (Sum.inl y)) (F.apply_zero x)
    · rfl
  · change h (addPointHomotopy F.toContinuousMap (1, h.symm z)) = z
    refine Eq.trans ?_ (h.apply_symm_apply z)
    rcases h.symm z with x | x
    · exact congrArg (fun y => h (Sum.inl y)) (F.apply_one x)
    · rfl
  · change h (addPointHomotopy F.toContinuousMap (t, h.symm (h _))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  · rcases z with x | x
    · exact congrArg Sum.inl (F'.map_smul t w x)
    · rfl
  · change _ = Sum.map e.toFun id (h.symm (h (Sum.map e.invFun id z)))
    rw [Homeomorph.symm_apply_apply]
    rcases z with x | x
    · exact congrArg Sum.inl (F'.apply_zero x)
    · rfl
  · rcases z with x | x
    · exact congrArg Sum.inl (F'.apply_one x)
    · rfl

end Pointed

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : SubMulAction G X} {H : Subgroup G}

omit [TopologicalSpace X] in
/-- The base point of `X/A` is fixed by `H`. -/
theorem pt_mem_fixedPoints : Collapse.pt A ∈ MulAction.fixedPoints H (Collapse A) :=
  fun h => Collapse.smul_pt (h : G)

/-- **The fixed points of a quotient.** Let `A ⊆ X` be a closed `G`-subspace without points fixed by
`H`, and let `X^H` be closed. Then `(X/A)^H` is the disjoint union of `X^H` and the base point, as a
space with an action of `W = NH/H`. -/
theorem exists_collapse_fixedPoints_homeomorph (hA : IsClosed (A : Set X))
    (hXH : IsClosed (MulAction.fixedPoints H X)) (hAH : ∀ x ∈ A, x ∉ MulAction.fixedPoints H X) :
    ∃ h : (MulAction.fixedPoints H X ⊕ PUnit.{v + 1}) ≃ₜ MulAction.fixedPoints H (Collapse A),
      (∀ x, (h (.inl x) : Collapse A) = Collapse.mk A x) ∧
        h (.inr .unit) = ⟨Collapse.pt A, pt_mem_fixedPoints⟩ ∧
          ∀ (w : NormalizerQuotient H) z, h (w • z) = w • h z := by
  let f : MulAction.fixedPoints H X ⊕ PUnit.{v + 1} → MulAction.fixedPoints H (Collapse A) :=
    Sum.elim (fun x => ⟨Collapse.mk A x, fun h => congrArg (Collapse.mk A) (x.2 h)⟩)
      fun _ => ⟨Collapse.pt A, pt_mem_fixedPoints⟩
  have hf : Continuous f := continuous_sum_dom.2
    ⟨(Collapse.continuous_mk.comp continuous_subtype_val).subtype_mk _, continuous_const⟩
  have hnot (x : MulAction.fixedPoints H X) : (x : X) ∉ A := fun h => hAH _ h x.2
  have hinj : Injective f := by
    rintro (x | x) (y | y) hxy
    · have h1 : Collapse.mk A (x : X) = Collapse.mk A y := congrArg Subtype.val hxy
      exact congrArg Sum.inl (Subtype.ext ((Collapse.mk_eq_mk_iff (hnot x)).1 h1))
    · exact absurd (Collapse.mk_eq_pt_iff.1 (congrArg Subtype.val hxy)) (hnot x)
    · exact absurd (Collapse.mk_eq_pt_iff.1 (congrArg Subtype.val hxy).symm) (hnot y)
    · rfl
  have hsurj : Surjective f := by
    rintro ⟨z, hz⟩
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · by_cases hx : x ∈ A
      · exact ⟨.inr .unit, Subtype.ext (Collapse.mk_of_mem hx).symm⟩
      · refine ⟨.inl ⟨x, fun h => ?_⟩, rfl⟩
        exact ((Collapse.mk_eq_mk_iff hx).1 (hz h).symm).symm
    · exact ⟨.inr .unit, rfl⟩
  -- the image of a closed set `S` is the trace of a closed set `D`
  have key {T : Set X} {x : MulAction.fixedPoints H X} :
      Collapse.mk A (x : X) ∈ Collapse.mk A '' T ↔ (x : X) ∈ T := by
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    rwa [(Collapse.mk_eq_mk_iff (hnot x)).1 hyx.symm]
  have hclosed (S : Set (MulAction.fixedPoints H X ⊕ PUnit.{v + 1})) (hS : IsClosed S) :
      IsClosed (f '' S) := by
    obtain ⟨T, hT, hTS⟩ := isClosed_induced_iff.1 (hS.preimage continuous_inl)
    have hTx (x : MulAction.fixedPoints H X) : Sum.inl x ∈ S ↔ (x : X) ∈ T :=
      (Set.ext_iff.1 hTS x).symm
    by_cases hp : (.inr .unit : MulAction.fixedPoints H X ⊕ PUnit.{v + 1}) ∈ S
    · have h1 : IsClosed (insert (Collapse.pt A) (Collapse.mk A '' T)) := by
        rw [Collapse.isClosed_iff]
        convert hT.union hA using 1
        ext x
        by_cases hx : x ∈ A
        · exact ⟨fun _ => .inr hx, fun _ => .inl (Collapse.mk_of_mem hx)⟩
        · refine ⟨?_, fun h => .inr ⟨x, h.resolve_right hx, rfl⟩⟩
          rintro (h | ⟨y, hy, hyx⟩)
          · exact absurd (Collapse.mk_eq_pt_iff.1 h) hx
          · left
            rwa [(Collapse.mk_eq_mk_iff hx).1 hyx.symm]
      convert h1.preimage (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints H (Collapse A))))
        using 1
      ext z
      obtain ⟨x | x, rfl⟩ := hsurj z
      · refine hinj.mem_set_image.trans ((hTx x).trans (key.symm.trans ⟨.inr, fun h => ?_⟩))
        exact h.resolve_left fun h => hnot x (Collapse.mk_eq_pt_iff.1 h)
      · exact hinj.mem_set_image.trans ⟨fun _ => .inl rfl, fun _ => hp⟩
    · have h1 : IsClosed (Collapse.mk A '' (T ∩ MulAction.fixedPoints H X)) := by
        rw [Collapse.isClosed_iff]
        convert hT.inter hXH using 1
        ext x
        refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
        rintro ⟨y, hy, hyx⟩
        rwa [← (Collapse.mk_eq_mk_iff fun h => hAH _ h hy.2).1 hyx]
      convert h1.preimage (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints H (Collapse A))))
        using 1
      ext z
      obtain ⟨x | x, rfl⟩ := hsurj z
      · exact hinj.mem_set_image.trans ((hTx x).trans
          ((and_iff_left x.2).symm.trans (key (T := T ∩ MulAction.fixedPoints H X)).symm))
      · refine hinj.mem_set_image.trans ⟨fun h => absurd h hp, ?_⟩
        rintro ⟨y, hy, hyx⟩
        exact absurd hy.2 (hAH _ (Collapse.mk_eq_pt_iff.1 hyx))
  let h : (MulAction.fixedPoints H X ⊕ PUnit.{v + 1}) ≃ₜ MulAction.fixedPoints H (Collapse A) :=
    (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hclosed
  refine ⟨h, fun _ => rfl, rfl, fun w z => ?_⟩
  induction w using QuotientGroup.induction_on with
  | H n =>
    rcases z with x | x
    · rfl
    · exact Subtype.ext (Collapse.smul_pt (n : G)).symm

/-- **The fixed points of `E₁/E₂`.** Let `A ⊆ X` be a closed `G`-subspace without points fixed by
`H`, let `X^H` be closed, and let `X^H` be `W`-homotopy equivalent to `B`, `W = NH/H`. Then
`(X/A)^H` is pointed `W`-homotopy equivalent to the disjoint union of `B` and a point. -/
theorem pointedEquivalent_collapse_fixedPoints (hA : IsClosed (A : Set X))
    (hXH : IsClosed (MulAction.fixedPoints H X)) (hAH : ∀ x ∈ A, x ∉ MulAction.fixedPoints H X)
    {B : Type*} [TopologicalSpace B] [MulAction (NormalizerQuotient H) B]
    (e : EquivariantHomotopyEquiv (NormalizerQuotient H) (MulAction.fixedPoints H X) B) :
    PointedEquivalent (NormalizerQuotient H)
      (⟨Collapse.pt A, pt_mem_fixedPoints⟩ : MulAction.fixedPoints H (Collapse A))
        (.inr .unit : B ⊕ PUnit.{v + 1}) := by
  obtain ⟨h, -, h2, h3⟩ := exists_collapse_fixedPoints_homeomorph.{u, v} hA hXH hAH
  exact h2 ▸ pointedEquivalent_addPoint e h h3

end TopComb
