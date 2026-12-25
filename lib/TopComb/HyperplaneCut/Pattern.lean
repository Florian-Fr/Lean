module

public import TopComb.HyperplaneCut.RelativeTransfer
public import TauCeti.Topology.Covering.Quotient

@[expose] public section

/-!
# Orbit spaces of configurations with a pattern of conditions

A `Pattern` on a finite set `ι` consists of a relation on `ι` and a group of permutations that
preserves it. For a map `s : V → W` it has the space of all `x : ι → V` with `s (x i) ≠ s (x j)`
for related indices `i`, `j`, on which the group acts by permuting the coordinates, and the orbit
space `Pattern.Space`. We assume that every permutation of the group other than the identity
moves some index to a related one; the action is then free.

Examples: for the relation `≠` and the group of all permutations, `Space` is the space of
unordered configurations of points in `V` (`s = id`); for the group of the permutations that
preserve a colouring of `ι` it is the space of coloured configurations; if in addition only the
points of the same colour are required to be distinct, it is a product of spaces of unordered
configurations.

* `Pattern.spaceMap`: the map of the orbit spaces induced by a smaller set of conditions, a larger
  group and a map of `V`;
* `Pattern.isCoveringMap_spaceMap`, `Pattern.bijOn_spaceMap`: for the same relation and a larger
  group it is a finite covering, and the squares with the maps induced by maps of `V` are cartesian.
-/

noncomputable section

open Set Topology CategoryTheory

namespace TopComb.HyperplaneCut

/-- A relation on `ι` with a group of permutations that preserve it. Every permutation of the group
other than the identity moves some index to a related one. -/
structure Pattern (ι : Type) where
  /-- The relation. -/
  rel : ι → ι → Prop
  /-- The group of permutations. -/
  group : Subgroup (Equiv.Perm ι)
  rel_perm : ∀ g ∈ group, ∀ i j, rel i j → rel (g i) (g j)
  exists_rel : ∀ g ∈ group, g ≠ 1 → ∃ i, rel i (g i)

namespace Pattern

variable {ι : Type}

/-- `P ≤ Q` if `Q` has fewer conditions and a larger group. -/
instance : LE (Pattern ι) := ⟨fun P Q ↦ P.group ≤ Q.group ∧ ∀ i j, Q.rel i j → P.rel i j⟩

theorem le_refl (P : Pattern ι) : P ≤ P := ⟨_root_.le_refl _, fun _ _ h ↦ h⟩

variable (P Q : Pattern ι) {V W V' W' V'' W'' : Type} [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace V'] [TopologicalSpace W'] [TopologicalSpace V''] [TopologicalSpace W'']

/-- The space of all `x : ι → V` with `s (x i) ≠ s (x j)` for related indices. -/
def Conf (s : C(V, W)) : Type := {x : ι → V // ∀ i j, P.rel i j → s (x i) ≠ s (x j)}

namespace Conf

variable (s : C(V, W)) {P}

instance : TopologicalSpace (P.Conf s) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : CoeFun (P.Conf s) fun _ ↦ ι → V := ⟨Subtype.val⟩

variable {s}

@[ext] theorem ext {x y : P.Conf s} (h : ∀ i, x i = y i) : x = y := Subtype.ext (funext h)

theorem continuous_eval (i : ι) : Continuous fun x : P.Conf s ↦ x i :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_mk {X : Type} [TopologicalSpace X] {f : X → P.Conf s}
    (h : ∀ i, Continuous fun a ↦ f a i) : Continuous f :=
  (continuous_pi h).subtype_mk _

theorem isOpenEmbedding_val [Finite ι] [T2Space W] :
    IsOpenEmbedding (Subtype.val : P.Conf s → ι → V) := by
  refine IsOpen.isOpenEmbedding_subtypeVal
    (s := {x : ι → V | ∀ i j, P.rel i j → s (x i) ≠ s (x j)}) ?_
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  by_cases h : P.rel i j
  · simpa [h] using isOpen_ne_fun (s.continuous.comp (continuous_apply i))
      (s.continuous.comp (continuous_apply j))
  · simp [h]

instance [T2Space V] : T2Space (P.Conf s) := inferInstanceAs (T2Space (Subtype _))

instance [Finite ι] [T2Space W] [LocallyCompactSpace V] : LocallyCompactSpace (P.Conf s) :=
  isOpenEmbedding_val.locallyCompactSpace

instance : MulAction P.group (P.Conf s) where
  smul g x := ⟨fun i ↦ x (g⁻¹.1 i), fun i j h ↦ x.2 _ _ (P.rel_perm _ g⁻¹.2 i j h)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_apply (g : P.group) (x : P.Conf s) (i : ι) : (g • x) i = x (g⁻¹.1 i) := rfl

instance : ContinuousConstSMul P.group (P.Conf s) :=
  ⟨fun g ↦ continuous_mk fun i ↦ continuous_eval (g⁻¹.1 i)⟩

/-- The action is free. -/
theorem eq_one_of_smul_eq {g : P.group} {x : P.Conf s} (h : g • x = x) : g = 1 := by
  by_contra hg
  obtain ⟨i, hi⟩ := P.exists_rel g⁻¹.1 g⁻¹.2 fun h' ↦ hg (by
    rw [← inv_inj, inv_one]
    exact Subtype.ext h')
  exact x.2 _ _ hi (congrArg s (congrFun (congrArg Subtype.val h) i).symm)

instance : IsCancelSMul P.group (P.Conf s) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ _ h ↦ eq_one_of_smul_eq h

end Conf

/-- The orbit space of the configurations with the pattern `P`. -/
def Space (s : C(V, W)) : Type := MulAction.orbitRel.Quotient P.group (P.Conf s)

instance (s : C(V, W)) : TopologicalSpace (P.Space s) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

/-- The orbit of a configuration. -/
def proj (s : C(V, W)) : C(P.Conf s, P.Space s) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

section Quotient

variable (s : C(V, W)) {P}

theorem proj_surjective : Function.Surjective (P.proj s) := Quotient.mk_surjective

variable {s}

theorem proj_eq_iff {x y : P.Conf s} : P.proj s x = P.proj s y ↔ ∃ g : P.group, g • y = x :=
  Quotient.eq''

theorem proj_smul (g : P.group) (x : P.Conf s) : P.proj s (g • x) = P.proj s x :=
  proj_eq_iff.2 ⟨g, rfl⟩

variable (P s)

theorem isOpenQuotientMap_proj : IsOpenQuotientMap (P.proj s) :=
  MulAction.isOpenQuotientMap_quotientMk

variable [Finite ι] [T2Space V] [LocallyCompactSpace V] [T2Space W]

/-- The projection to the orbit space is a covering. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap (P.proj s) P.group :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

end Quotient

/-! ### Maps -/

section Map

variable {P Q} (h : P ≤ Q) {s : C(V, W)} {s' : C(V', W')} (φ : C(V, V'))
  (hφ : ∀ x y, s' (φ x) = s' (φ y) → s x = s y)

/-- The map of configurations induced by a map `φ` of the space of points. -/
def confMap : C(P.Conf s, Q.Conf s') :=
  ⟨fun x ↦ ⟨fun i ↦ φ (x i), fun i j hij e ↦ x.2 i j (h.2 i j hij) (hφ _ _ e)⟩,
    Conf.continuous_mk fun i ↦ φ.continuous.comp (Conf.continuous_eval i)⟩

@[simp] theorem confMap_apply (x : P.Conf s) (i : ι) : confMap h φ hφ x i = φ (x i) := rfl

theorem confMap_smul (g : P.group) (x : P.Conf s) :
    confMap h φ hφ (g • x) = (⟨g.1, h.1 g.2⟩ : Q.group) • confMap h φ hφ x := rfl

/-- The map of orbit spaces induced by a map `φ` of the space of points. -/
def spaceMap : C(P.Space s, Q.Space s') where
  toFun := Quotient.lift (fun x ↦ Q.proj s' (confMap h φ hφ x)) fun x y (hxy : _ ∈ _) ↦ by
    obtain ⟨g, rfl⟩ := hxy
    exact proj_smul (⟨g.1, h.1 g.2⟩ : Q.group) (confMap h φ hφ y)
  continuous_toFun := Continuous.quotient_lift
    ((Q.proj s').continuous.comp (confMap h φ hφ).continuous) _

@[simp] theorem spaceMap_proj (x : P.Conf s) :
    spaceMap h φ hφ (P.proj s x) = Q.proj s' (confMap h φ hφ x) := rfl

/-- The action of the group of `Q` on the configurations of `P` with the same relation. -/
theorem exists_lift (hr : ∀ i j, P.rel i j → Q.rel i j) (g : Q.group) (x : P.Conf s) :
    ∃ y : P.Conf s, confMap h φ hφ y = g • confMap h φ hφ x ∧ ∀ i, y i = x (g⁻¹.1 i) :=
  ⟨⟨fun i ↦ x (g⁻¹.1 i), fun i j hij ↦
    x.2 _ _ (h.2 _ _ (Q.rel_perm _ g⁻¹.2 i j (hr i j hij)))⟩, rfl, fun _ ↦ rfl⟩

/-- **Cartesian squares.** Let `P` and `Q` have the same relation. A map of the space of points
induces bijections between the fibres of the coverings `P.Space → Q.Space`. -/
theorem bijOn_spaceMap (hr : ∀ i j, P.rel i j → Q.rel i j) (b : Q.Space s) :
    BijOn (spaceMap (le_refl P) φ hφ) (spaceMap h (ContinuousMap.id V) (fun _ _ e ↦ e) ⁻¹' {b})
      (spaceMap h (ContinuousMap.id V') (fun _ _ e ↦ e) ⁻¹' {spaceMap (le_refl Q) φ hφ b}) := by
  obtain ⟨b, rfl⟩ := proj_surjective s b
  let b' : P.Conf s := ⟨b.1, fun i j hij ↦ b.2 i j (hr i j hij)⟩
  refine ⟨fun x hx ↦ ?_, fun x hx y hy e ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := proj_surjective s x
    exact congrArg (spaceMap (le_refl Q) φ hφ) hx
  · obtain ⟨x, rfl⟩ := proj_surjective s x
    obtain ⟨y, rfl⟩ := proj_surjective s y
    obtain ⟨g, hg⟩ := proj_eq_iff.1 (Eq.trans hx hy.symm)
    obtain ⟨k, hk⟩ := proj_eq_iff.1 e
    have h₁ : (⟨k.1, h.1 k.2⟩ : Q.group) • confMap h φ hφ y = g • confMap h φ hφ y := by
      refine Conf.ext fun i ↦ ?_
      have e₁ := congrFun (congrArg Subtype.val hk) i
      have e₂ := congrFun (congrArg Subtype.val hg) i
      exact e₁.trans (congrArg φ e₂).symm
    have h₂ : (⟨k.1, h.1 k.2⟩ : Q.group) = g := IsCancelSMul.right_cancel _ _ _ h₁
    refine proj_eq_iff.2 ⟨k, Conf.ext fun i ↦ ?_⟩
    have e₂ := congrFun (congrArg Subtype.val hg) i
    rw [← h₂] at e₂
    exact e₂
  · obtain ⟨z, rfl⟩ := proj_surjective s' z
    obtain ⟨g, hg⟩ := proj_eq_iff.1 hz
    obtain ⟨y, -, hy⟩ := exists_lift h (ContinuousMap.id V) (fun _ _ e ↦ e) hr g b'
    refine ⟨P.proj s y, proj_eq_iff.2 ⟨g, Conf.ext fun i ↦ (hy i).symm⟩, ?_⟩
    refine congrArg (P.proj s') (Conf.ext fun i ↦ ?_)
    exact (congrArg φ (hy i)).trans (congrFun (congrArg Subtype.val hg) i)

/-- An open embedding of the spaces of points induces an open embedding of the orbit spaces. -/
theorem isOpenEmbedding_spaceMap [Finite ι] [T2Space W] [T2Space W'] (hφ' : IsOpenEmbedding φ) :
    IsOpenEmbedding (spaceMap (le_refl P) φ hφ) := by
  have h₁ : IsOpenEmbedding (confMap (le_refl P) φ hφ) := by
    refine (IsOpenEmbedding.of_comp_iff _ Conf.isOpenEmbedding_val).1 ?_
    exact (IsOpenEmbedding.piMap fun _ ↦ hφ').comp Conf.isOpenEmbedding_val
  refine .of_continuous_injective_isOpenMap (ContinuousMap.continuous _) (fun x y e ↦ ?_) ?_
  · obtain ⟨x, rfl⟩ := proj_surjective s x
    obtain ⟨y, rfl⟩ := proj_surjective s y
    obtain ⟨g, hg⟩ := proj_eq_iff.1 e
    exact proj_eq_iff.2 ⟨g, h₁.injective hg⟩
  · intro U hU
    have h₂ := ((isOpenQuotientMap_proj P s').isOpenMap.comp h₁.isOpenMap) _
      (hU.preimage (P.proj s).continuous)
    convert h₂ using 1
    ext z
    refine ⟨fun ⟨x, hx, hz⟩ ↦ ?_, fun ⟨x, hx, hz⟩ ↦ ⟨P.proj s x, hx, hz⟩⟩
    obtain ⟨x, rfl⟩ := proj_surjective s x
    exact ⟨x, hx, hz⟩

variable [Finite ι] [T2Space V] [LocallyCompactSpace V] [T2Space W]

/-- For the same relation and a larger group the map of orbit spaces is a covering. -/
theorem isCoveringMap_spaceMap (hr : ∀ i j, P.rel i j → Q.rel i j) :
    IsCoveringMap (spaceMap h (s := s) (s' := s) (ContinuousMap.id V) fun _ _ e ↦ e) := by
  let e : Q.Conf s ≃ₜ P.Conf s :=
    { toFun x := ⟨x.1, fun i j hij ↦ x.2 i j (hr i j hij)⟩
      invFun x := ⟨x.1, fun i j hij ↦ x.2 i j (h.2 i j hij)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := Conf.continuous_mk fun i ↦ Conf.continuous_eval i
      continuous_invFun := Conf.continuous_mk fun i ↦ Conf.continuous_eval i }
  let H : Subgroup Q.group := P.group.subgroupOf Q.group
  have : ContinuousConstSMul H (Q.Conf s) := ⟨fun g ↦ continuous_const_smul g.1⟩
  have hq : IsQuotientMap (P.proj s ∘ e) :=
    (isOpenQuotientMap_proj P s).isQuotientMap.comp e.isQuotientMap
  have hqH : IsQuotientCoveringMap (P.proj s ∘ e) H :=
    hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul fun {x y} ↦ by
      refine proj_eq_iff.trans ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
      · exact ⟨⟨⟨g.1, h.1 g.2⟩, g.2⟩, Conf.ext fun i ↦ congrFun (congrArg Subtype.val hg) i⟩
      · exact ⟨⟨g.1.1, g.2⟩, Conf.ext fun i ↦ congrFun (congrArg Subtype.val hg) i⟩
  exact (isQuotientCoveringMap_proj Q s).isCoveringMap_of_comp hqH rfl

/-- The fibres are finite. -/
theorem finite_spaceMap (hr : ∀ i j, P.rel i j → Q.rel i j) (b : Q.Space s) :
    Finite ↥(spaceMap h (s := s) (s' := s) (ContinuousMap.id V) (fun _ _ e ↦ e) ⁻¹' {b}) := by
  have hf := (isQuotientCoveringMap_proj Q s).finite_fiber b
  refine Finite.of_surjective (fun x : ↥(Q.proj s ⁻¹' {b}) ↦
    (⟨P.proj s ⟨x.1.1, fun i j hij ↦ x.1.2 i j (hr i j hij)⟩, x.2⟩ :
      ↥(spaceMap h (s := s) (s' := s) (ContinuousMap.id V) (fun _ _ e ↦ e) ⁻¹' {b})))
    fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨y, rfl⟩ := proj_surjective s y
  exact ⟨⟨⟨y.1, fun i j hij ↦ y.2 i j (h.2 i j hij)⟩, hy⟩, rfl⟩

end Map

end Pattern

end TopComb.HyperplaneCut
