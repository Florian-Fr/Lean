module

public import TopComb.EquivariantHopf.ExtensionClasses.WeightedNorm
public import TopComb.EquivariantHopf.CircleTargets.Obstruction
public import TopComb.GCW.HopfTheorem.Extension

/-!
# Extensions of a map over a relative complex of dimension `n` into an `(n - 1)`-connected space

Let `(U, B)` be a relative complex of dimension at most `n = m + 1 ≥ 1`, and let `V` be an
`(n - 1)`-connected space with `πₙ V ≅ ℤ` and a generator `z(V)` of `Hⁿ(V; ℤ) ≅ ℤ`. For maps
`f, g : U → V` that agree on `B`, let `ωⁿ(f, g) ∈ Hⁿ(U, B; ℤ)` be the relative class
`(f - g)^* z(V)` of `TopComb.differenceClass`. We compare it with the difference cochains of
equivariant obstruction theory.

* `TopComb.RelGCWComplex.cochainClass_difference`: the cellular difference cochain of two maps
  represents `ωⁿ(f, g)`.
* `TopComb.homotopicRel_iff_differenceClass_eq_zero`,
  `TopComb.exists_differenceClass_eq`: two maps are homotopic relative to `B` if and only if
  `ωⁿ(f, g) = 0`, and every class in `Hⁿ(U, B; ℤ)` is of the form `ωⁿ(f, g)`, for given `f`.
* `TopComb.RelGCWComplex.wholeDifference` and its properties: the equivariant class in
  `𝔥ⁿ_W(U, B; Hₙ V)` of two `W`-maps, which vanishes if and only if they are `W`-homotopic relative
  to `B`, and which is sent to `ωⁿ(f, g)` by the forgetful map.

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, Lecture
Notes in Math. 1632, Springer, 1996, pp. 102–105.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set unitInterval

namespace TopComb

open Fundamental RelGCWComplex RelGCWComplex.PairDifference RelGCWComplex.SkeletonGMap

attribute [local instance 2000] ModuleCat.instLinear

variable {W U V : Type} [Group W] [TopologicalSpace U] [TopologicalSpace V] {B : Set U} {m : ℕ}

/-- Two maps `f, g : U → V` are **`W`-homotopic relative to `B`** if there is a `W`-homotopy between
them which is constant on `B`. -/
def EquivariantHomotopicRel (W : Type) [Group W] [MulAction W U] [MulAction W V] (f g : C(U, V))
    (B : Set U) : Prop :=
  ∃ F : f.Homotopy g, (∀ (w : W) t u, F (t, w • u) = w • F (t, u)) ∧ ∀ t, ∀ b ∈ B, F (t, b) = f b

section Action

variable [MulAction W U] [MulAction W V]

theorem EquivariantHomotopicRel.refl {f : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u) :
    EquivariantHomotopicRel W f f B :=
  ⟨.refl f, fun w _ u ↦ hf w u, fun _ _ _ ↦ rfl⟩

theorem EquivariantHomotopicRel.eqOn {f g : C(U, V)} (h : EquivariantHomotopicRel W f g B) :
    EqOn f g B := by
  obtain ⟨F, -, hF⟩ := h
  exact fun b hb ↦ (hF 1 b hb).symm.trans (F.map_one_left b)

theorem EquivariantHomotopicRel.symm {f g : C(U, V)} (h : EquivariantHomotopicRel W f g B) :
    EquivariantHomotopicRel W g f B := by
  have he := h.eqOn
  obtain ⟨F, hG, hF⟩ := h
  exact ⟨F.symm, fun w t u ↦ hG w (unitInterval.symm t) u, fun t b hb ↦
    (hF (unitInterval.symm t) b hb).trans (he hb)⟩

theorem EquivariantHomotopicRel.trans {f g k : C(U, V)} (h : EquivariantHomotopicRel W f g B)
    (h' : EquivariantHomotopicRel W g k B) : EquivariantHomotopicRel W f k B := by
  have he := h.eqOn
  obtain ⟨F, hG, hF⟩ := h
  obtain ⟨F', hG', hF'⟩ := h'
  refine ⟨F.trans F', fun w t u ↦ ?_, fun t b hb ↦ ?_⟩
  · rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hG w _ u, hG' w _ u]
  · rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hF _ b hb, (hF' _ b hb).trans (he hb).symm]

/-- For a group with one element, a relative `W`-homotopy is a relative homotopy. -/
theorem equivariantHomotopicRel_iff_of_subsingleton [Subsingleton W] {f g : C(U, V)} :
    EquivariantHomotopicRel W f g B ↔ f.HomotopicRel g B := by
  constructor
  · rintro ⟨F, -, hF⟩
    exact ⟨⟨F, hF⟩⟩
  · rintro ⟨F⟩
    refine ⟨F.toHomotopy, fun w t u ↦ ?_, fun t b hb ↦ F.eq_fst t hb⟩
    rw [Subsingleton.elim w 1, one_smul, one_smul]

end Action

/-! ### The class of a difference cochain -/

section Coefficient

variable [TopologicalSpace W] [MulAction W V] [ContinuousSMul W V]

variable (W) in
/-- Evaluation on the generator `z(V)`, on the `ℤW`-module `Hₙ(V; ℤ)`. -/
def repEvaluation (o : CohomologyOrientation V (m + 1)) :
    ModuleCat.of ℤ (homologyRep W ℤ V (m + 1)) ⟶ Z :=
  orientationEvaluation o

theorem isIso_repEvaluation (T : CyclicTarget V m) (o : CohomologyOrientation V (m + 1)) :
    IsIso (repEvaluation W o) :=
  T.isIso_orientationEvaluation o

/-- `W` acts on `Hₙ(V; ℤ) ≅ ℤ` by the orientation behaviour of `V`. -/
theorem homologyRep_comp_repEvaluation (o : CohomologyOrientation V (m + 1)) (w : W) :
    ModuleCat.ofHom ((homologyRep W ℤ V (m + 1)).ρ w) ≫ repEvaluation W o =
      ((orientationSign (G := W) o w : ℤˣ) : ℤ) • repEvaluation W o := by
  have h1 := integralPullback_translation o w o.generator
  have h2 := congrArg ((TopCat.of V).singularKronecker ℤ (m + 1)) h1
  rw [map_zsmul] at h2
  exact (TopCat.singularKronecker_naturality (R := Z) (k := ℤ) (M := Z)
    (TopCat.ofHom (translation V w)) (m + 1) o.generator).symm.trans h2

end Coefficient

namespace RelGCWComplex

section Equivariant

variable [TopologicalSpace W] [DiscreteTopology W] [T2Space U] [MulAction W U]
  [ContinuousSMul W U] [MulAction W V] [ContinuousSMul W V]
  (K : RelGCWComplex.{0, 0} W (univ : Set U) B) (hdim : (univ : Set U) ⊆ K.skeletonLT (m + 2))
  (T : CyclicTarget V m) (o : CohomologyOrientation V (m + 1))

/-- The inclusion of `U` into a skeleton which is all of `U`. -/
def intoSkeleton {n : ℕ} (hdim : (univ : Set U) ⊆ K.skeletonLT n) : C(U, K.skeletonLT n) :=
  ⟨fun u ↦ ⟨u, hdim (mem_univ u)⟩, by fun_prop⟩

include T in
/-- **The class of a difference cochain.** For `W`-maps `f, g : U → V` that agree on `B`, the
difference cochain of a homotopy on `Uₙ₋₁` which is constant on `B` represents
`(f - g)^* z(V) ∈ Hⁿ(U, B; ℤ)`. -/
theorem cochainClass_difference {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B)
    (k : (K.ofWhole f hf (m + 1)).BelowHomotopy (K.ofWhole g hg (m + 1)))
    (hk : ∀ t (x : B), k.atBase t x = f x) :
    K.cochainClass hdim (K.forgetCochain (k.difference ℤ) ≫ repEvaluation W o) =
      differenceClass h o.generator := by
  let := K.toRelCWComplex
  obtain ⟨a', he, F, hF, -⟩ := k.exists_lift (c := K.ofWhole f hf (m + 1)) (fun _ _ ↦ rfl)
  let f' : C(U, V) := a'.toFun.comp (K.intoSkeleton hdim)
  have hf' : EqOn f' g B := fun x hx ↦ he x (K.base_subset_skeletonLT _ hx)
  have h1 : differenceClass h o.generator = differenceClass hf' o.generator := by
    refine differenceClass_transport h hf' (F.compContinuousMap (K.intoSkeleton hdim)) (.refl g)
      (fun t x hx ↦ ?_) _
    exact (hF t ⟨x, K.base_subset_skeletonLT _ hx⟩).trans ((hk t ⟨x, hx⟩).trans (h hx))
  rw [k.difference_eq ℤ he F hF, h1]
  apply (K.pairRestriction hdim).injective
  rw [K.pairRestriction_cochainClass]
  let P := skeletonPair (univ : Set U) (m + 1)
  have hP := map_comp_top_eq he
  have hv : classOf (R := Z) (T := TopCat.of V) (n := m + 1) (orientationEvaluation o) =
      o.generator := T.bijective_singularKronecker.1 (eval_classOf _)
  have h2 : (evaluation (univ : Set U) Z Z m).symm (HomologicalComplex.homologyMap
      (chains ℤ P a'.top (K.ofWhole g hg (m + 1)).top hP) (m + 1) ≫ orientationEvaluation o) =
        differencePull a'.top (K.ofWhole g hg (m + 1)).top hP (m + 1) o.generator := by
    apply (evaluation (univ : Set U) Z Z m).injective
    rw [LinearEquiv.apply_symm_apply, evaluation_apply, ← hv]
    exact (eval_relativePull (P := P) (n := m + 1) (orientationEvaluation o) hP).symm
  have h3 : (skeletonBasePair (univ : Set U) (m + 1)).map ≫ a'.top =
      (skeletonBasePair (univ : Set U) (m + 1)).map ≫ (K.ofWhole g hg (m + 1)).top := by
    ext x
    exact hf' ((K.skeletonLT_zero).subset ((K.mem_skeletonLT_toRelCWComplex (n := 0)).1 x.2))
  refine Eq.trans ?_ (differencePull_precomp (K.basePairIncl (m + 1)) (subset_map_eq hf') h3 rfl
    rfl o.generator).symm
  refine Eq.trans ?_ (differencePull_precomp (skeletonBasePairToSkeletonPair univ (m + 1)) hP h3
    (by rw [skeletonBasePairToSkeletonPair_fst]; exact Category.id_comp _)
    (by rw [skeletonBasePairToSkeletonPair_fst]; exact Category.id_comp _) o.generator)
  exact congrArg (TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z)
    (skeletonBasePairToSkeletonPair univ (m + 1)) (m + 1)) h2

/-! ### The equivariant class of two maps -/

variable [Nonempty V] (hfree : ∀ u ∉ B, MulAction.stabilizer W u = ⊥)

/-- The class in `𝔥ⁿ_W(U, B; Hₙ V)` of two `W`-maps `f, g : U → V` that agree on `B`. -/
def wholeDifference {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B) :
    K.cellularCohomology ℤ (homologyRep W ℤ V (m + 1)) (m + 1) :=
  T.hurewicz.relativeDifference (K := K) (fun u _ ↦ hfree u) (K.ofWhole_extendable f hf (m + 1))
    (K.ofWhole_extendable g hg (m + 1)) (ContinuousMap.ext fun b ↦ h b.2)

omit [Nonempty V] in
/-- The class of an extendable difference, forgetting the action. -/
theorem forgetClass_gammaExtended (e : ModuleCat.of ℤ (homologyRep W ℤ V (m + 1)) ⟶ Z)
    {a b : SkeletonGMap K (Y := V) (m + 1)} (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) : K.forgetClass hdim e (k.gammaExtended ha hb) =
      K.cochainClass hdim (K.forgetCochain (k.difference ℤ) ≫ e) := by
  have := K.isEmpty_cell_of_dim hdim
  have h : k.gammaExtended ha hb = K.topClass (homologyRep W ℤ V (m + 1)) m (k.difference ℤ) := rfl
  rw [h, K.forgetClass_topClass]

/-- The forgetful map sends the equivariant class to `ωⁿ(f, g)`. -/
theorem forgetClass_wholeDifference {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B) :
    K.forgetClass hdim (repEvaluation W o) (K.wholeDifference T hfree hf hg h) =
      differenceClass h o.generator := by
  have e : (K.ofWhole f hf (m + 1)).baseMap = (K.ofWhole g hg (m + 1)).baseMap :=
    ContinuousMap.ext fun b ↦ h b.2
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy_rel (fun u _ ↦ hfree u) T.hurewicz.connected
    (K.ofWhole f hf (m + 1)) (K.ofWhole g hg (m + 1)) e
  unfold wholeDifference
  rw [T.hurewicz.relativeDifference_eq (fun u _ ↦ hfree u) _ _ e k hk]
  exact (K.forgetClass_gammaExtended hdim _ k _ _).trans
    (K.cochainClass_difference hdim T o hf hg h k hk)

include hdim in
/-- The equivariant class vanishes if and only if the maps are `W`-homotopic relative to `B`. -/
theorem wholeDifference_eq_zero_iff {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B) :
    K.wholeDifference T hfree hf hg h = 0 ↔ EquivariantHomotopicRel W f g B := by
  refine (T.hurewicz.relativeDifference_zero_iff (fun u _ ↦ hfree u) _ _ _).trans ⟨?_, ?_⟩
  · rintro ⟨F, hF, hb⟩
    exact ⟨F.compContinuousMap (K.intoSkeleton hdim), fun w t u ↦ hF w t ⟨u, hdim (mem_univ u)⟩,
      fun t b hb' ↦ hb t ⟨b, hb'⟩⟩
  · rintro ⟨F, hF, hb⟩
    exact ⟨F.compContinuousMap ⟨Subtype.val, continuous_subtype_val⟩, fun w t u ↦ hF w t u,
      fun t b ↦ hb t b b.2⟩

theorem wholeDifference_add {f g k : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (hk : ∀ (w : W) u, k (w • u) = w • k u)
    (h : EqOn f g B) (h' : EqOn g k B) :
    K.wholeDifference T hfree hf hk (h.trans h') =
      K.wholeDifference T hfree hf hg h + K.wholeDifference T hfree hg hk h' :=
  T.hurewicz.relativeDifference_add _ _ _ _ _ _

include hdim in
/-- **Realization.** Every equivariant class is the class of `f` and a second `W`-map that agrees
with `f` on `B`. -/
theorem exists_wholeDifference_eq {f : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (v : K.cellularCohomology ℤ (homologyRep W ℤ V (m + 1)) (m + 1)) :
    ∃ (g : C(U, V)) (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B),
      K.wholeDifference T hfree hf hg h = v := by
  let a := K.ofWhole f hf (m + 1)
  obtain ⟨b, hb, k, hbe, hk, hv⟩ := T.hurewicz.realize_gammaExtended (fun u _ ↦ hfree u)
    (.constant (a := a) (b := a) fun _ _ ↦ rfl) (K.ofWhole_extendable f hf _) v
  obtain ⟨g, hg, rfl⟩ : ∃ (g : C(U, V)) (hg : ∀ (w : W) u, g (w • u) = w • g u),
      b = K.ofWhole g hg (m + 1) :=
    ⟨b.toFun.comp (K.intoSkeleton hdim), fun w u ↦ b.map_smul w ⟨u, hdim (mem_univ u)⟩, rfl⟩
  have h : EqOn f g B := fun u hu ↦ (hb u (K.base_subset_skeletonLT _ hu)).symm
  refine ⟨g, hg, h, ?_⟩
  exact (T.hurewicz.relativeDifference_eq (fun u _ ↦ hfree u) _ _ _ k
    fun t x ↦ hk (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩)).trans hv

end Equivariant

end RelGCWComplex

/-! ### Maps without a group action -/

section Ordinary

variable [TopologicalSpace W] [DiscreteTopology W] [T2Space U] [MulAction W U]
  [ContinuousSMul W U] [Nonempty V] (K : RelGCWComplex.{0, 0} W (univ : Set U) B)
  (hdim : (univ : Set U) ⊆ K.skeletonLT (m + 2)) (T : CyclicTarget V m)
  (o : CohomologyOrientation V (m + 1))

/-- The trivial action. -/
@[reducible] def identityMulAction (H V : Type) [Group H] : MulAction H V where
  smul _ v := v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

include K hdim T

/-- **Vanishing.** Two maps `f, g : U → V` that agree on `B` are homotopic relative to `B` if and
only if `ωⁿ(f, g) = 0` in `Hⁿ(U, B; ℤ)`. Here `(U, B)` is a relative complex of dimension at most
`n`, and `V` is `(n - 1)`-connected with `πₙ V ≅ ℤ`. -/
theorem homotopicRel_iff_differenceClass_eq_zero {f g : C(U, V)} (h : EqOn f g B) :
    f.HomotopicRel g B ↔ differenceClass h o.generator = 0 := by
  let H : Subgroup W := ⊥
  let := identityMulAction H V
  have : ContinuousSMul H V := ⟨continuous_snd⟩
  have hG (f : C(U, V)) (w : H) (u : U) : f (w • u) = w • f u := by
    rw [Subsingleton.elim w 1, one_smul, one_smul]
  have hfree (u : U) (_ : u ∉ B) : MulAction.stabilizer H u = ⊥ := Subsingleton.elim _ _
  have := isIso_repEvaluation (W := H) T o
  have hdim' : (univ : Set U) ⊆ (K.restrict H).skeletonLT (m + 2) := hdim
  rw [← (K.restrict H).forgetClass_wholeDifference hdim' T o hfree (hG f) (hG g) h,
    map_eq_zero_iff _ ((K.restrict H).forgetClass_bijective hdim' (repEvaluation H o)).1,
    (K.restrict H).wholeDifference_eq_zero_iff hdim' T hfree,
    equivariantHomotopicRel_iff_of_subsingleton]

/-- **Realization.** Every class in `Hⁿ(U, B; ℤ)` is `ωⁿ(f, g)` for a map `g` that agrees with the
given map `f` on `B`. -/
theorem exists_differenceClass_eq (f : C(U, V)) (u : integralPairCohomology B (m + 1)) :
    ∃ (g : C(U, V)) (h : EqOn f g B), differenceClass h o.generator = u := by
  let H : Subgroup W := ⊥
  let := identityMulAction H V
  have : ContinuousSMul H V := ⟨continuous_snd⟩
  have hG (f : C(U, V)) (w : H) (u : U) : f (w • u) = w • f u := by
    rw [Subsingleton.elim w 1, one_smul, one_smul]
  have hfree (u : U) (_ : u ∉ B) : MulAction.stabilizer H u = ⊥ := Subsingleton.elim _ _
  have := isIso_repEvaluation (W := H) T o
  have hdim' : (univ : Set U) ⊆ (K.restrict H).skeletonLT (m + 2) := hdim
  obtain ⟨v, rfl⟩ :=
    ((K.restrict H).forgetClass_bijective hdim' (repEvaluation H o)).2 u
  obtain ⟨g, hg, h, rfl⟩ := (K.restrict H).exists_wholeDifference_eq hdim' T hfree (hG f) v
  exact ⟨g, h, ((K.restrict H).forgetClass_wholeDifference hdim' T o hfree (hG f) hg h).symm⟩

end Ordinary

end TopComb
