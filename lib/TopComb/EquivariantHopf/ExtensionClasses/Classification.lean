module

public import TopComb.EquivariantHopf.ExtensionClasses.Difference

/-!
# The classification of extensions relative to a subcomplex

Let `(U, B)` be a relative complex of dimension at most `n = m + 1 ≥ 1` and let `V` be an
`(n - 1)`-connected space with `πₙ V ≅ ℤ` and a generator `z(V)` of `Hⁿ(V; ℤ)`. We prove the
statements of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant
Maps*, Lecture Notes in Math. 1632, Springer, 1996, Section 5.3.2, pp. 102–105, for relative
`W`-complexes of a finite group `W` with free cells. The orientation behaviour of `V` is
`ε : W → {1, -1}`, and `ω = Σ_w ε(w⁻¹) w`.

* `TopComb.exists_extensionClasses_equiv` (Proposition 5.2): for an extension `f` of a map on `B`,
  `g ↦ ωⁿ(g, f)` identifies the homotopy classes relative to `B` of the extensions with
  `Hⁿ(U, B; ℤ)`.
* `TopComb.RelGCWComplex.exists_weightedNorm_eq_differenceClass`,
  `TopComb.RelGCWComplex.exists_differenceClass_eq_weightedNorm`,
  `TopComb.RelGCWComplex.exists_equivariant_homotopy_iff` (Basic Lemma): the classes `ωⁿ(f, g)` of
  equivariant extensions are the elements of `ω · Hⁿ(U, B; ℤ)`; an equivariant homotopy on
  `B ∪ Uₙ₋₁` extends to an equivariant homotopy on `U` if it extends to a homotopy.
* `TopComb.RelGCWComplex.exists_equivariantExtensionClasses_equiv`,
  `TopComb.RelGCWComplex.exists_equivariantExtensionClasses_map` (Corollary 5.2): the equivariant
  classes correspond to `𝔥ⁿ_W(U, B; Hₙ V)`. The map `g ↦ ωⁿ(g, f)` on equivariant classes has the
  image `ω · Hⁿ(U, B; ℤ)`, and it is injective if and only if `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, B; ℤ)` is
  injective.
* `TopComb.RelGCWComplex.exists_coinvariants_classification`: the equivariant classes correspond to
  the coinvariants of `Hⁿ(U, B; ℤ)` for the action `w ↦ ε(w⁻¹) w^*`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set unitInterval

namespace TopComb

open Fundamental RelGCWComplex RelGCWComplex.SkeletonGMap

variable {W U V : Type} [Group W] [TopologicalSpace U] [TopologicalSpace V] {B : Set U} {m : ℕ}

/-! ### Classes of extensions -/

/-- The homotopy classes, relative to `B`, of the extensions `U → V` of a map `f : B → V`. -/
def extensionSetoid (f : C(B, V)) : Setoid {g : C(U, V) // ∀ b : B, g b = f b} where
  r g g' := g.1.HomotopicRel g'.1 B
  iseqv := ⟨fun g ↦ .refl g.1, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

/-- The set of homotopy classes, relative to `B`, of the extensions of a map `f : B → V`. -/
abbrev ExtensionClasses (f : C(B, V)) : Type := Quotient (extensionSetoid (U := U) f)

/-- The `W`-homotopy classes, relative to `B`, of the equivariant extensions of a map
`f : B → V`. -/
def equivariantExtensionSetoid (W : Type) [Group W] [MulAction W U] [MulAction W V] (f : C(B, V)) :
    Setoid {g : C(U, V) // (∀ (w : W) u, g (w • u) = w • g u) ∧ ∀ b : B, g b = f b} where
  r g g' := EquivariantHomotopicRel W g.1 g'.1 B
  iseqv := ⟨fun g ↦ .refl g.2.1, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

/-- The set of `W`-homotopy classes, relative to `B`, of the equivariant extensions of a map
`f : B → V`. -/
abbrev EquivariantExtensionClasses (W : Type) [Group W] [MulAction W U] [MulAction W V]
    (f : C(B, V)) : Type := Quotient (equivariantExtensionSetoid (U := U) W f)

theorem eqOn_of_extends {f : C(B, V)} {g g' : C(U, V)} (h : ∀ b : B, g b = f b)
    (h' : ∀ b : B, g' b = f b) : EqOn g g' B :=
  fun b hb ↦ (h ⟨b, hb⟩).trans (h' ⟨b, hb⟩).symm

/-! ### Maps without a group action -/

section Ordinary

variable [TopologicalSpace W] [DiscreteTopology W] [T2Space U] [MulAction W U]
  [ContinuousSMul W U] [Nonempty V] (K : RelGCWComplex.{0, 0} W (univ : Set U) B)
  (hdim : (univ : Set U) ⊆ K.skeletonLT (m + 2)) (T : CyclicTarget V m)
  (o : CohomologyOrientation V (m + 1))

include K hdim T

omit [T2Space U] in
/-- Every map `B → V` extends to `U`. -/
theorem exists_extension (f : C(B, V)) : ∃ g : C(U, V), ∀ b : B, g b = f b := by
  let H : Subgroup W := ⊥
  let := identityMulAction H V
  have : ContinuousSMul H V := ⟨continuous_snd⟩
  have hfree (u : U) (_ : u ∉ B) : MulAction.stabilizer H u = ⊥ := Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := (K.restrict H).exists_skeletal_extension (n := m + 1) (fun u _ ↦ hfree u)
    T.hurewicz.connected f fun w b ↦ by
      have h : (⟨w • b.1, (K.restrict H).smul_mem_base w b.2⟩ : B) = b := by
        rw [Subsingleton.elim w 1]
        exact Subtype.ext (one_smul H b.1)
      rw [h, Subsingleton.elim w 1, one_smul]
  exact ⟨a.toFun.comp ((K.restrict H).intoSkeleton hdim), fun b ↦ DFunLike.congr_fun ha b⟩

/-- **Proposition 5.2, p. 102.** Let `f₁ : U → V` be an extension of `f : B → V`. Then
`g ↦ ωⁿ(g, f₁)` is a bijection from the homotopy classes, relative to `B`, of the extensions of `f`
onto `Hⁿ(U, B; ℤ)`. -/
theorem exists_extensionClasses_equiv {f : C(B, V)} {f₁ : C(U, V)} (h₁ : ∀ b : B, f₁ b = f b) :
    ∃ Φ : ExtensionClasses (U := U) f ≃ integralPairCohomology B (m + 1),
      ∀ g : {g : C(U, V) // ∀ b : B, g b = f b},
        Φ (Quotient.mk (extensionSetoid f) g) =
          differenceClass (eqOn_of_extends g.2 h₁) o.generator := by
  have key (g g' : {g : C(U, V) // ∀ b : B, g b = f b}) :
      differenceClass (eqOn_of_extends g.2 h₁) o.generator =
        differenceClass (eqOn_of_extends g'.2 h₁) o.generator ↔ g.1.HomotopicRel g'.1 B := by
    rw [homotopicRel_iff_differenceClass_eq_zero K hdim T o (eqOn_of_extends g.2 g'.2),
      ← add_eq_right, ← differenceClass_add (eqOn_of_extends g.2 g'.2) (eqOn_of_extends g'.2 h₁)]
  refine ⟨Equiv.ofBijective (Quotient.lift
    (fun g ↦ differenceClass (eqOn_of_extends g.2 h₁) o.generator) fun g g' h ↦ (key g g').2 h)
    ⟨?_, fun u ↦ ?_⟩, fun _ ↦ rfl⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro g g' h
    exact Quotient.sound ((key g g').1 h)
  · obtain ⟨g, h, hg⟩ := exists_differenceClass_eq K hdim T o f₁ (-u)
    refine ⟨Quotient.mk _ ⟨g, fun b ↦ (h b.2).symm.trans (h₁ b)⟩, ?_⟩
    exact (differenceClass_symm h _).trans (by rw [hg, neg_neg])

end Ordinary

/-! ### Equivariant maps -/

namespace RelGCWComplex

variable [TopologicalSpace W] [DiscreteTopology W] [T2Space U] [MulAction W U]
  [ContinuousSMul W U] [MulAction W V] [ContinuousSMul W V] [Nonempty V]
  (K : RelGCWComplex.{0, 0} W (univ : Set U) B) (hdim : (univ : Set U) ⊆ K.skeletonLT (m + 2))
  (T : CyclicTarget V m) (o : CohomologyOrientation V (m + 1))
  (hfree : ∀ u ∉ B, MulAction.stabilizer W u = ⊥)

include hdim T hfree

omit [DiscreteTopology W] [T2Space U] in
/-- Every equivariant map `B → V` extends to an equivariant map on `U`. -/
theorem exists_equivariant_extension (f : C(B, V))
    (hf : ∀ (w : W) (b : B), f ⟨w • b.1, K.smul_mem_base w b.2⟩ = w • f b) :
    ∃ g : C(U, V), (∀ (w : W) u, g (w • u) = w • g u) ∧ ∀ b : B, g b = f b := by
  obtain ⟨a, ha⟩ := K.exists_skeletal_extension (n := m + 1) (fun u _ ↦ hfree u)
    T.hurewicz.connected f hf
  exact ⟨a.toFun.comp (K.intoSkeleton hdim), fun w u ↦ a.map_smul w ⟨u, hdim (mem_univ u)⟩,
    fun b ↦ DFunLike.congr_fun ha b⟩

variable [Fintype W]

/-- **Basic Lemma (i), p. 103.** The class `ωⁿ(f, g)` of two equivariant maps that agree on `B` is
in `ω · Hⁿ(U, B; ℤ)`. -/
theorem exists_weightedNorm_eq_differenceClass {f g : C(U, V)}
    (hf : ∀ (w : W) u, f (w • u) = w • f u) (hg : ∀ (w : W) u, g (w • u) = w • g u)
    (h : EqOn f g B) : ∃ u : integralPairCohomology B (m + 1),
      weightedNorm K.mapsTo_translation (orientationSign (G := W) o) (m + 1) u =
        differenceClass h o.generator := by
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨ν, hs, hν, -⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  obtain ⟨u, hu⟩ := hs (K.wholeDifference T hfree hf hg h)
  exact ⟨u, by rw [← hν, hu, K.forgetClass_wholeDifference hdim T o]⟩

/-- **Basic Lemma (ii), p. 103.** For an equivariant map `f` and `u ∈ Hⁿ(U, B; ℤ)` there is an
equivariant map `g` which agrees with `f` on `B` and satisfies `ωⁿ(f, g) = ω · u`. -/
theorem exists_differenceClass_eq_weightedNorm {f : C(U, V)}
    (hf : ∀ (w : W) u, f (w • u) = w • f u) (u : integralPairCohomology B (m + 1)) :
    ∃ (g : C(U, V)) (_ : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B),
      differenceClass h o.generator =
        weightedNorm K.mapsTo_translation (orientationSign (G := W) o) (m + 1) u := by
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨ν, -, hν, -⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  obtain ⟨g, hg, h, hv⟩ := K.exists_wholeDifference_eq hdim T hfree hf (ν u)
  exact ⟨g, hg, h, by rw [← hν, ← hv, K.forgetClass_wholeDifference hdim T o]⟩

omit [Fintype W]

/-- **Basic Lemma (iii), p. 103.** Let `f, g : U → V` be equivariant and let `h` be an equivariant
homotopy between their restrictions to `B ∪ Uₙ₋₁`. It extends to an equivariant homotopy between `f`
and `g` if and only if it extends to a homotopy between `f` and `g`. -/
theorem exists_equivariant_homotopy_iff {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : I × U → V)
    (hG : ∀ (w : W) t, ∀ u ∈ K.skeletonLT (m + 1), h (t, w • u) = w • h (t, u)) :
    (∃ F : f.Homotopy g, (∀ (w : W) t u, F (t, w • u) = w • F (t, u)) ∧
      ∀ t, ∀ u ∈ K.skeletonLT (m + 1), F (t, u) = h (t, u)) ↔
    ∃ F : f.Homotopy g, ∀ t, ∀ u ∈ K.skeletonLT (m + 1), F (t, u) = h (t, u) := by
  refine ⟨fun ⟨F, _, hF⟩ ↦ ⟨F, hF⟩, ?_⟩
  rintro ⟨F, hF⟩
  let L := K.relSkeletonLT (m + 1)
  have hL1 : L.skeletonLT (m + 1) = K.skeletonLT (m + 1) := by
    rw [relSkeletonLT_skeletonLT, max_self]
  have hL2 : (univ : Set U) ⊆ L.skeletonLT (m + 2) := by
    rw [relSkeletonLT_skeletonLT, Nat.max_eq_left (Nat.le_succ _)]
    exact hdim
  have hLf : ∀ u ∈ (univ : Set U), u ∉ K.skeletonLT (m + 1) → MulAction.stabilizer W u = ⊥ :=
    fun u _ hu ↦ hfree u fun hb ↦ hu (K.base_subset_skeletonLT _ hb)
  let k : (L.ofWhole f hf (m + 1)).BelowHomotopy (L.ofWhole g hg (m + 1)) := {
    homotopy := F.compContinuousMap ⟨Subtype.val, continuous_subtype_val⟩
    map_smul := fun w t x ↦ by
      have hx := hL1.subset x.2
      exact (hF t _ (K.smul_mem_skeletonLT w hx)).trans
        ((hG w t x.1 hx).trans (congrArg (w • ·) (hF t x.1 hx).symm)) }
  have hk : k.difference ℤ = 0 := k.difference_zero_of_extends ℤ
    (F.compContinuousMap ⟨Subtype.val, continuous_subtype_val⟩) fun _ _ ↦ rfl
  have hz := k.gammaExtended_eq_zero_of_boundary (L.ofWhole_extendable f hf _)
    (L.ofWhole_extendable g hg _) ⟨0, by rw [hk, comp_zero]⟩
  obtain ⟨F', hF', hb⟩ := (T.hurewicz.gammaExtended_zero_iff hLf k _ _).1 hz
  exact ⟨F'.compContinuousMap (L.intoSkeleton hL2), fun w t u ↦ hF' w t ⟨u, hL2 (mem_univ u)⟩,
    fun t u hu ↦ (hb t ⟨u, hu⟩).trans (hF t u hu)⟩

/-- **Corollary 5.2, p. 105, equivariant cohomology.** Let `f₁ : U → V` be an equivariant extension
of `f : B → V`. The `W`-homotopy classes, relative to `B`, of the equivariant extensions of `f`
correspond to the elements of `𝔥ⁿ_W(U, B; Hₙ V)`. -/
theorem exists_equivariantExtensionClasses_equiv {f : C(B, V)} {f₁ : C(U, V)}
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u) (h₁ : ∀ b : B, f₁ b = f b) :
    ∃ Φ : EquivariantExtensionClasses (U := U) W f ≃
        K.cellularCohomology ℤ (homologyRep W ℤ V (m + 1)) (m + 1),
      ∀ g : {g : C(U, V) // (∀ (w : W) u, g (w • u) = w • g u) ∧ ∀ b : B, g b = f b},
        Φ (Quotient.mk (equivariantExtensionSetoid W f) g) =
          K.wholeDifference T hfree g.2.1 hf₁ (eqOn_of_extends g.2.2 h₁) := by
  have key (g g' : {g : C(U, V) // (∀ (w : W) u, g (w • u) = w • g u) ∧ ∀ b : B, g b = f b}) :
      K.wholeDifference T hfree g.2.1 hf₁ (eqOn_of_extends g.2.2 h₁) =
        K.wholeDifference T hfree g'.2.1 hf₁ (eqOn_of_extends g'.2.2 h₁) ↔
          EquivariantHomotopicRel W g.1 g'.1 B := by
    rw [← K.wholeDifference_eq_zero_iff hdim T hfree g.2.1 g'.2.1 (eqOn_of_extends g.2.2 g'.2.2),
      ← add_eq_right, ← K.wholeDifference_add T hfree g.2.1 g'.2.1 hf₁]
  refine ⟨Equiv.ofBijective (Quotient.lift
    (fun g ↦ K.wholeDifference T hfree g.2.1 hf₁ (eqOn_of_extends g.2.2 h₁))
      fun g g' h ↦ (key g g').2 h) ⟨?_, fun v ↦ ?_⟩, fun _ ↦ rfl⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro g g' h
    exact Quotient.sound ((key g g').1 h)
  · obtain ⟨g, hg, h, hv⟩ := K.exists_wholeDifference_eq hdim T hfree hf₁ (-v)
    refine ⟨Quotient.mk _ ⟨g, hg, fun b ↦ (h b.2).symm.trans (h₁ b)⟩, ?_⟩
    have h2 := K.wholeDifference_add T hfree hf₁ hg hf₁ h h.symm
    rw [(K.wholeDifference_eq_zero_iff hdim T hfree hf₁ hf₁ _).2 (.refl hf₁), hv] at h2
    exact (neg_eq_of_add_eq_zero_right h2.symm).symm.trans (neg_neg v)

variable [Fintype W]

/-- **Corollary 5.2, p. 105, ordinary cohomology.** Let `f₁ : U → V` be an equivariant extension of
`f : B → V`. The map `g ↦ ωⁿ(g, f₁)` from the `W`-homotopy classes, relative to `B`, of the
equivariant extensions of `f` to `Hⁿ(U, B; ℤ)` has the image `ω · Hⁿ(U, B; ℤ)`. It is injective, and
so a bijection onto `ω · Hⁿ(U, B; ℤ)`, if and only if the forgetful map
`𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, B; ℤ)` is injective. -/
theorem exists_equivariantExtensionClasses_map {f : C(B, V)} {f₁ : C(U, V)}
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u) (h₁ : ∀ b : B, f₁ b = f b) :
    ∃ Θ : EquivariantExtensionClasses (U := U) W f → integralPairCohomology B (m + 1),
      (∀ g : {g : C(U, V) // (∀ (w : W) u, g (w • u) = w • g u) ∧ ∀ b : B, g b = f b},
        Θ (Quotient.mk (equivariantExtensionSetoid W f) g) =
          differenceClass (eqOn_of_extends g.2.2 h₁) o.generator) ∧
      range Θ = range (weightedNorm K.mapsTo_translation (orientationSign (G := W) o) (m + 1)) ∧
      (Function.Injective Θ ↔ Function.Injective (K.forgetClass hdim (repEvaluation W o))) := by
  obtain ⟨Φ, hΦ⟩ := K.exists_equivariantExtensionClasses_equiv hdim T hfree hf₁ h₁
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨ν, hs, hν, -⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  refine ⟨K.forgetClass hdim (repEvaluation W o) ∘ Φ, fun g ↦ ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hΦ, K.forgetClass_wholeDifference hdim T o]
  · rw [Φ.surjective.range_comp, ← hs.range_comp]
    exact congrArg range (funext hν)
  · exact Φ.injective_comp _

/-- **The equivariant classes as coinvariants.** Let `f₁ : U → V` be an equivariant extension of
`f : B → V`. The homomorphism `ν` of `TopComb.RelGCWComplex.exists_normClass` identifies the
equivariant extension classes of `f` with the quotient of `Hⁿ(U, B; ℤ)` by the sums of elements
`u - ε(w⁻¹) w^* u`. The extension with the class of `u` satisfies `ωⁿ(g, f₁) = ω · u`. -/
theorem exists_coinvariants_classification {f : C(B, V)} {f₁ : C(U, V)}
    (hf₁ : ∀ (w : W) u, f₁ (w • u) = w • f₁ u) (h₁ : ∀ b : B, f₁ b = f b) :
    ∃ Ψ : integralPairCohomology B (m + 1) → EquivariantExtensionClasses (U := U) W f,
      Function.Surjective Ψ ∧
      Ψ 0 = Quotient.mk (equivariantExtensionSetoid W f) ⟨f₁, hf₁, h₁⟩ ∧
      (∀ u u', Ψ u = Ψ u' ↔ ∃ c : W → integralPairCohomology B (m + 1), u - u' = ∑ w : W,
        (c w - ((orientationSign (G := W) o w⁻¹ : ℤˣ) : ℤ) •
          pairPullback (translation U w) (K.mapsTo_translation w) (m + 1) (c w))) ∧
      ∀ u, ∀ g : {g : C(U, V) // (∀ (w : W) u, g (w • u) = w • g u) ∧ ∀ b : B, g b = f b},
        Ψ u = Quotient.mk (equivariantExtensionSetoid W f) g →
          differenceClass (eqOn_of_extends g.2.2 h₁) o.generator =
            weightedNorm K.mapsTo_translation (orientationSign (G := W) o) (m + 1) u := by
  obtain ⟨Φ, hΦ⟩ := K.exists_equivariantExtensionClasses_equiv hdim T hfree hf₁ h₁
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨ν, hs, hν, -, hk⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  refine ⟨Φ.symm ∘ ν, Φ.symm.surjective.comp hs, ?_, fun u u' ↦ ?_, fun u g hg ↦ ?_⟩
  · rw [Function.comp_apply, map_zero, Equiv.symm_apply_eq, hΦ]
    exact ((K.wholeDifference_eq_zero_iff hdim T hfree hf₁ hf₁ _).2 (.refl hf₁)).symm
  · rw [← hk, Function.comp_apply, Function.comp_apply, Φ.symm.injective.eq_iff, map_sub,
      sub_eq_zero]
  · rw [Function.comp_apply, Equiv.symm_apply_eq, hΦ] at hg
    rw [← hν, hg, K.forgetClass_wholeDifference hdim T o]

end RelGCWComplex

end TopComb
