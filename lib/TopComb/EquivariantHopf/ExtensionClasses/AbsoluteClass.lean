module

public import TopComb.EquivariantHopf.ExtensionClasses.Classification

/-!
# Equivariant maps with homotopic restrictions and their absolute classes

Let a finite group `W` act on `U`, let `(U, B)` be a relative `W`-complex of dimension at most
`n = m + 1 ≥ 1` with free cells, and let `V` be an `(n - 1)`-connected `W`-space with `πₙ V ≅ ℤ` and
a generator `z(V)` of `Hⁿ(V; ℤ)`. We study the classes `f^* z(V) ∈ Hⁿ(U; ℤ)` of `W`-maps
`f : U → V`. These are the steps for one orbit type of Theorem 5.4 in A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer,
1996, pp. 105–107. As before `ω = Σ_w ε(w⁻¹) w` with the orientation behaviour `ε` of `V`.

* `TopComb.RelGCWComplex.exists_absoluteWeightedNorm_eq`: if `f` and `g` are `W`-homotopic on `B`,
  then `f^* z(V) - g^* z(V) ∈ ω · Hⁿ(U; ℤ)`.
* `TopComb.RelGCWComplex.exists_pair_absoluteWeightedNorm`: if `Hⁿ(B; ℤ) = 0`, every `W`-map `B → V`
  has, for each `β ∈ Hⁿ(U; ℤ)`, two equivariant extensions with
  `f^* z(V) - g^* z(V) = ω · β`.
* `TopComb.RelGCWComplex.absoluteForgetClass`: the map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U; ℤ)`;
  `TopComb.RelGCWComplex.absoluteForgetClass_injective_iff`: it is injective if and only if
  `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, B; ℤ)` is injective and `j^*` is injective on `ω · Hⁿ(U, B; ℤ)`.
* `TopComb.RelGCWComplex.exists_equivariant_homotopy_of_absolute`: if this map is injective, a
  `W`-homotopy on `B` between two `W`-maps with the same class extends to `U`.
* `TopComb.RelGCWComplex.absoluteForgetClass_injective_iff_homotopicRel`: the map is injective if
  and only if any two `W`-maps that agree on `B` and have the same class are `W`-homotopic relative
  to `B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set unitInterval

namespace TopComb

open Fundamental RelGCWComplex RelGCWComplex.SkeletonGMap

namespace RelGCWComplex

variable {W U V : Type} [Group W] [TopologicalSpace U] [TopologicalSpace V] {B : Set U} {m : ℕ}
  [TopologicalSpace W] [DiscreteTopology W] [T2Space U] [MulAction W U]
  [ContinuousSMul W U] [MulAction W V] [ContinuousSMul W V]
  (K : RelGCWComplex.{0, 0} W (univ : Set U) B) (hdim : (univ : Set U) ⊆ K.skeletonLT (m + 2))

/-- The map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, B; ℤ) → Hⁿ(U; ℤ)`, for an identification of `Hⁿ(V; ℤ)` with
`ℤ`; it forgets the action and the subspace. -/
def absoluteForgetClass (o : CohomologyOrientation V (m + 1)) :
    K.cellularCohomology ℤ (homologyRep W ℤ V (m + 1)) (m + 1) →+ integralCohomology U (m + 1) :=
  (pairToSpace B (m + 1)).toAddMonoidHom.comp (K.forgetClass hdim (repEvaluation W o))

theorem absoluteForgetClass_apply (o : CohomologyOrientation V (m + 1))
    (v : K.cellularCohomology ℤ (homologyRep W ℤ V (m + 1)) (m + 1)) :
    K.absoluteForgetClass hdim o v =
      pairToSpace B (m + 1) (K.forgetClass hdim (repEvaluation W o) v) :=
  rfl

variable (T : CyclicTarget V m) (o : CohomologyOrientation V (m + 1))

include T in
/-- **The absolute class of a difference cochain.** For every equivariant homotopy between the
restrictions of two `W`-maps to `Uₙ₋₁` the class of the difference cochain in `Hⁿ(U; ℤ)` is
`f^* z(V) - g^* z(V)`. -/
theorem absoluteForgetClass_gammaExtended {f g : C(U, V)}
    (hf : ∀ (w : W) u, f (w • u) = w • f u) (hg : ∀ (w : W) u, g (w • u) = w • g u)
    (k : (K.ofWhole f hf (m + 1)).BelowHomotopy (K.ofWhole g hg (m + 1))) :
    K.absoluteForgetClass hdim o (k.gammaExtended (K.ofWhole_extendable f hf _)
      (K.ofWhole_extendable g hg _)) =
        integralPullback f (m + 1) o.generator - integralPullback g (m + 1) o.generator := by
  obtain ⟨a', he, F, hF, -⟩ := k.exists_lift (c := K.ofWhole f hf (m + 1)) (fun _ _ ↦ rfl)
  obtain ⟨f', hf', rfl⟩ : ∃ (f' : C(U, V)) (hf' : ∀ (w : W) u, f' (w • u) = w • f' u),
      a' = K.ofWhole f' hf' (m + 1) :=
    ⟨a'.toFun.comp (K.intoSkeleton hdim), fun w u ↦ a'.map_smul w ⟨u, hdim (mem_univ u)⟩, rfl⟩
  have h : EqOn f' g B := fun x hx ↦ he x (K.base_subset_skeletonLT _ hx)
  have h1 : f.Homotopic f' := ⟨F.compContinuousMap (K.intoSkeleton hdim)⟩
  rw [K.absoluteForgetClass_apply, K.forgetClass_gammaExtended, k.difference_eq ℤ he F hF,
    ← BelowHomotopy.difference_constant ℤ he,
    K.cochainClass_difference hdim T o hf' hg h (.constant he) fun _ _ ↦ rfl,
    pairToSpace_differenceClass, integralPullback_eq_of_homotopic h1]

variable [Nonempty V] (hfree : ∀ u ∉ B, MulAction.stabilizer W u = ⊥)

include T hfree

section Finite

variable [Fintype W]

include hdim

/-- **Theorem 5.4(b) for one free pair.** If the restrictions of two `W`-maps `f, g : U → V` to `B`
are `W`-homotopic, then `f^* z(V) - g^* z(V) = ω · β` for some `β ∈ Hⁿ(U; ℤ)`. -/
theorem exists_absoluteWeightedNorm_eq {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : I × U → V) (hc : ContinuousOn h (univ ×ˢ B))
    (hG : ∀ (w : W) t, ∀ b ∈ B, h (t, w • b) = w • h (t, b))
    (h0 : ∀ b ∈ B, h (0, b) = f b) (h1 : ∀ b ∈ B, h (1, b) = g b) :
    ∃ β : integralCohomology U (m + 1),
      integralPullback f (m + 1) o.generator - integralPullback g (m + 1) o.generator =
        absoluteWeightedNorm U (orientationSign (G := W) o) (m + 1) β := by
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨k, -⟩ := K.exists_belowHomotopy (fun u _ ↦ hfree u) T.hurewicz.connected
    (K.ofWhole f hf (m + 1)) (K.ofWhole g hg (m + 1)) (baseHomotopy h hc h0 h1)
    fun w t b ↦ hG w t b b.2
  obtain ⟨ν, hs, hν, -⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  obtain ⟨u, hu⟩ := hs (k.gammaExtended (K.ofWhole_extendable f hf _) (K.ofWhole_extendable g hg _))
  refine ⟨pairToSpace B (m + 1) u, ?_⟩
  rw [← K.absoluteForgetClass_gammaExtended hdim T o hf hg k, ← hu, K.absoluteForgetClass_apply,
    hν, pairToSpace_weightedNorm]

/-- **Theorem 5.4(c) for one free pair.** Let `Hⁿ(B; ℤ) = 0`. Every `W`-map `f : B → V` has, for
each `β ∈ Hⁿ(U; ℤ)`, equivariant extensions `f₁, f₂ : U → V` with
`f₁^* z(V) = f₂^* z(V) + ω · β`. The map `f₂` can be prescribed. -/
theorem exists_pair_absoluteWeightedNorm (hB : IsZero (integralCohomology B (m + 1)))
    {f₂ : C(U, V)} (hf₂ : ∀ (w : W) u, f₂ (w • u) = w • f₂ u) (β : integralCohomology U (m + 1)) :
    ∃ f₁ : C(U, V), (∀ (w : W) u, f₁ (w • u) = w • f₁ u) ∧ EqOn f₁ f₂ B ∧
      integralPullback f₁ (m + 1) o.generator = integralPullback f₂ (m + 1) o.generator +
        absoluteWeightedNorm U (orientationSign (G := W) o) (m + 1) β := by
  obtain ⟨u, rfl⟩ := pairToSpace_surjective hB β
  obtain ⟨f₁, hf₁, h, hu⟩ := K.exists_differenceClass_eq_weightedNorm hdim T o hfree hf₂ (-u)
  refine ⟨f₁, hf₁, h.symm, ?_⟩
  have h1 := pairToSpace_differenceClass h o.generator
  rw [hu, map_neg, map_neg, pairToSpace_weightedNorm] at h1
  rw [neg_eq_iff_eq_neg.1 h1, neg_sub, add_sub_cancel]

omit [Nonempty V] in
/-- The map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U; ℤ)` is injective if and only if the map to `Hⁿ(U, B; ℤ)` is
injective and the kernel of `j^* : Hⁿ(U, B; ℤ) → Hⁿ(U; ℤ)` meets `ω · Hⁿ(U, B; ℤ)` only in `0`. -/
theorem absoluteForgetClass_injective_iff :
    Function.Injective (K.absoluteForgetClass hdim o) ↔
      Function.Injective (K.forgetClass hdim (repEvaluation W o)) ∧
      ∀ u : integralPairCohomology B (m + 1),
        pairToSpace B (m + 1) (weightedNorm K.mapsTo_translation (orientationSign (G := W) o)
          (m + 1) u) = 0 →
            weightedNorm K.mapsTo_translation (orientationSign (G := W) o) (m + 1) u = 0 := by
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨ν, hs, hν, -⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  constructor
  · intro h
    refine ⟨h.of_comp (f := pairToSpace B (m + 1)), fun u hu ↦ ?_⟩
    rw [← hν] at hu ⊢
    rw [(injective_iff_map_eq_zero _).1 h (ν u) hu, map_zero]
  · rintro ⟨h1, h2⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨u, rfl⟩ := hs v
    refine (injective_iff_map_eq_zero _).1 h1 _ ?_
    rw [K.absoluteForgetClass_apply, hν] at hv
    rw [hν]
    exact h2 u hv

end Finite

/-- **Extension of homotopies.** Let `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U; ℤ)` be injective, and let `f` and `g`
be `W`-maps with `f^* z(V) = g^* z(V)`. Every `W`-homotopy between their restrictions to `B` extends
to a `W`-homotopy between `f` and `g`. -/
theorem exists_equivariant_homotopy_of_absolute
    (hinj : Function.Injective (K.absoluteForgetClass hdim o))
    {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u)
    (hd : integralPullback f (m + 1) o.generator = integralPullback g (m + 1) o.generator)
    (h : I × U → V) (hc : ContinuousOn h (univ ×ˢ B))
    (hG : ∀ (w : W) t, ∀ b ∈ B, h (t, w • b) = w • h (t, b))
    (h0 : ∀ b ∈ B, h (0, b) = f b) (h1 : ∀ b ∈ B, h (1, b) = g b) :
    ∃ F : C(I × U, V), (∀ (w : W) t u, F (t, w • u) = w • F (t, u)) ∧
      (∀ u, F (0, u) = f u) ∧ (∀ u, F (1, u) = g u) ∧ ∀ t, ∀ b ∈ B, F (t, b) = h (t, b) := by
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy (fun u _ ↦ hfree u) T.hurewicz.connected
    (K.ofWhole f hf (m + 1)) (K.ofWhole g hg (m + 1)) (baseHomotopy h hc h0 h1)
    fun w t b ↦ hG w t b b.2
  have hz : k.gammaExtended (K.ofWhole_extendable f hf _) (K.ofWhole_extendable g hg _) = 0 := by
    refine (injective_iff_map_eq_zero _).1 hinj _ ?_
    rw [K.absoluteForgetClass_gammaExtended hdim T o hf hg k, hd, sub_self]
  obtain ⟨F, hF, hFk⟩ := (T.hurewicz.gammaExtended_zero_iff (fun u _ ↦ hfree u) k _ _).1 hz
  let j : C(I × U, I × K.skeletonLT (m + 2)) :=
    ⟨fun p ↦ (p.1, K.intoSkeleton hdim p.2), by fun_prop⟩
  exact ⟨F.toContinuousMap.comp j, fun w t u ↦ hF w t ⟨u, hdim (mem_univ _)⟩,
    fun u ↦ F.map_zero_left _, fun u ↦ F.map_one_left _,
    fun t b hb ↦ (hFk t ⟨b, hb⟩).trans (hk t ⟨b, hb⟩)⟩

/-- **Theorem 5.4(d) for one free pair, relative to `B`.** Suppose that there is a `W`-map `U → V`.
The map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U; ℤ)` is injective if and only if any two `W`-maps `f, g : U → V`
which agree on `B` and satisfy `f^* z(V) = g^* z(V)` are `W`-homotopic relative to `B`. -/
theorem absoluteForgetClass_injective_iff_homotopicRel
    (hex : ∃ f : C(U, V), ∀ (w : W) u, f (w • u) = w • f u) :
    Function.Injective (K.absoluteForgetClass hdim o) ↔
      ∀ f g : C(U, V), (∀ (w : W) u, f (w • u) = w • f u) → (∀ (w : W) u, g (w • u) = w • g u) →
        EqOn f g B →
        integralPullback f (m + 1) o.generator = integralPullback g (m + 1) o.generator →
          EquivariantHomotopicRel W f g B := by
  have key {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
      (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B) :
      K.absoluteForgetClass hdim o (K.wholeDifference T hfree hf hg h) =
        integralPullback f (m + 1) o.generator - integralPullback g (m + 1) o.generator := by
    rw [K.absoluteForgetClass_apply, K.forgetClass_wholeDifference hdim T o,
      pairToSpace_differenceClass]
  constructor
  · intro hinj f g hf hg h hd
    rw [← K.wholeDifference_eq_zero_iff hdim T hfree hf hg h]
    refine (injective_iff_map_eq_zero _).1 hinj _ ?_
    rw [key, hd, sub_self]
  · intro H
    obtain ⟨f, hf⟩ := hex
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨g, hg, h, rfl⟩ := K.exists_wholeDifference_eq hdim T hfree hf v
    rw [key, sub_eq_zero] at hv
    exact (K.wholeDifference_eq_zero_iff hdim T hfree hf hg h).2 (H f g hf hg h hv)

end RelGCWComplex

end TopComb
