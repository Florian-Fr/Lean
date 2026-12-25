module

public import TopComb.EquivariantHopf.ExtensionClasses.AbsoluteClass

/-!
# Classes of equivariant maps relative to a smaller subspace

Let a finite group `W` act on `U`, let `(U, B)` be a relative `W`-complex of dimension at most
`n = m + 1 ≥ 1` with free cells, and let `C ⊆ B` be an invariant subspace. Let `V` be an
`(n - 1)`-connected `W`-space with `πₙ V ≅ ℤ` and a generator `z(V)` of `Hⁿ(V; ℤ)`. Two `W`-maps
`f, g : U → V` that agree on `C` have the class `ωⁿ(f, g) = (f - g)^* z(V) ∈ Hⁿ(U, C; ℤ)`. For
`C = ∅` this is the difference `f^* z(V) - g^* z(V)`. We prove the steps for one orbit type of
Theorem 5.4 in A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant
Maps*, Lecture Notes in Math. 1632, Springer, 1996, pp. 105–107, relative to `C`; compare Remark 5.5
there. As before `ω = Σ_w ε(w⁻¹) w` with the orientation behaviour `ε` of `V`.

* `TopComb.pairToPair`: the map `Hⁿ(U, B; ℤ) → Hⁿ(U, C; ℤ)`; `TopComb.pairToPair_surjective`: it is
  onto if `(B, C)` is a relative complex of dimension less than `n`.
* `TopComb.RelGCWComplex.exists_weightedNorm_eq_of_homotopy`: if `f` and `g` agree on `C` and are
  `W`-homotopic on `B` relative to `C`, then `ωⁿ(f, g) ∈ ω · Hⁿ(U, C; ℤ)`.
* `TopComb.RelGCWComplex.exists_absoluteWeightedNorm_eq_pairToSpace`: if `f` and `g` are
  `W`-homotopic on `B`, then `f^* z(V) - g^* z(V) ∈ ω · j^* Hⁿ(U, B; ℤ)`.
* `TopComb.RelGCWComplex.exists_differenceClass_eq_weightedNorm_pairToPair`: the elements `ω · β`,
  for the images `β` of the classes in `Hⁿ(U, B; ℤ)`, are classes of `W`-maps that agree on `B`.
* `TopComb.RelGCWComplex.tripleForgetClass`: the map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, C; ℤ)`;
  `TopComb.RelGCWComplex.exists_equivariant_homotopy_of_triple`: if it is injective, a `W`-homotopy
  on `B` relative to `C` between two `W`-maps with `ωⁿ(f, g) = 0` extends to `U`;
  `TopComb.RelGCWComplex.tripleForgetClass_injective_iff_homotopicRel`: the equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set unitInterval

namespace TopComb

open Fundamental RelGCWComplex RelGCWComplex.SkeletonGMap

/-! ### The cohomology of a triple -/

section Triple

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {B C : Set U} (hCB : C ⊆ B) {n : ℕ}

/-- The map `Hⁿ(U, B; ℤ) → Hⁿ(U, C; ℤ)` for `C ⊆ B ⊆ U`. -/
def pairToPair (n : ℕ) : integralPairCohomology B n →ₗ[ℤ] integralPairCohomology C n :=
  pairPullback (.id U) hCB n

theorem pairToSpace_pairToPair (u : integralPairCohomology B n) :
    pairToSpace C n (pairToPair hCB n u) = pairToSpace B n u := by
  exact (pairToSpace_pairPullback (.id U) hCB u).trans (integralPullback_id n _)

/-- For `B = ∅` the map `j^* : Hⁿ(U, ∅; ℤ) → Hⁿ(U; ℤ)` is bijective. -/
theorem pairToSpace_empty_bijective (n : ℕ) :
    Function.Bijective (pairToSpace (∅ : Set U) n) := by
  have : IsEmpty (TopPair.ofSubset (X := TopCat.of U) ∅).snd :=
    inferInstanceAs (IsEmpty (∅ : Set U))
  exact ConcreteCategory.bijective_of_isIso
    ((TopPair.ofSubset (X := TopCat.of U) ∅).singularCohomologyπ Z ℤ Z n)

variable {f g : C(U, V)}

/-- For `B = ∅` the class of two maps vanishes if and only if they induce the same class. -/
theorem differenceClass_empty_eq_zero_iff (h : EqOn f g ∅) (v : integralCohomology V n) :
    differenceClass h v = 0 ↔ integralPullback f n v = integralPullback g n v := by
  rw [← (map_eq_zero_iff _ (pairToSpace_empty_bijective n).1), pairToSpace_differenceClass,
    sub_eq_zero]

/-- The class of two maps that agree on `B` determines their class relative to `C ⊆ B`. -/
theorem pairToPair_differenceClass (h : EqOn f g B) (h' : EqOn f g C)
    (v : integralCohomology V n) :
    pairToPair hCB n (differenceClass h v) = differenceClass h' v :=
  (differenceClass_comp (.id U) hCB h h' v).symm

theorem pairToPair_weightedNorm {W : Type} [Group W] [MulAction W U] [ContinuousConstSMul W U]
    [Fintype W] (hB : ∀ w : W, MapsTo (translation U w) B B)
    (hC : ∀ w : W, MapsTo (translation U w) C C) (ε : W →* ℤˣ) (u : integralPairCohomology B n) :
    pairToPair hCB n (weightedNorm hB ε n u) = weightedNorm hC ε n (pairToPair hCB n u) := by
  rw [weightedNorm_apply, weightedNorm_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_zsmul]
  refine congrArg _ ?_
  exact (pairPullback_comp _ (hB w) (.id U) hCB u).symm.trans
    (pairPullback_comp (.id U) hCB _ (hC w) u)

/-- **Exactness for a triple.** If `(B, C)` is a relative complex of dimension at most `n`, the
map `Hⁿ⁺¹(U, B; ℤ) → Hⁿ⁺¹(U, C; ℤ)` is onto. -/
theorem pairToPair_surjective {W : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]
    [T2Space U] [MulAction W U] [ContinuousSMul W U] (L : RelGCWComplex.{0, 0} W B C)
    (hL : B ⊆ L.skeletonLT (n + 1)) : Function.Surjective (pairToPair hCB (n + 1)) := by
  intro u
  let T := TopTriple.ofSubset (X := TopCat.of U) hCB
  have hz : IsZero ((TopTriple.innerPair.obj T).singularCohomology Z ℤ Z (n + 1)) := by
    let := L.toRelCWComplex
    have h1 := isZero_singularCohomology_complexBasePair_of_isEmpty_cell_gt B Z Z (d := n)
      (n := n + 1) (fun m hm ↦ ⟨fun j ↦ (L.charMap_center_mem m j.1).2 (L.skeletonLT_mono hm
        (hL (L.skeletonLT_subset _ (L.charMap_center_mem m j.1).1)))⟩) (Nat.lt_succ_self n)
    rwa [complexBasePair_eq_ofInclusion] at h1
  have := ModuleCat.subsingleton_of_isZero hz
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (T.singularCohomology_exact_total Z ℤ Z (n + 1)) u
      (Subsingleton.elim
        (α := (TopTriple.innerPair.obj T).singularCohomology Z ℤ Z (n + 1)) _ _)
  refine ⟨v, Eq.trans ?_ hv⟩
  exact congrArg (fun φ ↦ TopPair.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) φ (n + 1) v)
    (TopTriple.totalToOuter_app_ofSubset (X := TopCat.of U) hCB).symm

end Triple

namespace RelGCWComplex

variable {W U V : Type} [Group W] [TopologicalSpace U] [TopologicalSpace V] {B C : Set U} {m : ℕ}
  [TopologicalSpace W] [DiscreteTopology W] [T2Space U] [MulAction W U]
  [ContinuousSMul W U] [MulAction W V] [ContinuousSMul W V]
  (K : RelGCWComplex.{0, 0} W (univ : Set U) B) (hdim : (univ : Set U) ⊆ K.skeletonLT (m + 2))
  (hCB : C ⊆ B)

/-- The map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, B; ℤ) → Hⁿ(U, C; ℤ)` for `C ⊆ B ⊆ U` and an identification of
`Hⁿ(V; ℤ)` with `ℤ`. -/
def tripleForgetClass (o : CohomologyOrientation V (m + 1)) :
    K.cellularCohomology ℤ (homologyRep W ℤ V (m + 1)) (m + 1) →+
      integralPairCohomology C (m + 1) :=
  (pairToPair hCB (m + 1)).toAddMonoidHom.comp (K.forgetClass hdim (repEvaluation W o))

theorem tripleForgetClass_apply (o : CohomologyOrientation V (m + 1))
    (v : K.cellularCohomology ℤ (homologyRep W ℤ V (m + 1)) (m + 1)) :
    K.tripleForgetClass hdim hCB o v =
      pairToPair hCB (m + 1) (K.forgetClass hdim (repEvaluation W o) v) :=
  rfl

/-- Forgetting also the subspace `C` gives the map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U; ℤ)`. -/
theorem pairToSpace_tripleForgetClass (o : CohomologyOrientation V (m + 1))
    (v : K.cellularCohomology ℤ (homologyRep W ℤ V (m + 1)) (m + 1)) :
    pairToSpace C (m + 1) (K.tripleForgetClass hdim hCB o v) = K.absoluteForgetClass hdim o v :=
  pairToSpace_pairToPair hCB _

/-- For `C = B` the map is the forgetful map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, B; ℤ)`. -/
theorem tripleForgetClass_self (o : CohomologyOrientation V (m + 1)) :
    K.tripleForgetClass hdim (Subset.refl B) o = K.forgetClass hdim (repEvaluation W o) :=
  AddMonoidHom.ext fun _ ↦ pairPullback_id _ _

/-- If `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U; ℤ)` is injective, the map to `Hⁿ(U, C; ℤ)` is injective. -/
theorem tripleForgetClass_injective_of_absolute (o : CohomologyOrientation V (m + 1))
    (h : Function.Injective (K.absoluteForgetClass hdim o)) :
    Function.Injective (K.tripleForgetClass hdim hCB o) := by
  refine Function.Injective.of_comp (f := pairToSpace C (m + 1)) ?_
  exact (funext (K.pairToSpace_tripleForgetClass hdim hCB o) :
    pairToSpace C (m + 1) ∘ K.tripleForgetClass hdim hCB o = K.absoluteForgetClass hdim o) ▸ h

variable (T : CyclicTarget V m) (o : CohomologyOrientation V (m + 1))

include T in
/-- **The class of a difference cochain relative to `C`.** Let `f` and `g` be `W`-maps that agree on
`C`. For every equivariant homotopy between their restrictions to `Uₙ₋₁` which is constant on `C`
the class of the difference cochain in `Hⁿ(U, C; ℤ)` is `ωⁿ(f, g)`. -/
theorem tripleForgetClass_gammaExtended {f g : C(U, V)}
    (hf : ∀ (w : W) u, f (w • u) = w • f u) (hg : ∀ (w : W) u, g (w • u) = w • g u)
    (h : EqOn f g C) (k : (K.ofWhole f hf (m + 1)).BelowHomotopy (K.ofWhole g hg (m + 1)))
    (hk : ∀ t (x : B), (x : U) ∈ C → k.atBase t x = f x) :
    K.tripleForgetClass hdim hCB o (k.gammaExtended (K.ofWhole_extendable f hf _)
      (K.ofWhole_extendable g hg _)) = differenceClass h o.generator := by
  obtain ⟨a', he, F, hF, -⟩ := k.exists_lift (c := K.ofWhole f hf (m + 1)) (fun _ _ ↦ rfl)
  obtain ⟨f', hf', rfl⟩ : ∃ (f' : C(U, V)) (hf' : ∀ (w : W) u, f' (w • u) = w • f' u),
      a' = K.ofWhole f' hf' (m + 1) :=
    ⟨a'.toFun.comp (K.intoSkeleton hdim), fun w u ↦ a'.map_smul w ⟨u, hdim (mem_univ u)⟩, rfl⟩
  have h' : EqOn f' g B := fun x hx ↦ he x (K.base_subset_skeletonLT _ hx)
  rw [K.tripleForgetClass_apply, K.forgetClass_gammaExtended, k.difference_eq ℤ he F hF,
    ← BelowHomotopy.difference_constant ℤ he,
    K.cochainClass_difference hdim T o hf' hg h' (.constant he) fun _ _ ↦ rfl,
    pairToPair_differenceClass hCB h' (h'.mono hCB)]
  refine (differenceClass_transport h (h'.mono hCB)
    (F.compContinuousMap (K.intoSkeleton hdim)) (.refl g) (fun t x hx ↦ ?_) _).symm
  exact (hF t ⟨x, K.base_subset_skeletonLT _ (hCB hx)⟩).trans
    ((hk t ⟨x, hCB hx⟩ hx).trans (h hx))

variable [Nonempty V] (hfree : ∀ u ∉ B, MulAction.stabilizer W u = ⊥)

include T hfree

section Finite

variable [Fintype W] (hC : ∀ w : W, MapsTo (translation U w) C C)

include hdim hCB

/-- **Theorem 5.4(b) for one free pair, relative to `C`.** Let the `W`-maps `f, g : U → V` agree on
`C`, and let their restrictions to `B` be `W`-homotopic relative to `C`. Then
`ωⁿ(f, g) = ω · β` for some `β ∈ Hⁿ(U, C; ℤ)`, which is the image of a class in `Hⁿ(U, B; ℤ)`. -/
theorem exists_weightedNorm_eq_of_homotopy {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g C) (φ : I × U → V)
    (hc : ContinuousOn φ (univ ×ˢ B)) (hG : ∀ (w : W) t, ∀ b ∈ B, φ (t, w • b) = w • φ (t, b))
    (h0 : ∀ b ∈ B, φ (0, b) = f b) (h1 : ∀ b ∈ B, φ (1, b) = g b)
    (hφ : ∀ t, ∀ x ∈ C, φ (t, x) = f x) :
    ∃ u : integralPairCohomology B (m + 1), differenceClass h o.generator =
      weightedNorm hC (orientationSign (G := W) o) (m + 1) (pairToPair hCB (m + 1) u) := by
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy (fun u _ ↦ hfree u) T.hurewicz.connected
    (K.ofWhole f hf (m + 1)) (K.ofWhole g hg (m + 1)) (baseHomotopy φ hc h0 h1)
    fun w t b ↦ hG w t b b.2
  obtain ⟨ν, hs, hν, -⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  obtain ⟨u, hu⟩ := hs (k.gammaExtended (K.ofWhole_extendable f hf _) (K.ofWhole_extendable g hg _))
  refine ⟨u, ?_⟩
  rw [← K.tripleForgetClass_gammaExtended hdim hCB T o hf hg h k fun t x hx ↦
      (hk t x).trans (hφ t x hx), ← hu, K.tripleForgetClass_apply, hν,
    pairToPair_weightedNorm hCB K.mapsTo_translation hC]

omit hCB in
/-- **Theorem 5.4(b) for one free pair, relative to `B`.** If the restrictions of two `W`-maps
`f, g : U → V` to `B` are `W`-homotopic, then `f^* z(V) - g^* z(V)` is `ω · j^* u` for the image of
some `u ∈ Hⁿ(U, B; ℤ)` under `j^* : Hⁿ(U, B; ℤ) → Hⁿ(U; ℤ)`. -/
theorem exists_absoluteWeightedNorm_eq_pairToSpace {f g : C(U, V)}
    (hf : ∀ (w : W) u, f (w • u) = w • f u) (hg : ∀ (w : W) u, g (w • u) = w • g u) (φ : I × U → V)
    (hc : ContinuousOn φ (univ ×ˢ B)) (hG : ∀ (w : W) t, ∀ b ∈ B, φ (t, w • b) = w • φ (t, b))
    (h0 : ∀ b ∈ B, φ (0, b) = f b) (h1 : ∀ b ∈ B, φ (1, b) = g b) :
    ∃ u : integralPairCohomology B (m + 1),
      integralPullback f (m + 1) o.generator - integralPullback g (m + 1) o.generator =
        absoluteWeightedNorm U (orientationSign (G := W) o) (m + 1) (pairToSpace B (m + 1) u) := by
  have hC (w : W) : MapsTo (translation U w) ∅ ∅ := fun _ h ↦ h
  have h : EqOn f g ∅ := fun _ h ↦ absurd h (notMem_empty _)
  obtain ⟨u, hu⟩ := K.exists_weightedNorm_eq_of_homotopy hdim (empty_subset B) T o hfree hC hf hg h
    φ hc hG h0 h1 fun _ _ h ↦ absurd h (notMem_empty _)
  refine ⟨u, ?_⟩
  rw [← pairToSpace_differenceClass h, hu, pairToSpace_weightedNorm, pairToSpace_pairToPair]

/-- **Theorem 5.4(c) for one free pair, relative to `C`.** Let `β ∈ Hⁿ(U, C; ℤ)` be the image of a
class in `Hⁿ(U, B; ℤ)`. For every `W`-map `f₂ : U → V` there is a `W`-map `f₁ : U → V` that agrees
with `f₂` on `B` and satisfies `ωⁿ(f₁, f₂) = ω · β`. -/
theorem exists_differenceClass_eq_weightedNorm_pairToPair {f₂ : C(U, V)}
    (hf₂ : ∀ (w : W) u, f₂ (w • u) = w • f₂ u) (u : integralPairCohomology B (m + 1)) :
    ∃ f₁ : C(U, V), (∀ (w : W) u, f₁ (w • u) = w • f₁ u) ∧ EqOn f₁ f₂ B ∧
      ∀ h : EqOn f₁ f₂ C, differenceClass h o.generator =
        weightedNorm hC (orientationSign (G := W) o) (m + 1) (pairToPair hCB (m + 1) u) := by
  obtain ⟨f₁, hf₁, h, hu⟩ := K.exists_differenceClass_eq_weightedNorm hdim T o hfree hf₂ (-u)
  refine ⟨f₁, hf₁, h.symm, fun h' ↦ ?_⟩
  rw [← pairToPair_differenceClass hCB h.symm h', differenceClass_symm h, hu, map_neg, map_neg,
    map_neg, neg_neg, pairToPair_weightedNorm hCB K.mapsTo_translation hC]

omit [Nonempty V] in
/-- The map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, C; ℤ)` is injective if and only if the map to `Hⁿ(U, B; ℤ)` is
injective and the kernel of `Hⁿ(U, B; ℤ) → Hⁿ(U, C; ℤ)` meets `ω · Hⁿ(U, B; ℤ)` only in `0`. -/
theorem tripleForgetClass_injective_iff :
    Function.Injective (K.tripleForgetClass hdim hCB o) ↔
      Function.Injective (K.forgetClass hdim (repEvaluation W o)) ∧
      ∀ u : integralPairCohomology B (m + 1),
        pairToPair hCB (m + 1) (weightedNorm K.mapsTo_translation (orientationSign (G := W) o)
          (m + 1) u) = 0 →
            weightedNorm K.mapsTo_translation (orientationSign (G := W) o) (m + 1) u = 0 := by
  have := isIso_repEvaluation (W := W) T o
  obtain ⟨ν, hs, hν, -⟩ := K.exists_normClass hdim (homologyRep_comp_repEvaluation o) hfree
  constructor
  · intro h
    refine ⟨h.of_comp (f := pairToPair hCB (m + 1)), fun u hu ↦ ?_⟩
    rw [← hν] at hu ⊢
    rw [(injective_iff_map_eq_zero _).1 h (ν u) hu, map_zero]
  · rintro ⟨h1, h2⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨u, rfl⟩ := hs v
    refine (injective_iff_map_eq_zero _).1 h1 _ ?_
    rw [K.tripleForgetClass_apply, hν] at hv
    rw [hν]
    exact h2 u hv

end Finite

/-- **Extension of homotopies relative to `C`.** Let `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, C; ℤ)` be injective,
and let `f` and `g` be `W`-maps that agree on `C` with `ωⁿ(f, g) = 0` in `Hⁿ(U, C; ℤ)`. Every
`W`-homotopy between their restrictions to `B` which is constant on `C` extends to a `W`-homotopy
between `f` and `g`. -/
theorem exists_equivariant_homotopy_of_triple
    (hinj : Function.Injective (K.tripleForgetClass hdim hCB o))
    {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
    (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g C)
    (hd : differenceClass h o.generator = 0)
    (φ : I × U → V) (hc : ContinuousOn φ (univ ×ˢ B))
    (hG : ∀ (w : W) t, ∀ b ∈ B, φ (t, w • b) = w • φ (t, b))
    (h0 : ∀ b ∈ B, φ (0, b) = f b) (h1 : ∀ b ∈ B, φ (1, b) = g b)
    (hφ : ∀ t, ∀ x ∈ C, φ (t, x) = f x) :
    ∃ F : C(I × U, V), (∀ (w : W) t u, F (t, w • u) = w • F (t, u)) ∧
      (∀ u, F (0, u) = f u) ∧ (∀ u, F (1, u) = g u) ∧ ∀ t, ∀ b ∈ B, F (t, b) = φ (t, b) := by
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy (fun u _ ↦ hfree u) T.hurewicz.connected
    (K.ofWhole f hf (m + 1)) (K.ofWhole g hg (m + 1)) (baseHomotopy φ hc h0 h1)
    fun w t b ↦ hG w t b b.2
  have hz : k.gammaExtended (K.ofWhole_extendable f hf _) (K.ofWhole_extendable g hg _) = 0 := by
    refine (injective_iff_map_eq_zero _).1 hinj _ ?_
    rw [K.tripleForgetClass_gammaExtended hdim hCB T o hf hg h k fun t x hx ↦
      (hk t x).trans (hφ t x hx), hd]
  obtain ⟨F, hF, hFk⟩ := (T.hurewicz.gammaExtended_zero_iff (fun u _ ↦ hfree u) k _ _).1 hz
  let j : C(I × U, I × K.skeletonLT (m + 2)) :=
    ⟨fun p ↦ (p.1, K.intoSkeleton hdim p.2), by fun_prop⟩
  exact ⟨F.toContinuousMap.comp j, fun w t u ↦ hF w t ⟨u, hdim (mem_univ _)⟩,
    fun u ↦ F.map_zero_left _, fun u ↦ F.map_one_left _,
    fun t b hb ↦ (hFk t ⟨b, hb⟩).trans (hk t ⟨b, hb⟩)⟩

/-- **Theorem 5.4(d) for one free pair, relative to `B` and `C`.** Suppose that there is a `W`-map
`U → V`. The map `𝔥ⁿ_W(U, B; Hₙ V) → Hⁿ(U, C; ℤ)` is injective if and only if any two `W`-maps
`f, g : U → V` which agree on `B` and satisfy `ωⁿ(f, g) = 0` in `Hⁿ(U, C; ℤ)` are `W`-homotopic
relative to `B`. -/
theorem tripleForgetClass_injective_iff_homotopicRel
    (hex : ∃ f : C(U, V), ∀ (w : W) u, f (w • u) = w • f u) :
    Function.Injective (K.tripleForgetClass hdim hCB o) ↔
      ∀ f g : C(U, V), (∀ (w : W) u, f (w • u) = w • f u) → (∀ (w : W) u, g (w • u) = w • g u) →
        EqOn f g B → (∀ h : EqOn f g C, differenceClass h o.generator = 0) →
          EquivariantHomotopicRel W f g B := by
  have key {f g : C(U, V)} (hf : ∀ (w : W) u, f (w • u) = w • f u)
      (hg : ∀ (w : W) u, g (w • u) = w • g u) (h : EqOn f g B) :
      K.tripleForgetClass hdim hCB o (K.wholeDifference T hfree hf hg h) =
        differenceClass (h.mono hCB) o.generator := by
    rw [K.tripleForgetClass_apply, K.forgetClass_wholeDifference hdim T o,
      pairToPair_differenceClass hCB h (h.mono hCB)]
  constructor
  · intro hinj f g hf hg h hd
    rw [← K.wholeDifference_eq_zero_iff hdim T hfree hf hg h]
    refine (injective_iff_map_eq_zero _).1 hinj _ ?_
    rw [key, hd]
  · intro H
    obtain ⟨f, hf⟩ := hex
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨g, hg, h, rfl⟩ := K.exists_wholeDifference_eq hdim T hfree hf v
    rw [key] at hv
    exact (K.wholeDifference_eq_zero_iff hdim T hfree hf hg h).2 (H f g hf hg h fun _ ↦ hv)

end RelGCWComplex

end TopComb
