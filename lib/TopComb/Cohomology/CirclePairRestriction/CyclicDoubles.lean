module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairSpecialization
public import TopComb.Cohomology.PeriodicExtensions.SemidirectGrading

/-!
# The specialization of the Borel cohomology of a double

Let `G = ℤ/p` act on `Y` with an invariant subset `B`, and let `E` be the double of `Y` along `B`.
The fixed point set of `E` is the double of `Y^G` along `B^G`. If the localization theorem holds for
`Y` and for `B`, then the homomorphism `Θ : H_G^*(E; 𝔽_p) → H^*(E^G; 𝔽_p)` is surjective, and its
kernel is spanned by the elements `b x - η(b) x`. No tautness of `E^G` in `E` is supposed; the
statement follows from the corresponding ones for `Y` and for the pair `(Y, B)`.

* `TopComb.RelativeDouble.map_fromTotal`: naturality of the projection onto the relative cohomology;
* `TopComb.CyclicPairs.fixedDoubleHomeomorph`: the fixed point set of a double;
* `TopComb.CyclicPairs.surjective_fixedSpecialization_double`,
  `TopComb.CyclicPairs.mem_etaRelations_double`: the specialization for the double.

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise III.(4.45).3,
for pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set

namespace TopComb

/-! ### Naturality of the projection onto the relative cohomology -/

namespace RelativeDouble

variable {K : Type} [CommRing K] {P Q : TopPair.{0}} {W V : Type} [TopologicalSpace W]
  [TopologicalSpace V] (j : W ≃ₜ Double (rangeSet P)) (i : V ≃ₜ Double (rangeSet Q)) (f : Q ⟶ P)
  (φ : C(V, W))
  (hφ : ∀ v, j (φ v) = RelativeDouble.map (TopPair.Hom.fst f).hom (mapsTo_rangeSet f) (i v))

include hφ

/-- **Naturality** of the projection `H^*(W; K) → H^*(Z, B; K)` in the pair. -/
theorem map_fromTotal (z : CohomologyRing K (TopCat.of W)) :
    PairCohomology.map f (fromTotal j z) =
      fromTotal i (cohomologyRingMap (TopCat.ofHom φ) z) := by
  refine injective_toTotal i ?_
  have h₁ : TopCat.ofHom φ ≫ retraction j = retraction i ≫ TopPair.Hom.fst f :=
    TopCat.ext fun v ↦ congrArg (fold (rangeSet P)) (hφ v)
  have h₂ : section₀ i ≫ TopCat.ofHom φ = TopPair.Hom.fst f ≫ section₀ j := by
    refine TopCat.ext fun v ↦ j.injective ?_
    refine (hφ _).trans (Eq.trans ?_ (j.apply_symm_apply _).symm)
    exact congrArg (RelativeDouble.map (TopPair.Hom.fst f).hom (mapsTo_rangeSet f))
      (i.apply_symm_apply (bottom (rangeSet Q) v))
  rw [toTotal_map j i f φ hφ, toTotal_fromTotal, toTotal_fromTotal, map_sub]
  refine congrArg (_ - ·) ?_
  rw [← cohomologyRingMap_comp, ← cohomologyRingMap_comp, ← cohomologyRingMap_comp,
    ← cohomologyRingMap_comp, h₁, Category.assoc, Category.assoc, h₂]

omit hφ in
/-- The projection vanishes on the classes pulled back along the retraction. -/
theorem fromTotal_retraction (a : CohomologyRing K P.fst) :
    fromTotal j (cohomologyRingMap (retraction j) a) = 0 :=
  injective_toTotal j (by rw [toTotal_fromTotal, section_retraction, sub_self, map_zero])

omit hφ in
/-- The projection in single degrees: if a component of `z` vanishes, so does the component of its
projection. -/
theorem fromTotal_apply_eq_zero {z : CohomologyRing K (TopCat.of W)} {n : ℕ} (hz : z n = 0) :
    fromTotal j z n = 0 := by
  refine injective_toDegree j n ?_
  rw [← toTotal_apply, toTotal_fromTotal, map_zero, DirectSum.sub_apply, cohomologyRingMap_apply,
    cohomologyRingMap_apply, hz, map_zero, map_zero, sub_zero]

end RelativeDouble

namespace CyclicPairs

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh one)
open BorelCyclicDegrees (Base projB eta)
open CyclicSpecialization RelativeDouble

variable (p : ℕ) [Fact p.Prime] {t : Coh p 2} (ht : t ≠ 0) {s : Coh p 1} (hs : s ≠ 0)

/-- **Naturality** of the homomorphism `Θ : H_G^*(Y) → H^*(Y^G)`. -/
theorem fixedSpecialization_borelPull {Y Y' : Type} [TopologicalSpace Y] [MulAction (Cg p) Y]
    [TopologicalSpace Y'] [MulAction (Cg p) Y'] (f : EquivariantMap (Cg p) Y' Y)
    (x : CohomologyRing (ZMod p) (Base p Y)) :
    fixedSpecialization p ht hs Y' (borelPull p f x) =
      cohomologyRingMap (TopCat.ofHom (fixedMap p f).toContinuousMap)
        (fixedSpecialization p ht hs Y x) := by
  let ι := Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) Y)
  let ι' := Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) Y')
  let g : EquivariantMap (Cg p) (fixedSetSubMulAction (Cg p) Y') Y :=
    { f.toContinuousMap.comp ι'.toContinuousMap with
      map_smul' := fun a y ↦ f.map_smul' a y.1 }
  have h : borelPull p ι' (borelPull p f x) = borelPull p (fixedMap p f) (borelPull p ι x) :=
    (borelPull_comp p f ι' g (fun _ ↦ rfl) x).trans
      (borelPull_comp p ι (fixedMap p f) g (fun _ ↦ rfl) x).symm
  exact (congrArg (evaluation p ht hs (smul_fixed p Y')) h).trans
    (evaluation_borelPull p ht hs (smul_fixed p Y') (smul_fixed p Y) (fixedMap p f) _)

/-- The evaluation for a pair with trivial action, on the projection of a class of the double. -/
theorem pairEvaluation_fromTotal {F : Type} [TopologicalSpace F] [MulAction (Cg p) F]
    [ContinuousConstSMul (Cg p) F] (hF : ∀ (g : Cg p) (x : F), g • x = x)
    (B : SubMulAction (Cg p) F) (w : CohomologyRing (ZMod p) (Base p (Double (B : Set F)))) :
    pairEvaluation p ht hs hF B (fromTotal (P := borelPair B) (borelDoubleHomeomorph B) w) =
      fromTotal (P := pair (B : Set F)) (subsetDoubleHomeomorph (B : Set F))
        (evaluation p ht hs (smul_double p hF B) w) := by
  let L := fromTotal (K := ZMod p) (P := pair (B : Set F)) (subsetDoubleHomeomorph (B : Set F))
  let ev := evaluation p ht hs (smul_double p hF B)
  let u : CohomologyRing (ZMod p) (Base p F) := borelPull p (bottomMap B) w
  have h₁ : borelDoubleMap p B (fromTotal (P := borelPair B) (borelDoubleHomeomorph B) w) =
      w - borelPull p (foldMap B) u := by
    have h := toTotal_fromTotal (P := borelPair B) (borelDoubleHomeomorph B) w
    rw [retraction_borelDouble, section_borelDouble] at h
    exact h
  have h₂ : ev (borelPull p (foldMap B) u) = cohomologyRingMap (TopCat.ofHom (fold (B : Set F)))
      (evaluation p ht hs hF u) :=
    evaluation_borelPull p ht hs (smul_double p hF B) hF (foldMap B) u
  have h₃ : L (ev (borelPull p (foldMap B) u)) = 0 :=
    (congrArg L h₂).trans (fromTotal_retraction (P := pair (B : Set F))
      (subsetDoubleHomeomorph (B : Set F)) _)
  calc L (ev (borelDoubleMap p B (fromTotal (P := borelPair B) (borelDoubleHomeomorph B) w)))
      = L (ev (w - borelPull p (foldMap B) u)) := congrArg (fun z ↦ L (ev z)) h₁
    _ = L (ev w) - L (ev (borelPull p (foldMap B) u)) :=
      (congrArg L (map_sub ev _ _)).trans (map_sub L _ _)
    _ = L (ev w) := by rw [h₃, sub_zero]

variable {Y : Type} [TopologicalSpace Y] [MulAction (Cg p) Y] (B : SubMulAction (Cg p) Y)

/-- The double of `Y^G` along `B^G` as a subset of the double of `Y` along `B`. -/
def fixedDouble : EquivariantMap (Cg p)
    (Double (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y)))
    (fixedSetSubMulAction (Cg p) (Double (B : Set Y))) where
  toFun d := ⟨⟨(d.1.1.1, d.1.2), d.2⟩, (mem_fixedSetSubMulAction _ _).2 fun g ↦
    Subtype.ext (Prod.ext ((mem_fixedSetSubMulAction _ _).1 d.1.1.2 g) rfl)⟩
  continuous_toFun := by fun_prop
  map_smul' _ _ := rfl

/-- **The fixed point set of a double** is the double of the fixed point sets. -/
def fixedDoubleHomeomorph : Double (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y)) ≃ₜ
    fixedSetSubMulAction (Cg p) (Double (B : Set Y)) where
  toFun := fixedDouble p B
  invFun d := ⟨(⟨d.1.1.1, (mem_fixedSetSubMulAction _ _).2 fun g ↦
    congrArg (fun z ↦ z.1.1) ((mem_fixedSetSubMulAction _ _).1 d.2 g)⟩, d.1.1.2), d.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (fixedDouble p B).continuous_toFun
  continuous_invFun := by fun_prop

/-- The identification of the cohomology of the fixed point set of the double. -/
abbrev fixedDoublePull :
    CohomologyRing (ZMod p)
      (TopCat.of (fixedSetSubMulAction (Cg p) (Double (B : Set Y)))) →ₐ[ZMod p]
      CohomologyRing (ZMod p)
        (TopCat.of (Double (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y)))) :=
  cohomologyRingMap (TopCat.ofHom (fixedDouble p B).toContinuousMap)

/-- The identification is bijective. -/
theorem bijective_fixedDoublePull : Function.Bijective (fixedDoublePull p B) := by
  let e := fixedDoubleHomeomorph p B
  let i : TopCat.of (fixedSetSubMulAction (Cg p) (Double (B : Set Y))) ⟶
      TopCat.of (Double (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y))) :=
    TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  refine Function.bijective_iff_has_inverse.2 ⟨cohomologyRingMap i, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (cohomologyRingMap_comp _ _ x).symm.trans (cohomologyRingMap_id x)
  · exact (cohomologyRingMap_comp _ _ x).symm.trans (cohomologyRingMap_id x)

variable [ContinuousConstSMul (Cg p) Y]

/-- **The homomorphism** `Θ` **for a pair in terms of the double**, on the projection of a class of
the double. -/
theorem pairSpecialization_fromTotal (z : CohomologyRing (ZMod p) (Base p (Double (B : Set Y)))) :
    pairSpecialization p ht hs B (fromTotal (P := borelPair B) (borelDoubleHomeomorph B) z) =
      fromTotal (P := pair (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y)))
        (subsetDoubleHomeomorph _)
          (fixedDoublePull p B (fixedSpecialization p ht hs (Double (B : Set Y)) z)) := by
  let ι := Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) Y)
  let ι' := Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) (Double (B : Set Y)))
  let D := Double (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y))
  let ψ : EquivariantMap (Cg p) D (Double (B : Set Y)) :=
    { ι'.toContinuousMap.comp (fixedDouble p B).toContinuousMap with map_smul' := fun _ _ ↦ rfl }
  have h₁ : pairRestriction p B (fromTotal (P := borelPair B) (borelDoubleHomeomorph B) z) =
      fromTotal (P := borelPair (fixedPart p B)) (borelDoubleHomeomorph (fixedPart p B))
        (borelPull p ψ z) := by
    refine map_fromTotal (borelDoubleHomeomorph B) (borelDoubleHomeomorph (fixedPart p B))
      (borelPairMap p ι fun _ h ↦ h) (borelMap ψ) (fun v ↦ ?_) z
    obtain ⟨⟨e, d⟩, rfl⟩ := borelMk_surjective v
    rw [borelMap_mk, borelDoubleHomeomorph_mk, borelDoubleHomeomorph_mk]
    exact Subtype.ext (Prod.ext (borelMap_mk ι e d.1.1).symm rfl)
  have h₂ : borelPull p ψ z = borelPull p (fixedDouble p B) (borelPull p ι' z) :=
    (borelPull_comp p ι' (fixedDouble p B) ψ (fun _ ↦ rfl) z).symm
  refine (congrArg (pairEvaluation p ht hs (smul_fixed p Y) (fixedPart p B)) h₁).trans ?_
  refine (pairEvaluation_fromTotal p ht hs (smul_fixed p Y) (fixedPart p B) _).trans ?_
  refine congrArg (fromTotal (P := pair (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y)))
    (subsetDoubleHomeomorph _)) ?_
  exact (congrArg _ h₂).trans (evaluation_borelPull p ht hs _
    (smul_fixed p (Double (B : Set Y))) (fixedDouble p B) (borelPull p ι' z))

/-- The relations `b x = η(b) x`, `b ∈ H^*(BG; 𝔽_p)`, in `H_G^*(X; 𝔽_p)`. -/
def etaRelations (X : Type) [TopologicalSpace X] [MulAction (Cg p) X] :
    Submodule (ZMod p) (CohomologyRing (ZMod p) (Base p X)) :=
  Submodule.span (ZMod p) {z | ∃ (a : ℕ) (u : CohomologyGroup (ZMod p) (BG p) a)
    (x : CohomologyRing (ZMod p) (Base p X)),
      z = baseMap p X (cohomologyOf a u) * x - eta p ht hs a u • x}

/-- The relations for homogeneous classes. -/
theorem balancing_le_etaRelations (X : Type) [TopologicalSpace X] [MulAction (Cg p) X] :
    BorelCyclicDegrees.balancing p ht hs X ≤ etaRelations p ht hs X := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, c, h, u, x, rfl⟩
  refine Submodule.subset_span ⟨a, u, cohomologyOf b x, congrArg (· - _) ?_⟩
  rw [baseMap, cohomologyRingMap_of, cohomologyOf_mul h]
  rfl

variable {p ht hs B}

/-- `Θ` for the double, restricted to the fixed points in the two parts of the double. -/
theorem fixedDoublePull_toTotal (x : BorelTotal p B) :
    fixedDoublePull p B (fixedSpecialization p ht hs (Double (B : Set Y)) (borelDoubleMap p B x)) =
      ordinaryDoubleMap p (fixedPart p B) (pairSpecialization p ht hs B x) := by
  let F := fixedSetSubMulAction (Cg p) Y
  let z := borelDoubleMap p B x
  let c := fixedDoublePull p B (fixedSpecialization p ht hs (Double (B : Set Y)) z)
  have h₁ : pairSpecialization p ht hs B x = fromTotal (P := pair (fixedPart p B : Set F))
      (subsetDoubleHomeomorph _) c :=
    (congrArg _ (fromTotal_toTotal (P := borelPair B) (borelDoubleHomeomorph B) x).symm).trans
      (pairSpecialization_fromTotal p ht hs B z)
  have h₂ : borelPull p (bottomMap B) z = 0 := by
    have h := (exact_toTotal (K := ZMod p) (borelDoubleHomeomorph B) _).2 ⟨x, rfl⟩
    rwa [section_borelDouble] at h
  have h₃ : cohomologyRingMap (TopCat.ofHom (bottom (fixedPart p B : Set F))) c = 0 := by
    have h := fixedSpecialization_borelPull p ht hs (bottomMap B) z
    rw [h₂, map_zero] at h
    exact (cohomologyRingMap_comp _ _ _).symm.trans h.symm
  have h₄ := toTotal_fromTotal (P := pair (fixedPart p B : Set F)) (subsetDoubleHomeomorph _) c
  refine Eq.trans ?_ (h₄.symm.trans (congrArg _ h₁.symm))
  have h₅ : cohomologyRingMap (section₀ (P := pair (fixedPart p B : Set F))
      (subsetDoubleHomeomorph _)) c = 0 := h₃
  rw [h₅, map_zero, sub_zero]

omit [ContinuousConstSMul (Cg p) Y] in
/-- `Θ` for the double on the classes pulled back along the retraction. -/
theorem fixedDoublePull_fold (x : CohomologyRing (ZMod p) (Base p Y)) :
    fixedDoublePull p B (fixedSpecialization p ht hs (Double (B : Set Y))
      (borelPull p (foldMap B) x)) =
        cohomologyRingMap (TopCat.ofHom
          (fold (fixedPart p B : Set (fixedSetSubMulAction (Cg p) Y))))
            (fixedSpecialization p ht hs Y x) :=
  (congrArg _ (fixedSpecialization_borelPull p ht hs (foldMap B) x)).trans
    (cohomologyRingMap_comp _ _ _).symm

/-- A class of the double is the sum of a relative class and a class of the space. -/
theorem double_decomposition (z : CohomologyRing (ZMod p) (Base p (Double (B : Set Y)))) :
    z = borelDoubleMap p B (fromTotal (P := borelPair B) (borelDoubleHomeomorph B) z) +
      borelPull p (foldMap B) (borelPull p (bottomMap B) z) := by
  have h := toTotal_fromTotal (P := borelPair B) (borelDoubleHomeomorph B) z
  rw [retraction_borelDouble, section_borelDouble] at h
  exact sub_eq_iff_eq_add.1 h.symm

/-- **Surjectivity for the double**: if `Θ` is surjective for `Y` and for the pair `(Y, B)`, then it
is surjective for the double. -/
theorem surjective_fixedSpecialization_double
    (hY : Function.Surjective (fixedSpecialization p ht hs Y))
    (hP : Function.Surjective (pairSpecialization p ht hs B)) :
    Function.Surjective (fixedSpecialization p ht hs (Double (B : Set Y))) := by
  intro y
  let F := fixedSetSubMulAction (Cg p) Y
  let c := fixedDoublePull p B y
  obtain ⟨x₀, h₀⟩ := hY (cohomologyRingMap (TopCat.ofHom (bottom (fixedPart p B : Set F))) c)
  obtain ⟨x₁, h₁⟩ := hP (fromTotal (P := pair (fixedPart p B : Set F))
    (subsetDoubleHomeomorph _) c)
  refine ⟨borelDoubleMap p B x₁ + borelPull p (foldMap B) x₀,
    (bijective_fixedDoublePull p B).1 ?_⟩
  have h₂ := toTotal_fromTotal (P := pair (fixedPart p B : Set F)) (subsetDoubleHomeomorph _) c
  rw [map_add, map_add, fixedDoublePull_toTotal, fixedDoublePull_fold, h₀, h₁]
  exact (congrArg (· + _) h₂).trans (sub_add_cancel _ _)

/-- **The kernel for the double**: if the kernels of `Θ` for `Y` and for the pair `(Y, B)` are
spanned by the relations, then so is the kernel for the double. -/
theorem mem_etaRelations_double
    (hY : ∀ x, fixedSpecialization p ht hs Y x = 0 → x ∈ etaRelations p ht hs Y)
    (hP : ∀ x, pairSpecialization p ht hs B x = 0 → x ∈ pairBalancing p ht hs B)
    (z : CohomologyRing (ZMod p) (Base p (Double (B : Set Y))))
    (hz : fixedSpecialization p ht hs (Double (B : Set Y)) z = 0) :
    z ∈ etaRelations p ht hs (Double (B : Set Y)) := by
  rw [double_decomposition z]
  refine Submodule.add_mem _ ?_ ?_
  · have h : fromTotal (P := borelPair B) (borelDoubleHomeomorph B) z ∈ pairBalancing p ht hs B :=
      hP _ (by rw [pairSpecialization_fromTotal, hz, map_zero, map_zero])
    generalize fromTotal (P := borelPair B) (borelDoubleHomeomorph B) z = w at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, u, x, rfl⟩ := hx
      refine Submodule.subset_span ⟨a, u, borelDoubleMap p B x, ?_⟩
      rw [map_sub, map_smul]
      have h' := toTotal_smul (P := borelPair B) (borelDoubleHomeomorph B)
        (pairBase p B (cohomologyOf a u)) x
      rw [retraction_borelDouble] at h'
      exact congrArg (· - _) (h'.trans (congrArg (· * borelDoubleMap p B x)
        (borelPull_baseMap p (foldMap B) (cohomologyOf a u))))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  · have h : borelPull p (bottomMap B) z ∈ etaRelations p ht hs Y :=
      hY _ (by rw [fixedSpecialization_borelPull, hz, map_zero])
    generalize borelPull p (bottomMap B) z = w at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, u, x, rfl⟩ := hx
      refine Submodule.subset_span ⟨a, u, borelPull p (foldMap B) x, ?_⟩
      rw [map_sub, map_smul, map_mul, borelPull_baseMap]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end CyclicPairs

end TopComb
