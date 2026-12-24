module

public import TopComb.Cech.ProductFiberProjection
public import TopComb.Cech.OrbitMaps
public import TopComb.Cech.QuotientIntegral

@[expose] public section

/-!
# Orbit spaces of products with free actions

Bredon, *Introduction to Compact Transformation Groups*, Corollary III.7.15 (p. 147). Let a finite
group `G` act freely on connected compact Hausdorff spaces `X` and `Y`. If `Ȟⁱ(X) = 0` and
`Ȟⁱ(Y) = 0` for `0 < i < n` (coefficients `ℤ`, or `ℤ_p` throughout), the maps of orbit spaces
`X/G ← X ×_G Y → Y/G` induced by the projections induce isomorphisms in Čech cohomology for `i < n`
and monomorphisms for `i = n` (`Cech.orbitMap_fst_cohomology_of_free`,
`Cech.orbitMap_fst_intCohomology_of_free`, and the same for the second projection).

**Proof.** The projections `X ← X × Y → Y` induce isomorphisms for `i < n` and monomorphisms in
all degrees (`Cech.isIso_cohomologyMap_fst`). For a nontrivial subgroup `P` both fixed sets are
empty, and for `P = 1` the map of fixed sets is the projection itself
(`Cech.fixedPointsMap_cohomology_of_free`); Corollary III.7.14
(`Cech.orbitMap_cohomology_of_pSubgroups`) gives the mod `p` statement. For integral coefficients
the projections induce isomorphisms mod `p` only for `i < n - 1`; the integral clause of
Corollary III.7.14 holds with the mod `p` hypothesis one degree lower
(`Cech.orbitMap_cohomology_int_of_pSubgroups_succ`), since the mod `p` vanishing is used only to
exclude `p`-torsion in the next degree.
-/

noncomputable section

open Set CategoryTheory MulAction TauCeti TauCeti.MappingCylinder
open scoped Pointwise

namespace TopComb.Cech

universe u v w

open TopComb.MappingCylinder

section Fixed

variable {G : Type v} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] {R : Type w} [CommRing R] (M : ModuleCat.{max u w} R)

variable (G X) in
/-- **The fixed set of the trivial subgroup is the whole space.** -/
def fixedPointsBotHomeomorph : fixedPoints (⊥ : Subgroup G) X ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x, fun g => by rw [Subgroup.smul_def, Subgroup.mem_bot.1 g.2, one_smul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

omit [TopologicalSpace X] in
/-- **A free action has no fixed points under a nontrivial subgroup.** -/
theorem isEmpty_fixedPoints_of_free (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    {P : Subgroup G} (hP : P ≠ ⊥) : IsEmpty (fixedPoints P X) := by
  obtain ⟨g, hg⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hP
  exact ⟨fun x => hg (Subtype.ext (hfree _ _ (x.2 g)))⟩

/-- The inclusions of the fixed sets of the trivial subgroup commute with `f` and `f^{1}`. -/
theorem cohomologyMap_fixedPointsMap_bot (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (i : ℕ) :
    cohomologyMap (G := PUnit.{1}) .rel M i (continuous_subtype_val (p := (· ∈ fixedPoints
        (⊥ : Subgroup G) Y))) (fun _ _ => rfl) (empty_subset _) ≫
      cohomologyMap (G := PUnit.{1}) .rel M i (fixedPointsMap ⊥ f hf).continuous
        (fun _ _ => rfl) (empty_subset (⇑(fixedPointsMap ⊥ f hf) ⁻¹' ∅)) =
    cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
        (empty_subset (⇑f ⁻¹' ∅)) ≫
      cohomologyMap (G := PUnit.{1}) .rel M i (continuous_subtype_val (p := (· ∈ fixedPoints
        (⊥ : Subgroup G) X))) (fun _ _ => rfl) (empty_subset _) := by
  have e₁ := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (A := ∅) (B := ∅) (C := ∅) (M := M)
    (n := i) (fixedPointsMap ⊥ f hf).continuous (fun _ _ => rfl)
    (continuous_subtype_val (p := (· ∈ fixedPoints (⊥ : Subgroup G) Y))) (fun _ _ => rfl)
    (f.continuous.comp continuous_subtype_val) (fun _ _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _)
  have e₂ := cohomologyMap_comp (G := PUnit.{1}) (k := .rel) (A := ∅) (B := ∅) (C := ∅) (M := M)
    (n := i) (continuous_subtype_val (p := (· ∈ fixedPoints (⊥ : Subgroup G) X)))
    (fun _ _ => rfl) f.continuous (fun _ _ => rfl) (f.continuous.comp continuous_subtype_val)
    (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
  exact e₁.symm.trans e₂

/-- **Free actions and fixed sets**: for actions without fixed points of nontrivial elements, the
condition of Corollary III.7.14 on the maps `f^P` of fixed sets reduces to `P = 1`, that is, to
`f` itself. -/
theorem fixedPointsMap_cohomology_of_free (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hX : ∀ (g : G) (x : X), g • x = x → g = 1) (hY : ∀ (g : G) (y : Y), g • y = y → g = 1)
    (P : Subgroup G) {n : ℕ}
    (h : (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
        (empty_subset (⇑f ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
        (empty_subset (⇑f ⁻¹' ∅)))) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i (fixedPointsMap P f hf).continuous
        (fun _ _ => rfl) (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n (fixedPointsMap P f hf).continuous
        (fun _ _ => rfl) (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅))) := by
  by_cases hP : P = ⊥
  · subst hP
    have hι : ∀ (Z : Type u) [TopologicalSpace Z] [MulAction G Z] (i : ℕ),
        IsIso (cohomologyMap (G := PUnit.{1}) .rel M i (continuous_subtype_val (p := (· ∈
          fixedPoints (⊥ : Subgroup G) Z))) (fun _ _ => rfl) (empty_subset _)) :=
      fun Z _ _ i => (cohomologyIsoOfHomeomorph .rel M i (fixedPointsBotHomeomorph G Z)
        (preimage_empty)).isIso_hom
    have key : ∀ i, cohomologyMap (G := PUnit.{1}) .rel M i (fixedPointsMap ⊥ f hf).continuous
        (fun _ _ => rfl) (empty_subset (⇑(fixedPointsMap ⊥ f hf) ⁻¹' ∅)) =
        inv (cohomologyMap (G := PUnit.{1}) .rel M i (continuous_subtype_val (p := (· ∈
          fixedPoints (⊥ : Subgroup G) Y))) (fun _ _ => rfl) (empty_subset _)) ≫
        cohomologyMap (G := PUnit.{1}) .rel M i f.continuous (fun _ _ => rfl)
          (empty_subset (⇑f ⁻¹' ∅)) ≫
        cohomologyMap (G := PUnit.{1}) .rel M i (continuous_subtype_val (p := (· ∈
          fixedPoints (⊥ : Subgroup G) X))) (fun _ _ => rfl) (empty_subset _) := fun i => by
      have := hι Y i
      rw [← cohomologyMap_fixedPointsMap_bot M f hf i, IsIso.inv_hom_id_assoc]
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h.1 i hi
      have := hι X i
      have := hι Y i
      rw [key i]
      infer_instance
    · have := h.2
      have := hι X n
      have := hι Y n
      rw [key n]
      infer_instance
  · have := isEmpty_fixedPoints_of_free hX hP
    have := isEmpty_fixedPoints_of_free hY hP
    have hiso : ∀ i, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅))) := fun i => by
      have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) (X := fixedPoints P X)
        ∅ .rel M i
      have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) (X := fixedPoints P Y)
        ∅ .rel M i
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨0, Subsingleton.elim _ _⟩⟩
    exact ⟨fun i _ => hiso i, inferInstance⟩

end Fixed

section Integral

variable {G : Type v} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {A : Set X}

/-- **Theorem III.7.13, integral clause, with the mod `p` hypothesis one degree lower**: if
`Ȟᵏ(X^P, A^P; 𝔽_p) = 0` for `k ≤ N` for all primes `p` and `p`-subgroups `P`, and
`Ȟᵏ(X, A; ℤ) = 0` for `k ≤ N + 1`, then `Ȟᵏ(X/G, A/G; ℤ) = 0` for `k ≤ N + 1`. -/
theorem subsingleton_quotient_cohomology_int_of_pSubgroups_succ (hAc : IsClosed A)
    (hA : ∀ g : G, g • A ⊆ A) {N : ℕ}
    (hyp : ∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P → ∀ k ≤ N, Subsingleton
      (cohomology PUnit.{1} ↥(fixedPoints P X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod p)) k))
    (hint : ∀ k ≤ N + 1, Subsingleton (cohomology PUnit.{1} X A intCoeff.{u} k)) :
    ∀ k ≤ N + 1, Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' A) intCoeff.{u} k) :=
  subsingleton_quotient_cohomology_int_of_pSubgroups_of_le hAc hA le_rfl hyp hint

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y]

/-- **Corollary III.7.14, integral clause, with the mod `p` hypothesis one degree lower**: if
for every prime `p` and `p`-subgroup `P` the map `(f^P)^*` is bijective mod `p` for `i < n` and
injective for `i = n`, and `f^*` is bijective with integral coefficients for `i < n + 1` and
injective for `i = n + 1`, then so is `(f/G)^*` with integral coefficients. -/
theorem orbitMap_cohomology_int_of_pSubgroups_succ (f : C(X, Y))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P →
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅))))
    (hZ : (∀ i < n + 1, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i f.continuous
        (fun _ _ => rfl) (empty_subset (⇑f ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} (n + 1) f.continuous
        (fun _ _ => rfl) (empty_subset (⇑f ⁻¹' ∅)))) :
    (∀ i < n + 1, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G f hf ⁻¹' ∅)))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} (n + 1)
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G f hf ⁻¹' ∅))) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : EquivariantMap G X Y, φ.toContinuousMap = f := ⟨⟨f, hf⟩, rfl⟩
  have hfix := fun p (hp : p.Prime) P hP =>
    (subsingleton_cohomology_fixedPoints_mappingCylinder_iff φ P
      (Smith.fieldCoeff.{0, u} (ZMod p)) n).2 (h p hp P hP)
  have hint :=
    (subsingleton_cohomology_mappingCylinder_iff intCoeff.{u} φ.toContinuousMap (n + 1)).2 hZ
  exact (subsingleton_cohomology_orbits_mappingCylinder_iff φ intCoeff.{u} (n + 1)).1
    (subsingleton_quotient_cohomology_int_of_pSubgroups_succ (G := G)
      (X := MappingCylinder φ.toContinuousMap) isClosed_range_incl
      (smul_range_incl_subset φ) hfix hint)

end Integral

section Product

section Free

variable {G : Type v} [Group G] {X Y : Type u} [MulAction G X] [MulAction G Y]

/-- The diagonal action on `X × Y` is free if the action on `X` is. -/
theorem free_prod_of_free_left (hX : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ∀ (g : G) (z : X × Y), g • z = z → g = 1 :=
  fun g z h => hX g z.1 (congrArg Prod.fst h)

/-- The diagonal action on `X × Y` is free if the action on `Y` is. -/
theorem free_prod_of_free_right (hY : ∀ (g : G) (y : Y), g • y = y → g = 1) :
    ∀ (g : G) (z : X × Y), g • z = z → g = 1 :=
  fun g z h => hY g z.2 (congrArg Prod.snd h)

end Free

variable {G : Type v} [Group G] [Finite G] {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
  [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y] [CompactSpace Y]
  [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **Corollary III.7.15 for the first projection, mod `p`**: for free actions of `G` on compact
Hausdorff spaces `X` and `Y` with `Y` connected and `Ȟⁱ(Y; 𝔽_p) = 0` for `0 < i < n`, the map
`X ×_G Y → X/G` induces isomorphisms `Ȟⁱ(X/G; 𝔽_p) → Ȟⁱ(X ×_G Y; 𝔽_p)` for `i < n` and a
monomorphism for `i = n`. -/
theorem orbitMap_fst_cohomology_of_free (p : ℕ) [Fact p.Prime] [ConnectedSpace Y]
    (hX : ∀ (g : G) (x : X), g • x = x → g = 1) {n : ℕ}
    (hYc : ∀ i, 0 < i → i < n →
      Subsingleton (cohomology PUnit.{1} Y ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
      (GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × Y, X)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G (ContinuousMap.fst : C(X × Y, X))
        (fun _ _ => rfl) ⁻¹' ∅)))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
      (GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × Y, X)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G (ContinuousMap.fst : C(X × Y, X))
        (fun _ _ => rfl) ⁻¹' ∅))) :=
  orbitMap_cohomology_of_pSubgroups p _ ContinuousMap.fst (fun _ _ => rfl) n fun P _ =>
    fixedPointsMap_cohomology_of_free _ _ _ (free_prod_of_free_left hX) hX P
      ⟨fun _ hi => isIso_cohomologyMap_fst _ hYc hi, mono_cohomologyMap_fst _ n⟩

/-- **Corollary III.7.15 for the second projection, mod `p`**: for free actions of `G` on compact
Hausdorff spaces `X` and `Y` with `X` connected and `Ȟⁱ(X; 𝔽_p) = 0` for `0 < i < n`, the map
`X ×_G Y → Y/G` induces isomorphisms `Ȟⁱ(Y/G; 𝔽_p) → Ȟⁱ(X ×_G Y; 𝔽_p)` for `i < n` and a
monomorphism for `i = n`. -/
theorem orbitMap_snd_cohomology_of_free (p : ℕ) [Fact p.Prime] [ConnectedSpace X]
    (hY : ∀ (g : G) (y : Y), g • y = y → g = 1) {n : ℕ}
    (hXc : ∀ i, 0 < i → i < n →
      Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i)) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
      (GCovering.continuous_orbitMap (ContinuousMap.snd : C(X × Y, Y)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G (ContinuousMap.snd : C(X × Y, Y))
        (fun _ _ => rfl) ⁻¹' ∅)))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
      (GCovering.continuous_orbitMap (ContinuousMap.snd : C(X × Y, Y)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G (ContinuousMap.snd : C(X × Y, Y))
        (fun _ _ => rfl) ⁻¹' ∅))) :=
  orbitMap_cohomology_of_pSubgroups p _ ContinuousMap.snd (fun _ _ => rfl) n fun P _ =>
    fixedPointsMap_cohomology_of_free _ _ _ (free_prod_of_free_right hY) hY P
      ⟨fun _ hi => isIso_cohomologyMap_snd _ hXc hi, mono_cohomologyMap_snd _ n⟩

/-- **Mod `p` vanishing below `n - 1` from integral vanishing below `n`.** -/
theorem subsingleton_modCohomology_of_int_lt {Z : Type u} [TopologicalSpace Z] (p : ℕ)
    [Fact p.Prime] {n : ℕ}
    (hZ : ∀ i, 0 < i → i < n + 1 → Subsingleton (cohomology PUnit.{1} Z ∅ intCoeff.{u} i)) :
    ∀ i, 0 < i → i < n →
      Subsingleton (cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) :=
  fun i hi hin => subsingleton_modCohomology_of_int p i (hZ i hi (by omega))
    (hZ (i + 1) (by omega) (by omega))

/-- **Corollary III.7.15 for the first projection, integral coefficients**: for free actions of
`G` on compact Hausdorff spaces `X` and `Y` with `Y` connected and `Ȟⁱ(Y; ℤ) = 0` for
`0 < i < n`, the map `X ×_G Y → X/G` induces isomorphisms `Ȟⁱ(X/G; ℤ) → Ȟⁱ(X ×_G Y; ℤ)` for
`i < n` and a monomorphism for `i = n`. -/
theorem orbitMap_fst_intCohomology_of_free [ConnectedSpace Y]
    (hX : ∀ (g : G) (x : X), g • x = x → g = 1) {n : ℕ}
    (hYc : ∀ i, 0 < i → i < n → Subsingleton (cohomology PUnit.{1} Y ∅ intCoeff.{u} i)) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i
      (GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × Y, X)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G (ContinuousMap.fst : C(X × Y, X))
        (fun _ _ => rfl) ⁻¹' ∅)))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n
      (GCovering.continuous_orbitMap (ContinuousMap.fst : C(X × Y, X)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G (ContinuousMap.fst : C(X × Y, X))
        (fun _ _ => rfl) ⁻¹' ∅))) := by
  cases n with
  | zero =>
    exact orbitMap_cohomology_int_of_pSubgroups ContinuousMap.fst (fun _ _ => rfl) 0
      (fun p hp P _ => haveI : Fact p.Prime := ⟨hp⟩
        fixedPointsMap_cohomology_of_free _ _ _ (free_prod_of_free_left hX) hX P
          ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), mono_cohomologyMap_fst _ 0⟩)
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), mono_cohomologyMap_fst _ 0⟩
  | succ m =>
    exact orbitMap_cohomology_int_of_pSubgroups_succ ContinuousMap.fst (fun _ _ => rfl) m
      (fun p hp P _ => haveI : Fact p.Prime := ⟨hp⟩
        fixedPointsMap_cohomology_of_free _ _ _ (free_prod_of_free_left hX) hX P
          ⟨fun _ hi => isIso_cohomologyMap_fst _ (subsingleton_modCohomology_of_int_lt p hYc) hi,
            mono_cohomologyMap_fst _ m⟩)
      ⟨fun _ hi => isIso_cohomologyMap_fst _ hYc hi, mono_cohomologyMap_fst _ (m + 1)⟩

/-- **Corollary III.7.15 for the second projection, integral coefficients**: for free actions of
`G` on compact Hausdorff spaces `X` and `Y` with `X` connected and `Ȟⁱ(X; ℤ) = 0` for
`0 < i < n`, the map `X ×_G Y → Y/G` induces isomorphisms `Ȟⁱ(Y/G; ℤ) → Ȟⁱ(X ×_G Y; ℤ)` for
`i < n` and a monomorphism for `i = n`. -/
theorem orbitMap_snd_intCohomology_of_free [ConnectedSpace X]
    (hY : ∀ (g : G) (y : Y), g • y = y → g = 1) {n : ℕ}
    (hXc : ∀ i, 0 < i → i < n → Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{u} i)) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i
      (GCovering.continuous_orbitMap (ContinuousMap.snd : C(X × Y, Y)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G (ContinuousMap.snd : C(X × Y, Y))
        (fun _ _ => rfl) ⁻¹' ∅)))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n
      (GCovering.continuous_orbitMap (ContinuousMap.snd : C(X × Y, Y)).continuous
        fun (_ : G) _ => rfl) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G (ContinuousMap.snd : C(X × Y, Y))
        (fun _ _ => rfl) ⁻¹' ∅))) := by
  cases n with
  | zero =>
    exact orbitMap_cohomology_int_of_pSubgroups ContinuousMap.snd (fun _ _ => rfl) 0
      (fun p hp P _ => haveI : Fact p.Prime := ⟨hp⟩
        fixedPointsMap_cohomology_of_free _ _ _ (free_prod_of_free_right hY) hY P
          ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), mono_cohomologyMap_snd _ 0⟩)
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), mono_cohomologyMap_snd _ 0⟩
  | succ m =>
    exact orbitMap_cohomology_int_of_pSubgroups_succ ContinuousMap.snd (fun _ _ => rfl) m
      (fun p hp P _ => haveI : Fact p.Prime := ⟨hp⟩
        fixedPointsMap_cohomology_of_free _ _ _ (free_prod_of_free_right hY) hY P
          ⟨fun _ hi => isIso_cohomologyMap_snd _ (subsingleton_modCohomology_of_int_lt p hXc) hi,
            mono_cohomologyMap_snd _ m⟩)
      ⟨fun _ hi => isIso_cohomologyMap_snd _ hXc hi, mono_cohomologyMap_snd _ (m + 1)⟩

end Product

end TopComb.Cech
