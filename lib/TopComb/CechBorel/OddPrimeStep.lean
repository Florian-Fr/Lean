module

public import TopComb.CechBorel.OddPrimeGysin
public import TopComb.CechBorel.ProjectiveInequality

@[expose] public section

/-!
# The double connecting map and the fixed set

Let `G` be a finite cyclic group with generator `g` and `R` a commutative ring. The composite
`E : Ȟⁿ_G(X, A; R) → Ȟⁿ⁺²_G(X, A; R)` of the two connecting maps of the Gysin sequences is
`CechBorel.altStep`, and `CechBorel.altSteps` are its iterates.

* `CechBorel.altMap`: the maps of equivariant maps of pairs. They commute with the connecting maps
  (`CechBorel.altMap_connecting`) and with the restriction to the fibre
  (`CechBorel.altMap_fibre_false`).
* `CechBorel.exists_altSteps_eq_zero`: for `G` of prime order and `X` finitistic every class of
  `Ȟ_G^*(X, A ∪ F; R)` is annihilated by a power of `E`.
* `CechBorel.exists_altSteps_eq_altMap`: for every `z ∈ Ȟⁿ_G(F, F ∩ A; R)` some `Eʳ z` is the
  restriction of a class of `Ȟ_G^*(X, A; R)`.
* `CechBorel.altCofibre_altFibre_false`: the restriction to the fibre followed by the transfer is
  the multiplication with the order of `G`.
* `CechBorel.altConnecting_injective_of_trivial`: for a trivial action a connecting map is injective
  on the image of the connecting map before it.

This is the localization step in the proof of Bredon, *Introduction to Compact Transformation
Groups*, Theorem VII.2.2 (p. 376).
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Naturality

variable (R : Type) [CommRing R] {G : Type} [Group G] [Finite G] {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X Y : Type u} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {B : Set Y}
  (hB : ∀ g : G, g • B ⊆ B) {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
  (hAB : A ⊆ f ⁻¹' B)

/-- **The map of an equivariant map of pairs** with the coefficients `R` or `I`. -/
def altMap (b : Bool) (n : ℕ) : AltGroup R G B b n ⟶ AltGroup R G A b n :=
  cohomologyInMap (MonoidHom.id G) hf hfe (A := Set.univ) (A' := Set.univ) (Set.subset_univ _) hAB
    (CoeffHom.id (altRep.{u} R G b)) n

theorem altMap_connecting (b : Bool) (n : ℕ) (y : AltGroup R G B b n) :
    (altMap R hf hfe hAB (!b) (n + 1)).hom ((altConnecting R hg hB b n).hom y) =
      (altConnecting R hg hA b n).hom ((altMap R hf hfe hAB b n).hom y) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (coeffCohomologyConnecting_naturality (α := MonoidHom.id G) hf hfe (coeffExact_alt.{u} R hg b)
      (coeffExact_alt.{u} R hg b) (Set.subset_univ _) hAB (fun _ => Set.subset_univ _) hA
      (fun _ => Set.subset_univ _) hB (CoeffHom.id _) (CoeffHom.id _) (CoeffHom.id _)
      (fun _ => rfl) (fun _ => rfl) n)) y

omit [Finite G] in
/-- **The restriction to the fibre is natural** in equivariant maps of pairs, for coefficients in a
trivial module. -/
theorem toCech_cohomologyInMap (M : ModuleCat.{u} R) (n : ℕ)
    (y : cohomology (G := G) B (trivialCoeff G M) n) :
    (toCech (G := G) A M n).hom ((cohomologyInMap (MonoidHom.id G) hf hfe
      (A := Set.univ) (A' := Set.univ) (Set.subset_univ _) hAB
        (CoeffHom.id (trivialCoeff G M)) n).hom y) =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel M n hf (fun _ _ => rfl) hAB).hom
        ((toCech (G := G) B M n).hom y) := by
  have h₁ := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := MonoidHom.id G)
    (f := (id : X → X)) (f' := f) (A := Set.univ) (B := A) (A' := Set.univ) (B' := A)
    (A'' := Set.univ) (B'' := B) continuous_id (fun _ x => (one_smul G x).symm) hf hfe
    (hf.comp continuous_id) (fun _ x => (one_smul G (f x)).symm) subset_rfl subset_rfl
    (Set.subset_univ _) hAB (Set.subset_univ _) hAB
    (CoeffHom.id (trivialCoeff G M))
    (CoeffHom.ofTrivial _ (LinearMap.id : M →ₗ[R] M)) n
  have h₂ := cohomologyInMap_comp (α := MonoidHom.id PUnit.{1}) (β := (1 : PUnit.{1} →* G))
    (f := f) (f' := (id : Y → Y)) (A := Set.univ) (B := A) (A' := Set.univ) (B' := B)
    (A'' := Set.univ) (B'' := B) hf (fun _ _ => rfl) continuous_id
    (fun _ x => (one_smul G x).symm) (continuous_id.comp hf)
    (fun _ x => (one_smul G (f x)).symm) (Set.subset_univ _) hAB subset_rfl subset_rfl
    (Set.subset_univ _) hAB
    (CoeffHom.ofTrivial _ (LinearMap.id : M →ₗ[R] M))
    (CoeffHom.id (trivialCoeff PUnit.{1} M)) n
  have h₃ := h₁.symm.trans h₂
  have e : cohomologyInMap (MonoidHom.id G) hf hfe (A := Set.univ) (A' := Set.univ)
      (Set.subset_univ _) hAB (CoeffHom.id (trivialCoeff G M)) n ≫
        toCech (G := G) A M n = toCech (G := G) B M n ≫
          Cech.cohomologyMap (G := PUnit.{1}) .rel M n hf (fun _ _ => rfl) hAB := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (trivialGroupIso A M n).hom) h₃).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (trivialGroupIso_naturality hf hAB n)).trans (Category.assoc _ _ _).symm)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) y

variable [ContinuousConstSMul G X] [T2Space X] [ContinuousConstSMul G Y] [T2Space Y]

theorem altMap_fibre_false (n : ℕ) (y : AltGroup R G B false n) :
    (altFibre R G hA false n).hom ((altMap R hf hfe hAB false n).hom y) =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel (fieldCoeff.{0, u} R) n hf (fun _ _ => rfl)
        hAB).hom ((altFibre R G hB false n).hom y) := by
  rw [altFibre_false, altFibre_false]
  exact toCech_cohomologyInMap R hf hfe hAB _ n y

end Naturality

section Steps

variable (R : Type) [CommRing R] {G : Type} [Group G] [Finite G] {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A)

/-- **The double connecting map** `Ȟⁿ_G(X, A; R) → Ȟⁿ⁺¹_G(X, A; I) → Ȟⁿ⁺²_G(X, A; R)`. -/
def altStep (n : ℕ) : AltGroup R G A false n →ₗ[R] AltGroup R G A false (n + 2) :=
  (altConnecting R hg hA true (n + 1)).hom ∘ₗ (altConnecting R hg hA false n).hom

/-- **The iterates of the double connecting map.** -/
def altSteps (n : ℕ) : ∀ r : ℕ, AltGroup R G A false n →ₗ[R] AltGroup R G A false (n + 2 * r)
  | 0 => LinearMap.id
  | r + 1 => altStep R hg hA (n + 2 * r) ∘ₗ altSteps n r

/-- **The double connecting map is a product with a class of `BG`**: `E(a x) = (E a) x`. -/
theorem altStep_act {m n s : ℕ} (h : m + n = s) (h' : m + 2 + n = s + 2)
    (a : classifyingCohomology.{u} G R m) (x : AltGroup R G A false n) :
    altStep R hg hA s (act Set.univ A (trivialCoeff G (fieldCoeff.{0, u} R)) h a x) =
      act Set.univ A (trivialCoeff G (fieldCoeff.{0, u} R)) h'
        (altStep (X := PUnit.{u + 1}) (A := ∅) R hg smul_empty_subset m a) x := by
  have e : ∀ {q s : ℕ} (h : q + n = s) (a : classifyingCohomology.{u} G R q)
      (x : cohomology (G := G) A (trivialCoeff G (fieldCoeff.{0, u} R)) n),
      act Set.univ A (trivialCoeff G (fieldCoeff.{0, u} R)) h a x =
        cup (rightPairing (trivialCoeff G (fieldCoeff.{0, u} R))) Set.univ
          Set.subset_union_right h ((pullPoint X _ q).hom a) x := fun h a x => by
    rw [act_apply, scalarPairing_eq_rightPairing]
    rfl
  refine (congrArg (altStep R hg hA s) (e h a x)).trans (Eq.trans ?_ (e h' _ x).symm)
  refine Eq.symm ((cup_pullPoint_connecting (coeffExact_cyclicConst.{u} R hg) hA
    (show m + 1 + n = s + 1 by omega) h' _ x).trans (congrArg _ ?_))
  exact cup_pullPoint_connecting (coeffExact_cyclicSum.{u} R G) hA h _ _ x

theorem altSteps_eq_act (n r : ℕ) (x : AltGroup R G A false n) (h : 0 + 2 * r + n = n + 2 * r) :
    altSteps R hg hA n r x = act Set.univ A (trivialCoeff G (fieldCoeff.{0, u} R)) h
      (altSteps (X := PUnit.{u + 1}) (A := ∅) R hg smul_empty_subset 0 r
        (classifyingOne.{u} G R)) x := by
  induction r with
  | zero => exact (one_act x).symm
  | succ r ih =>
    refine (congrArg (altStep R hg hA (n + 2 * r)) (ih (by omega))).trans ?_
    exact altStep_act R hg hA _ _ _ x

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {B : Set Y}
  (hB : ∀ g : G, g • B ⊆ B) {f : X → Y} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
  (hAB : A ⊆ f ⁻¹' B)

theorem altMap_altStep (n : ℕ) (y : AltGroup R G B false n) :
    (altMap R hf hfe hAB false (n + 2)).hom (altStep R hg hB n y) =
      altStep R hg hA n ((altMap R hf hfe hAB false n).hom y) :=
  (altMap_connecting R hg hA hB hf hfe hAB true (n + 1) _).trans
    (congrArg _ (altMap_connecting R hg hA hB hf hfe hAB false n y))

theorem altMap_altSteps (n r : ℕ) (y : AltGroup R G B false n) :
    (altMap R hf hfe hAB false (n + 2 * r)).hom (altSteps R hg hB n r y) =
      altSteps R hg hA n r ((altMap R hf hfe hAB false n).hom y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact (altMap_altStep R hg hA hB hf hfe hAB _ _).trans (congrArg _ ih)

end Steps

section Localization

variable (R : Type) [CommRing R] {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (hG : Nat.card G = p) {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] {A : Set X}
  (hA' : IsClosed A) (hA : ∀ g : G, g • A ⊆ A) (hX : Finitistic X)

include hG hX hA in
/-- **Classes relative to the fixed set are annihilated by a power of the double connecting map.**
-/
theorem exists_altSteps_eq_zero (n : ℕ)
    (x : AltGroup R G (A ∪ MulAction.fixedPoints G X) false n) :
    ∃ r, act Set.univ (A ∪ MulAction.fixedPoints G X) (trivialCoeff G (fieldCoeff.{0, u} R))
      (show 0 + 2 * r + n = n + 2 * r by omega)
      (altSteps (X := PUnit.{u + 1}) (A := ∅) R hg smul_empty_subset 0 r
        (classifyingOne.{u} G R)) x = 0 :=
  let ⟨N, hN⟩ := exists_forall_subsingleton_of_free hX _ (smul_union_fixedPoints_subset hA)
    (eq_one_of_notMem_fixedPoints hG A) (fieldCoeff.{0, u} R) n x
  ⟨N, hN _ (by omega) _ _ _⟩

omit [Finite G] [TopologicalSpace X] [ContinuousConstSMul G X] [ParacompactSpace X]
  [T2Space X] in
theorem smul_preimage_fixedSub (hA : ∀ g : G, g • A ⊆ A) (g : G) :
    g • (Subtype.val ⁻¹' A : Set (fixedSub G X)) ⊆ Subtype.val ⁻¹' A := by
  rintro _ ⟨x, hx, rfl⟩
  exact hA g ⟨x.1, hx, rfl⟩

variable (A) in
/-- **The restriction to the fixed set** `F` as a space with trivial action. -/
abbrev altFixed (b : Bool) (n : ℕ) :
    AltGroup R G A b n ⟶ AltGroup R G (Subtype.val ⁻¹' A : Set (fixedSub G X)) b n :=
  altMap (X := fixedSub G X) (Y := X) R (f := Subtype.val) continuous_subtype_val
    (fun _ _ => rfl) subset_rfl b n

include hG hX hA' in
/-- **After enough double connecting maps a class of the fixed set comes from the space**: for
`z ∈ Ȟⁿ_G(F, F ∩ A; R)` there are `r` and `y ∈ Ȟ_G^{n+2r}(X, A; R)` with `Eʳ z = y|F`. -/
theorem exists_altSteps_eq_altMap (n : ℕ)
    (z : AltGroup R G (Subtype.val ⁻¹' A : Set (fixedSub G X)) false n) :
    ∃ (r : ℕ) (y : AltGroup R G A false (n + 2 * r)),
      altSteps R hg (smul_preimage_fixedSub hA) n r z = (altFixed R A false (n + 2 * r)).hom y := by
  let ρ := trivialCoeff G (fieldCoeff.{0, u} R)
  have hB := smul_union_fixedPoints_subset hA
  -- the class `z` as a class of `(A ∪ F, A)`
  have hsub : (Subtype.val ⁻¹' A : Set (fixedSub G X)) =
      Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X) :=
    Set.ext fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
  let j : ∀ m, cohomologyIn (A ∪ MulAction.fixedPoints G X) A ρ m ⟶
      AltGroup R G (Subtype.val ⁻¹' A : Set (fixedSub G X)) false m := fun m =>
    cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G) (f := Subtype.val)
      continuous_subtype_val (fun _ _ => rfl) (A := Set.univ)
      (A' := A ∪ MulAction.fixedPoints G X) (fun a _ => Or.inr a.2) subset_rfl (CoeffHom.id ρ) m
  have hj : ∀ m, Function.Surjective (j m).hom := fun m w => by
    have key : ∀ (C : Set (fixedSub G X)) (hC : C = Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X))
        (hC' : C ⊆ Subtype.val ⁻¹' A), Function.Surjective
        (cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G) (f := Subtype.val)
          continuous_subtype_val (fun _ _ => rfl) (A := Set.univ)
          (A' := A ∪ MulAction.fixedPoints G X) (fun a _ => Or.inr a.2) hC'
          (CoeffHom.id ρ) m).hom := by
      rintro _ rfl hC'
      have h₁ := (bijective_restrict_excision hA' hA
        TauCeti.isClosed_fixedPoints_of_continuousConstSMul
        (fun g => by
          rintro _ ⟨x, hx, rfl⟩
          change g • x ∈ _
          rwa [hx g]) ρ m).2
      have h₂ := ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_restrictSubspace
        (fixedSub G X) TauCeti.isClosed_fixedPoints_of_continuousConstSMul
        (A ∩ MulAction.fixedPoints G X) Set.inter_subset_right ρ m)).2
      have e := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
        (f := (Subtype.val : fixedSub G X → X)) (f' := id) (A := Set.univ)
        (A' := MulAction.fixedPoints G X) (A'' := A ∪ MulAction.fixedPoints G X)
        (B' := A ∩ MulAction.fixedPoints G X) (B'' := A) continuous_subtype_val (fun _ _ => rfl)
        continuous_id (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) (fun a _ => a.2)
        subset_rfl Set.subset_union_right Set.inter_subset_left (fun a _ => Or.inr a.2) hC'
        (CoeffHom.id ρ) (CoeffHom.id ρ) m
      rw [cohomologyInMap_eq_restrict] at e
      intro w
      obtain ⟨w, rfl⟩ := h₂ w
      obtain ⟨w, rfl⟩ := h₁ w
      exact ⟨w, LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) w⟩
    exact key _ hsub subset_rfl w
  obtain ⟨z, rfl⟩ := hj n z
  obtain ⟨r, hr⟩ := exists_altSteps_eq_zero R hg hG hA hX (n + 1)
    ((cohomologyInConnecting ρ (Set.subset_univ _) Set.subset_union_left hB n).hom z)
  let a : classifyingCohomology.{u} G R (0 + 2 * r) :=
    altSteps (X := PUnit.{u + 1}) (A := ∅) R hg smul_empty_subset 0 r (classifyingOne.{u} G R)
  have h : 0 + 2 * r + n = n + 2 * r := by omega
  obtain ⟨y, hy⟩ := (exact_restrict_connecting ρ (Set.subset_univ _) Set.subset_union_left hB
    (n + 2 * r) (act _ _ ρ h a z)).1 (by
      refine (connecting_act (Set.subset_univ _) Set.subset_union_left hB h a z).trans ?_
      have e : act Set.univ (A ∪ MulAction.fixedPoints G X) ρ
          (show 0 + 2 * r + (n + 1) = n + 2 * r + 1 by omega) a ((cohomologyInConnecting ρ
            (Set.subset_univ _) Set.subset_union_left hB n).hom z) = 0 := by
        have key : ∀ {s : ℕ} (h : 0 + 2 * r + (n + 1) = s), act Set.univ
            (A ∪ MulAction.fixedPoints G X) ρ h a ((cohomologyInConnecting ρ
              (Set.subset_univ _) Set.subset_union_left hB n).hom z) = 0 := by
          rintro s h
          obtain rfl : n + 1 + 2 * r = s := by omega
          exact hr
        exact key _
      rw [e, smul_zero])
  refine ⟨r, y, ?_⟩
  rw [altSteps_eq_act R hg _ n r _ h]
  have e₁ : act Set.univ _ ρ h a ((j n).hom z) = (j (n + 2 * r)).hom (act _ _ ρ h a z) :=
    (cohomologyInMap_act (X := fixedSub G X) (Y := X) continuous_subtype_val (fun _ _ => rfl)
      (A := Set.univ) (A' := A ∪ MulAction.fixedPoints G X) (fun a _ => Or.inr a.2) subset_rfl
      (CoeffHom.id ρ) h a z).symm
  refine e₁.trans ((congrArg (j (n + 2 * r)).hom hy.symm).trans ?_)
  have e₂ := cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
    (f := (Subtype.val : fixedSub G X → X)) (f' := id) (A := Set.univ)
    (A' := A ∪ MulAction.fixedPoints G X) (A'' := Set.univ)
    (B := Subtype.val ⁻¹' A) (B' := A) (B'' := A) continuous_subtype_val (fun _ _ => rfl)
    continuous_id (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) (fun a _ => Or.inr a.2)
    subset_rfl (Set.subset_univ _) subset_rfl (Set.subset_univ _) subset_rfl
    (CoeffHom.id ρ) (CoeffHom.id ρ) (n + 2 * r)
  rw [cohomologyInMap_eq_restrict] at e₂
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₂) y).symm

end Localization

section TrivialAction

variable (R : Type) [CommRing R] {G : Type} [Group G] [Finite G] {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) [ContinuousConstSMul G X] [T2Space X]

/-- **The restriction to the fibre followed by the transfer** is the multiplication with the order
of the group. -/
theorem altCofibre_altFibre_false (n : ℕ) (x : AltGroup R G A false n) :
    (altCofibre R hg hA false n).hom ((altFibre R G hA false n).hom x) = Nat.card G • x := by
  let _ := Fintype.ofFinite G
  let χ : CoeffHom (MonoidHom.id G) (trivialCoeff G (fieldCoeff.{0, u} R))
      (trivialCoeff G (fieldCoeff.{0, u} R)) :=
    ⟨(cyclicSum.{u} R G).toLinearMap ∘ₗ (constCoeff G (fieldCoeff.{0, u} R)).toLinearMap,
      fun _ _ => rfl⟩
  have hχ : χ.toLinearMap = ∑ _h : G,
      (CoeffHom.id (trivialCoeff G (fieldCoeff.{0, u} R))).toLinearMap := LinearMap.ext fun a =>
    (cyclicSum_apply R G _).trans (LinearMap.sum_apply Finset.univ (fun _ : G =>
      (CoeffHom.id (trivialCoeff G (fieldCoeff.{0, u} R))).toLinearMap) a).symm
  have h := coeffCohomologyMap_sum_apply (A := Set.univ) (B := A) (Finset.univ : Finset G)
    (fun _ => CoeffHom.id (trivialCoeff G (fieldCoeff.{0, u} R))) χ hχ n x
  have h' := coeffCohomologyMap_comp_apply (constCoeff G (fieldCoeff.{0, u} R))
    (cyclicSum.{u} R G) χ rfl n x
  have e : (shapiroIso A hA (fieldCoeff.{0, u} R) n).inv.hom ((altFibre R G hA false n).hom x) =
      (coeffCohomologyMap Set.univ A (constCoeff G (fieldCoeff.{0, u} R)) n).hom x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (shapiroIso A hA (fieldCoeff.{0, u} R) n).hom_inv_id) _
  refine (congrArg (coeffCohomologyMap Set.univ A (cyclicSum.{u} R G) n).hom e).trans
    ((h'.trans h).trans ?_)
  refine (Finset.sum_congr rfl fun _ _ => coeffCohomologyMap_id_apply n x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

variable (hX : ∀ (g : G) (x : X), g • x = x)

variable (A) in
/-- **The map along the projection of a space with trivial action**,
`Ȟⁿ(X, A; M) → Ȟⁿ_G(X, A; M)`, induced by `X × BG → X`. -/
def baseMap (M : ModuleCat.{u} R) (n : ℕ) :
    Cech.cohomology PUnit.{1} X A M n ⟶ cohomology (G := G) A (trivialCoeff G M) n :=
  (trivialGroupIso A M n).inv ≫ cohomologyInMap (1 : G →* PUnit.{1})
    (f := id) continuous_id (fun g x => hX g x) subset_rfl subset_rfl
    (CoeffHom.ofTrivial _ LinearMap.id) n

omit [Finite G] [ContinuousConstSMul G X] [T2Space X] in
/-- The classes of the base restrict to themselves on the fibre. -/
theorem toCech_baseMap (M : ModuleCat.{u} R) (n : ℕ) (x : Cech.cohomology PUnit.{1} X A M n) :
    (toCech (G := G) A M n).hom ((baseMap R A hX M n).hom x) = x := by
  have h := cohomologyInMap_comp (α := (1 : PUnit.{1} →* G)) (β := (1 : G →* PUnit.{1}))
    (f := (id : X → X)) (f' := (id : X → X)) (A := Set.univ) (B := A) (A' := Set.univ) (B' := A)
    (A'' := Set.univ) (B'' := A) continuous_id (fun _ x => (one_smul G x).symm) continuous_id
    (fun g x => hX g x) continuous_id (fun _ _ => rfl) subset_rfl subset_rfl subset_rfl subset_rfl
    subset_rfl subset_rfl (CoeffHom.ofTrivial _ (LinearMap.id : M →ₗ[R] M))
    (CoeffHom.ofTrivial _ LinearMap.id) n
  have h' := h.symm.trans (cohomologyInMap_id (G := PUnit.{1}) (X := X) (A := Set.univ) (B := A)
    (ρ := trivialCoeff PUnit.{1} M) continuous_id (fun _ _ => rfl) subset_rfl subset_rfl n)
  have e : baseMap R A hX M n ≫ toCech (G := G) A M n = 𝟙 _ := by
    rw [baseMap, toCech, Category.assoc]
    refine (Iso.inv_comp_eq _).2 ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ _) h').trans (Category.id_comp _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x

variable (A) in
/-- `CechBorel.baseMap` for the coefficients `R`. -/
def altBase (n : ℕ) :
    Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n ⟶ AltGroup R G A false n :=
  baseMap R A hX (fieldCoeff.{0, u} R) n

theorem altFibre_altBase (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n) :
    (altFibre R G hA false n).hom ((altBase R A hX n).hom x) = x := by
  rw [altFibre_false]
  exact toCech_baseMap R hX _ n x

include hX in
theorem altCofibre_true_eq_zero (n : ℕ)
    (x : Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n) :
    (altCofibre R hg hA true n).hom x = 0 :=
  (exact_altFibre_altCofibre R hg hA true n x).2 ⟨_, altFibre_altBase R hA hX n x⟩

/-- The transfer of a trivial action is a multiple of the map along the projection. -/
theorem altCofibre_false_eq (n : ℕ) (x : Cech.cohomology PUnit.{1} X A (fieldCoeff.{0, u} R) n) :
    (altCofibre R hg hA false n).hom x = (altBase R A hX n).hom (Nat.card G • x) := by
  rw [map_nsmul, ← altCofibre_altFibre_false R hg hA, altFibre_altBase]

include hX in
/-- **For a trivial action the connecting maps are injective on images of connecting maps.** -/
theorem altConnecting_injective_of_trivial (b : Bool) (n : ℕ) (x : AltGroup R G A b n)
    (hx : (altConnecting R hg hA (!b) (n + 1)).hom ((altConnecting R hg hA b n).hom x) = 0) :
    (altConnecting R hg hA b n).hom x = 0 := by
  obtain ⟨y, hy⟩ := (exact_altCofibre_altConnecting R hg hA (!b) (n + 1) _).1 hx
  have h0 := (exact_altConnecting_altFibre R hg hA b n).apply_apply_eq_zero x
  cases b with
  | false => exact hy.symm.trans (altCofibre_true_eq_zero R hg hA hX (n + 1) y)
  | true =>
    have h1 : (altConnecting R hg hA true n).hom x =
        (altBase R A hX (n + 1)).hom (Nat.card G • y) :=
      hy.symm.trans (altCofibre_false_eq R hg hA hX (n + 1) y)
    have h2 : Nat.card G • y = 0 := by
      rw [← altFibre_altBase R hA hX (n + 1) (Nat.card G • y), ← h1]
      exact h0
    rw [h1, h2, map_zero]

end TrivialAction

end TopComb.CechBorel
