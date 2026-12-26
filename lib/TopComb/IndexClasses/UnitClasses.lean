module

public import TopComb.IndexClasses.CrossProducts
public import TopComb.BaseBordism.LinearProducts
public import TopComb.FramedManifolds.PointSets
public import TopComb.InvolutionSignature.IdempotentThom

@[expose] public section

/-!
# Unit classes of vector spaces

Let `ω ∈ H²(ℂ, ℂ ∖ 0; ℝ)` be a fixed class that is not zero. The products of the pull backs of `ω`
under the coordinates give a class in `H²ᵏ(ℂᵏ, ℂᵏ ∖ 0; ℝ)`, `k ≥ 1`. The images of these classes
under linear isomorphisms, and their negatives, are the *unit classes*
(`TopComb.IndexClasses.IsUnitClass`). A real vector space of dimension `2k` has two unit classes
`± u` (`TopComb.IndexClasses.IsUnitClass.eq_or_eq_neg`), and the product of two unit classes is a
unit class (`TopComb.IndexClasses.IsUnitClass.crossAt`).
-/

noncomputable section

open Set Topology Module
open TopComb.FramedManifolds TopComb.InvolutionSignature

namespace TopComb.IndexClasses

section Compare

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
  {Z : Set (X × Y)} {n p q : ℕ}

open CategoryTheory MonoidalCategory in
/-- The product of the components of a map to a product of spaces is the product of the two
pairs. -/
theorem cross_eq_relCup (hA : IsOpen A) (hB : IsOpen B) (hZ : ∀ z ∈ Z, z.1 ∈ A ∨ z.2 ∈ B)
    (h : p + q = n) (a : PairH ℝ X A p) (b : PairH ℝ Y B q) :
    cross hA hB hZ h a b = BaseBordism.relCup (ContinuousMap.fst : C(X × Y, X))
      (ContinuousMap.snd : C(X × Y, Y)) hA hB hZ h a b := by
  have hA' : IsOpen (Prod.fst ⁻¹' A : Set (X × Y)) := hA.preimage continuous_fst
  have hB' : IsOpen (Prod.snd ⁻¹' B : Set (X × Y)) := hB.preimage continuous_snd
  refine Eq.symm ((TopCat.singularRelativeCupPullback_apply ℝ (λ_ (𝟙_ (ModuleCat.{0} ℝ))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} ℝ))).hom (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X)))
    (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y))) hA hB hZ p q n h a b).trans ?_)
  refine congrArg (pairPull (ContinuousMap.id (X × Y)) (subset_preimage_union hZ) n) ?_
  exact BaseBordism.singularRelativeCup_eq_excisiveCup ℝ _ _ (X := TopCat.of (X × Y))
    (Prod.fst ⁻¹' A) (Prod.snd ⁻¹' B) _ _ (InvolutionSignature.isExcisiveFamily_union hA' hB')
    p q n h _ _

end Compare

section Units

/-- The complement of the origin of a product. -/
theorem forall_mem_or {V W : Type} [Zero V] [Zero W] (z : V × W)
    (hz : z ∈ ({0}ᶜ : Set (V × W))) : z.1 ∈ ({0}ᶜ : Set V) ∨ z.2 ∈ ({0}ᶜ : Set W) := by
  by_contra h
  simp only [mem_compl_iff, mem_singleton_iff, not_or, not_not] at h
  exact hz (Prod.ext h.1 h.2)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem mapsTo_linear (φ : V ≃L[ℝ] W) : MapsTo (φ : C(V, W)) {0}ᶜ {0}ᶜ := fun _ hx h ↦
  hx (φ.map_eq_zero_iff.1 h)

/-- The pull back of classes at the origin under a linear isomorphism. -/
def linPull (φ : V ≃L[ℝ] W) (n : ℕ) : PairH ℝ W {0}ᶜ n →ₗ[ℝ] PairH ℝ V {0}ᶜ n :=
  pairPull (φ : C(V, W)) (mapsTo_linear φ) n

theorem linPull_linPull {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] (φ : V ≃L[ℝ] W)
    (ψ : W ≃L[ℝ] U) (n : ℕ) (a : PairH ℝ U {0}ᶜ n) :
    linPull φ n (linPull ψ n a) = linPull (φ.trans ψ) n a := pairPull_pairPull _ _ _ _ _ _

theorem linPull_refl (n : ℕ) (a : PairH ℝ V {0}ᶜ n) : linPull (.refl ℝ V) n a = a :=
  pairPull_id _ n a

theorem linPull_symm_linPull (φ : V ≃L[ℝ] W) (n : ℕ) (a : PairH ℝ W {0}ᶜ n) :
    linPull φ.symm n (linPull φ n a) = a := by
  rw [linPull_linPull, ContinuousLinearEquiv.symm_trans_self, linPull_refl]

theorem linPull_self [FiniteDimensional ℝ V] (φ : V ≃L[ℝ] V) (n : ℕ) (a : PairH ℝ V {0}ᶜ n) :
    linPull φ n a = a ∨ linPull φ n a = -a := by
  have h := pairPull_linear φ (mapsTo_linear φ) a
  have h₀ : (φ : V →L[ℝ] V).det ≠ 0 := φ.toLinearEquiv.isUnit_det'.ne_zero
  change linPull φ n a = _ at h
  rcases lt_or_gt_of_ne h₀ with h₁ | h₁
  · right
    simpa [h₁] using h
  · left
    simpa [h₁] using h

/-- The product of classes at the origin of two vector spaces. -/
def crossAt {p q n : ℕ} (h : p + q = n) : PairH ℝ V {0}ᶜ p →ₗ[ℝ] PairH ℝ W {0}ᶜ q →ₗ[ℝ]
    PairH ℝ (V × W) {0}ᶜ n :=
  cross isOpen_compl_singleton isOpen_compl_singleton forall_mem_or h

theorem linPull_crossAt {V' W' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (φ : V' ≃L[ℝ] V) (ψ : W' ≃L[ℝ] W) {p q n : ℕ}
    (h : p + q = n) (a : PairH ℝ V {0}ᶜ p) (b : PairH ℝ W {0}ᶜ q) :
    linPull (φ.prodCongr ψ) n (crossAt h a b) = crossAt h (linPull φ p a) (linPull ψ q b) :=
  pairPull_cross _ _ _ _ _ _ h _ _ (φ : C(V', V)) (ψ : C(W', W)) (fun _ ↦ rfl) (mapsTo_linear φ)
    (mapsTo_linear ψ) a b

theorem crossAt_assoc {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {p q r m m' n : ℕ}
    (hpq : p + q = m) (hmr : m + r = n) (hqr : q + r = m') (hpm : p + m' = n)
    (a : PairH ℝ V {0}ᶜ p) (b : PairH ℝ W {0}ᶜ q) (c : PairH ℝ U {0}ᶜ r) :
    linPull (ContinuousLinearEquiv.prodAssoc ℝ V W U) n
        (crossAt (V := V) (W := W × U) hpm a (crossAt (V := W) (W := U) hqr b c)) =
      crossAt (V := V × W) (W := U) hmr (crossAt (V := V) (W := W) hpq a b) c :=
  have o₁ : IsOpen ({0}ᶜ : Set V) := isOpen_compl_singleton
  have o₂ : IsOpen ({0}ᶜ : Set W) := isOpen_compl_singleton
  have o₃ : IsOpen ({0}ᶜ : Set U) := isOpen_compl_singleton
  have o₄ : IsOpen ({0}ᶜ : Set (V × W)) := isOpen_compl_singleton
  have o₅ : IsOpen ({0}ᶜ : Set (W × U)) := isOpen_compl_singleton
  cross_assoc o₁ o₂ o₃ o₄ o₅ forall_mem_or forall_mem_or (D := {0}ᶜ) (D' := {0}ᶜ) forall_mem_or
    forall_mem_or (ContinuousLinearEquiv.prodAssoc ℝ V W U : C((V × W) × U, V × W × U))
    (fun _ ↦ rfl) (mapsTo_linear (ContinuousLinearEquiv.prodAssoc ℝ V W U)) hpq hmr hqr hpm a b c

/-- A class `ω ∈ H²(ℂ, ℂ ∖ 0; ℝ)` that is not zero. -/
theorem exists_planeClass : ∃ u : PairH ℝ ℂ {0}ᶜ 2, u ≠ 0 := by
  obtain ⟨u, hu, -⟩ := BaseBordism.exists_generator ℂ
  exact Complex.finrank_real_complex ▸ ⟨u, hu⟩

/-- The fixed class `ω ∈ H²(ℂ, ℂ ∖ 0; ℝ)`. -/
def planeClass : PairH ℝ ℂ {0}ᶜ 2 := exists_planeClass.choose

theorem planeClass_ne_zero : planeClass ≠ 0 := exists_planeClass.choose_spec

/-- The isomorphism `ℂᵏ⁺² = ℂᵏ⁺¹ × ℂ`. -/
def splitLast (k : ℕ) : (Fin (k + 1) → ℂ) ≃L[ℝ] (Fin k → ℂ) × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (Fin.init x, x (Fin.last k))
      invFun := fun z ↦ Fin.snoc z.1 z.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ Fin.snoc_init_self x
      right_inv := fun z ↦ Prod.ext (by simp) (by simp) }

/-- The class of `ℂᵏ⁺¹` that is the product of the pull backs of `ω`. -/
def stdClass : ∀ (k n : ℕ), 2 * (k + 1) = n → PairH ℝ (Fin (k + 1) → ℂ) {0}ᶜ n
  | 0, n, h => linPull (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ) n (h ▸ planeClass)
  | k + 1, n, h => linPull (splitLast (k + 1)) n
      (crossAt (by omega) (stdClass k (2 * (k + 1)) rfl) planeClass)

theorem finrank_fin_complex (k : ℕ) : finrank ℝ (Fin k → ℂ) = 2 * k := by
  rw [finrank_pi_fintype]
  simp [mul_comm]

theorem linPull_ne_zero (φ : V ≃L[ℝ] W) {n : ℕ} {a : PairH ℝ W {0}ᶜ n} (ha : a ≠ 0) :
    linPull φ n a ≠ 0 := fun h ↦ ha (by rw [← linPull_symm_linPull φ n a, h, map_zero])

/-- The product of nonzero classes in the top degrees is not zero. -/
theorem crossAt_ne_zero [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {p q n : ℕ}
    (hV : finrank ℝ V = p) (hW : finrank ℝ W = q) (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p + q = n)
    {a : PairH ℝ V {0}ᶜ p} (ha : a ≠ 0) {b : PairH ℝ W {0}ᶜ q} (hb : b ≠ 0) :
    crossAt h a b ≠ 0 := by
  subst hV hW
  have h₁ := BaseBordism.relCup_fst_snd_ne_zero hp hq ha hb h
  rwa [← cross_eq_relCup] at h₁

theorem stdClass_ne_zero (k n : ℕ) (h : 2 * (k + 1) = n) : stdClass k n h ≠ 0 := by
  induction k generalizing n with
  | zero =>
    subst h
    exact linPull_ne_zero _ planeClass_ne_zero
  | succ k ih =>
    exact linPull_ne_zero _ (crossAt_ne_zero (finrank_fin_complex _) Complex.finrank_real_complex
      (by omega) le_rfl _ (ih _ rfl) planeClass_ne_zero)

/-- **Generators** of `Hⁿ(V, V ∖ 0; ℝ)` for a real vector space `V` of dimension `n ≥ 2`. -/
structure IsGenerator {n : ℕ} (u : PairH ℝ V {0}ᶜ n) : Prop where
  finiteDimensional : FiniteDimensional ℝ V
  finrank_eq : finrank ℝ V = n
  two_le : 2 ≤ n
  ne_zero : u ≠ 0

namespace IsGenerator

variable {n : ℕ} {u : PairH ℝ V {0}ᶜ n}

theorem neg (hu : IsGenerator u) : IsGenerator (-u) :=
  ⟨hu.1, hu.2, hu.3, neg_ne_zero.2 hu.4⟩

theorem linPull (hu : IsGenerator u) (φ : W ≃L[ℝ] V) : IsGenerator (linPull φ n u) :=
  ⟨have := hu.1; φ.symm.toLinearEquiv.finiteDimensional,
    φ.toLinearEquiv.finrank_eq.trans hu.2, hu.3, linPull_ne_zero φ hu.4⟩

theorem crossAt {q m : ℕ} {v : PairH ℝ W {0}ᶜ q} (hu : IsGenerator u) (hv : IsGenerator v)
    (h : n + q = m) : IsGenerator (crossAt (V := V) (W := W) h u v) := by
  have := hu.1
  have := hv.1
  exact ⟨inferInstance, by rw [finrank_prod, hu.2, hv.2, h], h ▸ hu.3.trans (Nat.le_add_right _ _),
    crossAt_ne_zero hu.2 hv.2 hu.3 hv.3 h hu.4 hv.4⟩

theorem exists_smul_eq (hu : IsGenerator u) (v : PairH ℝ V {0}ᶜ n) : ∃ c : ℝ, v = c • u := by
  have := hu.finiteDimensional
  obtain rfl := hu.finrank_eq
  have h := InvolutionSignature.span_eq_top_of_ne_zero hu.ne_zero ▸ Submodule.mem_top (x := v)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  exact ⟨c, hc.symm⟩

end IsGenerator

/-- Every real vector space of dimension at least two has a generator. -/
theorem exists_isGenerator [FiniteDimensional ℝ V] {n : ℕ} (hn : 2 ≤ n) (h : finrank ℝ V = n) :
    ∃ u : PairH ℝ V {0}ᶜ n, IsGenerator u := by
  subst h
  obtain ⟨u, hu, -⟩ := BaseBordism.exists_generator V
  exact ⟨u, inferInstance, rfl, hn, hu⟩

/-- **Unit classes** of a real vector space of dimension `2 k ≥ 2`: the images of `± ω × ⋯ × ω`
under linear isomorphisms with `ℂᵏ`. -/
def IsUnitClass {n : ℕ} (u : PairH ℝ V {0}ᶜ n) : Prop :=
  ∃ (k : ℕ) (h : 2 * (k + 1) = n) (φ : V ≃L[ℝ] (Fin (k + 1) → ℂ)),
    u = linPull φ n (stdClass k n h) ∨ u = -linPull φ n (stdClass k n h)

namespace IsUnitClass

variable {n : ℕ} {u : PairH ℝ V {0}ᶜ n}

theorem neg (hu : IsUnitClass u) : IsUnitClass (-u) := by
  obtain ⟨k, h, φ, rfl | rfl⟩ := hu
  · exact ⟨k, h, φ, .inr rfl⟩
  · exact ⟨k, h, φ, .inl (neg_neg _)⟩

theorem linPull (hu : IsUnitClass u) (φ : W ≃L[ℝ] V) : IsUnitClass (linPull φ n u) := by
  obtain ⟨k, h, ψ, rfl | rfl⟩ := hu
  · exact ⟨k, h, φ.trans ψ, .inl (linPull_linPull _ _ _ _)⟩
  · exact ⟨k, h, φ.trans ψ, .inr ((map_neg _ _).trans (congrArg _ (linPull_linPull _ _ _ _)))⟩

/-- A vector space has at most two unit classes. -/
theorem eq_or_eq_neg [FiniteDimensional ℝ V] {u' : PairH ℝ V {0}ᶜ n} (hu : IsUnitClass u)
    (hu' : IsUnitClass u') : u' = u ∨ u' = -u := by
  obtain ⟨k, h, φ, hφ⟩ := hu
  obtain ⟨k', h', φ', hφ'⟩ := hu'
  obtain rfl : k' = k := by omega
  have h₁ : IndexClasses.linPull φ' n (stdClass k' n h') =
      IndexClasses.linPull (φ'.trans φ.symm) n (IndexClasses.linPull φ n (stdClass k' n h)) := by
    rw [linPull_linPull]
    exact congrArg (fun χ ↦ IndexClasses.linPull χ n (stdClass k' n h))
      (ContinuousLinearEquiv.ext (funext fun x ↦ (φ.apply_symm_apply _).symm))
  have h₂ := linPull_self (φ'.trans φ.symm) n (IndexClasses.linPull φ n (stdClass k' n h))
  rw [← h₁] at h₂
  generalize IndexClasses.linPull φ' n (stdClass k' n h') = a at *
  generalize IndexClasses.linPull φ n (stdClass k' n h) = b at *
  rcases hφ with rfl | rfl <;> rcases hφ' with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp

theorem crossAt_planeClass {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (φ : W ≃L[ℝ] ℂ)
    (hu : IsUnitClass u) {m : ℕ} (h : n + 2 = m) :
    IsUnitClass (IndexClasses.crossAt (V := V) (W := W) h u
      (IndexClasses.linPull φ 2 planeClass)) := by
  obtain ⟨k, rfl, ψ, hψ⟩ := hu
  have h₁ : IndexClasses.crossAt (V := V) (W := W) h (IndexClasses.linPull ψ _ (stdClass k _ rfl))
      (IndexClasses.linPull φ 2 planeClass) =
        IndexClasses.linPull ((ψ.prodCongr φ).trans (splitLast (k + 1)).symm) m
          (stdClass (k + 1) m (by omega)) := by
    rw [stdClass, linPull_linPull, ← linPull_crossAt]
    exact congrArg (fun χ ↦ IndexClasses.linPull χ m _) (ContinuousLinearEquiv.ext (funext fun x ↦
      ((splitLast (k + 1)).apply_symm_apply _).symm))
  refine ⟨k + 1, by omega, (ψ.prodCongr φ).trans (splitLast (k + 1)).symm, ?_⟩
  rcases hψ with rfl | rfl
  · exact .inl h₁
  · exact .inr (by rw [map_neg, LinearMap.neg_apply, h₁])

/-- **The product of two unit classes is a unit class.** -/
theorem crossAt {q m : ℕ} {v : PairH ℝ W {0}ᶜ q} (hu : IsUnitClass u) (hv : IsUnitClass v)
    (h : n + q = m) : IsUnitClass (IndexClasses.crossAt (V := V) (W := W) h u v) := by
  obtain ⟨k, hk, φ, hφ⟩ := hv
  suffices H : IsUnitClass (IndexClasses.crossAt (V := V) (W := W) h u
      (IndexClasses.linPull φ q (stdClass k q hk))) by
    rcases hφ with rfl | rfl
    · exact H
    · rw [map_neg]
      exact H.neg
  clear hφ v
  induction k generalizing W q m with
  | zero =>
    subst hk
    rw [stdClass, linPull_linPull]
    exact hu.crossAt_planeClass _ h
  | succ k ih =>
    rw [stdClass, linPull_linPull]
    have h₁ : n + 2 * (k + 1) = n + 2 * (k + 1) := rfl
    have h₂ := (ih h₁ rfl (.refl ℝ _)).crossAt_planeClass (.refl ℝ ℂ)
      (by omega : n + 2 * (k + 1) + 2 = m)
    rw [linPull_refl, linPull_refl, ← crossAt_assoc h₁ _ (by omega : 2 * (k + 1) + 2 = q) h] at h₂
    have h₃ := h₂.linPull (W := V × (Fin (k + 1) → ℂ) × ℂ)
      (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm
    have h₄ := linPull_symm_linPull (V := (V × (Fin (k + 1) → ℂ)) × ℂ)
      (W := V × (Fin (k + 1) → ℂ) × ℂ) (ContinuousLinearEquiv.prodAssoc ℝ V (Fin (k + 1) → ℂ) ℂ) m
      (IndexClasses.crossAt (V := V) (W := (Fin (k + 1) → ℂ) × ℂ) h u
        (IndexClasses.crossAt (V := Fin (k + 1) → ℂ) (W := ℂ) hk (stdClass k _ rfl) planeClass))
    have h₅ := (h₄ ▸ h₃).linPull (W := V × W)
      ((ContinuousLinearEquiv.refl ℝ V).prodCongr (φ.trans (splitLast (k + 1))))
    rwa [linPull_crossAt, linPull_refl] at h₅

theorem ne_zero (hu : IsUnitClass u) : u ≠ 0 := by
  obtain ⟨k, h, φ, rfl | rfl⟩ := hu
  · exact linPull_ne_zero φ (stdClass_ne_zero k n h)
  · exact neg_ne_zero.2 (linPull_ne_zero φ (stdClass_ne_zero k n h))

theorem finiteDimensional (hu : IsUnitClass u) : FiniteDimensional ℝ V := by
  obtain ⟨k, h, φ, -⟩ := hu
  exact φ.symm.toLinearEquiv.finiteDimensional

theorem finrank_eq (hu : IsUnitClass u) : finrank ℝ V = n := by
  obtain ⟨k, h, φ, -⟩ := hu
  rw [φ.toLinearEquiv.finrank_eq, finrank_fin_complex, h]

theorem even (hu : IsUnitClass u) : Even n := by
  obtain ⟨k, rfl, -⟩ := hu
  exact even_two_mul _

theorem two_le (hu : IsUnitClass u) : 2 ≤ n := by
  obtain ⟨k, rfl, -⟩ := hu
  omega

/-- A unit class is a generator. -/
theorem gen (hu : IsUnitClass u) : IsGenerator u :=
  ⟨hu.finiteDimensional, hu.finrank_eq, hu.two_le, hu.ne_zero⟩

/-- A unit class generates the cohomology of the pair in its degree. -/
theorem exists_smul_eq (hu : IsUnitClass u) (v : PairH ℝ V {0}ᶜ n) : ∃ c : ℝ, v = c • u :=
  hu.gen.exists_smul_eq v

end IsUnitClass

/-- Every real vector space of even positive dimension has a unit class. -/
theorem exists_isUnitClass [FiniteDimensional ℝ V] {n k : ℕ} (hn : 2 * (k + 1) = n)
    (h : finrank ℝ V = n) : ∃ u : PairH ℝ V {0}ᶜ n, IsUnitClass u :=
  ⟨_, k, hn, .ofFinrankEq (h.trans (hn.symm.trans (finrank_fin_complex _).symm)),
    .inl rfl⟩

end Units

end TopComb.IndexClasses
