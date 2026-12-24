module

public import TopComb.CechBorel.ProjectiveComponents
public import TopComb.CechBorel.CupCommutative
public import TopComb.CechBorel.TrivialGroup

/-!
# Poincaré duality pairs in Čech cohomology

Let `k` be a field and `A` a subset of a space `X`.

* `TopComb.Cech.PairGroup k X A n`: the group `Ȟⁿ(X, A; k)`;
* `TopComb.Cech.pairCup`: the product `Ȟⁱ(X; k) × Ȟʲ(X, A; k) → Ȟⁿ(X, A; k)`, `i + j = n`, which
  makes `Ȟ^*(X, A; k)` a module over the graded commutative ring `Ȟ^*(X; k)`;
* `TopComb.Cech.relMap`: the map of a continuous map of pairs;
* `TopComb.Cech.extendZero`: for an open and closed `C ⊆ X` the extension by zero
  `Ȟⁿ(C, A ∩ C; k) → Ȟⁿ(X, A; k)`, which is linear over `Ȟ^*(X; k)`;
* `TopComb.Cech.IsPoincareDualityPair k X A n`: the pair `(X, A)` is a Poincaré duality pair over
  `k` of formal dimension `n` (Bredon, *Introduction to Compact Transformation Groups*, Section
  VII.6, p. 400).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set

universe u

namespace TopComb.Cech

section Pairs

variable {k : Type} [Field k] {X : Type u} [TopologicalSpace X] {A : Set X}

variable (k X A) in
/-- The Čech cohomology group `Ȟⁿ(X, A; k)`. -/
abbrev PairGroup (n : ℕ) : Type u :=
  cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} k) n

/-- **The product** `Ȟⁱ(X; k) × Ȟʲ(X, A; k) → Ȟⁿ(X, A; k)`, `i + j = n`. -/
abbrev pairCup {i j n : ℕ} (h : i + j = n) :
    PairGroup k X ∅ i →ₗ[k] PairGroup k X A j →ₗ[k] PairGroup k X A n :=
  cup (Smith.smulPairing k (Smith.fieldCoeff.{0, u} k)) subset_union_right h

theorem pairCup_assoc {i j l m m' n : ℕ} (h₁₂ : i + j = m) (h : m + l = n) (h₂₃ : j + l = m')
    (h' : i + m' = n) (a : PairGroup k X ∅ i) (b : PairGroup k X ∅ j) (x : PairGroup k X A l) :
    pairCup h (pairCup h₁₂ a b) x = pairCup h' a (pairCup h₂₃ b x) :=
  cup_assoc _ _ _ _ _ _ _ _ (fun _ _ _ => ULift.ext (mul_assoc _ _ _)) _ _ _ _ _ _ _

theorem one_pairCup {j : ℕ} (h : 0 + j = j) (x : PairGroup k X A j) :
    pairCup h (one PUnit.{1} X k) x = x :=
  one_cup x

theorem pairCup_one {i : ℕ} (h : i + 0 = i) (a : PairGroup k X ∅ i) :
    pairCup h a (one PUnit.{1} X k) = a :=
  cup_one a

/-- **Graded commutativity** of the product of `Ȟ^*(X; k)`. -/
theorem pairCup_comm {i j n : ℕ} (h : i + j = n) (h' : j + i = n) (a : PairGroup k X ∅ i)
    (b : PairGroup k X ∅ j) : pairCup h a b = (-1 : k) ^ (i * j) • pairCup h' b a := by
  have e : ∀ {m : ℕ} (x : PairGroup k X ∅ m),
      (CechBorel.trivialGroupIso (∅ : Set X) (Smith.fieldCoeff.{0, u} k) m).hom.hom
        ((CechBorel.trivialGroupIso (∅ : Set X) (Smith.fieldCoeff.{0, u} k) m).inv.hom x) = x :=
    fun {m} x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (CechBorel.trivialGroupIso (∅ : Set X) (Smith.fieldCoeff.{0, u} k) m).inv_hom_id) x
  rw [← e a, ← e b]
  refine (CechBorel.trivialGroupIso_cup _ _ h _ _).symm.trans (Eq.trans ?_
    (congrArg _ (CechBorel.trivialGroupIso_cup _ _ h' _ _)))
  rw [← map_smul]
  exact congrArg _ (CechBorel.cup_comm _ _
    (fun a b : ULift k => ULift.down_injective (mul_comm b.down a.down)) _ _ h h' _ _)

/-- Exchanging the first two factors of `a (b x)`. -/
theorem pairCup_left_comm {i j l m m' n : ℕ} (h₁ : j + l = m) (h : i + m = n) (h₂ : i + l = m')
    (h' : j + m' = n) (a : PairGroup k X ∅ i) (b : PairGroup k X ∅ j) (x : PairGroup k X A l) :
    pairCup h a (pairCup h₁ b x) = (-1 : k) ^ (i * j) • pairCup h' b (pairCup h₂ a x) := by
  rw [← pairCup_assoc rfl (by omega) h₁ h, ← pairCup_assoc (add_comm j i) (by omega) h₂ h',
    pairCup_comm rfl (add_comm j i), map_smul, LinearMap.smul_apply]

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {B : Set Y} {C : Set Z}

/-- **The map of a continuous map of pairs** `f : (X, A) → (Y, B)`. -/
abbrev relMap {f : X → Y} (hf : Continuous f) (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    PairGroup k Y B n →ₗ[k] PairGroup k X A n :=
  (cohomologyMap .rel (Smith.fieldCoeff.{0, u} k) n hf (fun _ _ => rfl) hAB).hom

theorem relMap_cup {f : X → Y} (hf : Continuous f) (hAB : A ⊆ f ⁻¹' B) {i j n : ℕ}
    (h : i + j = n) (a : PairGroup k Y ∅ i) (x : PairGroup k Y B j) :
    relMap hf hAB n (pairCup h a x) = pairCup h (groupMap hf i a) (relMap hf hAB j x) :=
  cohomologyMap_cup hf _ _ _ _ _ _ _ h a x

theorem relMap_comp {f : X → Y} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    (hgf : Continuous (g ∘ f)) (hAB : A ⊆ f ⁻¹' B) (hBC : B ⊆ g ⁻¹' C) (hAC : A ⊆ g ∘ f ⁻¹' C)
    {n : ℕ} (x : PairGroup k Z C n) :
    relMap hgf hAC n x = relMap hf hAB n (relMap hg hBC n x) := by
  have h := cohomologyMap_comp (k := .rel) (M := Smith.fieldCoeff.{0, u} k) (n := n)
    (G := PUnit.{1}) (A := A) (B := B) (C := C) hf (fun _ _ => rfl) hg
    (fun _ _ => rfl) hgf (fun _ _ => rfl) hAB hBC hAC
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

theorem relMap_id (h : Continuous (id : X → X)) (hA : A ⊆ id ⁻¹' A) {n : ℕ}
    (x : PairGroup k X A n) : relMap h hA n x = x := by
  have h := cohomologyMap_id (G := PUnit.{1}) (X := X) (k := .rel) (A := A)
    (M := Smith.fieldCoeff.{0, u} k) (n := n) h (fun _ _ => rfl) hA
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

variable (k X A) in
/-- **Poincaré duality pairs** (Bredon, *Introduction to Compact Transformation Groups*, Section
VII.6, p. 400): the pair `(X, A)`, `A` closed in `X`, is a Poincaré duality pair over the field `k`
of formal dimension `n` if

* `Ȟ^*(X; k)` is finitely generated,
* `Ȟⁱ(X, A; k) = 0` for `i > n` and `Ȟⁿ(X, A; k) ≅ k`,
* for all `i` the product `Ȟⁱ(X; k) ⊗ Ȟⁿ⁻ⁱ(X, A; k) → Ȟⁿ(X, A; k) ≅ k` is nonsingular.

The groups are indexed by the natural numbers. For `i > n` the last condition says that
`Ȟⁱ(X; k) = 0`, since then `Ȟⁿ⁻ⁱ(X, A; k) = 0`; this is the field `subsingleton_absolute`. With it
the first condition says that each `Ȟⁱ(X; k)` has finite dimension. A pairing of vector spaces with
one space of finite dimension is a duality pairing if and only if it is nondegenerate. -/
structure IsPoincareDualityPair (n : ℕ) : Prop where
  isClosed : IsClosed A
  finite : ∀ i, FiniteDimensional k (PairGroup k X ∅ i)
  subsingleton : ∀ i > n, Subsingleton (PairGroup k X A i)
  finrank_top : Module.finrank k (PairGroup k X A n) = 1
  nondegenerate : ∀ {i j : ℕ} (h : i + j = n), (pairCup (k := k) (X := X) (A := A) h).Nondegenerate
  subsingleton_absolute : ∀ i > n, Subsingleton (PairGroup k X ∅ i)

namespace IsPoincareDualityPair

variable {n : ℕ} (hP : IsPoincareDualityPair k X A n)

include hP

theorem finite_top : FiniteDimensional k (PairGroup k X A n) :=
  .of_finrank_pos (hP.finrank_top ▸ one_pos)

/-- A class of `Ȟʲ(X, A; k)` that is not zero has a product in `Ȟⁿ(X, A; k)` that is not zero. -/
theorem exists_pairCup_ne_zero {j : ℕ} {x : PairGroup k X A j} (hx : x ≠ 0) :
    ∃ (i : ℕ) (h : i + j = n) (a : PairGroup k X ∅ i), pairCup h a x ≠ 0 := by
  have hj : j ≤ n := by
    by_contra hj
    have := hP.subsingleton j (not_le.1 hj)
    exact hx (Subsingleton.elim _ _)
  refine ⟨n - j, Nat.sub_add_cancel hj, ?_⟩
  by_contra! h
  exact hx ((hP.nondegenerate (Nat.sub_add_cancel hj)).2 x h)

/-- A class of `Ȟⁱ(X; k)` that is not zero has a product in `Ȟⁿ(X, A; k)` that is not zero. -/
theorem exists_pairCup_ne_zero' {i : ℕ} {a : PairGroup k X ∅ i} (ha : a ≠ 0) :
    ∃ (j : ℕ) (h : i + j = n) (x : PairGroup k X A j), pairCup h a x ≠ 0 := by
  have hi : i ≤ n := by
    by_contra hi
    have := hP.subsingleton_absolute i (not_le.1 hi)
    exact ha (Subsingleton.elim _ _)
  refine ⟨n - i, Nat.add_sub_cancel' hi, ?_⟩
  by_contra! h
  exact ha ((hP.nondegenerate (Nat.add_sub_cancel' hi)).1 a h)

/-- The relative groups are finitely generated as well, and dual groups have the same dimension. -/
theorem finite_relative_and_finrank_eq {i j : ℕ} (h : i + j = n) :
    FiniteDimensional k (PairGroup k X A j) ∧
      Module.finrank k (PairGroup k X ∅ i) = Module.finrank k (PairGroup k X A j) := by
  have := hP.finite i
  have := hP.finite_top
  let e : PairGroup k X A n ≃ₗ[k] k :=
    (LinearEquiv.ofFinrankEq _ _ (hP.finrank_top.trans (Module.finrank_self k).symm))
  have h₁ : Function.Injective ((LinearMap.llcomp k _ _ _ e.toLinearMap) ∘ₗ
      (pairCup (k := k) (X := X) (A := A) h).flip) :=
    (injective_iff_map_eq_zero _).2 fun x hx => (hP.nondegenerate h).2 x fun a =>
      e.injective ((LinearMap.congr_fun hx a).trans (map_zero e).symm)
  have h₂ : Function.Injective ((LinearMap.llcomp k _ _ _ e.toLinearMap) ∘ₗ
      (pairCup (k := k) (X := X) (A := A) h)) :=
    (injective_iff_map_eq_zero _).2 fun a ha => (hP.nondegenerate h).1 a fun x =>
      e.injective ((LinearMap.congr_fun ha x).trans (map_zero e).symm)
  have hf : FiniteDimensional k (PairGroup k X A j) := Module.Finite.of_injective _ h₁
  have e₁ := LinearMap.finrank_le_finrank_of_injective h₁
  have e₂ := LinearMap.finrank_le_finrank_of_injective h₂
  exact ⟨hf, le_antisymm (e₂.trans Subspace.dual_finrank_eq.le)
    (e₁.trans Subspace.dual_finrank_eq.le)⟩

theorem finite_relative (j : ℕ) : FiniteDimensional k (PairGroup k X A j) := by
  by_cases hj : j ≤ n
  · exact (hP.finite_relative_and_finrank_eq (Nat.sub_add_cancel hj)).1
  · have := hP.subsingleton j (not_le.1 hj)
    infer_instance

end IsPoincareDualityPair

end Pairs

section Clopen

variable {k : Type} [Field k] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  {A C : Set X} (hA : IsClosed A) (hC : IsClopen C)

/-- The restriction `Ȟⁿ(X, A; k) → Ȟⁿ(C, A ∩ C; k)` to a subspace. -/
abbrev relRestrict (C : Set X) (n : ℕ) :
    PairGroup k X A n →ₗ[k] PairGroup k C (Subtype.val ⁻¹' A) n :=
  relMap continuous_subtype_val (fun _ h => h) n

include hA hC in
/-- **The restrictions to an open and closed subset and to its complement** form a bijection. -/
theorem bijective_relRestrict_prod (n : ℕ) : Function.Bijective fun x : PairGroup k X A n =>
    (relRestrict C n x, relRestrict Cᶜ n x) :=
  bijective_mvToProd_of_disjoint hA hC.isClosed hC.compl.isClosed (union_compl_self C)
    (Smith.fieldCoeff.{0, u} k) (inter_compl_self C) n

include hA hC in
theorem ext_relRestrict {n : ℕ} {x y : PairGroup k X A n}
    (h : relRestrict C n x = relRestrict C n y)
    (h' : relRestrict Cᶜ n x = relRestrict Cᶜ n y) : x = y :=
  (bijective_relRestrict_prod hA hC n).1 (Prod.ext h h')

/-- **The decomposition along an open and closed subset**,
`Ȟⁿ(X, A; k) ≅ Ȟⁿ(C, A ∩ C; k) × Ȟⁿ(X ∖ C, A ∖ C; k)`. -/
def clopenEquiv (n : ℕ) : PairGroup k X A n ≃ₗ[k]
    PairGroup k C (Subtype.val ⁻¹' A) n × PairGroup k ↥Cᶜ (Subtype.val ⁻¹' A) n :=
  LinearEquiv.ofBijective ((relRestrict C n).prod (relRestrict Cᶜ n))
    (bijective_relRestrict_prod hA hC n)

/-- **The extension by zero** `Ȟⁿ(C, A ∩ C; k) → Ȟⁿ(X, A; k)` from an open and closed subset. -/
def extendZero (n : ℕ) : PairGroup k C (Subtype.val ⁻¹' A) n →ₗ[k] PairGroup k X A n :=
  (clopenEquiv hA hC n).symm.toLinearMap ∘ₗ LinearMap.inl k _ _

theorem clopenEquiv_extendZero {n : ℕ} (x : PairGroup k C (Subtype.val ⁻¹' A) n) :
    clopenEquiv hA hC n (extendZero hA hC n x) = (x, 0) :=
  LinearEquiv.apply_symm_apply _ _

theorem restrict_extendZero {n : ℕ} (x : PairGroup k C (Subtype.val ⁻¹' A) n) :
    relRestrict C n (extendZero hA hC n x) = x :=
  congrArg Prod.fst (clopenEquiv_extendZero hA hC x)

theorem restrict_compl_extendZero {n : ℕ} (x : PairGroup k C (Subtype.val ⁻¹' A) n) :
    relRestrict Cᶜ n (extendZero hA hC n x) = 0 :=
  congrArg Prod.snd (clopenEquiv_extendZero hA hC x)

theorem injective_extendZero (n : ℕ) : Function.Injective (extendZero (k := k) hA hC n) :=
  fun x y h => by rw [← restrict_extendZero hA hC x, h, restrict_extendZero]

/-- **The extension by zero is linear over the cohomology of the space**. -/
theorem pairCup_extendZero {i j n : ℕ} (h : i + j = n) (a : PairGroup k X ∅ i)
    (x : PairGroup k C (Subtype.val ⁻¹' A) j) : pairCup h a (extendZero hA hC j x) =
      extendZero hA hC n (pairCup h (groupMap continuous_subtype_val i a) x) := by
  refine ext_relRestrict hA hC ?_ ?_
  · rw [restrict_extendZero]
    refine (relMap_cup _ _ h _ _).trans (congrArg _ ?_)
    exact restrict_extendZero hA hC x
  · rw [restrict_compl_extendZero]
    refine (relMap_cup _ _ h _ _).trans ((congrArg _ ?_).trans (map_zero _))
    exact restrict_compl_extendZero hA hC x

end Clopen

end TopComb.Cech
