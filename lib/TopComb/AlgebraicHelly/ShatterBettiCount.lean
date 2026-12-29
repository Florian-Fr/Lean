module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Total-degree coefficient rank counts for fractional Helly

A finite squarefree coefficient diagram is repeated over exponent vectors in
each total degree. This file bounds the rank of the resulting degreewise
linear map, and counts the contribution of the squarefree witnesses.
-/

@[expose] public section

noncomputable section

namespace TopComb.AlgebraicHelly

open Finset BigOperators

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The exponent vectors in a fixed total degree. -/
abbrev ShatterDegree (k : ℕ) := {a : ι →₀ ℕ // a.degree = k}

instance (k : ℕ) : Fintype (ShatterDegree ι k) :=
  (Finsupp.finite_of_degree_eq (σ := ι) k).fintype

/-- A word of length k gives its degree-k monomial exponent. -/
def shatterWordExponent {k : ℕ} (f : Fin k → ι) : ShatterDegree ι k :=
  ⟨((List.ofFn f : List ι) : Multiset ι).toFinsupp, by
    change (Multiset.toFinsupp (List.ofFn f : Multiset ι)).sum (fun _ => id) = k
    rw [← Finsupp.card_toMultiset, Multiset.toFinsupp_toMultiset]
    exact List.length_ofFn⟩

omit [Fintype ι] in
theorem shatterWordExponent_surj (k : ℕ) :
    Function.Surjective (shatterWordExponent ι (k := k)) := by
  intro a
  obtain ⟨l,hl⟩ := Quotient.exists_rep (Finsupp.toMultiset a.val)
  change (l : Multiset ι) = Finsupp.toMultiset a.val at hl
  have hlen : l.length = k := by
    change ((l : Multiset ι)).card = k
    rw [hl, Finsupp.card_toMultiset]
    exact a.property
  refine ⟨fun j => l.get (Fin.cast hlen.symm j), ?_⟩
  apply Subtype.ext
  change ((List.ofFn fun j => l.get (Fin.cast hlen.symm j) : List ι) : Multiset ι).toFinsupp = a.val
  subst k
  simp only [Fin.cast_eq_self, List.ofFn_get]
  rw [hl, Finsupp.toMultiset_toFinsupp]

theorem card_shatterDegree_le_pow (k : ℕ) :
    Fintype.card (ShatterDegree ι k) ≤ (Fintype.card ι)^k := by
  have h := Fintype.card_le_of_surjective _ (shatterWordExponent_surj ι k)
  simpa [Fintype.card_fun] using h

omit [Fintype ι] [DecidableEq ι] in
theorem shatterDegree_support_card_le {k : ℕ} (a : ShatterDegree ι k) :
    a.val.support.card ≤ k := by
  calc
    a.val.support.card = ∑ i ∈ a.val.support, 1 := by simp
    _ ≤ ∑ i ∈ a.val.support, a.val i := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ = a.val.degree := by rfl
    _ = k := a.property

/-- A squarefree exponent with support the given finite set. -/
def shatterFaceExponent (S : Finset ι) : ShatterDegree ι S.card :=
  ⟨∑ i ∈ S, Finsupp.single i 1, by
    rw [map_sum]
    simp [Finsupp.degree_apply]⟩

omit [Fintype ι] in
theorem shatterFaceExponent_support (S : Finset ι) :
    (shatterFaceExponent ι S).val.support = S := by
  ext i
  simp only [Finsupp.mem_support_iff, shatterFaceExponent]
  change Finsupp.lapply (R := ℕ) i (∑ j ∈ S, Finsupp.single j 1 : ι →₀ ℕ) ≠ 0 ↔ i ∈ S
  rw [map_sum]
  simp only [Finsupp.lapply_apply, Finsupp.single_apply]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single i (fun j _ hji => ite_eq_right hji)
      (fun h => (h hi).elim)]
    simp [hi]
  · have heq : (∑ j ∈ S, if j = i then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [ite_eq_right hji]
    rw [heq]
    simp [hi]

variable {K : Type*} [Field K]
variable {M N : Finset ι → Type*}
  [∀ S, AddCommGroup (M S)] [∀ S, Module K (M S)]
  [∀ S, AddCommGroup (N S)] [∀ S, Module K (N S)]

/-- The total-degree linear map for a squarefree coefficient system. -/
def shatterDegreeMap (f : ∀ S, M S →ₗ[K] N S) (k : ℕ) :
    (∀ a : ShatterDegree ι k, M a.val.support) →ₗ[K]
      (∀ a : ShatterDegree ι k, N a.val.support) where
  toFun x a := f a.val.support (x a)
  map_add' x y := by ext a; exact map_add _ _ _
  map_smul' c x := by ext a; exact map_smul _ _ _

/-- The range of the total-degree map is the product of the individual ranges. -/
def shatterDegreeRangeEquiv (f : ∀ S, M S →ₗ[K] N S) (k : ℕ) :
    LinearMap.range (shatterDegreeMap ι f k) ≃ₗ[K]
      (∀ a : ShatterDegree ι k, LinearMap.range (f a.val.support)) := by
  classical
  let g : LinearMap.range (shatterDegreeMap ι f k) →ₗ[K]
      (∀ a : ShatterDegree ι k, LinearMap.range (f a.val.support)) := {
    toFun x a := ⟨x.val a, by
      obtain ⟨y,hy⟩ := x.property
      exact ⟨y a, congrFun hy a⟩⟩
    map_add' x y := by ext a; rfl
    map_smul' c x := by ext a; rfl }
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    funext a
    exact congrArg (fun z => (z a).val) h
  · intro x
    choose y hy using (fun a => (x a).property)
    refine ⟨⟨fun a => (x a).val, ⟨y,by funext a; exact hy a⟩⟩, ?_⟩
    funext a
    exact Subtype.ext rfl

omit [DecidableEq ι] in
theorem finrank_shatterDegreeMap (f : ∀ S, M S →ₗ[K] N S) (k : ℕ)
    [∀ S, Module.Finite K (M S)] :
    Module.finrank K (LinearMap.range (shatterDegreeMap ι f k)) =
      ∑ a : ShatterDegree ι k, Module.finrank K (LinearMap.range (f a.val.support)) := by
  rw [(shatterDegreeRangeEquiv ι f k).finrank_eq, Module.finrank_pi_fintype]

/-- A common bound on the ranks of the support-wise maps controls the rank
in degree k by the number of words of length k. -/
theorem finrank_shatterDegreeMap_le (f : ∀ S, M S →ₗ[K] N S) (k B : ℕ)
    [∀ S, Module.Finite K (M S)]
    (hB : ∀ S, S.card ≤ k → Module.finrank K (LinearMap.range (f S)) ≤ B) :
    Module.finrank K (LinearMap.range (shatterDegreeMap ι f k)) ≤
      B * (Fintype.card ι)^k := by
  rw [finrank_shatterDegreeMap]
  calc
    _ ≤ ∑ _a : ShatterDegree ι k, B :=
      Finset.sum_le_sum fun a _ => hB _ (shatterDegree_support_card_le ι a)
    _ = Fintype.card (ShatterDegree ι k) * B := by simp
    _ ≤ (Fintype.card ι)^k * B := Nat.mul_le_mul_right _ (card_shatterDegree_le_pow ι k)
    _ = B * (Fintype.card ι)^k := Nat.mul_comm ..

/-- Each squarefree support on which the map has positive rank contributes
at least one independent rank to the total degree map. -/
theorem card_intersecting_faces_le_degree_rank (f : ∀ S, M S →ₗ[K] N S)
    [∀ S, Module.Finite K (M S)] (k : ℕ) (faces : Finset (Finset ι))
    (hcard : ∀ S ∈ faces, S.card = k)
    (hpos : ∀ S ∈ faces, 1 ≤ Module.finrank K (LinearMap.range (f S))) :
    faces.card ≤ Module.finrank K (LinearMap.range (shatterDegreeMap ι f k)) := by
  classical
  let emb : {S // S ∈ faces} → ShatterDegree ι k := fun S =>
    ⟨(shatterFaceExponent ι S.1).val,
      (shatterFaceExponent ι S.1).property.trans (hcard S.1 S.2)⟩
  have hemb : Function.Injective emb := by
    intro S T h
    apply Subtype.ext
    have hh := congrArg (fun a : ShatterDegree ι k => a.val.support) h
    change (shatterFaceExponent ι S.val).val.support =
      (shatterFaceExponent ι T.val).val.support at hh
    simpa only [shatterFaceExponent_support] using hh
  let image := Finset.univ.image emb
  have himage : image.card = faces.card := by
    rw [Finset.card_image_of_injective _ hemb, Finset.card_univ, Fintype.card_coe]
  rw [finrank_shatterDegreeMap, ← himage]
  calc
    _ = ∑ a ∈ image, 1 := by simp
    _ ≤ ∑ a ∈ image, Module.finrank K (LinearMap.range (f a.val.support)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp ha
      change 1 ≤ Module.finrank K (LinearMap.range
        (f (shatterFaceExponent ι S.val).val.support))
      rw [shatterFaceExponent_support]
      exact hpos S.val S.property
    _ ≤ ∑ a : ShatterDegree ι k, Module.finrank K (LinearMap.range (f a.val.support)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

end TopComb.AlgebraicHelly
