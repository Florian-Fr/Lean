module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.CharP.Two
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Augmented chain complexes with an involution

An algebraic form of the theorem of Borsuk and Ulam for chain complexes over the field with two
elements, Lemma 3.1 of H. Wu and N. Yang, arXiv:2607.19276. The complexes are concentrated in the
degrees `i ≥ 0`, with an augmentation and an involution.

## Main definitions

* `TopComb.CubeColorings.InvolutiveComplex`: augmented chain complexes with an involution.
* `TopComb.CubeColorings.InvolutiveComplex.Hom`: equivariant augmentation-preserving chain maps.

## Main results

* `TopComb.CubeColorings.InvolutiveComplex.isEmpty_hom`: Lemma 3.1 of arXiv:2607.19276. There is no
  equivariant augmentation-preserving chain map from a complex that is exact up to the degree `d`
  to a free complex that is zero above the degree `d`.
* `TopComb.CubeColorings.ker_one_add_eq_range_one_add_iff`: the condition on the target for an
  involution that permutes a basis.
-/

@[expose] public section

namespace TopComb.CubeColorings

universe u v

/-- An augmented chain complex over the field with two elements, in the degrees `i ≥ 0`, with an
involution that preserves the augmentation. -/
structure InvolutiveComplex where
  /-- The chains. -/
  X : ℕ → Type u
  [addCommGroup : ∀ i, AddCommGroup (X i)]
  [module : ∀ i, Module (ZMod 2) (X i)]
  /-- The boundary map from the degree `i + 1` to the degree `i`. -/
  d : ∀ i, X (i + 1) →ₗ[ZMod 2] X i
  d_d : ∀ i x, d i (d (i + 1) x) = 0
  /-- The augmentation. -/
  aug : X 0 →ₗ[ZMod 2] ZMod 2
  aug_d : ∀ x, aug (d 0 x) = 0
  /-- The involution. -/
  inv : ∀ i, X i →ₗ[ZMod 2] X i
  inv_inv : ∀ i x, inv i (inv i x) = x
  d_inv : ∀ i x, d i (inv (i + 1) x) = inv i (d i x)
  aug_inv : ∀ x, aug (inv 0 x) = aug x

namespace InvolutiveComplex

attribute [instance] addCommGroup module

/-- Equivariant augmentation-preserving chain maps. -/
structure Hom (C : InvolutiveComplex.{u}) (D : InvolutiveComplex.{v}) where
  /-- The map in each degree. -/
  map : ∀ i, C.X i →ₗ[ZMod 2] D.X i
  d_map : ∀ i x, D.d i (map (i + 1) x) = map i (C.d i x)
  aug_map : ∀ x, D.aug (map 0 x) = C.aug x
  inv_map : ∀ i x, D.inv i (map i x) = map i (C.inv i x)

variable {C : InvolutiveComplex.{u}} {D : InvolutiveComplex.{v}} {d : ℕ}

private theorem add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- The chains `x i` of the source with `∂ x (i + 1) = x i + T (x i)`. -/
theorem exists_ascending_chains (haug : Function.Surjective C.aug)
    (h₀ : ∀ x, C.aug x = 0 → ∃ y, C.d 0 y = x)
    (h : ∀ i, i + 1 ≤ d → ∀ x, C.d i x = 0 → ∃ y, C.d (i + 1) y = x) :
    ∃ x : ∀ i, C.X i, C.aug (x 0) = 1 ∧ ∀ i ≤ d, C.d i (x (i + 1)) = x i + C.inv i (x i) := by
  suffices H : ∀ n ≤ d + 1, ∃ x : ∀ i, C.X i, C.aug (x 0) = 1 ∧
      ∀ i < n, C.d i (x (i + 1)) = x i + C.inv i (x i) by
    obtain ⟨x, hx, hx'⟩ := H (d + 1) le_rfl
    exact ⟨x, hx, fun i hi => hx' i (Nat.lt_succ_of_le hi)⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := haug 1
    exact fun _ => ⟨Function.update 0 0 x, by simpa using hx, fun i hi => absurd hi (by simp)⟩
  | succ n ih =>
    intro hn
    obtain ⟨x, hx, hx'⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨y, hy⟩ : ∃ y, C.d n y = x n + C.inv n (x n) := by
      cases n with
      | zero => exact h₀ _ (by rw [map_add, C.aug_inv, add_self])
      | succ n =>
        refine h n (by omega) _ ?_
        rw [map_add, C.d_inv, hx' n n.lt_succ_self, map_add, C.inv_inv,
          add_comm (C.inv n (x n)), add_self]
    refine ⟨Function.update x (n + 1) y, ?_, fun i hi => ?_⟩
    · rwa [Function.update_of_ne (by simp)]
    · rw [Function.update_of_ne (by omega : i ≠ n + 1)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne (by omega), hx' i hi]
      · rw [Function.update_self, hy]

/-- **An algebraic form of the theorem of Borsuk and Ulam** (Lemma 3.1 of arXiv:2607.19276). Let `C`
and `D` be augmented chain complexes with involutions `T` and `U` over the field with two elements.
Assume that the augmented complex `C` is exact in the degrees `-1, 0, …, d`, that `D` is zero in the
degrees greater than `d`, and that `ker (1 + U) = im (1 + U)` in the degrees `0, …, d`. Then there
is no equivariant augmentation-preserving chain map from `C` to `D`. -/
theorem isEmpty_hom (haug : Function.Surjective C.aug)
    (h₀ : LinearMap.ker C.aug = LinearMap.range (C.d 0))
    (h : ∀ i, i + 1 ≤ d → LinearMap.ker (C.d i) = LinearMap.range (C.d (i + 1)))
    (hD : ∀ i, d < i → Subsingleton (D.X i))
    (hU : ∀ i ≤ d, LinearMap.ker (1 + D.inv i) = LinearMap.range (1 + D.inv i)) :
    IsEmpty (Hom C D) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨x, hx, hx'⟩ := exists_ascending_chains haug (fun x hx => h₀.le hx)
    fun i hi x hx => (h i hi).le hx
  have key : ∀ i ≤ d, D.d i (φ.map (i + 1) (x (i + 1))) =
      φ.map i (x i) + D.inv i (φ.map i (x i)) := fun i hi => by
    rw [φ.d_map, hx' i hi, map_add, φ.inv_map]
  have hz : ∃ (z : D.X 0) (w : D.X 1), φ.map 0 (x 0) = D.d 0 w + (z + D.inv 0 z) := by
    refine Nat.decreasingInduction (n := d) (motive := fun i _ => ∃ (z : D.X i) (w : D.X (i + 1)),
      φ.map i (x i) = D.d i w + (z + D.inv i z)) ?_ ?_ d.zero_le
    · rintro i hi ⟨z, w, hw⟩
      have h1 : φ.map i (x i) + D.d i z ∈ LinearMap.ker (1 + D.inv i) := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, map_add, ← D.d_inv,
          add_add_add_comm, ← key i hi.le, ← map_add, ← map_add, hw, map_add, map_add, D.d_d,
          zero_add, ← map_add, add_self, map_zero]
      rw [hU i hi.le] at h1
      obtain ⟨z', hz'⟩ := h1
      refine ⟨z', z, ?_⟩
      change z' + D.inv i z' = _ at hz'
      rw [hz', add_left_comm, add_self, add_zero]
    · have h1 : φ.map d (x d) ∈ LinearMap.ker (1 + D.inv d) := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, ← key d le_rfl]
        exact (congrArg _ ((hD (d + 1) d.lt_succ_self).elim _ 0)).trans (map_zero _)
      rw [hU d le_rfl] at h1
      obtain ⟨z, hz⟩ := h1
      exact ⟨z, 0, by rw [map_zero, zero_add]; exact hz.symm⟩
  obtain ⟨z, w, hw⟩ := hz
  have h1 : D.aug (φ.map 0 (x 0)) = 1 := (φ.aug_map _).trans hx
  rw [hw, map_add, D.aug_d, map_add, D.aug_inv, zero_add, add_self] at h1
  exact zero_ne_one h1

end InvolutiveComplex

/-- For an involution that permutes a basis, the condition on the target in Lemma 3.1 of
arXiv:2607.19276 holds if and only if no element of the basis is fixed. -/
theorem ker_one_add_eq_range_one_add_iff {B : Type*} {σ : B → B} (hσ : Function.Involutive σ) :
    LinearMap.ker (1 + Finsupp.lmapDomain (ZMod 2) (ZMod 2) σ) =
      LinearMap.range (1 + Finsupp.lmapDomain (ZMod 2) (ZMod 2) σ) ↔ ∀ b, σ b ≠ b := by
  have hap : ∀ (x : B →₀ ZMod 2) b, Finsupp.lmapDomain (ZMod 2) (ZMod 2) σ x b = x (σ b) := by
    intro x b
    rw [Finsupp.lmapDomain_apply]
    conv_lhs => rw [← hσ b]
    exact Finsupp.mapDomain_apply_of_injective hσ.injective x (σ b)
  constructor
  · intro h b hb
    have h1 : Finsupp.single b (1 : ZMod 2) ∈
        LinearMap.ker (1 + Finsupp.lmapDomain (ZMod 2) (ZMod 2) σ) := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, hb]
      exact InvolutiveComplex.add_self _
    rw [h] at h1
    obtain ⟨x, hx⟩ := h1
    have h2 := DFunLike.congr_fun hx b
    rw [LinearMap.add_apply, one_apply_eq_self, Finsupp.add_apply, hap, hb,
      CharTwo.add_self_eq_zero, Finsupp.single_eq_same] at h2
    exact zero_ne_one h2
  · intro hfix
    refine le_antisymm (fun x hx => ?_) ?_
    · classical
      have hx' : ∀ b, x (σ b) = x b := fun b => by
        have h1 := DFunLike.congr_fun (LinearMap.mem_ker.1 hx) b
        rw [LinearMap.add_apply, one_apply_eq_self, Finsupp.add_apply, hap] at h1
        exact (CharTwo.add_eq_zero.1 h1).symm
      let _ : LinearOrder B := linearOrderOfSTO (WellOrderingRel (α := B))
      refine ⟨x.filter fun b => b < σ b, Finsupp.ext fun b => ?_⟩
      rw [LinearMap.add_apply, one_apply_eq_self, Finsupp.add_apply, hap]
      rcases lt_or_gt_of_ne (hfix b) with h | h
      · have h1 : (x.filter fun b => b < σ b) b = 0 := Finsupp.filter_apply_neg _ _ h.not_gt
        have h2 : (x.filter fun b => b < σ b) (σ b) = x (σ b) :=
          Finsupp.filter_apply_pos _ _ (by rwa [hσ b])
        rw [h1, h2, hx', zero_add]
      · have h1 : (x.filter fun b => b < σ b) b = x b := Finsupp.filter_apply_pos _ _ h
        have h2 : (x.filter fun b => b < σ b) (σ b) = 0 :=
          Finsupp.filter_apply_neg _ _ (by rw [hσ b]; exact h.not_gt)
        rw [h1, h2, add_zero]
    · rintro _ ⟨x, rfl⟩
      refine LinearMap.mem_ker.2 (Finsupp.ext fun b => ?_)
      simp only [LinearMap.add_apply, one_apply_eq_self, Finsupp.add_apply, hap, hσ b,
        Finsupp.zero_apply]
      rw [add_comm (x (σ b)), CharTwo.add_self_eq_zero]

end TopComb.CubeColorings
