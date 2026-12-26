module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Zorn
public import Mathlib.Order.PrimeSeparator

import Mathlib.Tactic.Tauto

/-!
# Median algebras

A *median algebra* is a set `M` with a ternary operation `med` that is symmetric, satisfies
`med x x y = x` and the distributive law
`med (med x y z) u v = med x (med y u v) (med z u v)`. The basic example is the majority operation
on `{0, 1}`, and coordinatewise on every subset of a cube `{0, 1}^S` that is closed under it.

* `TopComb.CubeComplexes.MedianAlgebra M`: the class.
* `TopComb.CubeComplexes.medInterval x y`: the interval `[x, y]`, the set of all `z` with
  `med x y z = z`.
* `TopComb.CubeComplexes.IsMedConvex C`: convex sets, which contain `med x y z` for `x, y ∈ C`.
* `TopComb.CubeComplexes.exists_mem_forall_of_pairwise_inter`: **the Helly property.** Finitely many
  convex sets that meet pairwise have a common point.
* `TopComb.CubeComplexes.IsMedHalfspace H`: a set `H` such that `H` and its complement are convex.
* `TopComb.CubeComplexes.exists_isMedHalfspace_of_disjoint`: **separation.** Two disjoint convex
  sets are separated by a halfspace.
* `TopComb.CubeComplexes.halfspaceEmbedding_injective`, `halfspaceEmbedding_med`: **the embedding
  into a cube.** The map that sends `x` to the set of halfspaces containing `x` is injective and
  sends medians to majorities, so every median algebra is a subalgebra of a cube.
* `TopComb.CubeComplexes.medianAlgebraOfDistribLattice`: distributive lattices are median algebras.
  Products of median algebras are median algebras, in particular the cubes `ι → Bool`.

## References

* M. Roller, *Poc sets, median algebras and group actions*, arXiv:1607.07747.
-/

@[expose] public section

open Set

namespace TopComb.CubeComplexes

/-- A median algebra: a set with a symmetric ternary operation that satisfies the majority law
`med x x y = x` and a distributive law. -/
class MedianAlgebra (M : Type*) where
  /-- The median of three elements. -/
  med : M → M → M → M
  /-- The majority law. -/
  med_self_left : ∀ x y, med x x y = x
  /-- The first two arguments can be exchanged. -/
  med_comm_left : ∀ x y z, med x y z = med y x z
  /-- The last two arguments can be exchanged. -/
  med_comm_right : ∀ x y z, med x y z = med x z y
  /-- The distributive law. -/
  med_med : ∀ x y z u v, med (med x y z) u v = med x (med y u v) (med z u v)

export MedianAlgebra (med med_self_left med_comm_left med_comm_right med_med)

section Basic

variable {M : Type*} [MedianAlgebra M] {x y z u v w : M}

theorem med_rotate (x y z : M) : med x y z = med y z x := by rw [med_comm_left, med_comm_right]

theorem med_comm_outer (x y z : M) : med x y z = med z y x := by
  rw [med_comm_left, med_comm_right, med_comm_left]

@[simp] theorem med_self (x y : M) : med x x y = x := med_self_left x y

@[simp] theorem med_self_right (x y : M) : med y x x = x := by rw [med_rotate, med_self]

@[simp] theorem med_self_outer (x y : M) : med x y x = x := by rw [med_comm_right, med_self]

/-- For fixed `w` the operation `x, y ↦ med x w y` is associative. -/
theorem med_assoc (x y z w : M) : med (med x w y) w z = med x w (med y w z) := by
  rw [med_med, med_self]

/-- For fixed `u, v` the map `x ↦ med x u v` is a homomorphism. -/
theorem med_map (x y z u v : M) :
    med (med x y z) u v = med (med x u v) (med y u v) (med z u v) := by
  have h : med (med x u v) u v = med x u v := by rw [med_med, med_self, med_self_outer]
  rw [← med_med (med x u v), med_comm_left (med x u v), med_med y, h, ← med_med y,
    med_comm_left y]

/-- The interval `[x, y]` in a median algebra: all `z` with `med x y z = z`. -/
def medInterval (x y : M) : Set M := {z | med x y z = z}

theorem mem_medInterval : z ∈ medInterval x y ↔ med x y z = z := Iff.rfl

theorem med_mem_medInterval (x y z : M) : med x y z ∈ medInterval x y := by
  rw [mem_medInterval, ← med_rotate (med x y z), med_rotate x y z, med_rotate y z x, med_med,
    med_self, med_self_outer]

theorem medInterval_comm (x y : M) : medInterval x y = medInterval y x := by
  ext z; rw [mem_medInterval, mem_medInterval, med_comm_left]

theorem left_mem_medInterval (x y : M) : x ∈ medInterval x y := by simp [mem_medInterval]

theorem right_mem_medInterval (x y : M) : y ∈ medInterval x y := by simp [mem_medInterval]

@[simp] theorem medInterval_self (x : M) : medInterval x x = {x} := by
  ext z; simp [mem_medInterval, eq_comm]

/-- The median is the only point in the three intervals between three points. -/
theorem eq_med_of_mem (hxy : u ∈ medInterval x y) (hyz : u ∈ medInterval y z)
    (hxz : u ∈ medInterval x z) : u = med x y z := by
  rw [mem_medInterval] at *
  have hx : med x (med x y z) u = u := by
    rw [med_rotate, med_med, ← med_rotate x y u, hxy, ← med_rotate x z u, hxz, med_self_right]
  have hy : med y (med x y z) u = u := by
    rw [med_rotate, med_med, med_self_outer, ← med_rotate y z u, hyz, hxy]
  have hz : med z (med x y z) u = u := by
    rw [med_rotate, med_med, med_self_outer, med_comm_right y u z, hyz, med_comm_right x u z, hxz]
  have h := med_map x y z (med x y z) u
  rw [hx, hy, hz, med_self, med_self] at h
  exact h.symm

/-! ### Convex sets and the Helly property -/

/-- A subset `C` of a median algebra is convex if it contains `med x y z` for all `x, y ∈ C`. -/
def IsMedConvex (C : Set M) : Prop := ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ z, med x y z ∈ C

theorem isMedConvex_iff_medInterval_subset {C : Set M} :
    IsMedConvex C ↔ ∀ x ∈ C, ∀ y ∈ C, medInterval x y ⊆ C :=
  ⟨fun h x hx y hy z hz => by rw [← mem_medInterval.1 hz]; exact h hx hy z,
    fun h x hx y hy z => h x hx y hy (med_mem_medInterval x y z)⟩

theorem isMedConvex_univ : IsMedConvex (univ : Set M) := fun _ _ _ _ _ => mem_univ _

theorem isMedConvex_empty : IsMedConvex (∅ : Set M) := fun _ h => h.elim

theorem isMedConvex_singleton (x : M) : IsMedConvex ({x} : Set M) := by
  rintro _ rfl _ rfl z; simp

theorem IsMedConvex.inter {C D : Set M} (hC : IsMedConvex C) (hD : IsMedConvex D) :
    IsMedConvex (C ∩ D) := fun _ hx _ hy z => ⟨hC hx.1 hy.1 z, hD hx.2 hy.2 z⟩

theorem isMedConvex_iInter {ι : Sort*} {C : ι → Set M} (h : ∀ i, IsMedConvex (C i)) :
    IsMedConvex (⋂ i, C i) := fun _ hx _ hy z =>
  mem_iInter.2 fun i => h i (mem_iInter.1 hx i) (mem_iInter.1 hy i) z

theorem isMedConvex_sInter {𝒞 : Set (Set M)} (h : ∀ C ∈ 𝒞, IsMedConvex C) :
    IsMedConvex (⋂₀ 𝒞) := fun _ hx _ hy z C hC => h C hC (hx C hC) (hy C hC) z

/-- Intervals are convex. -/
theorem isMedConvex_medInterval (x y : M) : IsMedConvex (medInterval x y) := by
  intro u hu v hv z
  rw [mem_medInterval] at *
  rw [← med_rotate (med u v z) x y, med_rotate u v z, med_rotate v z u, med_med,
    med_rotate u x y, hu, med_rotate v x y, hv]

/-- Three pairwise intersecting convex sets have a common point. -/
theorem IsMedConvex.inter_inter_nonempty {A B C : Set M} (hA : IsMedConvex A) (hB : IsMedConvex B)
    (hC : IsMedConvex C) (hAB : (A ∩ B).Nonempty) (hBC : (B ∩ C).Nonempty)
    (hAC : (A ∩ C).Nonempty) : (A ∩ (B ∩ C)).Nonempty := by
  obtain ⟨x, hxA, hxB⟩ := hAB
  obtain ⟨y, hyB, hyC⟩ := hBC
  obtain ⟨z, hzA, hzC⟩ := hAC
  refine ⟨med x y z, ?_, hB hxB hyB z, ?_⟩
  · rw [med_comm_right]; exact hA hxA hzA y
  · rw [med_rotate]; exact hC hyC hzC x

/-- **The Helly property** of convex sets in a median algebra: finitely many convex sets that meet
pairwise have a common point. (For `i = j` the hypothesis says that the sets are nonempty.) -/
theorem exists_mem_forall_of_pairwise_inter [Nonempty M] {ι : Type*} (s : Finset ι) (C : ι → Set M)
    (hC : ∀ i ∈ s, IsMedConvex (C i)) (h : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) :
    ∃ x, ∀ i ∈ s, x ∈ C i := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty => exact ⟨Classical.arbitrary M, by simp⟩
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · obtain ⟨x, hx, -⟩ := h a (by simp) a (by simp)
      exact ⟨x, by simpa using hx⟩
    · obtain ⟨x, hx⟩ := ih (fun i => C a ∩ C i)
        (fun i hi => (hC a (by simp)).inter (hC i (by simp [hi]))) fun i hi j hj => by
          have := (hC a (by simp)).inter_inter_nonempty (hC i (by simp [hi]))
            (hC j (by simp [hj])) (h a (by simp) i (by simp [hi])) (h i (by simp [hi]) j
            (by simp [hj])) (h a (by simp) j (by simp [hj]))
          obtain ⟨x, h₁, h₂, h₃⟩ := this
          exact ⟨x, ⟨h₁, h₂⟩, h₁, h₃⟩
      refine ⟨x, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact (hx b hb).1
      · exact (hx i hi).2

/-! ### The join of a point and a convex set -/

/-- If `y ∈ [x, y']`, then `med y v w ∈ [x, med y' v w]`. -/
theorem med_mem_medInterval_of_mem {y' : M} (h : y ∈ medInterval x y') (v w : M) :
    med y v w ∈ medInterval x (med y' v w) := by
  rw [mem_medInterval] at *
  rw [← med_med, h]

/-- If `y ∈ [x, y']`, then `med y v w ∈ [med x v w, med y' v w]`. -/
theorem med_mem_medInterval_of_mem' {y' : M} (h : y ∈ medInterval x y') (v w : M) :
    med y v w ∈ medInterval (med x v w) (med y' v w) := by
  rw [mem_medInterval] at *
  rw [← med_map, h]

theorem medInterval_trans {y' : M} (h : y ∈ medInterval x y') (h' : y' ∈ medInterval x z) :
    y ∈ medInterval x z :=
  isMedConvex_iff_medInterval_subset.1 (isMedConvex_medInterval x z) x (left_mem_medInterval x z)
    y' h' h

/-- The union of the intervals between `x` and the points of a convex set is convex. -/
theorem IsMedConvex.join {A : Set M} (hA : IsMedConvex A) (x : M) :
    IsMedConvex {y | ∃ a ∈ A, y ∈ medInterval x a} := by
  rintro c ⟨a, ha, hca⟩ d ⟨b, hb, hdb⟩ z
  refine ⟨med a b z, hA ha hb z, ?_⟩
  have h₁ := med_mem_medInterval_of_mem hca d z
  have h₂ := med_mem_medInterval_of_mem hdb a z
  rw [med_comm_left d, med_comm_left b] at h₂
  exact medInterval_trans h₁ h₂

/-! ### Halfspaces and the embedding into a cube -/

/-- A halfspace of a median algebra is a convex set with convex complement. (The empty set and the
whole algebra are included.) -/
def IsMedHalfspace (H : Set M) : Prop := IsMedConvex H ∧ IsMedConvex Hᶜ

theorem IsMedHalfspace.compl {H : Set M} (h : IsMedHalfspace H) : IsMedHalfspace Hᶜ :=
  ⟨h.2, by rw [compl_compl]; exact h.1⟩

/-- A halfspace contains a median if and only if it contains two of the three points. -/
theorem IsMedHalfspace.med_mem_iff {H : Set M} (h : IsMedHalfspace H) (x y z : M) :
    med x y z ∈ H ↔ x ∈ H ∧ y ∈ H ∨ y ∈ H ∧ z ∈ H ∨ x ∈ H ∧ z ∈ H := by
  have a₁ (hx : x ∈ H) (hy : y ∈ H) : med x y z ∈ H := h.1 hx hy z
  have a₂ (hy : y ∈ H) (hz : z ∈ H) : med x y z ∈ H := by rw [med_rotate]; exact h.1 hy hz x
  have a₃ (hx : x ∈ H) (hz : z ∈ H) : med x y z ∈ H := by rw [med_comm_right]; exact h.1 hx hz y
  have b₁ (hx : x ∉ H) (hy : y ∉ H) : med x y z ∉ H := h.2 hx hy z
  have b₂ (hy : y ∉ H) (hz : z ∉ H) : med x y z ∉ H := by rw [med_rotate]; exact h.2 hy hz x
  have b₃ (hx : x ∉ H) (hz : z ∉ H) : med x y z ∉ H := by
    rw [med_comm_right]; exact h.2 hx hz y
  tauto

/-- **Separation of convex sets.** Two disjoint convex sets of a median algebra are separated by a
halfspace. -/
theorem exists_isMedHalfspace_of_disjoint {A B : Set M} (hA : IsMedConvex A) (hB : IsMedConvex B)
    (hAB : Disjoint A B) : ∃ H, IsMedHalfspace H ∧ A ⊆ H ∧ Disjoint H B := by
  obtain ⟨H, hAH, hmax⟩ := zorn_subset_nonempty {C : Set M | IsMedConvex C ∧ Disjoint C B}
    (fun 𝒞 h𝒞 hc hne => by
      refine ⟨⋃₀ 𝒞, ⟨?_, disjoint_sUnion_left.2 fun C hC => (h𝒞 hC).2⟩,
        fun C hC => subset_sUnion_of_mem hC⟩
      rintro x ⟨C, hC, hx⟩ y ⟨D, hD, hy⟩ z
      rcases hc.total hC hD with h | h
      · exact ⟨D, hD, (h𝒞 hD).1 (h hx) hy z⟩
      · exact ⟨C, hC, (h𝒞 hC).1 hx (h hy) z⟩) A ⟨hA, hAB⟩
  obtain ⟨hH, hHB⟩ := hmax.prop
  refine ⟨H, ⟨hH, ?_⟩, hAH, hHB⟩
  -- a point outside `H` is joined with a point of `H` by an interval that meets `B`
  have key (hne : H.Nonempty) (x : M) (hx : x ∉ H) : ∃ a ∈ H, ∃ b ∈ B, b ∈ medInterval x a := by
    by_contra hcon
    push Not at hcon
    refine hx (hmax.le_of_ge (y := {y | ∃ a ∈ H, y ∈ medInterval x a}) ⟨hH.join x, ?_⟩ ?_ ?_)
    · exact disjoint_left.2 fun y ⟨a, ha, hy⟩ hyB => hcon a ha y hyB hy
    · exact fun a ha => ⟨a, ha, right_mem_medInterval x a⟩
    · exact ⟨hne.some, hne.some_mem, left_mem_medInterval _ _⟩
  intro x hx y hy w hw
  obtain ⟨a₁, ha₁, b₁, hb₁, h₁⟩ := key ⟨_, hw⟩ x hx
  obtain ⟨a₂, ha₂, b₂, hb₂, h₂⟩ := key ⟨_, hw⟩ y hy
  set c := med x y w with hc
  have hcxy : med x y c = c := med_mem_medInterval x y w
  have hsub := isMedConvex_iff_medInterval_subset.1 hH
  have h₄ := med_mem_medInterval_of_mem' h₁ b₂ c
  have h₅ := med_mem_medInterval_of_mem' h₂ x c
  refine disjoint_left.1 hHB (hsub _ ?_ _ ?_ h₄) (hB hb₁ hb₂ c)
  · rw [med_comm_left]
    refine hsub _ ?_ _ ?_ h₅
    · rwa [med_comm_left, hcxy]
    · rw [med_comm_right]; exact hH ha₂ hw x
  · rw [med_comm_right]; exact hH ha₁ hw b₂

/-- Two points that lie in the same halfspaces are equal. -/
theorem eq_of_forall_isMedHalfspace (h : ∀ H : Set M, IsMedHalfspace H → x ∈ H → y ∈ H) :
    x = y := by
  by_contra hne
  obtain ⟨H, hH, h₁, h₂⟩ := exists_isMedHalfspace_of_disjoint (isMedConvex_singleton x)
    (isMedConvex_singleton y) (disjoint_singleton.2 hne)
  exact disjoint_singleton_right.1 h₂ (h H hH (h₁ rfl))

/-- A convex set is the intersection of the halfspaces that contain it. -/
theorem IsMedConvex.eq_sInter {C : Set M} (hC : IsMedConvex C) :
    C = ⋂₀ {H | IsMedHalfspace H ∧ C ⊆ H} := by
  refine Subset.antisymm (fun x hx H hH => hH.2 hx) fun x hx => by_contra fun hxC => ?_
  obtain ⟨H, hH, h₁, h₂⟩ := exists_isMedHalfspace_of_disjoint hC (isMedConvex_singleton x)
    (disjoint_singleton_right.2 hxC)
  exact disjoint_singleton_right.1 h₂ (hx H ⟨hH, h₁⟩)

variable (M) in
/-- The map of a median algebra to the cube of its halfspaces: `x` goes to the set of the halfspaces
that contain `x`. -/
def halfspaceEmbedding (x : M) : Set {H : Set M // IsMedHalfspace H} := {H | x ∈ H.1}

/-- **The embedding of a median algebra into a cube** is injective. -/
theorem halfspaceEmbedding_injective : Function.Injective (halfspaceEmbedding M) := fun _ _ h =>
  eq_of_forall_isMedHalfspace fun H hH hx => (Set.ext_iff.1 h ⟨H, hH⟩).1 hx

/-- **The embedding of a median algebra into a cube** sends medians to majorities. -/
theorem halfspaceEmbedding_med (x y z : M) : halfspaceEmbedding M (med x y z) =
    halfspaceEmbedding M x ∩ halfspaceEmbedding M y ∪
      halfspaceEmbedding M y ∩ halfspaceEmbedding M z ∪
      halfspaceEmbedding M x ∩ halfspaceEmbedding M z := by
  ext H
  simp only [halfspaceEmbedding, mem_ofPred_eq, mem_union, mem_inter_iff, H.2.med_mem_iff, or_assoc]

end Basic

/-! ### Examples -/

section Examples

/-- The two-element median algebra: the majority operation. -/
instance : MedianAlgebra Bool where
  med x y z := (x && y) || (y && z) || (x && z)
  med_self_left := by decide
  med_comm_left := by decide
  med_comm_right := by decide
  med_med := by decide

/-- The median of three truth values. -/
instance : MedianAlgebra Prop where
  med x y z := x ∧ y ∨ y ∧ z ∨ x ∧ z
  med_self_left _ _ := by ext; tauto
  med_comm_left _ _ _ := by ext; tauto
  med_comm_right _ _ _ := by ext; tauto
  med_med _ _ _ _ _ := by ext; tauto

/-- Products of median algebras; in particular the cubes `ι → Bool`. -/
instance {ι : Type*} {M : ι → Type*} [∀ i, MedianAlgebra (M i)] : MedianAlgebra (∀ i, M i) where
  med x y z i := med (x i) (y i) (z i)
  med_self_left _ _ := funext fun _ => med_self_left _ _
  med_comm_left _ _ _ := funext fun _ => med_comm_left _ _ _
  med_comm_right _ _ _ := funext fun _ => med_comm_right _ _ _
  med_med _ _ _ _ _ := funext fun _ => med_med _ _ _ _ _

@[simp] theorem med_apply {ι : Type*} {M : ι → Type*} [∀ i, MedianAlgebra (M i)]
    (x y z : ∀ i, M i) (i : ι) : med x y z i = med (x i) (y i) (z i) := rfl

/-- The product of two median algebras. -/
instance {M N : Type*} [MedianAlgebra M] [MedianAlgebra N] : MedianAlgebra (M × N) where
  med x y z := (med x.1 y.1 z.1, med x.2 y.2 z.2)
  med_self_left _ _ := Prod.ext (med_self_left _ _) (med_self_left _ _)
  med_comm_left _ _ _ := Prod.ext (med_comm_left _ _ _) (med_comm_left _ _ _)
  med_comm_right _ _ _ := Prod.ext (med_comm_right _ _ _) (med_comm_right _ _ _)
  med_med _ _ _ _ _ := Prod.ext (med_med _ _ _ _ _) (med_med _ _ _ _ _)

private theorem inf_mem_iff_of_isPrime {L : Type*} [SemilatticeInf L] {I : Order.Ideal L}
    (hI : I.IsPrime) {x y : L} : x ⊓ y ∈ I ↔ x ∈ I ∨ y ∈ I :=
  ⟨hI.mem_or_mem, fun h => h.elim (I.lower inf_le_left) (I.lower inf_le_right)⟩

/-- Two elements of a distributive lattice that lie in the same prime ideals are equal. -/
theorem eq_of_forall_isPrime_mem_iff {L : Type*} [DistribLattice L] {x y : L}
    (h : ∀ I : Order.Ideal L, I.IsPrime → (x ∈ I ↔ y ∈ I)) : x = y := by
  have key {x y : L} (h : ∀ I : Order.Ideal L, I.IsPrime → (y ∈ I → x ∈ I)) : x ≤ y := by
    by_contra hxy
    obtain ⟨J, hJ, h₁, h₂⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal
      (F := Order.PFilter.principal x) (I := Order.Ideal.principal y)
      (disjoint_left.2 fun z hz hz' => hxy (le_trans (Order.PFilter.mem_principal.1 hz) hz'))
    exact disjoint_left.1 h₂ (Order.PFilter.mem_principal.2 le_rfl)
      (h J hJ (h₁ Order.Ideal.mem_principal_self))
  exact le_antisymm (key fun I hI => (h I hI).2) (key fun I hI => (h I hI).1)

/-- **Distributive lattices are median algebras** with
`med x y z = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z)`. -/
@[reducible] def medianAlgebraOfDistribLattice (L : Type*) [DistribLattice L] :
    MedianAlgebra L where
  med x y z := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z)
  med_self_left x y := eq_of_forall_isPrime_mem_iff fun I hI => by
    simp only [Order.Ideal.sup_mem_iff, inf_mem_iff_of_isPrime hI]; tauto
  med_comm_left x y z := eq_of_forall_isPrime_mem_iff fun I hI => by
    simp only [Order.Ideal.sup_mem_iff, inf_mem_iff_of_isPrime hI]; tauto
  med_comm_right x y z := eq_of_forall_isPrime_mem_iff fun I hI => by
    simp only [Order.Ideal.sup_mem_iff, inf_mem_iff_of_isPrime hI]; tauto
  med_med x y z u v := eq_of_forall_isPrime_mem_iff fun I hI => by
    simp only [Order.Ideal.sup_mem_iff, inf_mem_iff_of_isPrime hI]
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp only [hu, hv, or_true, and_true,
      true_and, or_false, and_false, false_and, or_self, and_self]

/-- The median in a distributive lattice is self-dual. -/
theorem med_eq_inf_sup {L : Type*} [DistribLattice L] (x y z : L) :
    (medianAlgebraOfDistribLattice L).med x y z = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (x ⊔ z) :=
  eq_of_forall_isPrime_mem_iff fun I hI => by
    change (x ⊓ y) ⊔ (y ⊓ z) ⊔ (x ⊓ z) ∈ I ↔ _
    simp only [Order.Ideal.sup_mem_iff, inf_mem_iff_of_isPrime hI]; tauto

end Examples

end TopComb.CubeComplexes
