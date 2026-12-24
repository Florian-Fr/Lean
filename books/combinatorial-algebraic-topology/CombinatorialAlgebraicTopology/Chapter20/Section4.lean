module

public import CombinatorialAlgebraicTopology.Chapter20.Section3
public import TopComb.HomPlus.GapCubes

/-!
# Chapter 20, Section 4: the cubical complexes `Φ_{m,n,g}` and the second tableau

D. N. Kozlov, *Combinatorial Algebraic Topology*, Subsections 20.4.1 and 20.4.5, pp. 358–359 and
367.

**Notation.** The points of the circular `n`-set are the elements of `Fin n`, with addition modulo
`n`. The entry `E₂^{a,b}` of the spectral sequence for `Hom₊(C_m, K_n)` with coefficients in the
module `M` is `secondTableau m n M a b`, for `a, b ∈ ℤ`.

**The proof of Proposition 20.21** does not use torus fronts. The second page is computed with an
acyclic matching on the arc pictures (`TopComb.HomPlus.ArcMatching`,
`TopComb.HomPlus.CriticalPictures`), which works for all coefficients, and the entry `E₂^{m-2,n-2}`
is computed for all `m ≥ 4` and `n ≥ 3` together (`TopComb.HomPlus.SecondPageEdge`).
-/

@[expose] public section

open Finset CategoryTheory
open TopComb TopComb.JoinComplex

namespace CombinatorialAlgebraicTopology

/-! ### The cubical complexes -/

section Cubes

variable {n g m : ℕ} [NeZero n]

/-- **Definition 20.13** (p. 358): the cubes of the complex `Φ_{m,n,g}`. They are the collections of
`m` disjoint sets, each with one point or with two neighbouring points of the circular `n`-set, for
which the path from the last point of a set to the next point of the collection has at least the
length `g`. For `m = 1` this path leads once around the circle. -/
def definition_20_13 (m n g : ℕ) [NeZero n] : Type := CircularCube n g m

/-- **Definition 20.13** (p. 358), the condition of the text: for `m ≥ 2` and `g ≥ 1` a collection
of `m` sets is a cube if and only if each set has one point or two points at distance `1`, and the
distance of the elements of two different sets is at least `g`. The distance of two points is the
length of the shorter one of the two paths between them. -/
theorem definition_20_13_distances (hn : 2 ≤ n) (hg : 1 ≤ g) (hm : 2 ≤ m)
    (C : Finset (Finset (Fin n))) :
    (IsCircularCube g C ∧ #C = m) ↔
      ((∀ a ∈ C, ∃ x e, (e = x ∨ e = x + 1 ∧ e ≠ x) ∧ a = {x, e}) ∧
        ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∀ y ∈ a, ∀ z ∈ b, g ≤ circularDist y z) ∧ #C = m :=
  and_congr_left fun hC => isCircularCube_iff_circularDist hn hg (hC ▸ hm)

/-- **Definition 20.13** (p. 358): the vertices of `Φ_{m,n,g}` are the selections of `m` points. For
`m ≥ 2` and `g ≥ 1` every two of the points are at a distance at least `g`. The vertices are the
cubes of dimension `0`. -/
theorem definition_20_13_vertices (hn : 2 ≤ n) (hg : 1 ≤ g) (hm : 2 ≤ m)
    (C : Finset (Finset (Fin n))) :
    ((IsCircularCube g C ∧ #C = m) ∧ cubeDim C = 0) ↔
      ∃ P : Finset (Fin n), #P = m ∧ (∀ y ∈ P, ∀ z ∈ P, y ≠ z → g ≤ circularDist y z) ∧
        C = P.image fun y => {y} := by
  have hinj : Function.Injective fun y : Fin n => ({y} : Finset (Fin n)) := singleton_injective
  rw [definition_20_13_distances hn hg hm]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    have h₅ : ∀ a ∈ C, ∃ x, a = {x} := fun a ha => by
      obtain ⟨x, e, rfl | ⟨-, he⟩, h⟩ := h₁ a ha
      · exact ⟨e, by rw [h, pair_eq_singleton]⟩
      · exact (filter_eq_empty_iff.1 (card_eq_zero.1 h₄) ha (by
          rw [h, card_pair he.symm])).elim
    have h₆ : C = ({y | {y} ∈ C} : Finset (Fin n)).image fun y => {y} := by
      ext a
      rw [mem_image]
      constructor
      · intro ha
        obtain ⟨x, rfl⟩ := h₅ a ha
        exact ⟨x, mem_filter.2 ⟨mem_univ _, ha⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (mem_filter.1 hx).2
    refine ⟨({y | {y} ∈ C} : Finset (Fin n)), ?_, fun y hy z hz hyz => ?_, h₆⟩
    · rw [← card_image_of_injective _ hinj, ← h₆, h₃]
    · exact h₂ _ (mem_filter.1 hy).2 _ (mem_filter.1 hz).2 (hinj.ne hyz) y (mem_singleton_self y) z
        (mem_singleton_self z)
  · rintro ⟨P, rfl, hP, rfl⟩
    refine ⟨⟨⟨fun a ha => ?_, fun a ha b hb hab y hy z hz => ?_⟩, card_image_of_injective _ hinj⟩,
      card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha h => ?_)⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 ha
      exact ⟨x, x, Or.inl rfl, (pair_eq_singleton x).symm⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
      rw [mem_singleton.1 hy, mem_singleton.1 hz]
      exact hP u hu w hw fun h => hab (by rw [h])
    · obtain ⟨x, -, rfl⟩ := mem_image.1 ha
      rw [card_singleton] at h
      omega

/-- The text after **Definition 20.13** (p. 358): the facets of a cube arise if a set with two
points is replaced by one of its points. The dimension, that is, the number of the sets with two
points, is one less. -/
theorem definition_20_13_facets (hn : 2 ≤ n) {C D : Finset (Finset (Fin n))}
    (hC : IsCircularCube g C ∧ #C = m) (h : IsCubeFacet D C) :
    (IsCircularCube g D ∧ #D = m) ∧ cubeDim D + 1 = cubeDim C ∧
      (∀ b ∈ D, ∃ a ∈ C, b ⊆ a) ∧ ∀ a ∈ C, ∃ b ∈ D, b ⊆ a := by
  obtain ⟨h₁, h₂, h₃⟩ := h.isCircularCube hn hC.1
  refine ⟨⟨h₁, h₂.trans hC.2⟩, h₃, ?_⟩
  obtain ⟨a, ha, y, w, -, rfl, rfl⟩ := h
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases mem_insert.1 hb with rfl | hb
    · exact ⟨_, ha, singleton_subset_iff.2 (mem_insert_self _ _)⟩
    · exact ⟨b, mem_of_mem_erase hb, subset_rfl⟩
  · by_cases h : b = {y, w}
    · exact ⟨{y}, mem_insert_self _ _, h ▸ singleton_subset_iff.2 (mem_insert_self _ _)⟩
    · exact ⟨b, mem_insert_of_mem (mem_erase.2 ⟨h, hb⟩), subset_rfl⟩

/-- The convention after **Definition 20.13** (p. 359): `Φ_{0,n,g}` is a point, namely the empty
collection. -/
theorem definition_20_13_zero (n g : ℕ) [NeZero n] :
    ∃ C : definition_20_13 0 n g, (∀ D : definition_20_13 0 n g, D = C) ∧ cubeDim C.1 = 0 :=
  ⟨⟨∅, ⟨fun a ha => (notMem_empty a ha).elim, fun a ha => (notMem_empty a ha).elim⟩, card_empty⟩,
    fun D => Subtype.ext (card_eq_zero.1 D.2.2), rfl⟩

end Cubes

variable {m : ℕ} [NeZero m] {n t : ℕ}

/-- **Proposition 20.14** (p. 359), for `t ≥ 1`: the complex `(A_t^*, d₁)` is isomorphic to the
chain complex of `Φ_{t,m,3}` with coefficients in a module `M` with `x + x = 0` for all `x`, for
example `M = ℤ₂`. The chains of dimension `k` correspond to the elements of `A_t^p` for `p = m - t -
k - 1`, and an arc picture `(S, A)` corresponds to the collection of the gaps of `S`. -/
theorem proposition_20_14 {R : Type} [CommRing R] {M : ModuleCat.{0} R} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ht : 1 ≤ t) (hM : ∀ x : M, x + x = 0) :
    ∃ e : ∀ p k : ℕ, p + 1 + t + k = m → (cubeChains m R M t k ≃ₗ[R]
        arcCochains n R M (ArcPicture.IsFull (m := m)) p (t * (n - 2))),
      (∀ (p k : ℕ) (h : p + 1 + t + (k + 1) = m) (h' : p + 1 + 1 + t + k = m)
        (c : cubeChains m R M t (k + 1)) (c' : cubeChains m R M t k),
        c'.1 = cubeBoundary M c.1 →
          (reducedComplex m n t R M hm hn).d p (p + 1) (e p (k + 1) h c) = e (p + 1) k h' c') ∧
      ∀ (p k : ℕ) (h : p + 1 + t + k = m) (c : cubeChains m R M t k) (i : ArcPicture m)
        (hi : i.IsFull ∧ #i.reps = t),
        (e p k h c).1 i = c.1 ⟨gapCube i.verts, (fullArcCubeEquiv m t hm ht ⟨i, hi⟩).2⟩ := by
  refine ⟨fun p k h => cubeChainsEquiv n R M hm hn ht h, fun p k h h' c c' hc => ?_,
    fun p k h c i hi => ofCubeChain_of_mem hm ht c.1 ⟨i, hi⟩⟩
  refine (arcSubcomplex_d_apply hm hn isUpClosed_isFull _).trans ?_
  refine (cubeChainsEquiv_cubeBoundary hm hn ht hM h h' c).symm.trans (congrArg _ ?_)
  exact Subtype.ext hc.symm

/-! ### The second tableau -/

/-- The entry `E₂^{a,b}` of the spectral sequence of Section 20.2 for `Hom₊(C_m, K_n)` with
coefficients in `M`. -/
noncomputable abbrev secondTableau (m n : ℕ) {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    (a b : ℤ) : ModuleCat.{0} R :=
  ((homPlusSS (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin n)).Adj
    M).spectralSequence.page 2).X (a, b)

/-- **The zero entries of the second tableau** (p. 367), for all coefficients: an entry `E₂^{a,b}`
with `a ≠ m - 1` can only be different from zero for the pairs `(a, b)` of Proposition 20.21. In
particular `E₂^{m-2,n-2}` is zero. -/
theorem second_tableau_zero {R : Type} [CommRing R] (M : ModuleCat.{0} R) (hm : 4 ≤ m) (hn : 3 ≤ n)
    {a b : ℤ} (ha : a ≠ m - 1) (h0 : ¬ (a = 0 ∧ b = 0))
    (h₁ : ∀ t : ℕ, 1 ≤ t → t ≤ (m - 1) / 3 → ¬ (a = m - t - 2 ∧ b = (t * (n - 2) : ℕ)))
    (h₂ : ∀ t : ℕ, 2 ≤ t → 3 * t ≤ m → ¬ (a = m - t - 1 ∧ b = (t * (n - 2) : ℕ))) :
    Subsingleton (secondTableau m n M a b) := by
  by_cases h : a < 0 ∨ (Fintype.card (Fin m) : ℤ) ≤ a ∨ b < 0
  · exact subsingleton_page_suppSS zero_le_two h
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, a = p := ⟨a.toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, b = q := ⟨b.toNat, by omega⟩
  refine subsingleton_fullEntry_of_ne hm hn (by omega) (by omega) (fun t ht ht' h => ?_)
    fun t ht ht' h => ?_
  · exact h₁ t ht (by omega) ⟨by omega, by rw [h.2]⟩
  · exact h₂ t ht ht' ⟨by omega, by rw [h.2]⟩

/-- **Proposition 20.21** (p. 367). Let `m ≥ 4` and `n ≥ 3`. The entries `E₂^{a,b}`, `a ≠ m - 1`, of
the spectral sequence for `Hom₊(C_m, K_n)` with coefficients in `ℤ₂` are zero except for the
following ones: `E₂^{0,0} = ℤ₂`, `E₂^{m-3,n-2} = ℤ₂`, `E₂^{m-t-2,t(n-2)} = E₂^{m-t-1,t(n-2)} = ℤ₂`
for `2 ≤ t ≤ ⌊(m - 1) / 3⌋`, and, if `m = 3 t`, `E₂^{2t-1,t(n-2)} = ℤ₂³`. -/
theorem proposition_20_21 (hm : 4 ≤ m) (hn : 3 ≤ n) :
    Nonempty (secondTableau m n (ModuleCat.of (ZMod 2) (ZMod 2)) 0 0 ≃ₗ[ZMod 2] ZMod 2) ∧
    Nonempty (secondTableau m n (ModuleCat.of (ZMod 2) (ZMod 2)) (m - 3) (n - 2) ≃ₗ[ZMod 2]
      ZMod 2) ∧
    (∀ t : ℕ, 2 ≤ t → t ≤ (m - 1) / 3 →
      Nonempty (secondTableau m n (ModuleCat.of (ZMod 2) (ZMod 2)) (m - t - 2)
        (t * (n - 2)) ≃ₗ[ZMod 2] ZMod 2) ∧
      Nonempty (secondTableau m n (ModuleCat.of (ZMod 2) (ZMod 2)) (m - t - 1)
        (t * (n - 2)) ≃ₗ[ZMod 2] ZMod 2)) ∧
    (∀ t : ℕ, 3 * t = m →
      Nonempty (secondTableau m n (ModuleCat.of (ZMod 2) (ZMod 2)) (2 * t - 1)
        (t * (n - 2)) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2))) ∧
    ∀ a b : ℤ, a ≠ m - 1 → ¬ (a = 0 ∧ b = 0) → ¬ (a = m - 3 ∧ b = n - 2) →
      (∀ t : ℕ, 2 ≤ t → t ≤ (m - 1) / 3 →
        ¬ (a = m - t - 2 ∧ b = t * (n - 2)) ∧ ¬ (a = m - t - 1 ∧ b = t * (n - 2))) →
      (∀ t : ℕ, 3 * t = m → ¬ (a = 2 * t - 1 ∧ b = t * (n - 2))) →
        Subsingleton (secondTableau m n (ModuleCat.of (ZMod 2) (ZMod 2)) a b) := by
  have hZ : ∀ t, signDefect m n (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) t = 0 := fun t =>
    signDefect_of_two_eq_zero rfl
  have hcast : ∀ t : ℕ, ((t * (n - 2) : ℕ) : ℤ) = t * (n - 2) := fun t => by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hbelow : ∀ t : ℕ, 1 ≤ t → 3 * t < m →
      Nonempty (secondTableau m n (ModuleCat.of (ZMod 2) (ZMod 2)) (m - t - 2)
        (t * (n - 2)) ≃ₗ[ZMod 2] ZMod 2) := fun t ht ht' => by
    obtain ⟨e⟩ := nonempty_fullEntry_below (R := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (p := m - t - 2) (by omega) hn ht ht' (by omega)
    obtain ⟨e'⟩ := nonempty_ker_signDefect_equiv (hZ t)
    rw [← hcast, show (m : ℤ) - t - 2 = (m - t - 2 : ℕ) by omega]
    exact ⟨e.trans e'⟩
  refine ⟨nonempty_fullEntry_zero_zero hm hn, ?_,
    fun t ht ht' => ⟨hbelow t (by omega) (by omega), ?_⟩, fun t ht => ?_,
    fun a b ha h0 h₁ h₂ h₃ => ?_⟩
  · have := hbelow 1 le_rfl (by omega)
    rwa [Nat.cast_one, one_mul, show (m : ℤ) - 1 - 2 = m - 3 by ring] at this
  · obtain ⟨e⟩ := nonempty_fullEntry_top (m := m) (n := n) (R := ZMod 2)
      (M := ModuleCat.of (ZMod 2) (ZMod 2)) (p := m - t - 1) (by omega) hn ht (by omega) (by omega)
    obtain ⟨e'⟩ := nonempty_coker_signDefect_equiv (hZ t)
    rw [← hcast, show (m : ℤ) - t - 1 = (m - t - 1 : ℕ) by omega]
    exact ⟨e.trans e'⟩
  · rw [← hcast, show 2 * (t : ℤ) - 1 = (2 * t - 1 : ℕ) by omega]
    exact nonempty_fullEntry_residue hm hn ht (by omega)
  · refine second_tableau_zero _ hm hn ha h0 (fun t ht ht' h => ?_) fun t ht ht' h => ?_
    · rw [hcast] at h
      by_cases h1 : t = 1
      · subst h1
        exact h₁ ⟨by rw [h.1]; push_cast; ring, by rw [h.2]; push_cast; ring⟩
      · exact (h₂ t (by omega) ht').1 h
    · rw [hcast] at h
      by_cases h3 : 3 * t = m
      · exact h₃ t h3 ⟨by omega, h.2⟩
      · exact (h₂ t ht (by omega)).2 h

/-- **Proposition 20.21** (p. 367), the entry `E₂^{m-2,n-2}`: it is zero, for all coefficients and
all `m ≥ 4` and `n ≥ 3`. In the book this follows from Proposition 20.9 for `(m, n) ≠ (7, 4)`. -/
theorem proposition_20_21_last {R : Type} [CommRing R] (M : ModuleCat.{0} R) (hm : 4 ≤ m)
    (hn : 3 ≤ n) : Subsingleton (secondTableau m n M (m - 2) (n - 2)) := by
  have h := subsingleton_fullEntry_edge (R := R) (M := M) (p := m - 2) hm hn (by omega)
  rwa [secondTableau, show (m : ℤ) - 2 = (m - 2 : ℕ) by omega,
    show (n : ℤ) - 2 = (n - 2 : ℕ) by omega]

end CombinatorialAlgebraicTopology
