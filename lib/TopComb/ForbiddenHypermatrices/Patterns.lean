module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Permutation hypermatrices

The set of ones is a finite set of vectors with natural coordinates.
On every active axis the ranks of the ones of the pattern are given by
a bijection. Inactive coordinates are kept at zero during projection.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

/-- Coordinate permutations of the pattern, using a common index set for its ones. -/
abbrev Pattern (ι P : Type) [Fintype P] := ι → P ≃ Fin (Fintype.card P)

/-- Containment by increasing coordinate selections on the indicated axes. -/
def Contains (R : Pattern ι P) (S : Finset ι) (M : Finset (ι → ℕ)) : Prop :=
  ∃ f : P → ι → ℕ, (∀ x, f x ∈ M) ∧
    ∀ i ∈ S, ∀ x y, R i x < R i y → f x i < f y i

/-- A cube on the active axes. -/
def cube (S : Finset ι) (n : ℕ) :=
  Fintype.piFinset (fun i => if i ∈ S then range n else {0})

/-- Projection onto the indicated coordinates. -/
def keep (S : Finset ι) (x : ι → ℕ) (i : ι) := if i ∈ S then x i else 0

variable {R : Pattern ι P} {S T : Finset ι} {M N : Finset (ι → ℕ)}
  {x y : ι → ℕ} {i : ι} {n : ℕ}

omit [Fintype ι] in
lemma Contains.mono (h : Contains R S M) (sub : M ⊆ N) : Contains R S N := by
  obtain ⟨f, m, u⟩ := h
  exact ⟨f, fun p => sub (m p), u⟩

omit [Fintype ι] in
lemma keep_eq_iff : keep S x = keep S y ↔ ∀ i ∈ S, x i = y i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  by_cases e : i ∈ S <;> simp [keep, e]

lemma mem_cube : x ∈ cube S n ↔ (∀ i ∈ S, x i < n) ∧ ∀ i ∉ S, x i = 0 := by
  rw [cube, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
  · intro h i
    by_cases hi : i ∈ S
    · simpa [hi] using h.1 i hi
    · simpa [hi] using h.2 i hi

lemma card_cube (S : Finset ι) (n : ℕ) : #(cube S n) = n ^ #S := by
  rw [cube, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_range, card_singleton]
  rw [prod_ite_mem univ S (fun _ => n), univ_inter, prod_const]

lemma cube_mono (h : x ∈ cube S n) {m : ℕ} (le : n ≤ m) : x ∈ cube S m :=
  mem_cube.mpr ⟨fun j u => ((mem_cube.mp h).1 j u).trans_le le, (mem_cube.mp h).2⟩

lemma keep_cube (sub : T ⊆ S) (h : x ∈ cube S n) : keep T x ∈ cube T n :=
  mem_cube.mpr ⟨fun j u => by simpa [keep, u] using (mem_cube.mp h).1 j (sub u),
    fun j u => by simp [keep, u]⟩

lemma coord_inj (sub : M ⊆ cube S n) (i : ι) (r : ι → ℕ) :
    Set.InjOn (fun x : ι → ℕ => x i)
      ↑(M.filter (fun x => keep (S.erase i) x = r)) := by
  intro x hx y hy e
  obtain ⟨mx, a⟩ := mem_filter.mp hx
  obtain ⟨my, b⟩ := mem_filter.mp hy
  ext j
  by_cases eq : j = i
  · exact eq.symm ▸ (show x i = y i from e)
  by_cases m : j ∈ S
  · exact keep_eq_iff.mp (a.trans b.symm) j (mem_erase.mpr ⟨eq, m⟩)
  · rw [(mem_cube.mp (sub mx)).2 j m, (mem_cube.mp (sub my)).2 j m]

lemma card_le_axis (sub : M ⊆ cube S n) (m : i ∈ S) :
    #M ≤ n * #(M.image (keep (S.erase i))) := by
  refine card_le_mul_card_image _ _ fun r _ => ?_
  rw [← card_range n]
  exact card_le_card_of_injOn _ (fun x hx => mem_range.mpr
    ((mem_cube.mp (sub (mem_filter.mp hx).1)).1 _ m)) (coord_inj sub i r)

/-- The one-dimensional bound. -/
lemma one_axis (sub : M ⊆ cube {i} n) (avoid : ¬Contains R {i} M) :
    #M ≤ Fintype.card P := by
  by_contra! h
  let r := fun x : ι → ℕ => x i
  have inj : Set.InjOn r ↑M := by
    intro x hx y hy e
    ext j
    by_cases a : j = i
    · subst j
      exact e
    · have k : j ∉ ({i} : Finset ι) := by simpa using a
      rw [(mem_cube.mp (sub hx)).2 j k, (mem_cube.mp (sub hy)).2 j k]
  have le : Fintype.card P ≤ #(M.image r) := (card_image_of_injOn inj).symm ▸ h.le
  let a := orderEmbOfCardLe _ le
  choose f m eq using fun x : P => mem_image.mp (orderEmbOfCardLe_mem _ le (R i x))
  apply avoid
  refine ⟨f, m, ?_⟩
  intro j hj x y lt
  obtain rfl := mem_singleton.mp hj
  change r _ < r _
  rw [eq, eq]
  exact a.strictMono lt

end TopComb.ForbiddenHypermatrices
