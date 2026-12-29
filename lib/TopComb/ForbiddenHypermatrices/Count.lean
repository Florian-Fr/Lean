module

public import TopComb.ForbiddenHypermatrices.Prefixes
public import TopComb.Combinatorics.DisjointMembers

@[expose] public section

/-!
# Counting incidences with prefix unions

For a fixed set, choose a weak composition of its size and one of its
complement's size. The two length vectors determine the block lengths
and the cuts. The permutation still has independent choices on the
chosen positions and their complement.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

variable {n d : ℕ} {F : Finset (Finset (Fin n))} {T : Finset (Fin n)}

/-- A length vector, a permutation, and the prefix lengths. -/
abbrev Record (ι : Type) (n : ℕ) := Σ _ : ι → ℕ, Σ _ : Equiv.Perm (Fin n), ι → ℕ

/-- The set represented by a record. -/
def entry (z : Record ι n) : Finset (Fin n) := prefixes z.1 z.2.1 z.2.2

/-- All incidences between ordered partitions and members of the family. -/
def incidences (ι : Type) [Fintype ι] (F : Finset (Finset (Fin n))) : Finset (Record ι n) :=
  (parts ι n).sigma fun l => univ.sigma fun σ => grid l σ F

/-- The number of permutations carrying a prefix union of the right size onto T. -/
lemma count_perms {l x : ι → ℕ} (m : l ∈ parts ι n) (u : x ≤ l) (sz : ∑ i, x i = #T) :
    #{σ : Equiv.Perm (Fin n) | prefixes l σ x = T} =
      (#T).factorial * (n - #T).factorial := by
  let S := (slots l x).map (numbering m).toEmbedding
  have eq : #S = #T := (card_map _).trans ((card_slots u).trans sz)
  have h := card_filter_map_mem_mul_choose S (𝓑 := {T}) (by simpa using eq.symm)
  simp only [mem_singleton, card_singleton, one_mul, Fintype.card_perm, Fintype.card_fin, eq] at h
  have le : #T ≤ n := by simpa using card_le_univ T
  apply Nat.eq_of_mul_eq_mul_right (Nat.choose_pos le)
  simp only [prefixes, dite_eq_left m]
  rw [show #({σ : Equiv.Perm (Fin n) |
    ((slots l x).map (numbering m).toEmbedding).map σ.toEmbedding = T}) * n.choose #T = _ from h,
      mul_comm _ (n.choose #T), ← mul_assoc, Nat.choose_mul_factorial_mul_factorial le]

/-- Split block lengths into an initial and a final length in each coordinate. -/
def splits (ι : Type) [Fintype ι] (T : Finset (Fin n)) :
    Finset (Σ _ : (ι → ℕ) × (ι → ℕ), Equiv.Perm (Fin n)) :=
  (parts ι #T ×ˢ parts ι (n - #T)).sigma fun z =>
    univ.filter fun σ => prefixes (z.1 + z.2) σ z.1 = T

lemma mem_add_parts {x y : ι → ℕ} (t : Finset (Fin n))
    (m : (x, y) ∈ parts ι #t ×ˢ parts ι (n - #t)) : x + y ∈ parts ι n := by
  obtain ⟨a, b⟩ := mem_product.mp m
  have h : #t ≤ n := by simpa using card_le_univ t
  simp only [mem_parts, Pi.add_apply, sum_add_distrib, mem_parts.mp a, mem_parts.mp b]
  omega

lemma card_splits (ι : Type) [Fintype ι] (T : Finset (Fin n)) :
    #(splits ι T) = #(parts ι #T) * #(parts ι (n - #T)) *
      ((#T).factorial * (n - #T).factorial) := by
  rw [splits, card_sigma, ← card_product, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z m => count_perms (mem_add_parts T m) ?_
    (mem_parts.mp (mem_product.mp m).1)
  exact fun i => Nat.le_add_right _ _

lemma splits_incidences (h : T ∈ F) :
    #(splits ι T) ≤ #{z ∈ incidences ι F | entry z = T} := by
  let f : (Σ _ : (ι → ℕ) × (ι → ℕ), Equiv.Perm (Fin n)) → Record ι n :=
    fun z => ⟨z.1.1 + z.1.2, z.2, z.1.1⟩
  refine card_le_card_of_injOn f ?_ ?_
  · intro z hz
    obtain ⟨a, b⟩ := mem_sigma.mp hz
    have e := (mem_filter.mp b).2
    exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_add_parts T a, mem_sigma.mpr
      ⟨mem_univ _, mem_grid.mpr ⟨fun _ => Nat.le_add_right _ _, e.symm ▸ h⟩⟩⟩, e⟩
  · rintro ⟨⟨x, y⟩, σ⟩ _ ⟨⟨u, v⟩, τ⟩ _ eq
    have ex : x = u := congrArg (fun z : Record ι n => z.2.2) eq
    have et : σ = τ := congrArg (fun z : Record ι n => z.2.1) eq
    have sum : x + y = u + v := congrArg (fun z : Record ι n => z.1) eq
    subst u τ
    rw [add_left_cancel sum]

/-- The lower estimate on one fiber after clearing binomial denominators. -/
lemma incidence_fiber (dim : Fintype.card ι = d + 1) (h : T ∈ F) :
    (n + 2 * d).factorial ≤ #{z ∈ incidences ι F | entry z = T} *
      (d.factorial ^ 2 * (n + 2 * d).choose ((n + 2 * d) / 2)) := by
  have le : #T ≤ n := by simpa using card_le_univ T
  have den := Nat.choose_mul_factorial_mul_factorial
    (show #T + d ≤ n + 2 * d by omega)
  rw [show n + 2 * d - (#T + d) = n - #T + d by omega,
    ← parts_factorial dim #T, ← parts_factorial dim (n - #T)] at den
  have a := Nat.choose_le_middle (#T + d) (n + 2 * d)
  refine le_trans ?_ (Nat.mul_le_mul (splits_incidences h) (Nat.mul_le_mul_left _ a))
  rw [card_splits, ← den]
  exact le_of_eq (by ring)

/-- The lower count over all members. -/
lemma count_lower (dim : Fintype.card ι = d + 1) (F : Finset (Finset (Fin n))) :
    #F * (n + 2 * d).factorial ≤ #(incidences ι F) *
      (d.factorial ^ 2 * (n + 2 * d).choose ((n + 2 * d) / 2)) := by
  have into : Set.MapsTo (@entry ι _ n) ↑(incidences ι F) ↑F := by
    intro z m
    exact (mem_grid.mp (mem_sigma.mp (mem_sigma.mp m).2).2).2
  rw [card_eq_sum_card_fiberwise into, sum_mul, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ m => incidence_fiber dim m

end TopComb.ForbiddenHypermatrices
