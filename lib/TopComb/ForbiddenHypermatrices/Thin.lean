module

public import TopComb.ForbiddenHypermatrices.Patterns

@[expose] public section

/-!
# Thin blocks

A projection estimate by successive removal of short fibers suffices
here. If at most B fibers occur in each direction, a set with more
than d t B entries has a projection of size at least t^d on the d
chosen coordinates.
-/

noncomputable section

namespace TopComb.ForbiddenHypermatrices

open Finset
open scoped Classical

variable {ι P : Type} [Fintype ι] [Fintype P]

variable {S T : Finset ι} {M : Finset (ι → ℕ)} {i : ι} {s B t : ℕ}

/-- Inserting one axis multiplies the number of projected points by at
least the size of the retained fibers. -/
lemma spread_step (sub : M ⊆ cube S s) (Tsub : T ⊆ S) (hi : i ∉ T)
    {N : Finset (ι → ℕ)} (hN : N ⊆ M)
    (rich : ∀ x ∈ N, t ≤ #{y ∈ M | keep (S.erase i) y = keep (S.erase i) x}) :
    t * #(N.image (keep T)) ≤ #(M.image (keep (insert i T))) := by
  let L := M.image (keep (insert i T))
  have each (z) (hz : z ∈ N.image (keep T)) : t ≤ #{w ∈ L | keep T w = z} := by
    obtain ⟨x, m, rfl⟩ := mem_image.mp hz
    refine (rich x m).trans (card_le_card_of_injOn (keep (insert i T)) ?_ ?_)
    · intro y hy
      obtain ⟨b, eq⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_image_of_mem _ b, keep_eq_iff.mpr fun j u => ?_⟩
      rw [show keep (insert i T) y j = y j by simp [keep, u]]
      exact keep_eq_iff.mp eq j (mem_erase.mpr ⟨ne_of_mem_of_not_mem u hi, Tsub u⟩)
    · intro a ma b mb eq
      exact coord_inj sub i _ ma mb (keep_eq_iff.mp eq i (mem_insert_self ..))
  have ss : N.image (keep T) ⊆ L.image (keep T) := by
    intro z hz
    obtain ⟨x, m, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, mem_image_of_mem _ (hN m),
      keep_eq_iff.mpr fun j u => by simp [keep, u]⟩
  calc
    _ = ∑ _ ∈ N.image (keep T), t := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ N.image (keep T), #{w ∈ L | keep T w = z} :=
      sum_le_sum each
    _ ≤ ∑ z ∈ L.image (keep T), #{w ∈ L | keep T w = z} :=
      sum_le_sum_of_subset ss
    _ = #L := (card_eq_sum_card_fiberwise fun _ h => mem_image_of_mem (keep T) h).symm

/-- A large set with bounded projections has many choices along successive axes. -/
lemma spread (Tsub : T ⊆ S) (sub : M ⊆ cube S s)
    (bound : ∀ i ∈ T, #(M.image (keep (S.erase i))) ≤ B)
    (large : #T * (t * B) < #M) : t ^ #T ≤ #(M.image (keep T)) := by
  induction T using Finset.induction_on generalizing M with
  | empty =>
    rw [card_empty, pow_zero]
    exact card_pos.mpr ((card_pos.mp (Nat.zero_lt_of_lt large)).image _)
  | @insert i T hi ih =>
    let r := keep (S.erase i)
    let small (x) := #{y ∈ M | r y = r x} ≤ t
    let N := M.filter (fun x => ¬small x)
    have short : #(M.filter small) ≤ t * B := by
      refine (card_le_mul_card_image (f := r) _ t ?_).trans (Nat.mul_le_mul_left _
        ((card_le_card (image_subset_image (filter_subset _ _))).trans
          (bound i (mem_insert_self ..))))
      intro b h
      obtain ⟨x, m, rfl⟩ := mem_image.mp h
      exact (card_le_card (filter_subset_filter _ (filter_subset small M))).trans
        (mem_filter.mp m).2
    have nsub : N ⊆ M := filter_subset _ _
    have nt : #T * (t * B) < #N := by
      have eq : #(M.filter small) + #N = #M := card_filter_add_card_filter_not _
      rw [card_insert_of_notMem hi, Nat.succ_mul] at large
      omega
    have hT := (subset_insert i T).trans Tsub
    rw [card_insert_of_notMem hi, pow_succ']
    have le := ih hT (nsub.trans sub)
      (fun j m => (card_le_card (image_subset_image nsub)).trans
        (bound j (mem_insert_of_mem m))) nt
    exact (Nat.mul_le_mul_left _ le).trans
      (spread_step sub hT hi nsub fun _ m => (lt_of_not_ge (mem_filter.mp m).2).le)

/-- The thin-block term in the recurrence, with an explicit side length. -/
lemma thin_bound {d C L : ℕ} (dim : #S = d + 2) (len : L = 2 * (d + 2) * C + 2)
    (width : t = C * L ^ (d + 1) + 1) (size : s = L * t)
    (sub : M ⊆ cube S s)
    (bound : ∀ i ∈ S, #(M.image (keep (S.erase i))) ≤ C * s ^ d) :
    2 * #M ≤ s ^ (d + 1) := by
  obtain ⟨i, m⟩ := card_pos.mp (by omega : 0 < #S)
  have atMost : #M ≤ C * s ^ (d + 1) := by
    refine (card_le_axis sub m).trans ((Nat.mul_le_mul_left s (bound _ m)).trans_eq ?_)
    rw [pow_succ]
    ring
  have tiny : #M ≤ #S * (t * (C * s ^ d)) := by
    by_contra! large
    have h := (spread (Subset.refl S) sub bound large).trans card_image_le
    rw [dim, pow_succ' t (d + 1)] at h
    rw [size, mul_pow, ← mul_assoc] at atMost
    have pt : 0 < t := by omega
    exact (Nat.mul_lt_mul_of_pos_right (show C * L ^ (d + 1) < t by omega)
      (pow_pos pt _)).not_ge (h.trans atMost)
  rw [dim] at tiny
  calc
    _ ≤ 2 * ((d + 2) * (t * (C * s ^ d))) := Nat.mul_le_mul_left _ tiny
    _ = (2 * (d + 2) * C * t) * s ^ d := by ring
    _ ≤ s * s ^ d := Nat.mul_le_mul_right _ (by rw [size]; exact Nat.mul_le_mul_right _ (by omega))
    _ = _ := (pow_succ' s d).symm

end TopComb.ForbiddenHypermatrices
