module

public import TopComb.PartitionLatticeRepresentation.WordProducts

/-!
# Products over the edges of trees as combinations of products along paths

Let `A` be an algebra with elements `α i j` that satisfy the relations of the classes of pairs in
the cohomology of a configuration space (`IsArnoldSystem`). A tree with the root `v` whose vertices
are added one after the other gives a product of elements `α a (g a)`, where `a` is a new vertex and
`g a` an earlier one. This module shows that the product is a linear combination of the products
along the paths that begin at `v` and contain all vertices.

## Main results

* `pathSpan α R v L`: the span of the products along the paths `v, l₀, l₁, …`, where `l` is a
  rearrangement of `L`.
* `mul_mem_pathSpan`: the product of `α a y` with an element of the span for `L` lies in the span
  for `a :: L`, if `y = v` or `y ∈ L`.
* `prod_mem_pathSpan`: products over the edges of trees.
* `factorial_eq_prod_card`: the number of such trees on a finite linearly ordered set.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Nat

namespace TopComb.PartitionRep

variable {ι : Type*} {A : Type*} [Ring A] {ε : ℤˣ} {π : Setoid ι} {α : ι → ι → A}

theorem pathProd_append (l₁ l₂ : List ι) (y : ι) : ∀ v : ι,
    pathProd α v (l₁ ++ y :: l₂) = pathProd α v (l₁ ++ [y]) * pathProd α y l₂ := by
  induction l₁ with
  | nil => intro v; simp [pathProd]
  | cons a l₁ ih => intro v; simp only [List.cons_append, pathProd, ih, mul_assoc]

variable (R : Type*) [CommRing R] [Algebra R A]

theorem units_smul_mem (N : Submodule R A) (s : ℤˣ) {z : A} (hz : z ∈ N) : s • z ∈ N := by
  rw [Units.smul_def]
  exact zsmul_mem hz _

variable (α) in
/-- The span of the products along the paths that begin at `v` and continue with a rearrangement of
the list `L`. -/
def pathSpan (v : ι) (L : List ι) : Submodule R A :=
  Submodule.span R {z | ∃ l : List ι, l.Perm L ∧ z = pathProd α v l}

variable {R}

theorem pathSpan_congr {v : ι} {L L' : List ι} (h : L.Perm L') :
    pathSpan α R v L = pathSpan α R v L' := by
  rw [pathSpan, pathSpan]
  congr 1
  ext z
  exact ⟨fun ⟨l, hl, hz⟩ => ⟨l, hl.trans h, hz⟩, fun ⟨l, hl, hz⟩ => ⟨l, hl.trans h.symm, hz⟩⟩

theorem leaf_mul_pathProd_mem [Countable ι] (h : IsArnoldSystem ε π α) {a b : ι} {l : List ι}
    (hb : (b :: a :: l).Nodup) (hab : ∀ x ∈ a :: l, π b x) :
    α a b * pathProd α b l ∈ pathSpan α R b (a :: l) := by
  obtain ⟨k, hk⟩ := exists_injective_nat ι
  have h₁ := h.pathProd_mul_pathProd hk [a] l [] b hb hab
  have h₂ : pathProd α b [a] * pathProd α b l ∈ pathSpan α R b (a :: l) := by
    rw [← one_smul ℤˣ (pathProd α b [a] * pathProd α b l),
      ← Int.units_mul_self (ordSign ε k ([] ++ b :: ([a] ++ l))), mul_smul, h₁]
    refine units_smul_mem R _ _ (list_sum_mem fun z hz => ?_)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact units_smul_mem R _ _ (Submodule.subset_span ⟨w, perm_of_mem_shuffles hw, rfl⟩)
  have h₃ : α a b * pathProd α b l = -(ε • (pathProd α b [a] * pathProd α b l)) := by
    rw [h.symm b a]
    simp [pathProd, smul_mul_assoc]
  rw [h₃]
  exact neg_mem (units_smul_mem R _ _ h₂)

/-- **A new leaf**: the product of `α a y` with a combination of paths through the vertices `v` and
`L`, one of which is `y`, is a combination of paths through these vertices and `a`. -/
theorem mul_mem_pathSpan [Countable ι] (h : IsArnoldSystem ε π α) {v a y : ι} {L : List ι}
    (hn : (v :: a :: L).Nodup) (hπ : ∀ x ∈ v :: a :: L, ∀ x' ∈ v :: a :: L, π x x')
    (hy : y ∈ v :: L) {z : A} (hz : z ∈ pathSpan α R v L) :
    α a y * z ∈ pathSpan α R v (a :: L) := by
  suffices hs : pathSpan α R v L ≤ (pathSpan α R v (a :: L)).comap (LinearMap.mulLeft R (α a y))
    from hs hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, rfl⟩
  change α a y * pathProd α v l ∈ pathSpan α R v (a :: L)
  have hp : (v :: a :: l).Perm (v :: a :: L) := (hl.cons a).cons v
  have hn' := hp.nodup_iff.2 hn
  rw [← pathSpan_congr (hl.cons a)]
  rcases List.mem_cons.1 hy with rfl | hy
  · exact leaf_mul_pathProd_mem h hn' fun x hx =>
      hπ _ List.mem_cons_self _ (hp.mem_iff.1 (List.mem_cons_of_mem _ hx))
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hl.mem_iff.2 hy)
    have hq : (v :: a :: (l₁ ++ y :: l₂)).Perm ((v :: l₁) ++ (y :: a :: l₂)) := by
      refine List.Perm.cons v ?_
      refine List.perm_middle.symm.trans (List.Perm.append_left l₁ ?_)
      exact List.Perm.swap _ _ _
    have hm (x) (hx : x ∈ y :: a :: l₂) : x ∈ v :: a :: L :=
      hp.mem_iff.1 (hq.mem_iff.2 (List.mem_append_right _ hx))
    have h₁ := leaf_mul_pathProd_mem (R := R) h
      ((List.nodup_append.1 (hq.nodup_iff.1 hn')).2.1)
      fun x hx => hπ y (hm y List.mem_cons_self) x (hm x (List.mem_cons_of_mem _ hx))
    have h₂ : α a y * pathProd α v (l₁ ++ y :: l₂) = ε ^ (l₁ ++ [y]).length •
        (pathProd α v (l₁ ++ [y]) * (α a y * pathProd α y l₂)) := by
      rw [pathProd_append, ← mul_assoc, ← mul_assoc, h.mul_pathProd, smul_mul_assoc, smul_smul,
        Int.units_mul_self, one_smul]
    rw [h₂]
    refine units_smul_mem R _ _ ?_
    suffices hs : pathSpan α R y (a :: l₂) ≤ (pathSpan α R v (a :: (l₁ ++ y :: l₂))).comap
      (LinearMap.mulLeft R (pathProd α v (l₁ ++ [y]))) from hs h₁
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.subset_span ⟨l₁ ++ y :: w, ?_, (pathProd_append l₁ w y v).symm⟩
    refine List.Perm.trans (List.Perm.append_left l₁ (hw.cons y)) ?_
    exact List.Perm.trans (List.Perm.append_left l₁ (List.Perm.swap _ _ _)) List.perm_middle

/-- **Products over the edges of trees**: let the vertices of the list `L` be added to the root `v`
from the last to the first, where `a` is joined to an earlier vertex `g a`. The product of the
elements `α a (g a)` is a combination of the products along the paths that begin at `v` and contain
all vertices. -/
theorem prod_mem_pathSpan [Countable ι] (h : IsArnoldSystem ε π α) {v : ι} {g : ι → ι} :
    ∀ {L : List ι}, (v :: L).Nodup → (∀ x ∈ v :: L, ∀ x' ∈ v :: L, π x x') →
    (∀ L₁ a L₂, L = L₁ ++ a :: L₂ → g a ∈ v :: L₂) →
    (L.map fun a => α a (g a)).prod ∈ pathSpan α R v L
  | [], _, _, _ => Submodule.subset_span ⟨[], .refl _, by simp [pathProd]⟩
  | a :: L, hn, hπ, hg => by
    have hs : (v :: L).Sublist (v :: a :: L) := (List.sublist_cons_self a L).cons_cons v
    rw [List.map_cons, List.prod_cons]
    refine mul_mem_pathSpan h hn hπ (hg [] a L rfl) (prod_mem_pathSpan h (hn.sublist hs)
      (fun x hx x' hx' => hπ x (hs.subset hx) x' (hs.subset hx')) fun L₁ b L₂ e => ?_)
    exact hg (a :: L₁) b L₂ (by rw [e, List.cons_append])

/-- The number of the functions that map every element of a finite linearly ordered set, except the
greatest one, to a greater element. -/
theorem factorial_eq_prod_card {ι : Type*} [LinearOrder ι] (s : Finset ι) :
    ∏ i ∈ s, max 1 (s.filter (i < ·)).card = (s.card - 1)! := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => (ha a h).false
    rw [prod_insert has, card_insert_of_notMem has, Nat.add_sub_cancel]
    have h₁ : (insert a s).filter (a < ·) = s := by
      ext x
      simp only [mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2.ne', fun h => ⟨.inr h, ha x h⟩⟩
    have h₂ : ∏ i ∈ s, max 1 ((insert a s).filter (i < ·)).card =
        ∏ i ∈ s, max 1 (s.filter (i < ·)).card := prod_congr rfl fun i hi => by
      rw [filter_insert, ite_eq_right (ha i hi).not_gt]
    rw [h₁, h₂, ih]
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h]
    · rw [max_eq_right h, Nat.mul_factorial_pred h.ne']

end TopComb.PartitionRep
