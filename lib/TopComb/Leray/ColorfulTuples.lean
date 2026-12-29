module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TopComb.Leray.ColorfulFaceNumbers

/-!
# Tuples of vertices of prescribed colors in a `d`-collapsible complex

Let `S` be a `d`-collapsible complex whose vertices are colored by a map `c`, let `R` be a set of
vertices such that every face with vertices of one color `i` only has at most as many vertices as
there are vertices of color `i` in `R`, and let `a j`, for `j` in a finite set `J`, be colors.

* `TopComb.Leray.IsCollapsible.card_tuples_le`: **the number of the tuples `x : J → α` with
  `c (x j) = a j` whose set of entries is a face of `S` is at most the number of the tuples with
  `c (x j) = a j` that have at most `d` entries outside `R`.** The entries may be repeated.

This is the form for tuples of the bound for the number of the faces with `k i` vertices of color
`i`. In place of the exterior algebra the proof uses tensors, which are here functions on the set of
all tuples. The bound has the same content as the bound for faces in the complexes that arise if
every vertex is replaced by many copies, up to the tuples with repetitions.

## References

* D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
  arXiv:2010.15765, Section 3.
* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
-/

@[expose] public section

noncomputable section

open Finset Module Submodule

namespace TopComb.Leray

/-! ### Tensors as functions on tuples -/

section Tensors

variable {α J : Type*} [Fintype J]

/-- The product of vectors `w j`, as a function on the tuples. -/
def tupleTensor : MultilinearMap (RingHom.id ℚ) (fun _ : J => α → ℚ) ((J → α) → ℚ) where
  toFun w x := ∏ j, w j (x j)
  map_update_add' w j v v' := by
    funext x
    simp only [Pi.add_apply]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      ← mul_prod_erase univ _ (mem_univ j)]
    simp only [Function.update_self, Pi.add_apply, add_mul]
    congr 2 <;> exact prod_congr rfl fun i hi => by simp [(mem_erase.1 hi).1]
  map_update_smul' w j r v := by
    funext x
    simp only [Pi.smul_apply]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j)]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    congr 2
    exact prod_congr rfl fun i hi => by simp [(mem_erase.1 hi).1]

theorem tupleTensor_apply (w : J → α → ℚ) (x : J → α) : tupleTensor w x = ∏ j, w j (x j) := rfl

variable [DecidableEq J]

/-- A product of vectors from spans belongs to a subspace if the products of the spanning vectors
do. -/
theorem tupleTensor_mem {P : Submodule ℚ ((J → α) → ℚ)} {A : J → Set (α → ℚ)}
    (hP : ∀ u : J → α → ℚ, (∀ j, u j ∈ A j) → tupleTensor u ∈ P) {w : J → α → ℚ}
    (hw : ∀ j, w j ∈ span ℚ (A j)) : tupleTensor w ∈ P := by
  suffices h : ∀ (s : Finset J) (w : J → α → ℚ), (∀ j ∈ s, w j ∈ span ℚ (A j)) →
      (∀ j ∉ s, w j ∈ A j) → tupleTensor w ∈ P from
    h univ w (fun j _ => hw j) fun j hj => absurd (mem_univ j) hj
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun w _ h => hP w fun j => h j (notMem_empty j)
  | insert j s hj ih =>
    intro w h1 h2
    have h3 : span ℚ (A j) ≤ P.comap (tupleTensor.toLinearMap w j) := by
      rw [span_le]
      intro v hv
      refine ih _ (fun i hi => ?_) fun i hi => ?_
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
        exact h1 i (mem_insert_of_mem hi)
      · by_cases hij : i = j
        · subst hij
          rwa [Function.update_self]
        · rw [Function.update_of_ne hij]
          exact h2 i fun h => (mem_insert.1 h).elim hij hi
    have h4 := h3 (h1 j (mem_insert_self j s))
    rwa [mem_comap, MultilinearMap.toLinearMap_apply, Function.update_eq_self] at h4

variable [Fintype α] [DecidableEq α]

omit [DecidableEq J] in
theorem tupleTensor_basisFun (x : J → α) :
    tupleTensor (fun j => Pi.basisFun ℚ α (x j)) = Pi.basisFun ℚ (J → α) x := by
  funext y
  rw [tupleTensor_apply, Pi.basisFun_apply, Pi.single_apply]
  simp only [Pi.basisFun_apply, Pi.single_apply]
  split_ifs with h
  · exact prod_eq_one fun j _ => by rw [h, ite_eq_left rfl]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

end Tensors

/-! ### Tuples of faces -/

section Tuples

variable {α κ J : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ] [Fintype J] [DecidableEq J]

/-- The induction along a `d`-collapsing sequence for tuples: the unit vectors of the tuples whose
entries do not form a face, and the products of the vectors `g (x j)` for the tuples with at most
`d` entries outside `R`, span the unit vectors of all tuples with the prescribed colors. -/
theorem IsCollapsible.basisFun_mem_of_tuples {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) (c : α → κ) {R : Finset α}
    (hr : ∀ s ∈ S, ∀ i, (∀ v ∈ s, c v = i) → #s ≤ #{v ∈ R | c v = i}) (a : J → κ)
    {g : Basis α ℚ (α → ℚ)} (hg : ∀ v, Pi.basisFun ℚ α v ∈ span ℚ (g '' {t | c t = c v}))
    (hg' : ∀ (v : α) (D : Finset α), (∀ u ∈ D, c u = c v) → #D ≤ #{t ∈ R | c t = c v} → v ∈ D →
      ∃ h ∈ span ℚ (g '' {t | t ∈ R ∧ c t = c v}),
        h - Pi.basisFun ℚ α v ∈ span ℚ (Pi.basisFun ℚ α '' {u | u ∉ D ∧ c u = c v}))
    {P : Submodule ℚ ((J → α) → ℚ)}
    (hP : ∀ x : J → α, (∀ j, c (x j) = a j) → univ.image x ∉ S → Pi.basisFun ℚ (J → α) x ∈ P)
    (hP' : ∀ x : J → α, (∀ j, c (x j) = a j) → #{j | x j ∉ R} ≤ d →
      tupleTensor (fun j => g (x j)) ∈ P)
    (x : J → α) (hx : ∀ j, c (x j) = a j) : Pi.basisFun ℚ (J → α) x ∈ P := by
  set e := Pi.basisFun ℚ α with he
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing x with
  | refl => exact hP x hx (Set.notMem_empty _)
  | @head S S' hstep _ ih =>
    refine ih (hstep.isLowerSet hS) (fun t ht => hr t ?_) (fun x hx hxS' => ?_) x hx
    · obtain ⟨σ, τ, -, -, -, -, rfl⟩ := hstep
      exact ht.1
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    by_cases hxS : univ.image x ∈ S
    swap
    · exact hP x hx hxS
    have hσx : σ ⊆ univ.image x := by
      by_contra h
      exact hxS' ⟨hxS, h⟩
    have hxτ : ∀ j, x j ∈ τ := fun j => hu _ hxS hσx (mem_image_of_mem x (mem_univ j))
    -- positions for the vertices of `σ`
    obtain ⟨Q, hQσ, hQ⟩ : ∃ Q : Finset J, σ ⊆ Q.image x ∧ #Q ≤ d := by
      have h1 : ∀ v ∈ σ, ∃ j, x j = v := fun v hv => by
        obtain ⟨j, -, hj⟩ := mem_image.1 (hσx hv)
        exact ⟨j, hj⟩
      choose f hf using h1
      refine ⟨σ.attach.image fun v : σ => f v.1 v.2, fun v hv => ?_, card_image_le.trans
        ((card_attach (s := σ)).trans_le hc)⟩
      exact mem_image.2 ⟨f v hv, mem_image_of_mem (fun v : σ => f v v.2) (mem_attach σ ⟨v, hv⟩),
        hf v hv⟩
    -- the vectors of the span of `R` that agree with `e (x j)` on `τ`
    have h1 : ∀ j, ∃ h ∈ span ℚ (g '' {t | t ∈ R ∧ c t = c (x j)}),
        h - e (x j) ∈ span ℚ (e '' {u | u ∉ τ ∧ c u = c (x j)}) := by
      intro j
      obtain ⟨h, h1, h2⟩ := hg' (x j) {u ∈ τ | c u = c (x j)} (by simp)
        (hr _ (hS (filter_subset _ τ) hτ) _ (by simp)) (mem_filter.2 ⟨hxτ j, rfl⟩)
      have h3 : {u | u ∉ ({u ∈ τ | c u = c (x j)} : Finset α) ∧ c u = c (x j)} ⊆
          {u | u ∉ τ ∧ c u = c (x j)} := fun u hu =>
        ⟨fun h => hu.1 (mem_filter.2 ⟨h, hu.2⟩), hu.2⟩
      exact ⟨h, h1, span_mono (Set.image_mono h3) h2⟩
    choose w hw hw' using h1
    -- exchange of the vectors `w j` for the vectors `e (x j)`, one after the other
    suffices h : ∀ T : Finset J, tupleTensor (fun j => if j ∈ Q ∪ T then e (x j) else w j) ∈ P by
      have h2 := h univ
      simp only [mem_union, mem_univ, or_true, ite_true] at h2
      rwa [tupleTensor_basisFun] at h2
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [union_empty]
      refine tupleTensor_mem (A := fun j => g '' {t | c t = a j ∧ (j ∉ Q → t ∈ R)}) (fun u hu => ?_)
        fun j => ?_
      · choose y hy hyu using hu
        obtain rfl : u = fun j => g (y j) := funext fun j => (hyu j).symm
        refine hP' y (fun j => (hy j).1) ((card_le_card fun j hj => ?_).trans hQ)
        by_contra h
        exact (mem_filter.1 hj).2 ((hy j).2 h)
      · by_cases hj : j ∈ Q
        · simp only [hj, ite_true, not_true, false_imp_iff, and_true]
          rw [← hx j]
          exact hg (x j)
        · simp only [hj, ite_false, not_false_iff, true_imp_iff]
          rw [← hx j]
          simpa only [and_comm] using hw j
    | insert i T hi ih' =>
      by_cases hiQ : i ∈ Q ∪ T
      · rwa [union_insert, insert_eq_of_mem hiQ]
      -- the difference is the product with the vector `w i - e (x i)`
      let W : J → α → ℚ := fun j => if j ∈ Q ∪ T then e (x j) else w j
      have h2 : (fun j => if j ∈ Q ∪ insert i T then e (x j) else w j) =
          Function.update W i (e (x i)) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [W, hj]
      have h3 : tupleTensor (Function.update W i (e (x i))) =
          tupleTensor W - tupleTensor (Function.update W i (w i - e (x i))) := by
        rw [MultilinearMap.map_update_sub]
        have h4 : Function.update W i (w i) = W := by
          have h5 : W i = w i := ite_eq_right hiQ
          rw [← h5, Function.update_eq_self]
        rw [h4, sub_sub_cancel]
      rw [h2, h3]
      refine sub_mem ih' (tupleTensor_mem (A := fun j => e '' {t | c t = a j ∧ (j ∈ Q → t = x j) ∧
        (j = i → t ∉ τ)}) (fun u hu => ?_) fun j => ?_)
      · choose y hy hyu using hu
        obtain rfl : u = fun j => e (y j) := funext fun j => (hyu j).symm
        rw [tupleTensor_basisFun]
        refine hP y (fun j => (hy j).1) fun hyS => (hy i).2.2 rfl (hu _ hyS (fun v hv => ?_)
          (mem_image_of_mem y (mem_univ i)))
        obtain ⟨j, hj, rfl⟩ := mem_image.1 (hQσ hv)
        exact mem_image.2 ⟨j, mem_univ j, (hy j).2.1 hj⟩
      · by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          have h5 : j ∉ Q := fun h => hiQ (mem_union_left T h)
          simp only [h5, false_imp_iff, true_and, true_imp_iff]
          rw [← hx j]
          simpa only [and_comm] using hw' j
        · rw [Function.update_of_ne hj]
          have h6 : e (x j) ∈ span ℚ (e '' {t | c t = a j ∧ (j ∈ Q → t = x j) ∧
              (j = i → t ∉ τ)}) :=
            subset_span ⟨x j, ⟨hx j, fun _ => rfl, fun h => absurd h hj⟩, rfl⟩
          by_cases hjT : j ∈ Q ∪ T
          · simpa only [W, hjT, ite_true] using h6
          · simp only [W, hjT, ite_false]
            have h8 : {u | u ∉ τ ∧ c u = c (x j)} ⊆ {t | c t = a j ∧ (j ∈ Q → t = x j) ∧
                (j = i → t ∉ τ)} := fun u hu =>
              ⟨hu.2.trans (hx j), fun h => absurd (mem_union_left T h) hjT, fun h => absurd h hj⟩
            have h7 := add_mem (span_mono (Set.image_mono h8) (hw' j)) h6
            rwa [sub_add_cancel] at h7

/-- **The bound for tuples.** Let `S` be a `d`-collapsible complex, let `c` be a coloring of its
vertices, and let `R` be a set of vertices such that every face whose vertices all have the color
`i` has at most as many vertices as there are vertices of color `i` in `R`. For given colors `a j`
the number of the tuples `x` with `c (x j) = a j` whose entries form a face is at most the number of
such tuples with at most `d` entries outside `R`. This is a version for tuples with repetitions of
Theorem 10 of D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly
theorem*, arXiv:2010.15765. -/
theorem IsCollapsible.card_tuples_le {d : ℕ} {S : Set (Finset α)} [DecidablePred (· ∈ S)]
    (hS : IsLowerSet S) (h : IsCollapsible d S) (c : α → κ) {R : Finset α}
    (hr : ∀ s ∈ S, ∀ i, (∀ v ∈ s, c v = i) → #s ≤ #{v ∈ R | c v = i}) (a : J → κ) :
    #{x : J → α | (∀ j, c (x j) = a j) ∧ univ.image x ∈ S} ≤
      #{x : J → α | (∀ j, c (x j) = a j) ∧ #{j | x j ∉ R} ≤ d} := by
  obtain ⟨g, hg, hg'⟩ := exists_colored_basis c R
  let T : Finset (J → α) := {x | ∀ j, c (x j) = a j}
  let X : Finset (J → α) := {x ∈ T | univ.image x ∉ S}
  let Y : Finset (J → α) := {x ∈ T | #{j | x j ∉ R} ≤ d}
  have h2 : #T ≤ #X + #Y := by
    refine card_le_card_add_card_of_mem_span (Pi.basisFun ℚ (J → α))
      (fun x => tupleTensor fun j => g (x j)) fun x hx => ?_
    refine h.basisFun_mem_of_tuples hS c hr a hg hg' (fun x hx hxS => ?_) (fun x hx hxR => ?_) x
      (mem_filter.1 hx).2
    · exact subset_span (.inl ⟨x, mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ x, hx⟩, hxS⟩),
        rfl⟩)
    · exact subset_span (.inr ⟨x, mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ x, hx⟩, hxR⟩),
        rfl⟩)
  have h5 : #{x ∈ T | univ.image x ∈ S} + #X = #T := card_filter_add_card_filter_not _
  rw [← filter_filter, ← filter_filter]
  change #{x ∈ T | univ.image x ∈ S} ≤ #Y
  omega

end Tuples

end TopComb.Leray
