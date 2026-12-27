module

public import TopComb.SparseKomiya.ProductOfSimplices
import TopComb.SparseKomiya.Matching

/-!
# Fair division of several cakes

Each of `d` cakes, copies of the unit interval, is divided into `m` consecutive intervals. Such
divisions are the points `x` of a product of simplices (`IsDivision`): `x t j` is the length of the
`j`-th piece of the `t`-th cake. Every player prefers some `d`-tuples of pieces, one of each cake.

* `IsHungry`: the players are `(m, d)`-hungry if in every division each set of `n - d (m - 1)`
  players, `n` the number of all players, has a member who prefers a tuple of nonempty pieces, and
  if the preferences are closed.
* `IsHungry.exists_division`: if `n > d (m - 1)` players are `(m, d)`-hungry, `d ≥ 2`, then there
  are a division and pairwise disjoint tuples of pieces for at least `m / (d - 1)` players such that
  each of them prefers the assigned tuple.

This is Theorem 1.10 of D. McGinnis and S. Zerbib, *A sparse colorful polytopal KKM theorem*,
arXiv:2112.14421.
-/

@[expose] public section

open Set

namespace TopComb.SparseKomiya

variable {ι : Type*} [Fintype ι] {m d : ℕ}

/-- **`(m, d)`-hungry players** (Section 1 of arXiv:2112.14421). The player `i` prefers the tuple
`T` of pieces, the piece `T t` of every cake `t`, in the divisions `x ∈ Pref i T`. In every division
each set of `n - d (m - 1)` players has a member who prefers a tuple of pieces of positive length,
and a tuple that is preferred in all divisions of a convergent sequence is preferred in the limit.
-/
structure IsHungry (Pref : ι → (Fin d → Fin m) → Set (Fin d → Fin m → ℝ)) : Prop where
  exists_mem : ∀ I : Finset ι, I.card = Fintype.card ι - d * (m - 1) →
    ∀ x : Fin d → Fin m → ℝ, IsDivision x → ∃ i ∈ I, ∃ T, x ∈ Pref i T ∧ ∀ t, 0 < x t (T t)
  isClosed : ∀ i T, IsClosed {x | IsDivision x ∧ x ∈ Pref i T}

/-- **Fair division of several cakes** (Theorem 1.10 of D. McGinnis and S. Zerbib, *A sparse
colorful polytopal KKM theorem*, arXiv:2112.14421). Let `n ≥ d (m - 1) + 1` players be
`(m, d)`-hungry, where `m ≥ 1` and `d ≥ 2`. Then there are a division `x` of the `d` cakes into `m`
intervals each, a set `M` of at least `m / (d - 1)` players, and tuples `T i` of pieces such that
every player `i ∈ M` prefers the tuple `T i` in the division `x` and the tuples of two players in
`M` have no piece in common. -/
theorem IsHungry.exists_division {Pref : ι → (Fin d → Fin m) → Set (Fin d → Fin m → ℝ)}
    (h : IsHungry Pref) (hm : 1 ≤ m) (hd : 2 ≤ d) (hn : d * (m - 1) + 1 ≤ Fintype.card ι) :
    ∃ (x : Fin d → Fin m → ℝ) (M : Finset ι) (T : ι → Fin d → Fin m), IsDivision x ∧
      (∀ i ∈ M, x ∈ Pref i (T i)) ∧ (M : Set ι).Pairwise (fun i i' => ∀ t, T i t ≠ T i' t) ∧
        (m : ℝ) / (d - 1) ≤ M.card := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let A : ι → (Fin d → Finset (Fin m)) → Set (Fin d → Fin m → ℝ) := fun i S =>
    {x | ∃ T : Fin d → Fin m, (IsDivision x ∧ x ∈ Pref i T) ∧ S = fun t => {T t}}
  have hA : ∀ i S, IsClosed (A i S) := fun i S => by
    simp only [A, ofPred_exists]
    exact isClosed_iUnion_of_finite fun T => (h.isClosed i T).inter isClosed_const
  obtain ⟨π, S, x, μ, hπ, -, hx, hxA, hμ, hbal⟩ := exists_injective_balanced (ι := ι)
    (R := Fin d) (J := Fin m) (by simpa using hn) (Or.inl hA) fun I hI x hx => by
      obtain ⟨i, hi, T, hT, hpos⟩ := h.exists_mem I (by simpa using hI) x hx
      exact ⟨i, hi, _, ⟨T, ⟨hx, hT⟩, rfl⟩, fun t => ⟨Finset.singleton_nonempty _, fun j hj => by
        rw [Finset.mem_singleton.1 hj]
        exact hpos t⟩⟩
  choose T hT hST using hxA
  obtain ⟨M, hM, hMc⟩ := exists_pairwise_forall_ne hd (T := T) hμ fun t j => by
    have := hbal t j
    simpa [hST, eq_comm] using this
  refine ⟨x, M.image π, Function.extend π T fun _ _ => Classical.arbitrary _, hx, fun i hi => ?_,
    ?_, by rwa [Finset.card_image_of_injective _ hπ]⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    rw [hπ.extend_apply]
    exact (hT a).2
  · intro i hi i' hi' hii'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi')
    simp only [hπ.extend_apply]
    exact hM ha hb fun hab => hii' (congrArg π hab)

end TopComb.SparseKomiya
