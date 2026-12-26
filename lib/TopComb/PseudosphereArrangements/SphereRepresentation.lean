module

public import TopComb.PseudosphereArrangements.Arrangements
public import TopComb.PseudosphereArrangements.Representation

/-!
# Oriented matroids as arrangements of pseudospheres in the sphere

An oriented matroid is simple if it has no circuit with fewer than three elements. In terms of
covectors this means that there are no loops and no parallel elements
(`OrientedMatroid.three_le_ncard_iff`).

## Main results

* `exists_pseudosphereArrangement`: every simple oriented matroid of rank `n + 1` on a finite set is
  the oriented matroid of an essential arrangement of pseudospheres in the unit sphere of `ℝ^{n+1}`.
* `exists_pseudosphereArrangement_iso`: the same for the oriented matroids `(E, *, 𝒞)`.
* `PseudosphereArrangement.side_injective`: different elements `(i, u)` give different closed sides.
* `PseudosphereArrangement.three_le_ncard`: the oriented matroid of an arrangement is simple.

This is a part of the topological representation theorem of J. Folkman and J. Lawrence, *Oriented
matroids*, J. Combin. Theory Ser. B 25 (1978), 199–236.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb

open SignVector

namespace OrientedMatroid

variable {I : Type*} [Finite I] {M : OrientedMatroid I}

/-- An oriented matroid has no circuit with fewer than three elements if and only if it has no loops
and no parallel elements. -/
theorem three_le_ncard_iff : (∀ S, M.toMatroid.IsCircuit S → 3 ≤ S.ncard) ↔
    (∀ i, ∃ X ∈ M.covectors, X i ≠ 0) ∧ M.IsSimple := by
  constructor
  · intro h
    constructor
    · intro i
      by_contra! hcon
      have h1 := h {i} (Matroid.singleton_isCircuit.2 (isLoop_toMatroid_iff.2 hcon))
      rw [ncard_singleton] at h1
      omega
    · intro i j hij
      by_contra! hcon
      have h1 : j ∈ M.toMatroid.closure {i} :=
        mem_closure_toMatroid.2 fun X hX h => hcon X hX (h i rfl)
      obtain ⟨C, hC, hC', -⟩ := Matroid.exists_isCircuit_of_mem_closure h1 fun h => hij h.symm
      have h2 := h C hC'
      have h3 := (ncard_le_ncard hC).trans (ncard_insert_le j {i})
      rw [ncard_singleton] at h3
      omega
  · rintro ⟨h1, h2⟩ S hS
    by_contra! hcon
    obtain ⟨j, hj⟩ := hS.nonempty
    have h3 := hS.mem_closure_sdiff_singleton_of_mem hj
    have h4 := ncard_sdiff_singleton_add_one hj
    rcases (S \ {j}).eq_empty_or_nonempty with h5 | ⟨i, hi⟩
    · rw [h5] at h3
      obtain ⟨X, hX, hXj⟩ := h1 j
      exact hXj (mem_closure_toMatroid.1 h3 X hX (by simp))
    · have h5 : S \ {j} = {i} := (eq_of_subset_of_ncard_le (singleton_subset_iff.2 hi) (by
        rw [ncard_singleton]; omega)).symm
      rw [h5] at h3
      obtain ⟨X, hX, hXi, hXj⟩ := h2 (fun h => hi.2 h : i ≠ j)
      exact hXj (mem_closure_toMatroid.1 h3 X hX fun f hf => by rw [mem_singleton_iff.1 hf, hXi])

end OrientedMatroid

namespace PseudosphereArrangements

/-- **Representation theorem, existence, for covectors.** Every oriented matroid of rank `n + 1` on
a finite set without loops and parallel elements is the oriented matroid of an essential arrangement
of pseudospheres in the unit sphere of `ℝ^{n+1}`. -/
theorem exists_pseudosphereArrangement {I : Type*} [Finite I] (M : OrientedMatroid I) {n : ℕ}
    (hr : M.rank = n + 1) (h0 : ∀ i, ∃ X ∈ M.covectors, X i ≠ 0) (hM : M.IsSimple) :
    ∃ 𝒜 : PseudosphereArrangement I (UnitSphere n), 𝒜.IsEssential ∧ 𝒜.toOrientedMatroid = M := by
  obtain ⟨σ, h1, -, h2⟩ := exists_isArrangement M hr.le
  have h3 : ∀ X ∈ M.covectors, X ≠ 0 → ∃ x, σ x = X := fun X hX hX0 =>
    (h2 X).2 ⟨hX, fun _ => hX0⟩
  let 𝒜 := PseudosphereArrangement.ofSign σ h1 (fun i => by
      obtain ⟨X, hX, hXi⟩ := h0 i
      obtain ⟨x, rfl⟩ := h3 X hX fun h => hXi (by rw [h, Pi.zero_apply])
      exact ⟨x, hXi⟩) (fun i j hij => by
      by_contra hne
      obtain ⟨X, hX, hXi, hXj⟩ := hM hne
      obtain ⟨x, rfl⟩ := h3 X hX fun h => hXj (by rw [h, Pi.zero_apply])
      exact hXj ((Set.ext_iff.1 hij x).1 hXi))
  have hsign : 𝒜.sign = σ := PseudosphereArrangement.sign_ofSign _ _ _ _
  have h4 : 𝒜.toOrientedMatroid = M := by
    ext X
    rw [𝒜.mem_covectors, hsign]
    constructor
    · rintro (rfl | hX)
      · exact M.zero_mem
      · exact ((h2 X).1 hX).1
    · exact fun hX => or_iff_not_imp_left.2 fun h => h3 X hX h
  exact ⟨𝒜, 𝒜.isEssential_of_rank (h4 ▸ hr), h4⟩

/-- **Representation theorem, existence.** Every oriented matroid `(E, *, 𝒞)` of rank `n + 1` on a
finite set, without circuits with fewer than three elements, is isomorphic to the oriented matroid
of an essential arrangement of pseudospheres in the unit sphere of `ℝ^{n+1}`. The index set of the
arrangement is the set of the pairs `{x, x*}`. -/
theorem exists_pseudosphereArrangement_iso {E : Type*} [Finite E] (O : InvolutionOrientedMatroid E)
    {n : ℕ} (hr : O.rank = n + 1) (hO : ∀ C ∈ O.circuits, 3 ≤ C.ncard) :
    ∃ 𝒜 : PseudosphereArrangement O.Pair (UnitSphere n), 𝒜.IsEssential ∧
      Nonempty (O.Iso 𝒜.toInvolution) := by
  have h1 : ∀ S, O.toOrientedMatroid.toMatroid.IsCircuit S → 3 ≤ S.ncard := by
    intro S hS
    obtain ⟨C, hC, rfl⟩ := O.isCircuit_underlying_iff.1 hS
    refine (hO C hC).trans_eq (InjOn.ncard_image fun x hx y hy hxy => ?_).symm
    refine (O.pair_eq_iff.1 hxy).elim (fun h => h.symm) fun h => ?_
    exact absurd (O.inter_star C hC) (Nonempty.ne_empty ⟨y, hy, x, hx, h.symm⟩)
  obtain ⟨h2, h3⟩ := OrientedMatroid.three_le_ncard_iff.1 h1
  obtain ⟨𝒜, h4, h5⟩ := exists_pseudosphereArrangement O.toOrientedMatroid hr h2 h3
  refine ⟨𝒜, h4, ?_⟩
  rw [PseudosphereArrangement.toInvolution, h5]
  exact O.nonempty_iso_signed

/-- The closed sides of the pseudospheres of an arrangement are different from each other. -/
theorem PseudosphereArrangement.side_injective {I X : Type*} [Finite I] [TopologicalSpace X]
    (𝒜 : PseudosphereArrangement I X) : Function.Injective fun p : I × ℤˣ => 𝒜.side p.1 p.2 := by
  -- a sign vector and its negative
  have hneg : ∀ (x : X) (i : I) (u : ℤˣ), 𝒜.sign x i ≠ 0 → (𝒜.sign x i = SignType.sign (u : ℤ) ∨
      ∃ y, (∀ j, 𝒜.sign y j = -𝒜.sign x j) ∧ 𝒜.sign y i = SignType.sign (u : ℤ)) := by
    intro x i u hx
    refine or_iff_not_imp_left.2 fun h1 => ?_
    have h2 := 𝒜.toOrientedMatroid.neg_mem (𝒜.mem_covectors.2 (Or.inr ⟨x, rfl⟩))
    rw [𝒜.mem_covectors] at h2
    obtain ⟨y, hy⟩ := h2.resolve_left fun h => hx (aux₁ _ (congrFun h i))
    exact ⟨y, congrFun hy, (congrFun hy i).trans (aux₂ (𝒜.sign x i) u hx h1)⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  have h' : ∀ x, (𝒜.sign x i = 0 ∨ 𝒜.sign x i = SignType.sign (u : ℤ)) ↔
      (𝒜.sign x j = 0 ∨ 𝒜.sign x j = SignType.sign (v : ℤ)) := fun x => by
    rw [← 𝒜.mem_side, ← 𝒜.mem_side]
    exact Set.ext_iff.1 h x
  have hij : i = j := by
    by_contra hij
    obtain ⟨W, hW, hWi, hWj⟩ := 𝒜.isSimple_toOrientedMatroid hij
    obtain ⟨x, rfl⟩ := (𝒜.mem_covectors.1 hW).resolve_left fun h => hWj (by rw [h, Pi.zero_apply])
    rcases hneg x j (-v) hWj with h1 | ⟨y, hy, h1⟩
    · exact aux₃ v _ h1 ((h' x).1 (Or.inl hWi))
    · exact aux₃ v _ h1 ((h' y).1 (Or.inl (by rw [hy, hWi]; rfl)))
  subst hij
  refine Prod.ext rfl ?_
  obtain ⟨x, hx⟩ := 𝒜.exists_sign_ne_zero i
  rcases hneg x i u hx with h1 | ⟨y, -, h1⟩
  · exact aux₄ u v _ h1 ((h' x).1 (Or.inr h1))
  · exact aux₄ u v _ h1 ((h' y).1 (Or.inr h1))
where
  aux₁ : ∀ a : SignType, -a = 0 → a = 0 := by decide
  aux₂ : ∀ (a : SignType) (u : ℤˣ), a ≠ 0 → a ≠ SignType.sign (u : ℤ) →
    -a = SignType.sign (u : ℤ) := by decide
  aux₃ : ∀ (v : ℤˣ) (a : SignType), a = SignType.sign ((-v : ℤˣ) : ℤ) →
    ¬(a = 0 ∨ a = SignType.sign (v : ℤ)) := by decide
  aux₄ : ∀ (u v : ℤˣ) (a : SignType), a = SignType.sign (u : ℤ) →
    (a = 0 ∨ a = SignType.sign (v : ℤ)) → u = v := by decide

/-- The oriented matroid of an arrangement of pseudospheres has no circuit with fewer than three
elements. -/
theorem PseudosphereArrangement.three_le_ncard {I X : Type*} [Finite I] [TopologicalSpace X]
    (𝒜 : PseudosphereArrangement I X) (C : Set (I × ℤˣ)) (hC : C ∈ 𝒜.toInvolution.circuits) :
    3 ≤ C.ncard := by
  have h1 := OrientedMatroid.three_le_ncard_iff.2 ⟨fun i => by
    obtain ⟨x, hx⟩ := 𝒜.exists_sign_ne_zero i
    exact ⟨_, 𝒜.mem_covectors.2 (Or.inr ⟨x, rfl⟩), hx⟩, 𝒜.isSimple_toOrientedMatroid⟩
  obtain ⟨Y, hY, rfl⟩ := hC
  have h2 := h1 _ (OrientedMatroid.isCircuit_toMatroid_iff.2 ⟨Y, hY, rfl⟩)
  refine h2.trans ((ncard_le_ncard ?_).trans
    (ncard_image_le (s := InvolutionOrientedMatroid.graphSet Y) (f := Prod.fst)))
  intro i hi
  obtain ⟨u, hu⟩ := aux _ hi
  exact ⟨(i, u), hu, rfl⟩
where
  aux : ∀ a : SignType, a ≠ 0 → ∃ u : ℤˣ, a = SignType.sign (u : ℤ) := by decide

end PseudosphereArrangements

end TopComb
