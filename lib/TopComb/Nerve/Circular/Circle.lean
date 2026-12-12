module

public import TopComb.Nerve.Circular.Basic

/-!
# The circle regime of `N(n, k)`

For `1 ≤ k < n/2`, `N(n, k) ≃ S¹` (the regime "Circle" after Definition 3.2 of arXiv:1410.4336).
The paper derives it from the Nerve Theorem. Here the facets are split into two runs of consecutive
arcs, `[0, k], …, [k - 1, 2k - 1]` and `[k, 2k], …, [n - 1, n - 1 + k]`. Each run is contractible
(`TopComb.Nerve.Circular.contractibleSpace_run`), and since `2k < n` they meet in the two disjoint
simplices on `{k, …, 2k - 1}` and `{0, …, k - 1}`. Lemma 3.4 of arXiv:1410.4336 (stable form)
gives `N(n, k) ≈ Σ(two simplices) ≈ Σ S⁰`, the boundary of the square.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap

namespace TopComb.Nerve

theorem simplex_mono' {ι : Type*} {A B : Finset ι} (h : A ⊆ B) : simplex A ≤ simplex B :=
  fun _ hs => mem_simplex.2 ⟨(mem_simplex.1 hs).1, (mem_simplex.1 hs).2.trans h⟩

/-- Two disjoint simplices are stably two points. -/
theorem stablyEquiv_two_simplices {ι : Type} [DecidableEq ι] {A B : Finset ι} {u v : ι}
    (hu : u ∈ A) (hv : v ∈ B) (hAB : Disjoint A B) :
    StablyEquiv (simplex {u} ⊔ simplex {v}) (simplex A ⊔ simplex B) := by
  have hvA : v ∉ A := fun h => Finset.disjoint_left.1 hAB h hv
  have e₁ : (simplex {u} ⊔ simplex {v}) ⊓ simplex A = simplex {u} := by
    refine le_antisymm ?_ (le_inf (le_sup_left) (simplex_mono' (Finset.singleton_subset_iff.2 hu)))
    rintro s ⟨hs | hs, hsA⟩
    · exact hs
    · change s ∈ simplex {v} at hs
      change s ∈ simplex A at hsA
      rw [mem_simplex] at hs hsA
      obtain ⟨x, hx⟩ := hs.1
      have := Finset.mem_singleton.1 (hs.2 hx)
      subst this
      exact absurd (hsA.2 hx) hvA
  have e₂ : (simplex A ⊔ simplex {v}) ⊓ simplex B = simplex {v} := by
    refine le_antisymm ?_ (le_inf (le_sup_right) (simplex_mono' (Finset.singleton_subset_iff.2 hv)))
    rintro s ⟨hs | hs, hsB⟩
    · change s ∈ simplex A at hs
      change s ∈ simplex B at hsB
      rw [mem_simplex] at hs hsB
      obtain ⟨x, hx⟩ := hs.1
      exact absurd (hsB.2 hx) (Finset.disjoint_left.1 hAB (hs.2 hx))
    · exact hs
  have : ContractibleSpace (Poly (simplex A)) := contractibleSpace_simplex ⟨u, hu⟩
  have : ContractibleSpace (Poly (simplex B)) := contractibleSpace_simplex ⟨v, hv⟩
  have : ContractibleSpace (Poly ((simplex {u} ⊔ simplex {v}) ⊓ simplex A)) := by
    rw [e₁]; exact contractibleSpace_simplex (Finset.singleton_nonempty u)
  have : ContractibleSpace (Poly ((simplex A ⊔ simplex {v}) ⊓ simplex B)) := by
    rw [e₂]; exact contractibleSpace_simplex (Finset.singleton_nonempty v)
  have h₁ := stablyEquiv_sup (simplex {u} ⊔ simplex {v}) (simplex A)
  have h₂ := stablyEquiv_sup (simplex A ⊔ simplex {v}) (simplex B)
  rw [sup_right_comm, sup_eq_right.2 (simplex_mono' (Finset.singleton_subset_iff.2 hu))] at h₁
  rw [sup_right_comm, sup_eq_left.2 (le_sup_of_le_right
    (simplex_mono' (Finset.singleton_subset_iff.2 hv)))] at h₂
  exact h₁.trans h₂

namespace Circular

open Fin.NatCast

variable {n k : ℕ} [NeZero n]

theorem val_natCast_of_lt {j : ℕ} (h : j < n) : ((j : Fin n)).val = j := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt h]

/-- **The circle regime**: for `1 ≤ k < n/2`, `N(n, k)` is stably the boundary of the square. -/
theorem stablyEquiv_nerveComplex_crossBoundary_two (h₁ : 1 ≤ k) (h₂ : 2 * k < n) :
    StablyEquiv (nervePre n k) (crossBoundary 2) := by
  classical
  let c : Fin n := (k : Fin n)
  have hc : c.val = k := val_natCast_of_lt (by omega)
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = run n (k - 1) k := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂'⟩ : ∃ K, K = (run n (n - k - 1) k).map (Equiv.addRight c).toEmbedding :=
    ⟨_, rfl⟩
  have : ContractibleSpace (Poly K₁) := hK₁ ▸ contractibleSpace_run h₁ (by omega)
  have : ContractibleSpace (Poly (run n (n - k - 1) k)) := contractibleSpace_run h₁ (by omega)
  have : ContractibleSpace (Poly K₂) := hK₂' ▸
    (relabelHomeomorph (run n (n - k - 1) k) (Equiv.addRight c).toEmbedding).symm.contractibleSpace
  have hK₂ : K₂ = generated {A | ∃ j ≤ n - k - 1, A = cyclicInterval n ((j : Fin n) + c) k} := by
    rw [hK₂', run, map_generated]
    congr 1
    ext A
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, cyclicInterval_map_addRight _ _ _⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, ⟨j, hj, rfl⟩, cyclicInterval_map_addRight _ _ _⟩
  -- the generators of the second run, in coordinates
  have hval : ∀ j, j ≤ n - k - 1 → ((j : Fin n) + c).val = j + k := by
    intro j hj
    rw [Fin.val_add, val_natCast_of_lt (by omega), hc, Nat.mod_eq_of_lt (by omega)]
  have hcov : K₁ ⊔ K₂ = nervePre n k := by
    rw [hK₂, hK₁, run, ← generated_union, nervePre_eq]
    congr 1
    ext A
    constructor
    · rintro (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) <;> exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases Nat.lt_or_ge i.val k with h | h
      · exact Or.inl ⟨i.val, by omega, by rw [Fin.cast_val_eq_self]⟩
      · refine Or.inr ⟨i.val - k, by omega, ?_⟩
        congr 1
        apply Fin.ext
        rw [hval _ (by omega)]
        omega
  let A : Finset (Fin n) := Finset.univ.filter fun x => k ≤ x.val ∧ x.val ≤ 2 * k - 1
  let B : Finset (Fin n) := Finset.univ.filter fun x => x.val ≤ k - 1
  have hinf : K₁ ⊓ K₂ = simplex A ⊔ simplex B := by
    refine SetLike.ext fun s => ?_
    rw [hK₂, hK₁, mem_inf]
    change _ ↔ s ∈ simplex A ∨ s ∈ simplex B
    rw [run]
    simp only [mem_generated, mem_simplex]
    constructor
    · rintro ⟨⟨hne, _, ⟨j, hj, rfl⟩, hs₁⟩, -, _, ⟨j', hj', rfl⟩, hs₂⟩
      by_contra hcon
      simp only [not_or, not_and] at hcon
      obtain ⟨x, hxs, hxA⟩ := Finset.not_subset.1 (hcon.1 hne)
      obtain ⟨y, hys, hyB⟩ := Finset.not_subset.1 (hcon.2 hne)
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hyB
      have hx₁ := (mem_cyclicInterval_natCast_iff (by omega)).1 (hs₁ hxs)
      have hy₁ := (mem_cyclicInterval_natCast_iff (by omega)).1 (hs₁ hys)
      have hx₂ := (mem_cyclicInterval_iff (by omega)).1 (hs₂ hxs)
      have hy₂ := (mem_cyclicInterval_iff (by omega)).1 (hs₂ hys)
      rw [hval _ hj'] at hx₂ hy₂
      have := x.isLt
      have := y.isLt
      omega
    · rintro (⟨hne, hs⟩ | ⟨hne, hs⟩)
      · refine ⟨⟨hne, _, ⟨k - 1, le_rfl, rfl⟩, fun x hx => ?_⟩, hne, _, ⟨0, by omega, rfl⟩,
          fun x hx => ?_⟩
        · have := hs hx
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact (mem_cyclicInterval_natCast_iff (by omega)).2 (by omega)
        · have := hs hx
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
          rw [mem_cyclicInterval_iff (by omega), hval 0 (by omega)]
          omega
      · refine ⟨⟨hne, _, ⟨0, by omega, rfl⟩, fun x hx => ?_⟩, hne, _,
          ⟨n - k - 1, le_rfl, rfl⟩, fun x hx => ?_⟩
        · have := hs hx
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact (mem_cyclicInterval_natCast_iff (by omega)).2 (by omega)
        · have := hs hx
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at this
          rw [mem_cyclicInterval_iff (by omega), hval _ le_rfl]
          omega
  have huA : c ∈ A := by simp [A, hc]; omega
  have hvB : (0 : Fin n) ∈ B := by simp [B]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    omega
  have h3 := stablyEquiv_suspension_inf hcov
  rw [hinf] at h3
  refine h3.trans ((stablyEquiv_two_simplices huA hvB hAB).symm.suspension.trans ?_)
  exact (StablyEquiv.suspension (stablyEquiv_two_points (by
    intro h; rw [← Fin.val_eq_val, hc] at h; simp at h; omega))).trans
    (stablyEquiv_crossBoundary_succ 1)

/-- **The circle regime** (after Definition 3.2 of arXiv:1410.4336): for `1 ≤ k < n/2`,
`N(n, k) ≃ S¹`. -/
theorem nonempty_homotopyEquiv_nerveComplex_circle (h₁ : 1 ≤ k) (h₂ : 2 * k < n) :
    Nonempty (Realization (nerveComplex n k) ≃ₕ Examples.Sphere 1) := by
  obtain ⟨e⟩ := (stablyEquiv_nerveComplex_crossBoundary_two (n := n) h₁ h₂).nonempty_homotopyEquiv
  obtain ⟨f⟩ := nonempty_homeomorph_crossBoundary 1
  exact ⟨(realizationHomeomorph _).toHomotopyEquiv.trans (e.trans f.toHomotopyEquiv)⟩

end Circular

end TopComb.Nerve
