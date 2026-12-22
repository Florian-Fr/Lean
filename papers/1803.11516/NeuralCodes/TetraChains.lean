module

public import NeuralCodes.CellContraction

/-!
# Integral homology after attaching tetrahedra

Boundaries of the attached tetrahedra span the second homology of the original
complex exactly when they suffice to fill the remaining two-cycles. Independence
ensures that a three-cycle uses only original tetrahedra.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain Finsupp

/-- The boundaries indexed by `T` span the two-cycles modulo the boundaries in `S`
and have no nontrivial integral relation modulo these boundaries. -/
structure BoundaryBasis (S T : Set (Finset ℕ)) : Prop where
  span : ∀ z : Chains, supp ℤ S 3 z → bd ℤ z = 0 →
    ∃ u c : Chains, supp ℤ S 4 u ∧ supp ℤ T 4 c ∧ bd ℤ u + bd ℤ c = z
  independent : ∀ u c : Chains, supp ℤ S 4 u → supp ℤ T 4 c →
    bd ℤ u + bd ℤ c = 0 → c = 0

variable {S T : Set (Finset ℕ)} {n : ℕ} {x : Chains}

private theorem supp_union : supp ℤ (S ∪ T) n x ↔
    ∃ u c : Chains, supp ℤ S n u ∧ supp ℤ T n c ∧ u + c = x := by
  have e : faces (S ∪ T) n = faces S n ∪ faces T n := by
    ext t
    exact or_and_right
  unfold supp
  rw [e, supported_union, Submodule.mem_sup]
  exact ⟨fun ⟨u, hu, c, hc, h⟩ => ⟨u, c, hu, hc, h⟩,
    fun ⟨u, c, hu, hc, h⟩ => ⟨u, hu, c, hc, h⟩⟩

private theorem supp_left (h : supp ℤ S n x) : supp ℤ (S ∪ T) n x :=
  supported_mono (s := faces S n) (t := faces (S ∪ T) n)
    (fun _ hs => ⟨Or.inl hs.1, hs.2⟩) h

private theorem supp_original (ht : ∀ t ∈ T, t.card = 4) (hn : n ≠ 4)
    (h : supp ℤ (S ∪ T) n x) : supp ℤ S n x := by
  apply (supp_iff ℤ).2
  intro t htx
  obtain ⟨hs | hT, he⟩ := (supp_iff ℤ).1 h t htx
  · exact ⟨hs, he⟩
  · exact (hn (he.symm.trans (ht t hT))).elim

/-- Attaching tetrahedra along a basis of the second homology yields vanishing
integral homology in all positive degrees if it vanished outside degree two. -/
theorem attach_hZero (ht : ∀ t ∈ T, t.card = 4) (hb : BoundaryBasis S T)
    (h : ∀ j : ℕ, 1 ≤ j → j ≠ 2 → HZero ℤ S j) :
    ∀ j : ℕ, 1 ≤ j → HZero ℤ (S ∪ T) j := by
  intro j hj z hz hzero
  by_cases h₂ : j = 2
  · subst j
    obtain ⟨u, c, hu, hc, he⟩ := hb.span z (supp_original ht (by decide) hz) hzero
    exact ⟨u + c, supp_union.2 ⟨u, c, hu, hc, rfl⟩, by rw [map_add, he]⟩
  have hz' : supp ℤ S (j + 1) z := by
    by_cases h₃ : j = 3
    · subst j
      obtain ⟨u, c, hu, hc, rfl⟩ := supp_union.1 hz
      rw [map_add] at hzero
      rwa [hb.independent u c hu hc hzero, add_zero]
    exact supp_original ht (by omega) hz
  obtain ⟨y, hy, he⟩ := h j hj h₂ z hz' hzero
  exact ⟨y, supp_left hy, he⟩

/-- In dimension at most three, vanishing in degrees two and three after attaching
distinct additional tetrahedra implies the boundary basis criterion. -/
theorem boundaryBasis_of_hZero (hs : ∀ s ∈ S, s.card ≤ 4) (ht : ∀ t ∈ T, t.card = 4)
    (hd : Disjoint S T) (h₂ : HZero ℤ (S ∪ T) 2) (h₃ : HZero ℤ (S ∪ T) 3) :
    BoundaryBasis S T := by
  constructor
  · intro z hz hzero
    obtain ⟨y, hy, he⟩ := h₂ z (supp_left hz) hzero
    obtain ⟨u, c, hu, hc, rfl⟩ := supp_union.1 hy
    exact ⟨u, c, hu, hc, by rwa [← map_add]⟩
  · intro u c hu hc he
    obtain ⟨y, hy, hyz⟩ := h₃ (u + c) (supp_union.2 ⟨u, c, hu, hc, rfl⟩)
      (by rw [map_add, he])
    have h0 : y = 0 := by
      ext s
      by_contra hne
      obtain ⟨hm, hcard⟩ := (supp_iff ℤ).1 (supp_original ht (by decide) hy) s hne
      have := hs s hm
      omega
    rw [h0, map_zero] at hyz
    have hd' : Disjoint (faces S 4) (faces T 4) :=
      hd.mono (fun _ h => h.1) (fun _ h => h.1)
    refine Submodule.disjoint_def.mp (disjoint_supported_supported hd') c ?_ hc
    rw [eq_neg_of_add_eq_zero_right hyz.symm]
    exact (supported ℤ ℤ (faces S 4)).neg_mem hu

end NeuralCodes.Cells
