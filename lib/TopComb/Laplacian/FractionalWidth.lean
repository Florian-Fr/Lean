module

public import TopComb.Laplacian.FlagComplex

/-!
# Disjoint representatives and the fractional width of hypergraphs

A hypergraph on `γ` is a finite set `H` of finite subsets of `γ`. Its fractional width `w*(H)` is
the minimum of `∑_{E ∈ H} x E` over the functions `x ≥ 0` with `∑_{F ∈ H} x F |E ∩ F| ≥ 1` for all
`E ∈ H` (`fractionalWidth`).

`exists_disjoint_representatives`: if `w*(⋃_{i ∈ I} H i) > |I| - 1` for every nonempty set `I` of
indices, there are pairwise disjoint sets `r i ∈ H i`. This is a theorem of R. Aharoni, E. Berger,
R. Meshulam, *Eigenvalues and homology of flag complexes and vector representations of graphs*
(arXiv:math/0312482). It follows from their Hall type theorem `exists_colorful_independent` for the
graph of the pairs `(i, E)` with `E ∈ H i`, in which the pairs with intersecting sets are adjacent,
and for the characteristic vectors of the sets.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Laplacian

variable {γ : Type*} [DecidableEq γ]

/-- A nonnegative function `x` on the sets of `H` is a fractional cover if
`∑_{F ∈ H} x F |E ∩ F| ≥ 1` for all `E ∈ H`. -/
def IsFractionalCover (H : Finset (Finset γ)) (x : Finset γ → ℝ) : Prop :=
  (∀ E, 0 ≤ x E) ∧ ∀ E ∈ H, 1 ≤ ∑ F ∈ H, x F * #(E ∩ F)

/-- The fractional width of a hypergraph `H`: the infimum of `∑_{E ∈ H} x E` over the fractional
covers `x`. It is `0` if `H` contains the empty set, since `H` has no fractional cover in this
case. -/
def fractionalWidth (H : Finset (Finset γ)) : ℝ :=
  sInf {c | ∃ x, IsFractionalCover H x ∧ c = ∑ E ∈ H, x E}

theorem fractionalWidth_le {H : Finset (Finset γ)} {x : Finset γ → ℝ}
    (hx : IsFractionalCover H x) : fractionalWidth H ≤ ∑ E ∈ H, x E := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun E _ => hy.1 E

/-- **Disjoint representatives of hypergraphs** (Aharoni, Berger, Meshulam, arXiv:math/0312482): let
`H i` be finitely many hypergraphs with `w*(⋃_{i ∈ I} H i) > |I| - 1` for every nonempty set `I` of
indices. Then there are pairwise disjoint sets `r i ∈ H i`. -/
theorem exists_disjoint_representatives [Finite γ] {ι : Type*} [Finite ι]
    (H : ι → Finset (Finset γ))
    (hH : ∀ I : Finset ι, I.Nonempty → (#I : ℝ) - 1 < fractionalWidth (I.biUnion H)) :
    ∃ r : ι → Finset γ, (∀ i, r i ∈ H i) ∧ Pairwise (Function.onFun Disjoint r) := by
  classical
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite ι
  let V := {p : ι × Finset γ // p.2 ∈ H p.1}
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let G : SimpleGraph V :=
    { Adj := fun p q => p ≠ q ∧ ¬ Disjoint p.1.2 q.1.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let P : V → EuclideanSpace ℝ γ := fun p =>
    WithLp.toLp 2 fun v => if v ∈ p.1.2 then 1 else 0
  have hP : ∀ p q, inner ℝ (P p) (P q) = (#(p.1.2 ∩ q.1.2) : ℝ) := by
    intro p q
    simp only [P, PiLp.inner_apply]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ
      (p.1.2 ∩ q.1.2))]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_inter] at hv
      simp [hv.1, hv.2]
    · intro v _ hv
      rw [Finset.mem_inter, not_and_or] at hv
      rcases hv with hv | hv <;> simp [hv]
  have h0 : ∃ s : Finset V, G.IsIndepSet (s : Set V) ∧ #s = Fintype.card ι ∧
      s.image (fun p => p.1.1) = univ := by
    refine exists_colorful_independent G (fun p => p.1.1) (fun _ => P)
      (fun I => fractionalWidth (I.biUnion H))
      (fun I _ => ⟨fun p _ q _ hpq => ?_, fun p _ q _ => ?_⟩) (fun I _ x hx hcov => ?_) hH
    · rw [hP, Nat.one_le_cast, Nat.one_le_iff_ne_zero, Finset.card_ne_zero,
        ← Finset.not_disjoint_iff_nonempty_inter]
      exact hpq.2
    · rw [hP]; positivity
    · -- a dominating function on the pairs gives a fractional cover
      let y : Finset γ → ℝ := fun E =>
        ∑ p ∈ univ.filter (fun p : V => p.1.1 ∈ I), if p.1.2 = E then x p else 0
      have hy : ∀ g : Finset γ → ℝ, ∑ E ∈ I.biUnion H, y E * g E =
          ∑ p ∈ univ.filter (fun p : V => p.1.1 ∈ I), x p * g p.1.2 := by
        intro g
        simp only [y, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        have h1 : p.1.2 ∈ I.biUnion H :=
          Finset.mem_biUnion.2 ⟨p.1.1, (Finset.mem_filter.1 hp).2, p.2⟩
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq, ite_eq_left h1]
      have h1 : IsFractionalCover (I.biUnion H) y := by
        refine ⟨fun E => Finset.sum_nonneg fun p _ => ?_, fun E hE => ?_⟩
        · split_ifs
          · exact hx p
          · exact le_rfl
        · obtain ⟨i, hi, hE'⟩ := Finset.mem_biUnion.1 hE
          have h2 := hcov ⟨(i, E), hE'⟩ hi
          rw [hy fun F => (#(E ∩ F) : ℝ)]
          refine h2.trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
          rw [hP, Finset.inter_comm]
      refine (fractionalWidth_le h1).trans (le_of_eq ?_)
      have h2 := hy fun _ => 1
      simpa only [mul_one] using h2
  obtain ⟨s, hs, -, hs'⟩ := h0
  -- the representatives of the colors are pairwise disjoint
  have h1 : ∀ i, ∃ p ∈ s, p.1.1 = i := fun i =>
    Finset.mem_image.1 (hs' ▸ Finset.mem_univ i)
  choose p hp hpi using h1
  refine ⟨fun i => (p i).1.2, fun i => ?_, fun i j hij => ?_⟩
  · have h2 := (p i).2
    rwa [hpi i] at h2
  · have h2 : p i ≠ p j := fun h => hij (by rw [← hpi i, ← hpi j, h])
    by_contra h3
    exact hs (hp i) (hp j) h2 ⟨h2, h3⟩

end TopComb.Laplacian
