module

public import TopComb.Index.RealFiberGenus

@[expose] public section

/-!
# Closed split covers and genus

A closed split cover is specified by its positive halves; their translates by the involution
are the negative halves. On a normal space, this definition agrees with the open-slice genus
and with nonvanishing odd coordinates. This supplies the genus convention of Lemma 3 in
M. Ullrich, arXiv:2610.33781.
-/

noncomputable section
open Set Topology

namespace TopComb.Z2

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- A cover by `k` closed split sets, specified by their positive halves. -/
def ClosedSplitCoverLE (k : ℕ) : Prop :=
  ∃ A : Fin k → Set X, (∀ i, IsClosed (A i)) ∧
    (∀ i x, x ∈ A i → (-1 : ℤˣ) • x ∉ A i) ∧
    ∀ x, ∃ i, x ∈ A i ∨ (-1 : ℤˣ) • x ∈ A i

/-- A closed split cover extends to an open-slice cover in a normal space. -/
theorem ClosedSplitCoverLE.genusLE [NormalSpace X] [ContinuousConstSMul ℤˣ X]
    {k : ℕ} (h : ClosedSplitCoverLE (X := X) k) : GenusLE X k := by
  classical
  obtain ⟨A, hAc, hAd, hcov⟩ := h
  have sep (i : Fin k) := normal_separation (hAc i)
    ((hAc i).preimage (continuous_const_smul (-1 : ℤˣ)))
    (disjoint_left.mpr fun x hx hn => hAd i x hx hn)
  choose U V hU hV hAU hAV hUV using sep
  refine ⟨fun i => U i ∩ (fun x : X => (-1 : ℤˣ) • x) ⁻¹' V i,
    fun i => (hU i).inter ((hV i).preimage (continuous_const_smul _)),
    fun i x hx hnx => ?_, fun x => ?_⟩
  · have hxV : x ∈ V i := by simpa only [mem_preimage, neg_one_smul_neg_one_smul] using hnx.2
    exact disjoint_left.mp (hUV i) hx.1 hxV
  · obtain ⟨i, hx | hx⟩ := hcov x
    · refine ⟨i, Or.inl ⟨hAU i hx, hAV i ?_⟩⟩
      simpa only [mem_preimage, neg_one_smul_neg_one_smul] using hx
    · refine ⟨i, Or.inr ⟨hAU i hx, hAV i ?_⟩⟩
      simpa only [mem_preimage, neg_one_smul_neg_one_smul] using hx

/-- Nonvanishing odd coordinates give a closed split cover by maximum-coordinate regions. -/
theorem OddCoordinates.closedSplitCoverLE {k : ℕ} (h : OddCoordinates (X := X) k) :
    ClosedSplitCoverLE (X := X) k := by
  classical
  obtain ⟨f, ho, hn⟩ := h
  let A : Fin k → Set X := fun i => {x | ∀ j, |f j x| ≤ f i x}
  have hAc (i : Fin k) : IsClosed (A i) := by
    have hA : A i = ⋂ j, {x | |f j x| ≤ f i x} := by ext x; simp [A]
    rw [hA]
    exact isClosed_iInter fun j => isClosed_le (f j).continuous.abs (f i).continuous
  refine ⟨A, hAc, fun i x hx hnx => ?_, fun x => ?_⟩
  · obtain ⟨j, hj⟩ := hn x
    have h₁ := hx j
    have h₂ := hnx j
    rw [ho, ho, abs_neg] at h₂
    have := abs_pos.mpr hj
    linarith
  · obtain ⟨j, hj⟩ := hn x
    let _ : Nonempty (Fin k) := ⟨j⟩
    obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |f i x|)
      Finset.univ_nonempty
    have hmax' (l : Fin k) : |f l x| ≤ |f i x| := hmax l (Finset.mem_univ _)
    by_cases hi : 0 ≤ f i x
    · exact ⟨i, Or.inl (by intro l; simpa only [abs_of_nonneg hi] using hmax' l)⟩
    · refine ⟨i, Or.inr (fun l => ?_)⟩
      rw [ho, ho, abs_neg]
      simpa only [abs_of_neg (lt_of_not_ge hi)] using hmax' l

/-- **Lemma 3.** Closed split covers and nonvanishing odd coordinates give the same genus. -/
theorem closedSplitCoverLE_iff_oddCoordinates [NormalSpace X] [ContinuousConstSMul ℤˣ X]
    {k : ℕ} : ClosedSplitCoverLE (X := X) k ↔ OddCoordinates (X := X) k :=
  ⟨fun h => genusLE_iff_oddCoordinates.mp h.genusLE, OddCoordinates.closedSplitCoverLE⟩

/-- The closed split genus of the paper is the open-slice genus of the library. -/
theorem closedSplitCoverLE_iff_genusLE [NormalSpace X] [ContinuousConstSMul ℤˣ X]
    {k : ℕ} : ClosedSplitCoverLE (X := X) k ↔ GenusLE X k :=
  closedSplitCoverLE_iff_oddCoordinates.trans genusLE_iff_oddCoordinates.symm

end TopComb.Z2
