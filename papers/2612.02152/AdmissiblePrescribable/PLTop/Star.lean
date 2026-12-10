module

public import AdmissiblePrescribable.PL.Intersection

@[expose] public section

/-!
# Upper cones `K_{≥τ}` and the slot argument

For a face `τ` of `K`, [paper, §5 before Lemma 5.1 and §6 before Thm 6.1] writes
`K_{≥τ} = ⋃_{σ ⊇ τ} relint σ` and `K - τ = K ∖ K_{≥τ}`. Here `upCone τ` is the set of points of
`Δ_N` whose support contains `τ`, so `K_{≥τ} = |K| ∩ upCone τ`.

The proofs of Lemma 5.1 (Step 3) and Thm 6.1 (properties (b), (b')) rule out `r`-fold
coincidences by the same counting argument: two points of a coincidence on pairwise disjoint
faces have disjoint supports, so no two of them lie in a common cone `K_{≥τ}`, nor in a common
open face. `slot_injective` and `card_le_of_forall_mem_upCone` record this.

`disjoint_upCone_of_card` is the remark after [paper, Thm 6.1]: if every face of `K` has dimension
`≤ d - 2`, the cones over two disjoint faces of dimension `≥ ⌊d/2⌋` are disjoint.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ}

/-- The upper cone over `τ`: points of `Δ_N` whose support contains `τ`. On `|K|` this is
`K_{≥τ}` [paper, §5]. -/
def upCone (τ : Finset (Fin (N + 1))) : Set (Fin (N + 1) → ℝ) :=
  {x | x ∈ Simplex N ∧ τ ⊆ supp x}

theorem supp_nonempty_of_mem_simplex {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    (supp x).Nonempty := by
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra h
    push Not at h
    have := hx.2
    simp [h] at this
  exact ⟨v, by simp [supp, hv]⟩

theorem mem_upCone_of_mem_openFace {σ τ : Finset (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ openFace σ) : x ∈ upCone τ ↔ τ ⊆ σ := by
  obtain ⟨hxs, hxσ⟩ := hx
  exact ⟨fun h => hxσ ▸ h.2, fun h => ⟨hxs, hxσ ▸ h⟩⟩

theorem openFace_subset_upCone {σ τ : Finset (Fin (N + 1))} (h : τ ⊆ σ) :
    openFace σ ⊆ upCone τ := fun _ hx =>
  (mem_upCone_of_mem_openFace hx).2 h

theorem face_subset_space {K : Cx N} {σ : Finset (Fin (N + 1))} (hσ : σ ∈ K.faces) :
    face σ ⊆ K.space := fun _ hx =>
  ⟨hx.1.1, hx.1.2, K.down_closed σ hσ _ hx.2 (supp_nonempty_of_mem_simplex hx.1)⟩

theorem openFace_subset_face (σ : Finset (Fin (N + 1))) : openFace σ ⊆ face σ := fun _ hx =>
  ⟨hx.1, hx.2.subset⟩

/-- The points of a coincidence on pairwise disjoint faces have pairwise disjoint supports. -/
theorem disjoint_supp_of_mem_interPts {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f σ) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (supp (x i)) (supp (x j)) :=
  (hσ i j hij).mono (hx.1 i).2 (hx.1 j).2

/-- **Slot argument.** Assign to each point of a coincidence on pairwise disjoint faces a slot,
such that two points in the same slot have supports that meet. Then the assignment is
injective. -/
theorem slot_injective {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f σ) {ι : Type*} (slot : Fin r → ι)
    (h : ∀ k l, slot k = slot l → ¬ Disjoint (supp (x k)) (supp (x l))) :
    Function.Injective slot := by
  intro k l hkl
  by_contra hne
  exact h k l hkl (disjoint_supp_of_mem_interPts hσ hx hne)

/-- **Pigeonhole for cones.** If every point of a coincidence on pairwise disjoint faces lies in
one of the cones `upCone (τ j)`, `j ∈ S`, over nonempty faces, then `r ≤ #S`. -/
theorem card_le_of_forall_mem_upCone {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} (hσ : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ interPts f σ) {ι : Type*} (S : Finset ι)
    (τ : ι → Finset (Fin (N + 1))) (hτ : ∀ j ∈ S, (τ j).Nonempty)
    (h : ∀ k, ∃ j ∈ S, x k ∈ upCone (τ j)) : r ≤ #S := by
  choose j hjS hj using h
  have hinj : Function.Injective j := by
    refine slot_injective hσ hx j fun k l hkl hdisj => ?_
    obtain ⟨v, hv⟩ := hτ _ (hjS k)
    have hl := (hj l).2
    rw [← hkl] at hl
    exact Finset.disjoint_left.1 hdisj ((hj k).2 hv) (hl hv)
  calc r = #(univ : Finset (Fin r)) := by simp
    _ ≤ #S := card_le_card_of_injOn j (fun k _ => hjS k) hinj.injOn

/-- Cones over two faces with no common superface in `K` are disjoint on `|K|`. -/
theorem disjoint_upCone {K : Cx N} {σ τ : Finset (Fin (N + 1))}
    (h : ∀ ρ ∈ K.faces, ¬ σ ∪ τ ⊆ ρ) :
    Disjoint (K.space ∩ upCone σ) (K.space ∩ upCone τ) := by
  rw [Set.disjoint_left]
  rintro x ⟨hxK, hxσ⟩ ⟨-, hxτ⟩
  exact h (supp x) hxK.2.2 (union_subset hxσ.2 hxτ.2)

/-- If every face of `K` has fewer than `d` vertices, the cones `K_{≥σ}`, `K_{≥τ}` over disjoint
faces with `#σ + #τ ≥ d` are disjoint on `|K|`. (The paper's `⌊d/2⌋ ≤ d₁` gives this for any two
factors of a cell; without it, see `IsExactCell.disjoint_upCone` and
`IsCell.disjoint_upCone_of_codim_one`.) -/
theorem disjoint_upCone_of_card {K : Cx N} (hK : ∀ ρ ∈ K.faces, #ρ + 1 ≤ d)
    {σ τ : Finset (Fin (N + 1))} (hst : Disjoint σ τ) (hcard : d ≤ #σ + #τ) :
    Disjoint (K.space ∩ upCone σ) (K.space ∩ upCone τ) := by
  refine disjoint_upCone fun ρ hρ hsub => ?_
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hst] at h1
  have h2 := hK ρ hρ
  omega

end AdmissiblePrescribable

end
