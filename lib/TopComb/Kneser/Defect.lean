module

public import TopComb.Kneser.Sarkaria
public import TopComb.Kneser.Stable

/-!
# Topological colorability defect

The lower bound of arXiv:1710.09434 for the chromatic number of `KG^r(F)` by the topological
`r`-colorability defect `tcd^r(F)`.

For a family `F` of subsets of `[n]`, `tcd^r(F)` is the largest value of `N + 1 - (r - 1)(d + 1)`
over complexes on `N + 1 ≥ n` vertices whose minimal nonfaces are the minimal members of `F` (the
complex `Cx.ofMissing` of `F`, with the additional vertices free) and continuous maps of their
realizations to `ℝ^d` without `r` pairwise disjoint faces whose images meet. Such a maximum need
not exist for every `r`, so the statements here are in terms of witnesses: `TcdWitness r F w`
says that `w ≤ N + 1 - (r - 1)(d + 1)` for one such complex and map.

* `liftFamily h F`: the family `F` on `Fin n`, as a family on `Fin M` for `n ≤ M`.
* `TcdWitness r F w`: a complex and map as above witnessing `w ≤ tcd^r(F)`.
* `familyColorable_minNonfaces_avoid`: a coloring of a family `S` colors the minimal nonfaces of
  `L.avoid G` in `L` if every face of `L` containing a member of `G` contains a member of `S`.
* `not_familyColorable_of_tcdWitness`: Theorem 4.6 of arXiv:1710.09434,
  `χ(KG^r(F)) ≥ ⌈tcd^r(F) / (r - 1)⌉` for prime powers `r`, in colorability form.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {r n : ℕ}

/-- The family `F` on `Fin n`, as a family on `Fin M` for `n ≤ M` (the first `n` vertices). -/
def liftFamily {M : ℕ} (h : n ≤ M) (F : Set (Finset (Fin n))) : Set (Finset (Fin M)) :=
  (fun σ => σ.map (Fin.castLEEmb h)) '' F

/-- `w ≤ tcd^r(F)`, witnessed by a complex and a map (arXiv:1710.09434): the complex on `N + 1 ≥ n`
vertices whose minimal nonfaces are the minimal members of `F`, and a map to `ℝ^d`, continuous on
its realization, without `r` pairwise disjoint faces whose images meet, where
`w + (r - 1)(d + 1) ≤ N + 1`. -/
def TcdWitness (r : ℕ) (F : Set (Finset (Fin n))) (w : ℕ) : Prop :=
  ∃ (N d : ℕ) (h : n ≤ N + 1) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ),
    w + (r - 1) * (d + 1) ≤ N + 1 ∧
    ContinuousOn f (Cx.ofMissing (liftFamily h F)).space ∧
    ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ (Cx.ofMissing (liftFamily h F)).faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet f σ

/-- A witness for `w` is one for every smaller value. -/
theorem TcdWitness.mono {F : Set (Finset (Fin n))} {w w' : ℕ} (h : TcdWitness r F w)
    (hw : w' ≤ w) : TcdWitness r F w' := by
  obtain ⟨N, d, hn, f, hw', hf, hno⟩ := h
  exact ⟨N, d, hn, f, by omega, hf, hno⟩

/-- A witness for a family is one for every larger family, whose complex has fewer faces. -/
theorem TcdWitness.of_subset {F G : Set (Finset (Fin n))} {w : ℕ} (h : TcdWitness r F w)
    (hFG : F ⊆ G) : TcdWitness r G w := by
  obtain ⟨N, d, hn, f, hw, hf, hno⟩ := h
  have hsub : (Cx.ofMissing (liftFamily hn G)).faces ⊆ (Cx.ofMissing (liftFamily hn F)).faces :=
    Cx.avoid_antitone (Cx.full N) (Set.image_mono hFG)
  exact ⟨N, d, hn, f, hw, hf.mono (Cx.space_mono hsub),
    fun σ hσ hd => hno σ (fun i => hsub (hσ i)) hd⟩

/-- A coloring of a family `S` colors the generalized Kneser hypergraph of `L.avoid G` inside `L`
when every face of `L` containing a member of `G` contains a member of `S`: each minimal nonface
takes the color of a member of `S` inside it. -/
theorem familyColorable_minNonfaces_avoid {N c : ℕ} {L : Cx N}
    {G S : Set (Finset (Fin (N + 1)))} (hS : FamilyColorable r c S)
    (hGS : ∀ σ ∈ L.faces, ∀ τ ∈ G, τ ⊆ σ → ∃ υ ∈ S, υ ⊆ σ) :
    KGColorable r c (L.avoid G) L := by
  apply hS.of_forall_exists_subset
  intro σ hσ
  have hnot : ∃ τ ∈ G, τ ⊆ σ := by
    by_contra h
    push Not at h
    exact hσ.2.1 ⟨hσ.1, fun τ hτ => h τ hτ⟩
  obtain ⟨τ, hτ, hτσ⟩ := hnot
  exact hGS σ hσ.1 τ hτ hτσ

/-- The members of the family lifted to `M ≥ n` vertices are the images of the members of the
family under the inclusion `Fin n ↪ Fin M`. -/
theorem mem_liftFamily {M : ℕ} (h : n ≤ M) {F : Set (Finset (Fin n))}
    {τ : Finset (Fin M)} : τ ∈ liftFamily h F ↔ ∃ υ ∈ F, υ.map (Fin.castLEEmb h) = τ :=
  Iff.rfl

/-- Lifting a family to the same number of vertices does not change it. -/
theorem liftFamily_refl (F : Set (Finset (Fin n))) : liftFamily (le_refl n) F = F := by
  have he : Fin.castLEEmb (le_refl n) = Function.Embedding.refl _ := by
    ext i
    rfl
  simp [liftFamily, he]

/-- **Theorem 4.6 of arXiv:1710.09434** in colorability form: for a prime power `r` and a witness
`w ≤ tcd^r(F)`, `KG^r(F)` has no proper coloring with `c` colors when `(r - 1) c < w`. -/
theorem not_familyColorable_of_tcdWitness (hpp : IsPrimePow r) {F : Set (Finset (Fin n))}
    {w c : ℕ} (h : TcdWitness r F w) (hc : (r - 1) * c < w) : ¬ FamilyColorable r c F := by
  obtain ⟨N, d, hn, f, hw, hf, hno⟩ := h
  intro hcol
  have hr : 2 ≤ r := hpp.two_le
  have hN : (r - 1) * (d + 1) ≤ N := by omega
  have hkg : KGColorable r c (Cx.ofMissing (liftFamily hn F)) (Cx.full N) :=
    familyColorable_minNonfaces_avoid (hcol.map (Fin.castLEEmb hn))
      (fun σ _ τ hτ hτσ => ⟨τ, hτ, hτσ⟩)
  apply not_kgColorable_of_noCoincidence hpp hN _ f hf hno
  apply hkg.mono_colors
  have hpos : 0 < r - 1 := by omega
  have h1 : (r - 1) * (c + d + 1) ≤ N := by
    have e : (r - 1) * (c + d + 1) = (r - 1) * c + (r - 1) * (d + 1) := by ring
    omega
  have h2 : c + d + 1 ≤ N / (r - 1) :=
    (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact h1)
  omega

end TopComb
