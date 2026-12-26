module

public import TopComb.Evasive.Decomposable
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import PaperLib.Order.Interval.ShellablePoset
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarShelling
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing

/-!
# Shellable pseudomanifolds are balls or spheres

A theorem of Danaraj and Klee: let `K` be a shellable complex of dimension `d ≥ 1` in which every
face with `d` vertices is contained in at most two facets. Then `K` is a combinatorial `d`-sphere if
every such face is contained in exactly two facets, and a combinatorial `d`-ball otherwise.

* `TopComb.isCombinatorialBall_or_isCombinatorialSphere_of_isShellable`: `K` is a ball or a sphere.
* `TopComb.isCombinatorialBall_of_isShellable`: if some face with `d` vertices is contained in only
  one facet, then `K` is a ball. For the other case see
  `PreAbstractSimplicialComplex.IsShellable.isCombinatorialSphere_of_isClosedWeakPseudomanifold`.

The facets are attached in the order of the shelling. If a facet is attached along a proper nonempty
part of its boundary, a ball remains a ball. If a facet is attached along its whole boundary, the
result is a sphere, and since `K` is strongly connected, it is all of `K`.

## References

* G. Danaraj, V. Klee, *Shellings of spheres and polytopes*, Duke Math. J. 41 (1974), 443–451.
-/

public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} [DecidableEq ι] {d : ℕ} {K : PreAbstractSimplicialComplex ι}

omit [DecidableEq ι] in
private theorem mem_iSup_iff {α : Sort*} (P : α → PreAbstractSimplicialComplex ι)
    {σ : Finset ι} : σ ∈ ⨆ i, P i ↔ ∃ i, σ ∈ P i := by
  change σ ∈ ⋃ K ∈ Set.range P, K.faces ↔ ∃ i, σ ∈ P i
  rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨P i, ⟨i, rfl⟩, hi⟩⟩

omit [DecidableEq ι] in
private theorem mem_biSup_iff {κ : Type*} {R : Finset κ} {f : κ → PreAbstractSimplicialComplex ι}
    {σ : Finset ι} : σ ∈ ⨆ x ∈ R, f x ↔ ∃ x ∈ R, σ ∈ f x := by
  simp only [mem_iSup_iff, exists_prop]

/-- One step of the shelling: a simplex `s` is attached to a ball `K`. -/
private theorem isCombinatorialBall_or_isCombinatorialSphere_step {s : Finset ι}
    {L : PreAbstractSimplicialComplex ι} (hd : 1 ≤ d) (hL : L.IsPseudomanifold d)
    (hK : IsCombinatorialBall K d) (hs : s.card = d + 1) (hsK : s ∉ K) (hKL : K ⊔ simplex s ≤ L)
    (hne : ∃ x ∈ s, s.erase x ∈ K)
    (hK' : ∀ σ ∈ K, σ ⊆ s → ∃ x ∈ s, σ ⊆ s.erase x ∧ s.erase x ∈ K) :
    IsCombinatorialBall (K ⊔ simplex s) d ∨
      K ⊔ simplex s = L ∧ IsCombinatorialSphere (K ⊔ simplex s) d := by
  classical
  have hcard (x : ι) (hx : x ∈ s) : (s.erase x).card = d := by rw [card_erase_of_mem hx, hs]; rfl
  have hsne : s.Nonempty := card_pos.1 (by omega)
  have hrne (x : ι) (hx : x ∈ s) : (s.erase x).Nonempty := card_pos.1 (by rw [hcard x hx]; omega)
  set R := s.filter fun x => s.erase x ∈ K with hR
  have hinter : K ⊓ simplex s = ⨆ x ∈ R, simplex (s.erase x) := by
    refine SetLike.ext fun σ => ?_
    rw [PreAbstractSimplicialComplex.mem_inf, mem_biSup_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨hσ, h₂⟩ := mem_simplex.1 h₂
      obtain ⟨x, hx, h₃, h₄⟩ := hK' σ h₁ h₂
      exact ⟨x, mem_filter.2 ⟨hx, h₄⟩, mem_simplex.2 ⟨hσ, h₃⟩⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨hσ, h⟩ := mem_simplex.1 h
      exact ⟨(K.isRelLowerSet_faces (mem_filter.1 hx).2).2 h hσ,
        mem_simplex.2 ⟨hσ, h.trans (erase_subset _ _)⟩⟩
  have hbdry : K ⊓ simplex s ≤ K.pseudomanifoldBoundary d := by
    rw [hinter]
    refine iSup₂_le fun x hx σ hσ => ?_
    obtain ⟨hσ, hsub⟩ := mem_simplex.1 hσ
    obtain ⟨hxs, hxK⟩ := mem_filter.1 hx
    have hridge : K.IsRidge d (s.erase x) := isRidge_iff.2 ⟨hxK, hcard x hxs⟩
    refine mem_pseudomanifoldBoundary_iff.2 ⟨hσ, _, ?_, hsub⟩
    refine ((IsCombinatorialBall.isWeakPseudomanifold
      hK).isBoundaryRidge_or_isInteriorRidge hridge).resolve_right fun h => ?_
    have h₂ := (isWeakPseudomanifold_iff.1 hL.isWeakPseudomanifold).2
      (isRidge_iff.2 ⟨hKL (Or.inl hxK), hcard x hxs⟩ : L.IsRidge d (s.erase x))
    have hsub' : insert s (K.incidentFacets d (s.erase x)) ⊆ L.incidentFacets d (s.erase x) := by
      rintro τ (rfl | hτ)
      · exact mem_incidentFacets_iff.2 ⟨hKL (Or.inr (mem_simplex.2 ⟨hsne, Subset.rfl⟩)),
          erase_subset _ _, hs⟩
      · obtain ⟨h₁, h₂, h₃⟩ := mem_incidentFacets_iff.1 hτ
        exact mem_incidentFacets_iff.2 ⟨hKL (Or.inl h₁), h₂, h₃⟩
    have h₃ := (Set.encard_le_encard hsub').trans h₂
    rw [Set.encard_insert_of_notMem fun h => hsK (mem_incidentFacets_iff.1 h).1,
      (isInteriorRidge_iff.1 h).2] at h₃
    exact absurd h₃ (by decide)
  have hR1 : 1 ≤ R.card := card_pos.2 (hne.imp fun x hx => mem_filter.2 hx)
  by_cases hRs : R = s
  · right
    have hRK (x : ι) (hx : x ∈ s) : s.erase x ∈ K := (mem_filter.1 (hRs.symm ▸ hx : x ∈ R)).2
    have h₁ : K ⊓ simplex s = simplexBoundary s := by
      refine SetLike.ext fun σ => ?_
      rw [PreAbstractSimplicialComplex.mem_inf, mem_simplex, mem_simplexBoundary]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₂, h₃.ssubset_of_ne fun h => hsK (h ▸ h₁)⟩
      · rintro ⟨h₁, h₂⟩
        obtain ⟨x, hx, hxσ⟩ := exists_of_ssubset h₂
        exact ⟨(K.isRelLowerSet_faces (hRK x hx)).2 (subset_erase.2 ⟨h₂.subset, hxσ⟩) h₁, h₁,
          h₂.subset⟩
    have h₂ : K ⊓ simplex s = K.pseudomanifoldBoundary d :=
      eq_of_le_of_isCombinatorialSphere (n := d - 1) hbdry
        (h₁ ▸ isCombinatorialSphere_simplexBoundary (by omega))
        (IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hK hd)
    have h₃ := IsCombinatorialSphere.of_sup_isCombinatorialBall hd hK
      (isCombinatorialBall_simplex hs) h₂ (h₁.trans (pseudomanifoldBoundary_simplex hd hs).symm)
    refine ⟨?_, h₃⟩
    refine eq_of_le_of_isClosedWeakPseudomanifold_of_isPseudomanifold hd hKL (fun h => ?_)
      h₃.isClosedWeakPseudomanifold hL
    exact (h ▸ Or.inr (mem_simplex.2 ⟨hsne, Subset.rfl⟩) :
      s ∈ (⊥ : PreAbstractSimplicialComplex ι))
  · left
    have hRk : R.card < s.card := card_lt_card ((filter_subset _ _).ssubset_of_ne hRs)
    exact hK.sup_simplex_of_inter_eq_biUnion_erase hd hs hsK (filter_subset _ _) hR1
      (by rw [← hR]; omega)
      hinter hbdry

/-- **A shellable pseudomanifold is a ball or a sphere.** This is a theorem of G. Danaraj and
V. Klee, *Shellings of spheres and polytopes* (1974). -/
theorem isCombinatorialBall_or_isCombinatorialSphere_of_isShellable (hd : 1 ≤ d) (hne : K ≠ ⊥)
    (hK : K.IsShellable d) (hK' : K.IsWeakPseudomanifold d) :
    IsCombinatorialBall K d ∨ IsCombinatorialSphere K d := by
  have key : ∀ L : PreAbstractSimplicialComplex ι, K ≤ L → L.IsPseudomanifold d → K ≠ ⊥ →
      IsCombinatorialBall K d ∨ K = L ∧ IsCombinatorialSphere K d := by
    clear hK' hne
    refine IsShellable.induction (motive := fun K => ∀ L : PreAbstractSimplicialComplex ι, K ≤ L →
      L.IsPseudomanifold d → K ≠ ⊥ → IsCombinatorialBall K d ∨ K = L ∧ IsCombinatorialSphere K d)
      (fun _ _ _ h => absurd rfl h) (fun K s _ ih hs hne hK' L hKL hL _ => ?_) hK
    have hsne : s.Nonempty := card_pos.1 (by omega)
    by_cases hsK : s ∈ K
    · have h : K ⊔ simplex s = K := sup_eq_left.2 fun σ hσ =>
        (K.isRelLowerSet_faces hsK).2 (mem_simplex.1 hσ).2 (mem_simplex.1 hσ).1
      rw [h] at hKL ⊢
      exact ih L hKL hL fun h => (h ▸ hsK : s ∈ (⊥ : PreAbstractSimplicialComplex ι))
    by_cases hK0 : K = ⊥
    · rw [hK0, bot_sup_eq]
      exact Or.inl (isCombinatorialBall_simplex hs)
    rcases ih L (le_sup_left.trans hKL) hL hK0 with h | ⟨rfl, -⟩
    · refine isCombinatorialBall_or_isCombinatorialSphere_step hd hL h hs hsK hKL ?_ hK'
      obtain ⟨x, hx, h | h⟩ := hne hK0
      · have := congrArg card h
        rw [card_erase_of_mem hx, hs, card_empty] at this
        omega
      · exact ⟨x, hx, h⟩
    · exact absurd (hKL (Or.inr (mem_simplex.2 ⟨hsne, Subset.rfl⟩))) hsK
  exact (key K le_rfl (hK.isPseudomanifold_of_isWeakPseudomanifold hK') hne).imp_right And.right

/-- **A shellable pseudomanifold with boundary is a ball.** This is a theorem of G. Danaraj and
V. Klee, *Shellings of spheres and polytopes* (1974). -/
theorem isCombinatorialBall_of_isShellable (hd : 1 ≤ d) (hK : K.IsShellable d)
    (hK' : K.IsWeakPseudomanifold d) {ρ : Finset ι} (hρ : K.IsBoundaryRidge d ρ) :
    IsCombinatorialBall K d := by
  refine (isCombinatorialBall_or_isCombinatorialSphere_of_isShellable hd (fun h => ?_) hK
    hK').resolve_right fun h => ?_
  · exact (h ▸ (isRidge_iff.1 (isBoundaryRidge_iff.1 hρ).1).1 :
      ρ ∈ (⊥ : PreAbstractSimplicialComplex ι))
  · exact pseudomanifoldBoundary_eq_bot_iff.1
      (isClosedWeakPseudomanifold_iff.1 h.isClosedWeakPseudomanifold).2 ρ hρ

end TopComb
