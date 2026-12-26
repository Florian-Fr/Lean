module

public import TopComb.Evasive.Decomposable
public import TopComb.Simplicial.SimpleHomotopy

/-!
# Collapses of facets, and shellability

Let `K` be a pure simplicial complex of dimension `d`, and let `σ` be a face of dimension `k` that
is contained in exactly one face `τ` of dimension `d`. The removal of all faces between `σ` and `τ`
is a `(k, d)`-collapse. For `σ ≠ τ` it does not change the homotopy type; for `σ = τ` it is the
removal of an open facet. The complexes that can be reduced to a single simplex of dimension `d` by
such steps are the shellable complexes: the steps in the opposite order build the complex from its
facets, and `σ` is the restriction of the facet `τ` in the shelling.

See Section 11.2 of A. Björner, *Topological methods*, Handbook of Combinatorics (1995).

* `TopComb.ComplexClasses.IsFacetCollapse`: the `(k, d)`-collapses;
* `TopComb.ComplexClasses.IsFacetCollapse.collapsesTo`,
  `TopComb.ComplexClasses.IsFacetCollapse.nonempty_homotopyEquiv`: for `k < d` a `(k, d)`-collapse
  is a sequence of elementary collapses, and a homotopy equivalence;
* `TopComb.ComplexClasses.isShellable_iff_reflTransGen`: a complex with at least one face is
  shellable if and only if a sequence of `(k, d)`-collapses reduces it to a simplex.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti
open scoped ContinuousMap

namespace TopComb.ComplexClasses

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {d k : ℕ}

/-- **`(k, d)`-collapses.** The complex `K` is pure of dimension `d`, the face `σ` of dimension `k`
is contained in exactly one face `τ` of dimension `d`, and `L` consists of the faces of `K` that are
not between `σ` and `τ`. -/
def IsFacetCollapse (d k : ℕ) (K L : PreAbstractSimplicialComplex ι) : Prop :=
  K.IsPure d ∧ ∃ σ ∈ K, ∃ τ ∈ K, σ.card = k + 1 ∧ τ.card = d + 1 ∧ σ ⊆ τ ∧
    (∀ ρ ∈ K, ρ.card = d + 1 → σ ⊆ ρ → ρ = τ) ∧ ∀ γ, γ ∈ L ↔ γ ∈ K ∧ ¬ (σ ⊆ γ ∧ γ ⊆ τ)

/-- In a pure complex the faces between `σ` and `τ` are all faces that contain `σ`. -/
theorem IsFacetCollapse.exists_eq_deletion (h : IsFacetCollapse d k K L) :
    ∃ σ ∈ K, ∃ τ ∈ K, σ.card = k + 1 ∧ τ.card = d + 1 ∧ σ ⊆ τ ∧ (∀ ρ ∈ K, σ ⊆ ρ → ρ ⊆ τ) ∧
      L = deletion K σ := by
  obtain ⟨hpure, σ, hσ, τ, hτ, hσk, hτd, hστ, huniq, hL⟩ := h
  have hall : ∀ ρ ∈ K, σ ⊆ ρ → ρ ⊆ τ := fun ρ hρ hσρ => by
    obtain ⟨μ, hμ, hρμ, hμd⟩ := hpure.exists_coface hρ
    exact huniq μ hμ hμd (hσρ.trans hρμ) ▸ hρμ
  refine ⟨σ, hσ, τ, hτ, hσk, hτd, hστ, hall, SetLike.ext fun γ => ?_⟩
  rw [hL, mem_deletion]
  exact and_congr_right fun hγ => not_congr ⟨fun h => h.1, fun h => ⟨h, hall γ hγ h⟩⟩

theorem IsFacetCollapse.le (h : IsFacetCollapse d k K L) : L ≤ K := by
  obtain ⟨-, σ, -, τ, -, -, -, -, -, hL⟩ := h
  exact fun γ hγ => ((hL γ).1 hγ).1

/-- The face `σ` has at most the dimension of the facet `τ`. -/
theorem IsFacetCollapse.dimension_le (h : IsFacetCollapse d k K L) : k ≤ d := by
  obtain ⟨-, σ, -, τ, -, hσk, hτd, hστ, -⟩ := h
  have := card_le_card hστ
  omega

/-- For `k < d` a `(k, d)`-collapse is a finite sequence of elementary collapses. -/
theorem IsFacetCollapse.collapsesTo (h : IsFacetCollapse d k K L) (hk : k < d) :
    CollapsesTo K L := by
  classical
  obtain ⟨σ, hσ, τ, hτ, hσk, hτd, hστ, hall, rfl⟩ := h.exists_eq_deletion
  refine collapsesTo_deletion_of_forall_subset (K.isRelLowerSet_faces hσ).1 hτ
    (hστ.ssubset_of_ne ?_) hall
  rintro rfl
  omega

/-- For `k < d` a `(k, d)`-collapse does not change the homotopy type. -/
theorem IsFacetCollapse.nonempty_homotopyEquiv (h : IsFacetCollapse d k K L) (hk : k < d) :
    Nonempty (Nerve.Poly L ≃ₕ Nerve.Poly K) := by
  classical
  exact (nonempty_homotopyEquiv_of_collapsesTo (h.collapsesTo hk)).map (·.symm)

/-- If a `(k, d)`-collapse of `K` is shellable, then `K` is shellable. -/
theorem IsFacetCollapse.isShellable (h : IsFacetCollapse d k K L) (hL : L.IsShellable d) :
    K.IsShellable d := by
  classical
  obtain ⟨σ, hσ, τ, hτ, hσk, hτd, hστ, hall, rfl⟩ := h.exists_eq_deletion
  have hK : K = deletion K σ ⊔ simplex τ := by
    refine SetLike.ext fun γ => ⟨fun hγ => ?_, ?_⟩
    · by_cases h : σ ⊆ γ
      · exact Or.inr (mem_simplex.2 ⟨(K.isRelLowerSet_faces hγ).1, hall γ hγ h⟩)
      · exact Or.inl (mem_deletion.2 ⟨hγ, h⟩)
    · rintro (hγ | hγ)
      · exact (mem_deletion.1 hγ).1
      · exact (K.isRelLowerSet_faces hτ).2 (mem_simplex.1 hγ).2 (mem_simplex.1 hγ).1
  have herase : ∀ x ∈ σ, (τ.erase x).Nonempty → τ.erase x ∈ deletion K σ := fun x hx hne =>
    mem_deletion.2 ⟨(K.isRelLowerSet_faces hτ).2 (erase_subset _ _) hne,
      fun h => notMem_erase x τ (h hx)⟩
  rw [hK]
  refine isShellable_sup_simplex hL hτd (fun _ => ?_) fun γ hγ hγτ => ?_
  · obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
    exact ⟨x, hστ hx, (τ.erase x).eq_empty_or_nonempty.imp id (herase x hx)⟩
  · obtain ⟨hγK, hσγ⟩ := mem_deletion.1 hγ
    obtain ⟨x, hx, hxγ⟩ := not_subset.1 hσγ
    have hsub : γ ⊆ τ.erase x := subset_erase.2 ⟨hγτ, hxγ⟩
    exact ⟨x, hστ hx, hsub, herase x hx ((K.isRelLowerSet_faces hγK).1.mono hsub)⟩

/-- **Shellability in terms of collapses.** A complex with at least one face is shellable of
dimension `d` if and only if it can be reduced to a single simplex of dimension `d` by a finite
sequence of `(k, d)`-collapses with `0 ≤ k ≤ d`. -/
theorem isShellable_iff_reflTransGen : K.IsShellable d ∧ K ≠ ⊥ ↔ ∃ V : Finset ι, V.card = d + 1 ∧
    Relation.ReflTransGen (fun A B => ∃ k ≤ d, IsFacetCollapse d k A B) K (simplex V) := by
  classical
  constructor
  · rintro ⟨hK, hne⟩
    have key : K = ⊥ ∨ ∃ V : Finset ι, V.card = d + 1 ∧
        Relation.ReflTransGen (fun A B => ∃ k ≤ d, IsFacetCollapse d k A B) K (simplex V) := by
      clear hne
      refine IsShellable.induction (motive := fun K => K = ⊥ ∨ ∃ V : Finset ι, V.card = d + 1 ∧
        Relation.ReflTransGen (fun A B => ∃ k ≤ d, IsFacetCollapse d k A B) K (simplex V))
        (Or.inl rfl) (fun K s hK ih hs hne hK' => Or.inr ?_) hK
      rcases ih with rfl | ⟨V, hV, hKV⟩
      · exact ⟨s, hs, by rw [bot_sup_eq]⟩
      have hK₀ : K ≠ ⊥ := by
        rintro rfl
        rcases hKV.cases_head with h | ⟨L, ⟨k, -, h⟩, -⟩
        · have hV' : V ∈ simplex V := mem_simplex.2 ⟨card_pos.1 (by omega), Subset.rfl⟩
          rw [← h] at hV'
          exact hV'
        · obtain ⟨-, σ, hσ, -⟩ := h
          exact hσ
      refine ⟨V, hV, .head ?_ hKV⟩
      have hsne : s.Nonempty := card_pos.1 (by omega)
      -- the restriction of the new facet
      set σ := s.filter fun x => s.erase x = ∅ ∨ s.erase x ∈ K with hσdef
      have hσs : σ ⊆ s := filter_subset _ _
      have hσne : σ.Nonempty := by
        obtain ⟨x, hx, h⟩ := hne hK₀
        exact ⟨x, mem_filter.2 ⟨hx, h⟩⟩
      have hσK : ∀ γ ∈ K, ¬ (σ ⊆ γ ∧ γ ⊆ s) := by
        rintro γ hγ ⟨hσγ, hγs⟩
        obtain ⟨x, hx, hsub, h⟩ := hK' γ hγ hγs
        exact notMem_erase x s (hsub (hσγ (mem_filter.2 ⟨hx, Or.inr h⟩)))
      have hσ : σ ∈ K ⊔ simplex s := Or.inr (mem_simplex.2 ⟨hσne, hσs⟩)
      have hsmem : s ∈ K ⊔ simplex s := Or.inr (mem_simplex.2 ⟨hsne, Subset.rfl⟩)
      have hcard : σ.card ≤ d + 1 := hs ▸ card_le_card hσs
      have hpos := card_pos.2 hσne
      have hpure : (K ⊔ simplex s).IsPure d :=
        (isShellable_sup_simplex hK hs hne hK').isPure
      refine ⟨σ.card - 1, by omega, hpure, σ, hσ, s, hsmem, by omega, hs, hσs, ?_, fun γ => ?_⟩
      · rintro ρ (hρ | hρ) hρd hσρ
        · exact absurd ⟨Subset.rfl, hσs⟩ (hσK σ ((K.isRelLowerSet_faces hρ).2 hσρ hσne))
        · exact eq_of_subset_of_card_le (mem_simplex.1 hρ).2 (by omega)
      · constructor
        · exact fun hγ => ⟨Or.inl hγ, hσK γ hγ⟩
        · rintro ⟨hγ | hγ, h⟩
          · exact hγ
          · obtain ⟨hγne, hγs⟩ := mem_simplex.1 hγ
            have : ¬ σ ⊆ γ := fun h' => h ⟨h', hγs⟩
            obtain ⟨x, hx, hxγ⟩ := not_subset.1 this
            have hsub : γ ⊆ s.erase x := subset_erase.2 ⟨hγs, hxγ⟩
            rcases (mem_filter.1 hx).2 with he | he
            · rw [he, subset_empty] at hsub
              exact absurd hsub hγne.ne_empty
            · exact (K.isRelLowerSet_faces he).2 hsub hγne
    exact key.resolve_left hne
  · rintro ⟨V, hV, h⟩
    refine ⟨?_, ?_⟩
    · induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact (isVertexDecomposable_simplex V).isShellable (isPure_simplex hV)
      | head h _ ih =>
        obtain ⟨k, -, h⟩ := h
        exact h.isShellable ih
    · rcases h.cases_head with rfl | ⟨L, ⟨k, -, h⟩, -⟩
      · intro h
        have hV' : V ∈ simplex V := mem_simplex.2 ⟨card_pos.1 (by omega), Subset.rfl⟩
        rw [h] at hV'
        exact hV'
      · rintro rfl
        obtain ⟨-, σ, hσ, -⟩ := h
        exact hσ

end TopComb.ComplexClasses
