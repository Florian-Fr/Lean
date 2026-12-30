module

public import TopComb.Simplicial.OrientedChains
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # Cone filling avoiding a family of distinguished ridges

The actual oriented set-indexed boundary satisfies the cone identity. If a
cycle is supported away from designated ridges of the same cardinality, and
the cone apex lies in none of those ridges, all cone facets avoid them.
For every such facet, removing at most one vertex per designated ridge
produces an induced vertex set still containing the facet, but no designated
ridge. These combinatorial chain facts are the deterministic interface for
conditional exterior filling in the torsion counterexample.
-/

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.RandomGraph

variable {α : Type*} [LinearOrder α] {R : Type*} [CommRing R]

/-- A cone on a cycle supported away from designated ridges fills the cycle
and has no designated ridge in any of its supporting facets. -/
theorem exists_exterior_cone (d : ℕ) (S : Finset (Finset α))
    (ξ : Finset α →₀ R) (u : α)
    (hS : ∀ s ∈ S, s.card = d)
    (hu : ∀ s ∈ S, u ∉ s)
    (hξ : ∀ s ∈ ξ.support, s.card = d ∧ s ∉ S)
    (hz : bd R ξ = 0) :
    ∃ b : Finset α →₀ R, bd R b = ξ ∧ b.support.card ≤ ξ.support.card ∧ ∀ θ ∈ b.support,
      θ.card = d+1 ∧ ∀ s ∈ S, ¬ s ⊆ θ := by
  classical
  refine ⟨cone R u ξ, ?_, ?_, ?_⟩
  · rw [bd_cone_eq, hz, map_zero, sub_zero]
  · have hsub : (cone R u ξ).support ⊆ ξ.support.image (insert u) := by
      intro θ hθ
      obtain ⟨r,hr,_,hθr⟩ := exists_of_cone_apply_ne_zero R (Finsupp.mem_support_iff.mp hθ)
      exact Finset.mem_image.mpr ⟨r,Finsupp.mem_support_iff.mpr hr,hθr.symm⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · intro θ hθ
    obtain ⟨r,hr,hur,rfl⟩ := exists_of_cone_apply_ne_zero R (Finsupp.mem_support_iff.mp hθ)
    obtain ⟨hrcard,hrS⟩ := hξ r (Finsupp.mem_support_iff.mpr hr)
    refine ⟨by rw [Finset.card_insert_of_notMem hur, hrcard], ?_⟩
    intro s hs hsub
    have hsR : s ⊆ r := by
      intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with hxu | hxr
      · exact (hu s hs (hxu ▸ hx)).elim
      · exact hxr
    have heq : s = r := Finset.eq_of_subset_of_card_le hsR (by rw [hS s hs, hrcard])
    exact hrS (heq ▸ hs)

variable [Fintype α]

/-- A face avoiding all designated ridges lies in a vertex subset avoiding
them, formed by deleting at most one vertex per ridge. -/
theorem exists_clean_induced_vertices (S : Finset (Finset α)) (θ : Finset α)
    (hθ : ∀ s ∈ S, ¬ s ⊆ θ) :
    ∃ W : Finset α, θ ⊆ W ∧ (∀ s ∈ S, ¬ s ⊆ W) ∧
      (Finset.univ \ W).card ≤ S.card := by
  classical
  have hchoice : ∀ s : {s // s ∈ S}, ∃ x ∈ s.1, x ∉ θ := by
    intro s
    by_contra! h
    apply hθ s.1 s.2
    exact fun x hx => h x hx
  choose f hfmem hfnot using hchoice
  let D : Finset α := S.attach.image f
  let W := Finset.univ \ D
  have hDθ : ∀ x ∈ D, x ∉ θ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s,hs,rfl⟩
    exact hfnot s
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => hDθ x h hx⟩
  · intro s hs hsub
    let i : {s // s ∈ S} := ⟨s,hs⟩
    have hiD : f i ∈ D := Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hsub (hfmem i))).2 hiD
  · have h : (Finset.univ \ W) = D := by ext x; simp [W]
    rw [h]
    exact (Finset.card_image_le).trans_eq (Finset.card_attach)

/-- The cone boundary and all its clean induced vertex supports. -/
theorem exists_exterior_cone_clean (d : ℕ) (S : Finset (Finset α))
    (ξ : Finset α →₀ R) (u : α)
    (hS : ∀ s ∈ S, s.card = d) (hu : ∀ s ∈ S, u ∉ s)
    (hξ : ∀ s ∈ ξ.support, s.card = d ∧ s ∉ S) (hz : bd R ξ = 0) :
    ∃ b : Finset α →₀ R, bd R b = ξ ∧ b.support.card ≤ ξ.support.card ∧ ∀ θ ∈ b.support,
      θ.card = d+1 ∧ ∃ W : Finset α, θ ⊆ W ∧
        (∀ s ∈ S, ¬ s ⊆ W) ∧ (Finset.univ \ W).card ≤ S.card := by
  obtain ⟨b,hb,hcard,hb'⟩ := exists_exterior_cone d S ξ u hS hu hξ hz
  exact ⟨b,hb,hcard,fun θ hθ => ⟨(hb' θ hθ).1,exists_clean_induced_vertices S θ (hb' θ hθ).2⟩⟩

end TopComb.RandomGraph
