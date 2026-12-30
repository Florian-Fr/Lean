module

public import TopComb.StellarMoves.Preservation
public import TopComb.ShellableCount.Basic
public import PaperLib.Order.Interval.ShellablePoset
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Relabel

/-!
# Padding a family of shellable spheres

Stellar subdivisions of facets through a fixed vertex preserve every
test for membership on the original vertices away from that vertex.
This permits a common label set and an arbitrary sufficiently large
number of vertices.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace TopComb.NSWSpheres

variable {D N : ℕ} {K : PreAbstractSimplicialComplex ℕ} {p : ℕ}

/-- The old vertices and their induced subcomplex away from a specified vertex. -/
def Preserves (K L : PreAbstractSimplicialComplex ℕ) (p : ℕ) : Prop :=
  (∀ v, {v} ∈ K → {v} ∈ L) ∧
  ∀ σ, p ∉ σ → (∀ v ∈ σ, {v} ∈ K) → (σ ∈ L ↔ σ ∈ K)

theorem Preserves.refl (K : PreAbstractSimplicialComplex ℕ) (p : ℕ) : Preserves K K p :=
  ⟨fun _ h => h, fun _ _ _ => Iff.rfl⟩

theorem Preserves.trans {L M : PreAbstractSimplicialComplex ℕ}
    (h : Preserves K L p) (g : Preserves L M p) : Preserves K M p :=
  ⟨fun v hv => g.1 _ (h.1 v hv), fun σ hp hs =>
    (g.2 σ hp (fun v hv => h.1 v (hs v hv))).trans (h.2 σ hp hs)⟩

theorem extend_labels (hd : 1 ≤ D) (hs : K.IsShellable D) (ht : K.IsCombinatorialSphere D)
    (hp : {p} ∈ K) (hb : ∀ v, {v} ∈ K → v < N) (s : Finset ℕ) (h : ∀ i ∈ s, i < N) :
    ∃ L : PreAbstractSimplicialComplex ℕ, L.IsShellable D ∧ L.IsCombinatorialSphere D ∧
      (∀ v, {v} ∈ L → v < N) ∧ Preserves K L p ∧ ∀ i ∈ s, {i} ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K, hs, ht, hb, .refl _ _, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨L, hL, hS, hr, he, hv⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    by_cases ha : {a} ∈ L
    · exact ⟨L, hL, hS, hr, he, by simpa [ha] using hv⟩
    obtain ⟨σ, hσ, hpσ, hc⟩ := isPure_iff.mp hL.isPure _ (he.1 p hp)
    have hh : ∀ v, {v} ∈ L.stellarSubdivision σ a ↔ v = a ∨ {v} ∈ L := by
      intro v
      by_cases heq : v = a
      · simp [heq, singleton_mem_stellarSubdivision_iff, hσ]
      have hn : ¬ σ ⊆ {v} := fun h => by have := card_le_card h; rw [card_singleton] at this; omega
      rw [mem_stellarSubdivision_iff_of_notMem (by simp [Ne.symm heq])]
      simp [heq, hn]
    refine ⟨L.stellarSubdivision σ a, StellarMoves.isShellable_stellarSubdivision hL
      (L.isRelLowerSet_faces hσ).1 ha, hS.stellarSubdivision hσ ha, ?_, he.trans ?_, ?_⟩
    · intro v hh'
      exact ((hh v).mp hh').elim (fun e => e.symm ▸ h _ (mem_insert_self _ _)) (hr v)
    · refine ⟨fun v g => (hh v).mpr (.inr g), fun T hn hg => ?_⟩
      have hx : a ∉ T := fun h => ha (hg _ h)
      have hno : ¬ σ ⊆ T := fun h => hn (h (singleton_subset_iff.mp hpσ))
      rw [mem_stellarSubdivision_iff_of_notMem hx, and_iff_left hno]
    intro i hi
    exact (hh i).mpr ((mem_insert.mp hi).imp_right (hv i))

theorem pad (hd : 1 ≤ D) (hs : K.IsShellable D) (ht : K.IsCombinatorialSphere D)
    (hp : {p} ∈ K) (hb : ∀ v, {v} ∈ K → v < N) :
    ∃ L ∈ ShellableCount.spheres D N, Preserves K L p := by
  obtain ⟨L, hl, hc, hm, he, hr⟩ := extend_labels hd hs ht hp hb (range N)
    fun _ h => mem_range.mp h
  exact ⟨L, ⟨hl, hc, fun i => ⟨hm i, fun h => hr i (mem_range.mpr h)⟩⟩, he⟩

variable {α : Type} [DecidableEq α] [Countable α]

theorem bounded_embedding (s : Finset α) (h : s.card ≤ N) :
    ∃ f : α → ℕ, Function.Injective f ∧ ∀ v ∈ s, f v < N := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat α
  let e := Fintype.equivFin s
  let f (x : α) := if hx : x ∈ s then (e ⟨x, hx⟩).val else N + g x
  have hb (v) (hv : v ∈ s) : f v < N := by
    unfold f
    rw [dite_eq_left hv]
    exact (e ⟨v, hv⟩).isLt.trans_le (by simpa using h)
  refine ⟨f, ?_, hb⟩
  intro x y he
  by_cases hx : x ∈ s
  · have := hb x hx
    by_cases hy : y ∈ s
    · unfold f at he
      rw [dite_eq_left hx, dite_eq_left hy] at he
      exact congrArg Subtype.val (e.injective (Fin.ext he))
    rw [show f y = N + g y by simp [f, hy]] at he
    omega
  rw [show f x = N + g x by simp [f, hx]] at he
  by_cases hy : y ∈ s
  · have := hb y hy
    omega
  rw [show f y = N + g y by simp [f, hy]] at he
  exact hg (Nat.add_left_cancel he)

end TopComb.NSWSpheres
