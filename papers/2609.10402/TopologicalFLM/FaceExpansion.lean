module

public import TopologicalFLM.ComputationalSkeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Postnikov Finset
variable {V : Type} [DecidableEq V]

/-- Enumerate the subfaces with at most k vertices. Branches stop
immediately once the quota is exhausted. -/
def candidates : List V → ℕ → List (Finset V)
  | [],_ => [∅]
  | _::_,0 => [∅]
  | v::s,k+1 => candidates s (k+1) ++ (candidates s k).map (insert v)

theorem candidates_spec (s : List V) (k) (a : Finset V) :
    a ∈ candidates s k ↔ a ⊆ s.toFinset ∧ a.card ≤ k := by
  induction s generalizing k a with
  | nil => simp [candidates];rintro rfl;simp
  | cons v s ih =>
    cases k with
    | zero => simp [candidates];rintro rfl;simp
    | succ k =>
      rw [candidates,List.mem_append,List.mem_map,List.toFinset_cons]
      constructor
      · rintro (h|⟨b,h,rfl⟩)
        · obtain ⟨he,hk⟩ := (ih _ _).mp h;exact ⟨he.trans (subset_insert _ _),hk⟩
        obtain ⟨he,hk⟩ := (ih _ _).mp h
        exact ⟨insert_subset_insert v he,(card_insert_le _ _).trans (Nat.succ_le_succ hk)⟩
      rintro ⟨ha,hk⟩
      by_cases hv : v ∈ a
      · right;refine ⟨a.erase v,(ih _ _).mpr ⟨?_,by rw [card_erase_of_mem hv];omega⟩,insert_erase hv⟩
        intro x hx;exact (mem_insert.mp (ha (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      left;exact (ih _ _).mpr ⟨fun _ hx => (mem_insert.mp (ha hx)).resolve_left (fun e => hv (e ▸ hx)),hk⟩

/-- A list of maximal simplices, represented by lists of vertex labels. -/
abbrev Facets (V : Type) := List (List V)
def Presents (K : AbstractSimplicialComplex V) (fs : Facets V) :=
  ∀ s : Finset V,s ∈ K ↔ s.Nonempty ∧ ∃ a ∈ fs,s ⊆ a.toFinset
def expand (fs : Facets V) (D : ℕ) : Finset (Finset V) :=
  (fs.flatMap (fun a => candidates a (D+2))).toFinset.erase ∅
theorem expand_spec (K : AbstractSimplicialComplex V) (fs : Facets V) (h : Presents K fs) (D) (s) :
    s ∈ expand fs D ↔ s ∈ K.skeleton (D+1) := by
  simp only [expand,mem_erase,List.mem_toFinset,List.mem_flatMap,candidates_spec]
  rw [AbstractSimplicialComplex.mem_skeleton]
  rw [h s,nonempty_iff_ne_empty]
  aesop

end TopologicalFLM.Algorithms
