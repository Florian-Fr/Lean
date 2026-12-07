module

public import TopologicalFLM.ComputationalSkeleton
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms

open Postnikov Finset
variable {V : Type} [DecidableEq V]

/-- Enumerate the subfaces with at most k vertices. Branches stop
immediately once the quota is exhausted. -/
def candidates : List V → ℕ → List (Finset V)
  | [],_ => [∅]
  | _::_,0 => [∅]
  | v::s,k+1 => candidates s (k+1) ++ (candidates s k).map (insert v)

def calls : List V → ℕ → ℕ
  | [],_ => 1
  | _::_,0 => 1
  | _::s,k+1 => 1+calls s (k+1)+calls s k

theorem visits (s : List V) (k : ℕ) : calls s k + 1 = 2*(candidates s k).length := by
  induction s generalizing k with
  | nil => simp [calls,candidates]
  | cons v s ih =>
    cases k with
    | zero => simp [calls,candidates]
    | succ k =>
      simp only [calls,candidates,List.length_append,List.length_map]
      have := ih (k+1);have := ih k;omega

theorem candidates_length (s : List V) (k) : (candidates s k).length ≤ (s.length+1)^k := by
  induction s generalizing k with
  | nil => simp [candidates]
  | cons v s ih =>
    cases k with
    | zero => simp [candidates]
    | succ k =>
      simp only [candidates,List.length_append,List.length_map,List.length_cons]
      calc
        _ ≤ (s.length+1)^(k+1)+(s.length+1)^k := Nat.add_le_add (ih _) (ih _)
        _ = (s.length+1)^k * (s.length+1+1) := by ring
        _ ≤ _ := by rw [pow_succ];gcongr;omega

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

def leaves (fs : Facets V) (D : ℕ) := (fs.flatMap fun s => candidates s (D+2)).length
def nodesVisited (fs : Facets V) (D : ℕ) := (fs.map fun s => calls s (D+2)).sum
theorem nodes_bound (fs : Facets V) (D) : nodesVisited fs D ≤ 2*leaves fs D := by
  induction fs with
  | nil => simp [nodesVisited,leaves]
  | cons s fs ih =>
    have := visits s (D+2)
    simp only [nodesVisited,leaves,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] at *
    omega

def Fits (fs : Facets V) (L : ℕ) := fs.length ≤ L ∧ ∀ a ∈ fs,a.length ≤ L
theorem leaves_bound (fs : Facets V) (L D : ℕ) (h : ∀ a ∈ fs,a.length ≤ L) :
    leaves fs D ≤ fs.length*(L+1)^(D+2) := by
  induction fs with
  | nil => simp [leaves]
  | cons s fs ih =>
    have ha := h s (by simp)
    have hb := (candidates_length s (D+2)).trans (Nat.pow_le_pow_left (show s.length+1 ≤ L+1 by omega) _)
    have hc := ih (fun a ha => h _ (by simp [ha]))
    simp only [leaves,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul] at *
    omega
theorem output_bound (fs : Facets V) (D) : (expand fs D).card ≤ leaves fs D :=
  card_erase_le.trans (List.toFinset_card_le _)
end TopologicalFLM.Algorithms
