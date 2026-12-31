import RandomThresholds.LMRootNull
open Finset
open scoped Classical
noncomputable section
namespace RandomThresholds.LMClosureStages
open LMRootNull
variable {n : ℕ}
def CompleteOn (Y : Set (Finset (Fin n))) (r : Fin n) (C : Finset (Fin n)) : Prop :=
  ∀ x∈C,∀ y∈C,RootNull Y r x y

/-- The first independent reserve certifies the DRC neighborhood clique. -/
theorem complete_of_apexes {Y Z : Set (Finset (Fin n))} (hYZ : Y⊆Z)
    (r : Fin n) (C : Finset (Fin n))
    (h : ∀ x∈C,∀ y∈C,x≠y→∃ z,RootNull Y r x z ∧ RootNull Y r z y ∧
      ({x,z,y}:Finset (Fin n))∈Z) : CompleteOn Z r C := by
  intro x hx y hy
  by_cases he : x=y
  · exact rootNull_degenerate Z r x y (Or.inr (Or.inr he))
  obtain ⟨z,hxz,hzy,ht⟩ := h x hx y hy he
  exact rootNull_of_triangle Z r x y z (rootNull_mono hYZ _ _ _ hxz)
    (rootNull_mono hYZ _ _ _ hzy) ht

theorem completeOn_mono {Y Z : Set (Finset (Fin n))} (hYZ : Y⊆Z)
    (r : Fin n) (C : Finset (Fin n)) (h : CompleteOn Y r C) :
    CompleteOn Z r C := fun x hx y hy => rootNull_mono hYZ _ _ _ (h x hx y hy)

/-- The root-star reserve makes every sampled seed a known neighbor. -/
theorem seeds_of_root_faces (Y : Set (Finset (Fin n))) (r x : Fin n)
    (S : Finset (Fin n)) (hS : ∀ z∈S,({r,x,z}:Finset (Fin n))∈Y) :
    ∀ z∈S,RootNull Y r x z :=
  fun z hz => rootNull_triangle Y r x z (hS z hz)

/-- One independent expansion reserve grows the seed inside the completed
    clique, using only previous-stage certified root-null edges. -/
theorem expand_neighbors {Y Z : Set (Finset (Fin n))} (hYZ : Y⊆Z)
    (r x : Fin n) (C S A : Finset (Fin n)) (hC : CompleteOn Y r C)
    (hSC : S⊆C) (hAC : A⊆C) (hS : ∀ z∈S,RootNull Y r x z)
    (hA : ∀ y∈A,∃ z∈S,({x,z,y}:Finset (Fin n))∈Z) :
    ∀ y∈S∪A,RootNull Z r x y := by
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · exact rootNull_mono hYZ _ _ _ (hS y hy)
  obtain ⟨z,hz,ht⟩ := hA y hy
  exact rootNull_of_triangle Z r x y z (rootNull_mono hYZ _ _ _ (hS z hz))
    (rootNull_mono hYZ _ _ _ (hC z (hSC hz) y (hAC hy))) ht

/-- The next reserve connects every outsider to all members of the clique. -/
theorem connect_to_clique {Y Z : Set (Finset (Fin n))} (hYZ : Y⊆Z)
    (r : Fin n) (C U : Finset (Fin n)) (A : Fin n → Finset (Fin n))
    (hC : CompleteOn Y r C) (hAC : ∀ x∈U,A x⊆C)
    (hA : ∀ x∈U,∀ z∈A x,RootNull Y r x z)
    (h : ∀ x∈U,∀ y∈C,y∉A x→∃ z∈A x,({x,z,y}:Finset (Fin n))∈Z) :
    ∀ x∈U,∀ y∈C,RootNull Z r x y := by
  intro x hx y hy
  by_cases he : y∈A x
  · exact rootNull_mono hYZ _ _ _ (hA x hx y he)
  obtain ⟨z,hz,ht⟩ := h x hx y hy he
  exact rootNull_of_triangle Z r x y z (rootNull_mono hYZ _ _ _ (hA x hx z hz))
    (rootNull_mono hYZ _ _ _ (hC z (hAC x hx hz) y hy)) ht

/-- The last reserve connects all outsider pairs through the already completed
    clique. If all labels are in C or U, the actual realization is simply connected. -/
theorem connect_outsiders {Y Z : Set (Finset (Fin n))} (hYZ : Y⊆Z)
    (r : Fin n) (C U : Finset (Fin n)) (hcover : C∪U=univ)
    (hC : CompleteOn Y r C)
    (hUC : ∀ x∈U,∀ y∈C,RootNull Y r x y)
    (h : ∀ x∈U,∀ y∈U,x≠y→∃ z∈C,({x,z,y}:Finset (Fin n))∈Z) :
    SimplyConnectedSpace (K Z).Realization := by
  apply simplyConnected_of_all_rootNull Z r
  intro x y
  have hx : x∈C∪U := by rw [hcover]; simp
  have hy : y∈C∪U := by rw [hcover]; simp
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact rootNull_mono hYZ _ _ _ (hC x hx y hy)
  · exact rootNull_symm Z r y x (rootNull_mono hYZ _ _ _ (hUC y hy x hx))
  · exact rootNull_mono hYZ _ _ _ (hUC x hx y hy)
  · by_cases he : x=y
    · exact rootNull_degenerate Z r x y (Or.inr (Or.inr he))
    obtain ⟨z,hz,ht⟩ := h x hx y hy he
    exact rootNull_of_triangle Z r x y z (rootNull_mono hYZ _ _ _ (hUC x hx z hz))
      (rootNull_symm Z r y z (rootNull_mono hYZ _ _ _ (hUC y hy z hz))) ht
end RandomThresholds.LMClosureStages
