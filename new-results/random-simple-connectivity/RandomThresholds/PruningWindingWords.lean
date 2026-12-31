import RandomThresholds.PruningBranchRelators

/-! The winding budget extracted from actual branch-boundary edge words.
Deleting the spanning-tree edges of a rank-one branch graph leaves one
oriented generator edge. Each signed boundary word evaluates to the
corresponding generator power, and absolute winding is bounded by its
number of occurrences. -/
namespace RandomThresholds.Pruning

open scoped BigOperators

variable {E G I : Type*} [DecidableEq E] [Group G]

/-- Count signed occurrences of the distinguished branch edge. -/
def branchOccurrence (edge : E) (w : List (E × Bool)) : ℕ :=
  (w.filter fun d => d.1 = edge).length

/-- The signed contribution of a single branch edge after tree collapse. -/
def branchSign (edge : E) (d : E × Bool) : ℤ :=
  if d.1 = edge then if d.2 then 1 else -1 else 0

def branchWinding (edge : E) (w : List (E × Bool)) : ℤ :=
  (w.map (branchSign edge)).sum

/-- A signed winding number uses at least its absolute value many actual
occurrences of the chosen branch edge, even with cancellations. -/
theorem branchWinding_natAbs_le (edge : E) (w : List (E × Bool)) :
    (branchWinding edge w).natAbs ≤ branchOccurrence edge w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [branchWinding,List.map_cons,List.sum_cons]
    change (branchSign edge d + branchWinding edge w).natAbs ≤ _
    have hb : (branchSign edge d).natAbs ≤ if d.1 = edge then 1 else 0 := by
      by_cases h : d.1 = edge <;> simp [branchSign,h]
      cases d.2 <;> decide
    have htri := Int.natAbs_add_le (branchSign edge d) (branchWinding edge w)
    by_cases h : d.1 = edge
    · simp [branchOccurrence,h] at *
      omega
    · simp [branchOccurrence,h] at *
      omega

/-- Evaluate actual signed edge words in any group after contracting
all branch tree edges (their images are identity). -/
def branchWordEval (g : G) (edge : E) : List (E × Bool) → G
  | [] => 1
  | d::w =>
    (if d.1 = edge then if d.2 then g else g⁻¹ else 1) * branchWordEval g edge w

theorem branchWordEval_eq_zpow (g : G) (edge : E) (w : List (E × Bool)) :
    branchWordEval g edge w = g^(branchWinding edge w) := by
  induction w with
  | nil => simp [branchWordEval,branchWinding]
  | cons d w ih =>
    simp only [branchWordEval,ih,branchWinding,List.map_cons,List.sum_cons,zpow_add]
    by_cases h : d.1 = edge <;> simp [branchSign,h]

/-- A sheet's boundary list consists of incidence-path conjugators and
the actual signed edge words around its boundary components. -/
def sheetWindingRows (edge : E) (W : List (G × List (E × Bool))) : List (G × ℤ) :=
  W.map fun p => (p.1,branchWinding edge p.2)

def sheetOccurrences (edge : E) (W : List (G × List (E × Bool))) : ℕ :=
  (W.map fun p => branchOccurrence edge p.2).sum

def sheetBoundaryRelator (g : G) (edge : E) : List (G × List (E × Bool)) → G
  | [] => 1
  | (a,w)::W => a*branchWordEval g edge w*a⁻¹ * sheetBoundaryRelator g edge W

theorem sheetBoundaryRelator_eq (g : G) (edge : E) (W : List (G × List (E × Bool))) :
    sheetBoundaryRelator g edge W = windingRelator g (sheetWindingRows edge W) := by
  induction W with
  | nil => rfl
  | cons p W ih =>
    rcases p with ⟨a,w⟩
    simp [sheetBoundaryRelator,windingRelator,sheetWindingRows,branchWordEval_eq_zpow,ih]

omit [Group G] in
theorem sheet_winding_budget (edge : E) (W : List (G × List (E × Bool))) :
    windingWeight (sheetWindingRows edge W) ≤ sheetOccurrences edge W := by
  induction W with
  | nil => rfl
  | cons p W ih =>
    have hp := branchWinding_natAbs_le edge p.2
    simp [windingWeight,sheetWindingRows,sheetOccurrences] at *
    omega

/-- If a branch-cycle edge has at most three occurrences among the
genus-zero sheet boundaries, then the required rank-one nonabelian
relator redundancy follows from actual edge words. -/
theorem rankOne_sheet_redundancy_from_occurrences [DecidableEq I]
    (g : G) (edge : E) (S : Finset I) (genus : I → ℕ) (incidenceRank : ℕ)
    (W : I → List (G × List (E × Bool))) (r : I → G)
    (hEuler : S.card = 1 + incidenceRank + (∑ i ∈ S, genus i) + 1)
    (hzero : ∀ i ∈ S, genus i = 0 → r i = sheetBoundaryRelator g edge (W i))
    (hocc : ∑ i ∈ S.filter (fun i => genus i = 0), sheetOccurrences edge (W i) ≤ 3) :
    ∃ j ∈ S, genus j = 0 ∧
      Subgroup.normalClosure (r '' (S : Set I)) =
        Subgroup.normalClosure (r '' ((S.erase j : Finset I) : Set I)) := by
  apply rankOne_sheet_relator_redundancy g S genus incidenceRank
    (fun i => sheetWindingRows edge (W i)) r hEuler
  · intro i hi hgi
    rw [hzero i hi hgi,sheetBoundaryRelator_eq]
  · exact (Finset.sum_le_sum fun i _ => sheet_winding_budget edge (W i)).trans hocc

#print axioms branchWinding_natAbs_le
#print axioms branchWordEval_eq_zpow
#print axioms sheet_winding_budget
#print axioms rankOne_sheet_redundancy_from_occurrences

end RandomThresholds.Pruning
