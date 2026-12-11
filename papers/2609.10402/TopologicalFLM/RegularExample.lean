module

public import TopComb.CW.Hemispheres
public import TopologicalFLM.Cells

@[expose] public section
noncomputable section
open Set Topology Metric
namespace TopologicalFLM.Hemispheres
open TopComb TopComb.Hemispheres

open Examples
variable {n : ℕ}
local instance : CWComplex (univ : Set (Sphere n)) := cw n

theorem permutes (n : ℕ) : CW.PermutesCells (antipode n) := by
  intro S h
  obtain ⟨i,b,rfl⟩ := (caps S).mp h
  refine (caps _).mpr ⟨i,!b,?_⟩
  ext x; change x ∈ cap i (!b) ↔ -x ∈ cap i b
  cases b <;> simp [cap,Hemispheres.flip,hi]

theorem not_strong (n : ℕ) (hn : 0 < n) : ¬CW.StrongRegular (Sphere n) := by
  intro h
  let x := pole (0 : Fin (n+1)) false
  have hh (b) : pole (0 : Fin (n+1)) b ∈ cap (Fin.last n) false := subcap _ _ hn _ _ (pole_mem _ b)
  exact h.no_pair (τ := antipode n) (fun y => neg_neg y) (projectiveDoubleCover n).free (permutes n)
    (facet n false).property.1 (hh false) (hh true)

/-- Remark 13. The usual hemispherical cells are regular in every dimension. -/
theorem regular_example (n : ℕ) :
    letI := cw n
    RelCWComplex.Finite (univ : Set (Sphere n)) ∧
    (∀ m (i : CW.Cell (Sphere n) m), IsEmbedding (CW.characteristic i)) ∧
    CW.PermutesCells (antipode n) ∧ (∀ m ≤ n, Nat.card (CW.Cell (Sphere n) m) = 2) ∧
    Nat.card (CW.Vertex (Sphere n)) = 2 ∧ Nat.card (CW.Facet (Sphere n)) = 2 ∧
    index (antipode n) = ↑(n : ℝ) ∧ (0 < n → ¬CW.StrongRegular (Sphere n)) :=
  ⟨finite n,embedded,permutes n,count,count 0 (Nat.zero_le _),facet_count n,index_sphere n,not_strong n⟩
end TopologicalFLM.Hemispheres
