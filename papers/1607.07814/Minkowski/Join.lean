module

public import Minkowski.Boxes
public import Minkowski.Projection
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum

@[expose] public section

/-! # The forbidden induced subgraphs and convex threshold dimension (Theorem 3) -/

namespace Minkowski

open scoped Pointwise
open SimpleGraph

variable {α β : Type*} {Δ : Set (Finset α)} {Γ : Set (Finset β)}

private theorem join_realization_iff {d : ℕ} {P : α ⊕ β → Set (Fin d → ℝ)} {μ : Fin d → ℝ}
    (model : mcx P μ = join Δ Γ) (σ : Finset α) (τ : Finset β) :
    μ ∉ (∑ i ∈ σ, P (.inl i)) + ∑ j ∈ τ, P (.inr j) ↔ σ ∈ Δ ∧ τ ∈ Γ := by
  have eq := Set.ext_iff.mp model (σ.disjSum τ)
  simpa only [mcx, join, Set.mem_ofPred_eq, Finset.sum_disjSum, Finset.toLeft_disjSum,
    Finset.toRight_disjSum] using eq

/-- Restrict a particular realization of the join to its left vertex set. -/
theorem mcx_left_of_join {d : ℕ} {P : α ⊕ β → Set (Fin d → ℝ)} {μ : Fin d → ℝ}
    (model : mcx P μ = join Δ Γ) (hΓ : ∅ ∈ Γ) : mcx (fun i => P (.inl i)) μ = Δ := by
  ext σ
  simpa only [mcx, Set.mem_ofPred_eq, Finset.sum_empty, add_zero, and_iff_left hΓ] using
    join_realization_iff model σ ∅

/-- A line meeting sums indexed by a left and a right face meets them on the
same side, since the union of these two faces belongs to the join. -/
private theorem same_side_join {d : ℕ} {P : α ⊕ β → Set (Fin d → ℝ)} {μ : Fin d → ℝ}
    (hP : Admissible P) (model : mcx P μ = join Δ Γ)
    {σ : Finset α} {τ : Finset β} (hσ : σ ∈ Δ) (hτ : τ ∈ Γ) (v : Fin d → ℝ) {s t : ℝ}
    (hs : μ + s • v ∈ ∑ i ∈ σ, P (.inl i)) (ht : μ + t • v ∈ ∑ j ∈ τ, P (.inr j)) :
    0 < s*t := by
  classical
  let left := σ.map (Function.Embedding.inl : α ↪ α ⊕ β)
  let right := τ.map (Function.Embedding.inr : β ↪ α ⊕ β)
  have hunion : left ∪ right = σ.disjSum τ := by
    ext (i | j) <;> simp [left, right]
  have hface : left ∪ right ∈ mcx P μ := by
    rw [model, hunion]
    simpa only [join, Set.mem_ofPred_eq, Finset.toLeft_disjSum, Finset.toRight_disjSum] using And.intro hσ hτ
  apply same_side hP hface v
  · exact Or.inl (by simpa [left] using hs)
  · exact Or.inr (by simpa [right] using ht)

/-- **Theorem 3** in the four-vertex form. The join with two disjoint edges
whose two crossing pairs are absent raises convex threshold dimension.
The empty face of the left complex is required. -/
theorem ctd_join [Finite α] [Finite β] [DecidableEq β]
    (hΔ : IsLowerSet Δ) (hne : ∅ ∈ Δ) (hΓ : IsLowerSet Γ) {a b c e : β}
    (hdist : [a,b,c,e].Nodup) (hab : {a,b} ∈ Γ) (hce : {c,e} ∈ Γ)
    (hac : {a,c} ∉ Γ) (hbe : {b,e} ∉ Γ) : ctd Δ + 1 ≤ ctd (join Δ Γ) := by
  classical
  let d := ctd (join Δ Γ)
  obtain ⟨P, μ, hP, model⟩ : RealizableIn (join Δ Γ) d :=
    realizableIn_ctd (exists_realizableIn (isLowerSet_join hΔ hΓ))
  let Q (j : β) := P (.inr j)
  have edged (i j : β) (ne : i ≠ j) : μ ∉ Q i + Q j ↔ {i,j} ∈ Γ := by
    simpa only [Q, Finset.sum_empty, zero_add, Finset.sum_pair ne, and_iff_right hne] using
      join_realization_iff model ∅ {i,j}
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, not_false_eq_true, and_true] at hdist
  obtain ⟨⟨ab, ac, _⟩, ⟨_, be⟩, ce⟩ := hdist
  obtain ⟨xa, ha, xc, hc, hxac⟩ := not_not.mp (mt (edged a c ac).mp hac)
  obtain ⟨xb, hb, xe, he, hxbe⟩ := not_not.mp (mt (edged b e be).mp hbe)
  change xa + xc = μ at hxac
  change xb + xe = μ at hxbe
  let v := (xa + xb) - μ
  have meetAB : μ + (1 : ℝ) • v ∈ Q a + Q b := by
    simpa [v, add_comm μ] using Set.add_mem_add ha hb
  have meetCE : μ + (-1 : ℝ) • v ∈ Q c + Q e := by
    have sum : (xa + xb) + (xc + xe) = μ + μ := by
      calc
        (xa + xb) + (xc + xe) = (xa + xc) + (xb + xe) := by abel
        _ = μ + μ := by rw [hxac, hxbe]
    have val : μ + (-1 : ℝ) • v = xc + xe := by
      rw [neg_one_smul]
      calc
        μ + -v = μ + μ - (xa + xb) := by dsimp [v]; abel
        _ = xc + xe := sub_eq_iff_eq_add.mpr (sum.symm.trans (add_comm _ _))
    exact val ▸ Set.add_mem_add hc he
  have hv : v ≠ 0 := fun hz => ((edged a b ab).mpr hab) (by simpa [hz] using meetAB)
  have left := mcx_left_of_join model (hΓ (Finset.empty_subset _) hab)
  apply ctd_lt (fun i : α => hP (.inl i)) left hv
  intro σ hσ s hs
  have pos := same_side_join hP model hσ hab v hs (by
    rw [Finset.sum_pair ab]
    exact meetAB)
  have neg := same_side_join hP model hσ hce v hs (by
    rw [Finset.sum_pair ce]
    exact meetCE)
  have positive : 0 < s := by simpa using pos
  have negative : s < 0 := by simpa using neg
  exact (not_lt_of_ge positive.le) negative

/-- The one-skeleton, allowing ghost vertices in the ambient vertex type. -/
def oneSkeleton [DecidableEq β] (Γ : Set (Finset β)) : SimpleGraph β where
  Adj i j := i ≠ j ∧ {i,j} ∈ Γ
  symm.symm i j h := ⟨h.1.symm, Finset.pair_comm i j ▸ h.2⟩
  loopless.irrefl _ h := h.1 rfl

private theorem ctd_join_of_embedding [Finite α] [Finite β] [DecidableEq β]
    (hΔ : IsLowerSet Δ) (hne : ∅ ∈ Δ) (hΓ : IsLowerSet Γ) {ι : Type*} {G : SimpleGraph ι}
    (f : G ↪g oneSkeleton Γ) (a b c e : ι) (hdist : [a,b,c,e].Nodup)
    (ab : G.Adj a b) (ce : G.Adj c e) (ac : ¬G.Adj a c) (be : ¬G.Adj b e) :
    ctd Δ + 1 ≤ ctd (join Δ Γ) := by
  have nd : [f a,f b,f c,f e].Nodup := List.Nodup.map f.injective hdist
  apply ctd_join hΔ hne hΓ nd (f.map_rel_iff.mpr ab).2 (f.map_rel_iff.mpr ce).2
  · intro h
    have ne : f a ≠ f c := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    exact ac (f.map_rel_iff.mp ⟨ne,h⟩)
  · intro h
    have ne : f b ≠ f e := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
    exact be (f.map_rel_iff.mp ⟨ne,h⟩)

/-- **Theorem 3**, in its induced-subgraph formulation. Graph embeddings
preserve and reflect adjacency, so their images are induced copies of
two disjoint edges, the four-vertex path, or the four-cycle. -/
theorem ctd_join_of_induced [Finite α] [Finite β] [DecidableEq β]
    (hΔ : IsLowerSet Δ) (hne : ∅ ∈ Δ) (hΓ : IsLowerSet Γ)
    (hind : Nonempty (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ↪g oneSkeleton Γ) ∨
      Nonempty (pathGraph 4 ↪g oneSkeleton Γ) ∨ Nonempty (cycleGraph 4 ↪g oneSkeleton Γ)) :
    ctd Δ + 1 ≤ ctd (join Δ Γ) := by
  rcases hind with h | h | h <;> obtain ⟨f⟩ := h
  · apply ctd_join_of_embedding hΔ hne hΓ f (.inl 0) (.inl 1) (.inr 0) (.inr 1)
    · decide
    · exact (show (0 : Fin 2) ≠ 1 by decide)
    · exact (show (0 : Fin 2) ≠ 1 by decide)
    · simp [SimpleGraph.sum]
    · simp [SimpleGraph.sum]
  · apply ctd_join_of_embedding hΔ hne hΓ f 0 1 2 3 <;> decide
  · apply ctd_join_of_embedding hΔ hne hΓ f 0 1 2 3 <;> decide

end Minkowski
