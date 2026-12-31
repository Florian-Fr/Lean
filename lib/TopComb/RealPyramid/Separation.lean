module

public import TopComb.RealPyramid.Clock
public import TopComb.GraphConstancy.Range

/-!
# A common turning time for graph distance functions

Clip the critical levels to the diameter interval. Include the two
bounds as extra levels and choose separating cuts with the last one
equal to the common turning time used by the canonical diagram.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

open TopComb.GraphDiagrams

include S in
theorem final_cut {R : ℝ} (h : ∀ x ∈ C, x < R) :
    ∃ T : Sampling C n, T.s n = R := by
  let s (i : ℕ) := if i < n then S.s i else R + ((i-n : ℕ) : ℝ)
  have hg (i : ℕ) (hi : i ≤ n) : Separates S.levels i (s i) := by
    rcases hi.eq_or_lt with rfl|hi
    · simp only [s,lt_self_iff_false,ite_false,tsub_self,Nat.cast_zero,add_zero]
      intro j
      exact ⟨fun _ => h _ (S.exhaust.subset ⟨j,rfl⟩),fun hj => (j.isLt.not_ge hj).elim⟩
    simpa only [s,ite_eq_left hi] using S.gap _ hi.le
  have hm : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases hi : i < n
    · let j : Fin n := ⟨i,hi⟩
      exact ((hg i hi.le j).2 le_rfl).trans ((hg (i+1) hi j).1 (Nat.lt_succ_self _))
    simp only [s,ite_eq_right hi,ite_eq_right (show ¬ i+1 < n by omega),
      add_lt_add_iff_left,Nat.cast_lt]
    omega
  exact ⟨⟨S.levels,S.exhaust,s,hm,hg⟩,by simp [s]⟩

open TopComb.BandDiamonds TopComb.GraphConstancy

namespace Graph

variable (G : Network.{u}) (v : G.Space)
local notation "diam" => Metric.diam (univ : Set G.Space)

/-- The independent choices required of the finite set of heights. -/
structure Levels (C : Set ℝ) : Prop where
  zero : 0 ∈ C
  last : diam ∈ C
  inside : C ⊆ Icc 0 diam
  includes : cuts G v ⊆ C
  regular : ∀ t ∈ Icc 0 diam, t ∉ C → Regular (fun x => dist x v) t

theorem choose_levels :
    ∃ (C : Set ℝ) (n : ℕ) (S : Sampling C n), Levels G v C ∧ S.s n = G.height := by
  obtain ⟨A,hA,ha⟩ := graph_regular G v
  let C := insert 0 (insert diam ((A ∩ Icc 0 diam) ∪ cuts G v))
  have hC : C.Finite := (((hA.inter_of_left _).union (cuts_finite G v)).insert _).insert _
  have hi : C ⊆ Icc 0 diam := by
    rintro x (rfl|rfl|h|h)
    · exact ⟨le_rfl,Metric.diam_nonneg⟩
    · exact ⟨Metric.diam_nonneg,le_rfl⟩
    · exact h.2
    exact h.2
  obtain ⟨n,⟨T⟩⟩ := samples hC
  obtain ⟨S,hs⟩ := final_cut T (R := G.height) (fun _ hx =>
    (hi hx).2.trans_lt (lt_add_one _))
  exact ⟨C,n,S,⟨.inl rfl,.inr (.inl rfl),hi,fun _ h => .inr (.inr (.inr h)),
    fun t ht he => ha t fun h => he (.inr (.inr (.inl ⟨h,ht⟩)))⟩,hs⟩

end Graph

end TopComb.RealPyramid
