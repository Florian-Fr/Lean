module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Certificate

/-!
# The variable complex

The join of the paths `0–4–2` and `1–5–3` has four tetrahedra. Two collapses of the join
fix the square on the endpoints of the paths. Each leaves a different signal edge without
a proper coface. The square with one edge omitted is a tree onto which the square's filling
can collapse once the omitted edge is free.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace NeuralCodes.SAT

/-- The four tetrahedra of the variable complex, the join of two subdivided intervals. -/
def ball : PreAbstractSimplicialComplex (Fin 6) :=
  simplex {0, 4, 1, 5} ⊔ simplex {0, 4, 3, 5} ⊔ simplex {2, 4, 1, 5} ⊔ simplex {2, 4, 3, 5}

/-- A signal is the first edge of one of the two intervals. -/
def signal (v : Bool) : Finset (Fin 6) :=
  if v then {0, 4} else {1, 5}

/-- The cone on the square whose apex lies on the interval opposite to the chosen signal. -/
def side (v : Bool) : PreAbstractSimplicialComplex (Fin 6) :=
  if v then
    simplex {0, 1, 5} ⊔ simplex {0, 3, 5} ⊔ simplex {2, 1, 5} ⊔ simplex {2, 3, 5}
  else
    simplex {0, 4, 1} ⊔ simplex {0, 4, 3} ⊔ simplex {2, 4, 1} ⊔ simplex {2, 4, 3}

/-- The path through the endpoints of the intervals. -/
def tree : PreAbstractSimplicialComplex (Fin 6) :=
  simplex {0, 1} ⊔ simplex {0, 3} ⊔ simplex {2, 1}

/-- The square common to the two choices of side. -/
def equator : PreAbstractSimplicialComplex (Fin 6) :=
  tree ⊔ simplex {2, 3}

private theorem mem_union {K L : PreAbstractSimplicialComplex (Fin 6)} {σ : Finset (Fin 6)} :
    σ ∈ K ⊔ L ↔ σ ∈ K ∨ σ ∈ L := Iff.rfl

/-- The chosen signal is absent from the filling of the square. -/
theorem signal_notMem_side (v : Bool) : signal v ∉ side v := by
  cases v <;> simp only [side, Bool.false_eq_true, ↓reduceIte, mem_union, mem_simplex] <;> decide

/-- The entire equator belongs to either filling. -/
theorem equator_le_side (v : Bool) : equator ≤ side v := by
  cases v <;> simp only [equator, tree, side, Bool.false_eq_true, ↓reduceIte,
    sup_le_iff, simplex_le_iff, mem_union, mem_simplex, Finset.insert_nonempty,
    true_and, true_implies] <;> decide

/-- The opposite signal belongs to the filling. -/
theorem other_signal_mem_side (v : Bool) : signal (!v) ∈ side v := by
  cases v <;> simp only [side, Bool.false_eq_true, ↓reduceIte, mem_union, mem_simplex] <;> decide

/-- Both signals survive the first collapse. -/
theorem signal_mem_target (v w : Bool) : signal w ∈ side v ⊔ simplex (signal v) := by
  by_cases h : w = v
  · subst w
    exact Or.inr (mem_simplex.mpr ⟨by cases v <;> decide, Finset.Subset.refl _⟩)
  · have hw : w = !v := by cases v <;> cases w <;> simp_all
    rw [hw]
    exact Or.inl (other_signal_mem_side v)

/-- The chosen signal has no proper coface at the target of the first collapse. -/
theorem signal_maximal (v : Bool) {σ : Finset (Fin 6)}
    (hσ : σ ∈ side v ⊔ simplex (signal v)) (hs : signal v ⊆ σ) : σ = signal v := by
  rcases mem_union.mp hσ with h | h
  · have hne : (signal v).Nonempty := by cases v <;> decide
    exact (signal_notMem_side v (((side v).isRelLowerSet_faces h).2 hs hne)).elim
  · exact Finset.Subset.antisymm (mem_simplex.mp h).2 hs

/-- The first collapse fixes the public subcomplex of the variable complex. -/
theorem interface_le_target (v : Bool) :
    equator ⊔ simplex (signal true) ⊔ simplex (signal false) ≤ side v ⊔ simplex (signal v) := by
  refine sup_le (sup_le ((equator_le_side v).trans le_sup_left) ?_) ?_
  all_goals exact simplex_le_iff.mpr fun _ => signal_mem_target _ _

open TauCeti.PreAbstractSimplicialComplex

private theorem one_mask (g : ℕ) : ofMasks 6 [g] = simplex (maskFace 6 g) := by
  exact SetLike.ext fun σ => by simp [mem_simplex]

private theorem cons_mask (g : ℕ) (G : List ℕ) :
    ofMasks 6 (g :: G) = ofMasks 6 G ⊔ simplex (maskFace 6 g) := by
  refine SetLike.ext fun σ => ?_
  simp [mem_union, mem_simplex, or_comm, and_or_left]

private theorem four_masks {a b c d : ℕ} {A B C D : Finset (Fin 6)}
    (ha : A = maskFace 6 a) (hb : B = maskFace 6 b) (hc : C = maskFace 6 c)
    (hd : D = maskFace 6 d) :
    simplex A ⊔ simplex B ⊔ simplex C ⊔ simplex D = ofMasks 6 [d, c, b, a] := by
  rw [cons_mask, cons_mask, cons_mask, one_mask, ha, hb, hc, hd]

private theorem ball_masks : ball = ofMasks 6 [60, 54, 57, 51] := by
  apply four_masks <;> decide +kernel

private theorem side_true_masks : side true = ofMasks 6 [44, 38, 41, 35] := by
  apply four_masks <;> decide +kernel

private theorem side_false_masks : side false = ofMasks 6 [28, 22, 25, 19] := by
  apply four_masks <;> decide +kernel

private def covered (G H : List ℕ) : Bool :=
  G.all fun s => H.any fun g => s &&& g == s

private theorem le_of_covered {G H : List ℕ} (h : covered G H = true) :
    ofMasks 6 G ≤ ofMasks 6 H := by
  simp only [covered, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  intro σ hσ
  obtain ⟨hne, s, hs, hsub⟩ := mem_ofMasks.mp hσ
  obtain ⟨g, hg, hsg⟩ := h s hs
  exact mem_ofMasks.mpr ⟨hne, g, hg, hsub.trans (maskFace_subset_maskFace hsg)⟩

private theorem checked {G H : List ℕ} (steps : List (ℕ × ℕ))
    (h : checkMaskSteps 6 G steps = true)
    (h₁ : covered (deleteMaskSteps 6 G steps) H = true)
    (h₂ : covered H (deleteMaskSteps 6 G steps) = true) :
    CollapsesTo (ofMasks 6 G) (ofMasks 6 H) := by
  rw [← le_antisymm (le_of_covered h₁) (le_of_covered h₂)]
  exact collapsesTo_ofMasks_of_checkMaskSteps h

/-- Collapse the variable complex while fixing the equator and both signals. The chosen
signal becomes maximal. The certificates encode each free face by its binary mask and each
coface by the extra vertex. -/
theorem ball_collapses (v : Bool) : CollapsesTo ball (side v ⊔ simplex (signal v)) := by
  rw [ball_masks]
  cases v
  · rw [side_false_masks, show signal false = maskFace 6 34 by decide +kernel, ← cons_mask]
    apply checked [(41, 4), (49, 1), (50, 2), (56, 2), (33, 1), (40, 2), (48, 2), (36, 1)] <;>
      decide +kernel
  · rw [side_true_masks, show signal true = maskFace 6 17 by decide +kernel, ← cons_mask]
    apply checked [(25, 5), (49, 1), (50, 2), (56, 2), (48, 2), (24, 2), (20, 1), (18, 0)] <;>
      decide +kernel

/-- Once the edge `{2, 3}` of the square is free, collapse the filling onto the tree and
the opposite signal. -/
theorem side_collapses (v : Bool) : CollapsesTo (side v) (tree ⊔ simplex (signal (!v))) := by
  cases v
  · have hh : tree ⊔ simplex (signal (!false)) = ofMasks 6 [17, 6, 9, 3] := by
      apply four_masks <;> decide +kernel
    rw [side_false_masks, hh]
    apply checked [(12, 4), (20, 1), (24, 0), (18, 0)] <;> decide +kernel
  · have hh : tree ⊔ simplex (signal (!true)) = ofMasks 6 [34, 6, 9, 3] := by
      apply four_masks <;> decide +kernel
    rw [side_true_masks, hh]
    apply checked [(12, 5), (36, 1), (40, 0), (33, 1)] <;> decide +kernel

end NeuralCodes.SAT
