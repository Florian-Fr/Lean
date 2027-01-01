module

public import TopComb.SquareBraids.Unify

/-!
# Two vacancies on a ladder, from (11) to the bipartite graph

The parameter k is the width minus three. The subscript i : Fin (k+1)
denotes the printed subscript i+2 on a, b and c. The missing b₁ is
a separate generator. In the target the three isolated vertices are
y₁, x₂ and y_{p−1}. The remaining y's and x's are the two parts of B(k).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open SquareBraids (rel conjugate_eq)

/-- The letters of the Morse presentation at width k+3. -/
inductive Letter (k : ℕ) where
  | first
  | a (j : Fin (k+1))
  | b (i : Fin (k+1))
  | c (j : Fin (k+1))

/-- Generator labels for the graph 3 + B(k). -/
inductive Vertex (k : ℕ) where
  | yFirst
  | xFirst
  | yLast
  | u (i : Fin k)
  | v (j : Fin k)

variable {k : ℕ}

open Letter Vertex

/-- Word (11), including both inverse factors. -/
def squareWord (i : Letter k) (j : Fin (k+1)) : FreeGroup (Letter k) :=
  FreeGroup.of i * FreeGroup.of (a j) * (FreeGroup.of i)⁻¹ * (FreeGroup.of (c j))⁻¹

/-- A square for each pair of deleted edges. -/
def squares (k : ℕ) : Set (FreeGroup (Letter k)) :=
  {w | ∃ j, w = squareWord first j ∨ ∃ i < j, w = squareWord (b i) j}

/-- Only the cross pairs uᵢ,vⱼ with i ≤ j commute by definition. -/
def edges (k : ℕ) : Set (FreeGroup (Vertex k)) :=
  {w | ∃ i j : Fin k, i ≤ j ∧ w = rel (FreeGroup.of (u i)) (FreeGroup.of (v j))}

/-- The group with presentation (11) at width k+3. -/
abbrev Morse (k : ℕ) := PresentedGroup (squares k)

/-- The RAAG on 3 + B(k). -/
abbrev Bipartite (k : ℕ) := PresentedGroup (edges k)

/-- The x letters, starting at x₂. -/
def x (j : Fin (k+1)) : Vertex k := Fin.cases xFirst v j

/-- The y letters, starting at y₂. -/
def y (i : Fin (k+1)) : Vertex k := Fin.lastCases yLast u i

/-- The original generators of the square presentation. -/
abbrev gen : Letter k → Morse k := PresentedGroup.of

/-- The vertices in the RAAG. -/
abbrev vert : Vertex k → Bipartite k := PresentedGroup.of

theorem square_eq (i : Letter k) (j : Fin (k+1)) (h : squareWord i j ∈ squares k) :
    gen i * gen (a j) * (gen i)⁻¹ = gen (c j) := by
  have e := PresentedGroup.one_of_mem h
  rw [squareWord,map_mul,map_inv,map_mul,map_inv,map_mul,mul_inv_eq_one] at e
  exact e

theorem eliminate (j : Fin (k+1)) :
    gen (c j) = gen first * gen (a j) * (gen first)⁻¹ :=
  (square_eq first j ⟨j,Or.inl rfl⟩).symm

theorem edge_commutes {i j : Fin k} (h : i ≤ j) :
    Commute (vert (u i)) (vert (v j)) := by
  have e := PresentedGroup.one_of_mem (show
    rel (FreeGroup.of (u i)) (FreeGroup.of (v j)) ∈ edges k from ⟨i,j,h,rfl⟩)
  rw [rel,map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one] at e
  exact e

theorem xy_commutes {i j : Fin (k+1)} (h : i < j) :
    Commute (vert (y i)) (vert (x j)) := by
  cases i using Fin.lastCases with
  | last => exact (not_le.mpr h (Fin.le_last _)).elim
  | cast i =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ h).elim
    | succ j =>
      rw [y,x,Fin.lastCases_castSucc,Fin.cases_succ]
      exact edge_commutes (Fin.castSucc_lt_succ_iff.mp h)

/-- The substitution in the left column on page 16, with c already eliminated. -/
def toVertices : Letter k → Bipartite k
  | first => vert yFirst
  | a j => vert (x j)
  | b i => vert yFirst * (vert (y i))⁻¹
  | c j => vert yFirst * vert (x j) * (vert yFirst)⁻¹

/-- The substitution in the right column on page 16. -/
def toLetters : Vertex k → Morse k
  | yFirst => gen first
  | xFirst => gen (a 0)
  | yLast => (gen (b (Fin.last k)))⁻¹ * gen first
  | u i => (gen (b i.castSucc))⁻¹ * gen first
  | v j => gen (a j.succ)

theorem toLetters_x (j : Fin (k+1)) : toLetters (x j) = gen (a j) := by
  cases j using Fin.cases <;> simp [x,toLetters]

theorem toLetters_y (i : Fin (k+1)) : toLetters (y i) = (gen (b i))⁻¹ * gen first := by
  cases i using Fin.lastCases <;> simp [y,toLetters]

/-- The map from (11) to the right-angled presentation. -/
def send (k : ℕ) : Morse k →* Bipartite k :=
  PresentedGroup.toGroup (f := toVertices) (by
    rintro w ⟨j,rfl | ⟨i,h,rfl⟩⟩
    · simp [squareWord,toVertices]
    simp only [squareWord,map_mul,map_inv,FreeGroup.lift_apply_of,toVertices,mul_inv_eq_one]
    rw [conjugate_eq,mul_inv_rev,inv_inv,inv_mul_cancel_right]
    exact (xy_commutes h).symm)

/-- The map back to the original square generators. -/
def retrieve (k : ℕ) : Bipartite k →* Morse k :=
  PresentedGroup.toGroup (f := toLetters) (by
    rintro w ⟨i,j,h,rfl⟩
    simp only [rel,map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one]
    have e := square_eq (b i.castSucc) j.succ
      ⟨_,Or.inr ⟨_,Fin.castSucc_lt_succ_iff.mpr h,rfl⟩⟩
    rw [eliminate,conjugate_eq] at e
    exact e.symm)

theorem send_gen (l : Letter k) : send k (gen l) = toVertices l :=
  PresentedGroup.toGroup.of _

theorem retrieve_vert (z : Vertex k) : retrieve k (vert z) = toLetters z :=
  PresentedGroup.toGroup.of _

theorem retrieve_send : (retrieve k).comp (send k) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro l
  change retrieve k (send k (gen l)) = gen l
  rw [send_gen]
  cases l with
  | first => exact retrieve_vert yFirst
  | a j => rw [toVertices,retrieve_vert,toLetters_x]
  | b i =>
    rw [toVertices,map_mul,map_inv,retrieve_vert,retrieve_vert,toLetters_y,toLetters]
    group
  | c j => rw [toVertices,map_mul,map_inv,map_mul,retrieve_vert,retrieve_vert,toLetters_x,
      toLetters,← eliminate]

theorem send_retrieve : (send k).comp (retrieve k) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro z
  change send k (retrieve k (vert z)) = vert z
  rw [retrieve_vert]
  cases z <;> simp [toLetters,send_gen,toVertices,x,y]

/-- The algebraic identification in Theorem 1.3 at width k+3. -/
def fromSquares (k : ℕ) : Morse k ≃* Bipartite k :=
  (send k).toMulEquiv (retrieve k) retrieve_send send_retrieve

/-- Every width in the range of Theorem 1.3 has the displayed RAAG presentation. -/
theorem two_holes (p : ℕ) (hp : 3 ≤ p) :
    ∃ k, p = k+3 ∧ Nonempty (Morse k ≃* Bipartite (p-3)) :=
  ⟨p-3,by omega,⟨fromSquares (p-3)⟩⟩

end TopComb.LadderGroup
