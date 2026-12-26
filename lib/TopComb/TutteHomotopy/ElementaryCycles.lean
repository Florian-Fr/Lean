module

public import TopComb.TutteHomotopy.TutteGraph

/-!
# The elementary cycles of the Tutte graph

W. T. Tutte's homotopy theorem says that every closed path in the Tutte graph of a modular cut `Γ`
is a product of elementary closed paths. There are four kinds: `X Y X`, triangles, and two kinds of
squares.

* `TopComb.TutteHomotopy.IsThirdKind`: squares whose coatoms contain a common flat `P` of corank
  three, such that two coatoms in `Γ` contain all indecomposable flats of corank two above `P`.
* `TopComb.TutteHomotopy.ThetaFrame`, `TopComb.TutteHomotopy.IsFourthKind`: squares whose coatoms
  contain a common flat of corank four, above which six flats generate the lattice of flats of the
  cycle matroid of the complete bipartite graph `K_{2,3}`.
* `TopComb.TutteHomotopy.ContainsElementaryCycles 𝒞`: the family `𝒞` contains all of these
  triangles and squares.

The file also introduces the homotopy classes of walks, `TopComb.TutteHomotopy.WalkClass`, with
their composition.

## References

* W. T. Tutte, *A homotopy theorem for matroids. I*, Trans. Amer. Math. Soc. 88 (1958), 144–160.
* M. Baker, T. Jin, O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
  arXiv:2601.02582, Section 2.4.
-/

@[expose] public section

open SimpleGraph TopComb.PolygonComplexes

namespace TopComb.TutteHomotopy

/-! ### Homotopy classes of walks -/

section WalkClass

variable {V : Type*} {G : SimpleGraph V} (𝒞 : Set G.Subgraph) {u v w x y : V}

/-- The **homotopy classes of the walks** from `u` to `v`, with respect to the closed walks `u v u`
and the cycles of the family `𝒞`. -/
def WalkClass (u v : V) : Type _ := Quot (ElementaryHomotopy (CellLoop 𝒞) (u := u) (v := v))

/-- The homotopy class of a walk. -/
def cls (p : G.Walk u v) : WalkClass 𝒞 u v := Quot.mk _ p

variable {𝒞}

theorem cls_eq_iff {p q : G.Walk u v} :
    cls 𝒞 p = cls 𝒞 q ↔ WalkHomotopic (CellLoop 𝒞) p q := Quot.eq

/-- The composition of homotopy classes. -/
def WalkClass.comp : WalkClass 𝒞 u v → WalkClass 𝒞 v w → WalkClass 𝒞 u w :=
  Quot.map₂ Walk.append
    (fun p q q' h => by
      obtain ⟨a, r, b, hr⟩ := h
      rw [Walk.append_assoc, Walk.append_assoc]
      exact ⟨p.append a, r, b, hr⟩)
    fun p p' q h => by
      obtain ⟨a, r, b, hr⟩ := h
      rw [← Walk.append_assoc, ← Walk.append_assoc, ← Walk.append_assoc]
      exact ⟨a, r, b.append q, hr⟩

@[inherit_doc] scoped infixl:70 " ⬝ " => WalkClass.comp

theorem cls_append (p : G.Walk u v) (q : G.Walk v w) : cls 𝒞 (p.append q) = cls 𝒞 p ⬝ cls 𝒞 q := rfl

theorem comp_assoc (a : WalkClass 𝒞 u v) (b : WalkClass 𝒞 v w) (c : WalkClass 𝒞 w x) :
    a ⬝ b ⬝ c = a ⬝ (b ⬝ c) := by
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := b
  obtain ⟨r⟩ := c
  exact congrArg (cls 𝒞) (Walk.append_assoc p q r).symm

variable (𝒞) in
/-- The class of the walk along one edge. -/
def edge (h : G.Adj u v) : WalkClass 𝒞 u v := cls 𝒞 (.cons h .nil)

@[simp] theorem nil_comp (a : WalkClass 𝒞 u v) : cls 𝒞 .nil ⬝ a = a := by
  obtain ⟨p⟩ := a
  rfl

@[simp] theorem comp_nil (a : WalkClass 𝒞 u v) : a ⬝ cls 𝒞 .nil = a := by
  obtain ⟨p⟩ := a
  exact congrArg (cls 𝒞) (Walk.append_nil p)

theorem cls_cons (h : G.Adj u v) (p : G.Walk v w) : cls 𝒞 (.cons h p) = edge 𝒞 h ⬝ cls 𝒞 p := rfl

@[simp] theorem edge_comp_symm (h : G.Adj u v) : edge 𝒞 h ⬝ edge 𝒞 h.symm = cls 𝒞 .nil :=
  cls_eq_iff.2 (homotopic_nil_of_mem (.backtrack h))

theorem comp_reverse (p : G.Walk u v) : cls 𝒞 p ⬝ cls 𝒞 p.reverse = cls 𝒞 .nil :=
  cls_eq_iff.2 (append_reverse_homotopic (cellLoop_backtrack 𝒞) p)

theorem reverse_comp (p : G.Walk u v) : cls 𝒞 p.reverse ⬝ cls 𝒞 p = cls 𝒞 .nil := by
  have := comp_reverse (𝒞 := 𝒞) p.reverse
  rwa [Walk.reverse_reverse] at this

/-- Two walks are homotopic if the first one followed by the reverse of the second one is homotopic
to the trivial walk. -/
theorem cls_eq_of_comp_reverse {p q : G.Walk u v}
    (h : cls 𝒞 (p.append q.reverse) = cls 𝒞 .nil) : cls 𝒞 p = cls 𝒞 q := by
  rw [← comp_nil (cls 𝒞 p), ← reverse_comp q, ← comp_assoc, ← cls_append, h, nil_comp]

theorem cls_reverse_eq {p q : G.Walk u v} (h : cls 𝒞 p = cls 𝒞 q) :
    cls 𝒞 p.reverse = cls 𝒞 q.reverse := by
  rw [← comp_nil (cls 𝒞 p.reverse), ← comp_reverse q, ← comp_assoc, ← h, reverse_comp, nil_comp]

theorem edge_comp_of_triangle {h₁ : G.Adj u v} {h₂ : G.Adj v w} {h₃ : G.Adj w u}
    (h : (triangle h₁ h₂ h₃).toSubgraph ∈ 𝒞) : edge 𝒞 h₁ ⬝ edge 𝒞 h₂ = edge 𝒞 h₃.symm :=
  cls_eq_iff.2 (homotopic_of_triangle h)

theorem edge_comp_of_square {h₁ : G.Adj u v} {h₂ : G.Adj v w} {h₃ : G.Adj w x} {h₄ : G.Adj x u}
    (huw : u ≠ w) (hvx : v ≠ x) (h : (square h₁ h₂ h₃ h₄).toSubgraph ∈ 𝒞) :
    edge 𝒞 h₁ ⬝ edge 𝒞 h₂ = edge 𝒞 h₄.symm ⬝ edge 𝒞 h₃.symm :=
  cls_eq_iff.2 (homotopic_of_square huw hvx h)

end WalkClass

/-! ### The elementary cycles -/

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- **Squares of the third kind**: `P` is the intersection of the coatoms `X`, `Y`, `Z`, `T`, it has
corank three, and there are coatoms `A` and `B` in `Γ` such that every indecomposable flat of corank
two above `P` lies below `A` or `B`; the flats `X ⊓ Y` and `Z ⊓ T` lie below `A`, and `Y ⊓ Z` and
`T ⊓ X` lie below `B`. -/
def IsThirdKind (Γ : Set L) (X Y Z T : L) : Prop :=
  rk (X ⊓ Y ⊓ Z ⊓ T) + 3 = rk (⊤ : L) ∧ ∃ A B, IsCoatom A ∧ IsCoatom B ∧ A ∈ Γ ∧ B ∈ Γ ∧
    X ⊓ Y ≤ A ∧ Z ⊓ T ≤ A ∧ Y ⊓ Z ≤ B ∧ T ⊓ X ≤ B ∧
    ∀ K, Indecomposable K → rk K + 2 = rk (⊤ : L) → X ⊓ Y ⊓ Z ⊓ T ≤ K → K ≤ A ∨ K ≤ B

/-- The rank function of the cycle matroid of the complete bipartite graph `K_{2,3}`. The six edges
are the pairs `(i, ε)`, where the edges `(i, 0)` and `(i, 1)` form a path between the two vertices
of degree three. A set with at most three edges is independent, and a set with at least four edges has
rank four unless it is one of the three cycles of length four. -/
def thetaRank (S : Finset (Fin 3 × Fin 2)) : ℕ :=
  if S.card ≤ 3 then S.card else if ∃ i, ∀ e ∈ S, e.1 ≠ i then 3 else 4

/-- The edges of `K_{2,3}` that do not lie on the path number `i`; they form a cycle of length
four. -/
def thetaCycle (i : Fin 3) : Finset (Fin 3 × Fin 2) := Finset.univ.filter fun e => e.1 ≠ i

/-- One edge of every path in `K_{2,3}`. -/
def thetaTransversal (s : Fin 3 → Fin 2) : Finset (Fin 3 × Fin 2) :=
  Finset.univ.filter fun e => e.2 = s e.1

/-- The flats `b e` of a geometric lattice generate above the flat `P` of corank four the lattice of
flats of the cycle matroid of `K_{2,3}`. The three flats generated by the two edges of a path are
decomposable in the whole lattice. The coatoms in the cut `Γ` are four of the eight coatoms that are
generated by one edge of every path. -/
structure ThetaFrame (Γ : Set L) (P : L) (b : Fin 3 × Fin 2 → L) : Prop where
  /-- The flat `P` has corank four. -/
  corank : rk P + 4 = rk (⊤ : L)
  /-- The rank function. -/
  rank : ∀ S : Finset (Fin 3 × Fin 2), rk (P ⊔ S.sup b) = rk P + thetaRank S
  /-- The flats generated by the two edges of a path. -/
  decomposable : ∀ i, Decomposable (P ⊔ (b (i, 0) ⊔ b (i, 1)))
  /-- The coatoms generated by one edge of every path. -/
  transversal_mem_iff : ∀ s : Fin 3 → Fin 2,
    P ⊔ (thetaTransversal s).sup b ∈ Γ ↔ Even (∑ i, (s i : ℕ))
  /-- The coatoms generated by a cycle of length four. -/
  cycle_notMem : ∀ i, P ⊔ (thetaCycle i).sup b ∉ Γ

/-- **Squares of the fourth kind**: the coatoms `X` and `Z` are generated by two of the cycles of
length four in `K_{2,3}`, and `Y` and `T` by one edge of every path. -/
def IsFourthKind (Γ : Set L) (X Y Z T : L) : Prop :=
  ∃ (P : L) (b : Fin 3 × Fin 2 → L), ThetaFrame Γ P b ∧
    X = P ⊔ (thetaCycle 2).sup b ∧ Y = P ⊔ (thetaTransversal ![0, 0, 1]).sup b ∧
    Z = P ⊔ (thetaCycle 1).sup b ∧ T = P ⊔ (thetaTransversal ![1, 1, 1]).sup b

/-- A family `𝒞` of subgraphs of the Tutte graph contains the elementary triangles and the squares
of the third kind. -/
structure ContainsPlanarCycles (Γ : Set L) (𝒞 : Set (tutteGraph Γ).Subgraph) : Prop where
  /-- Triangles whose intersection has corank at most three. -/
  triangle : ∀ ⦃X Y Z : OffCoatom Γ⦄ (h₁ : (tutteGraph Γ).Adj X Y) (h₂ : (tutteGraph Γ).Adj Y Z)
    (h₃ : (tutteGraph Γ).Adj Z X), rk (⊤ : L) ≤ rk (X.1 ⊓ Y.1 ⊓ Z.1) + 3 →
    (triangle h₁ h₂ h₃).toSubgraph ∈ 𝒞
  /-- Squares of the third kind. -/
  square : ∀ ⦃X Y Z T : OffCoatom Γ⦄ (h₁ : (tutteGraph Γ).Adj X Y) (h₂ : (tutteGraph Γ).Adj Y Z)
    (h₃ : (tutteGraph Γ).Adj Z T) (h₄ : (tutteGraph Γ).Adj T X), X ≠ Z → Y ≠ T →
    IsThirdKind Γ X.1 Y.1 Z.1 T.1 → (square h₁ h₂ h₃ h₄).toSubgraph ∈ 𝒞

/-- A family `𝒞` of subgraphs of the Tutte graph **contains the elementary cycles**: the triangles
whose intersection has corank at most three, and the squares of the third and fourth kind. -/
structure ContainsElementaryCycles (Γ : Set L) (𝒞 : Set (tutteGraph Γ).Subgraph) : Prop
    extends ContainsPlanarCycles Γ 𝒞 where
  /-- Squares of the fourth kind. -/
  square_four : ∀ ⦃X Y Z T : OffCoatom Γ⦄ (h₁ : (tutteGraph Γ).Adj X Y)
    (h₂ : (tutteGraph Γ).Adj Y Z) (h₃ : (tutteGraph Γ).Adj Z T) (h₄ : (tutteGraph Γ).Adj T X),
    X ≠ Z → Y ≠ T → IsFourthKind Γ X.1 Y.1 Z.1 T.1 →
    (PolygonComplexes.square h₁ h₂ h₃ h₄).toSubgraph ∈ 𝒞

/-- Triangles above a flat `P` of corank at most three. -/
theorem ContainsPlanarCycles.edge_comp [Finite L] [IsUpperModularLattice L] {Γ : Set L}
    {𝒞 : Set (tutteGraph Γ).Subgraph} (h𝒞 : ContainsPlanarCycles Γ 𝒞) {P : L}
    (hP : rk (⊤ : L) ≤ rk P + 3) {X Y Z : OffCoatom Γ} (hX : P ≤ X.1) (hY : P ≤ Y.1)
    (hZ : P ≤ Z.1) (h₁ : (tutteGraph Γ).Adj X Y) (h₂ : (tutteGraph Γ).Adj Y Z)
    (h₃ : (tutteGraph Γ).Adj X Z) : edge 𝒞 h₁ ⬝ edge 𝒞 h₂ = edge 𝒞 h₃ :=
  edge_comp_of_triangle (h₃ := h₃.symm) (h𝒞.triangle h₁ h₂ h₃.symm
    (hP.trans (by have := rk_le (le_inf (le_inf hX hY) hZ); omega)))

end TopComb.TutteHomotopy
