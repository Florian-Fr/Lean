module

public import TopComb.TutteHomotopy.Deletion
public import TopComb.TutteHomotopy.FanoPlane
public import TopComb.PolygonComplexes.Cells

/-!
# The Tutte complex of a geometric lattice and a point

Let `a` be a point of a finite geometric lattice `L`. The vertices of the Tutte graph are the
copoints that do not contain `a`; two of them are adjacent if they intersect in a coline and some
point different from `a` lies in neither of them. The Tutte complex arises from the graph by
attaching 2-cells to certain triangles and squares.

* `TopComb.TutteHomotopy.pointGraph a`: the Tutte graph.
* `TopComb.TutteHomotopy.IsPlanarSquare`: the condition on squares whose copoints intersect in a
  coplane.
* `TopComb.TutteHomotopy.planarCycles a`: the triangles whose intersection has corank at most three
  and these squares.
* `TopComb.TutteHomotopy.isPlanarSquare_of_isThirdKind`: squares of the third kind for the modular
  cut of the flats above `a` satisfy the condition.
* `TopComb.TutteHomotopy.homotopic_map`, `TopComb.TutteHomotopy.homotopic_of_pointCut`: the passage
  between `L` and the lattice without the point `a`.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6.
* W. T. Tutte, *A homotopy theorem for matroids. I*, Trans. Amer. Math. Soc. 88 (1958), 144–160.
-/

@[expose] public section

open SimpleGraph Matroid TopComb.PolygonComplexes TopComb.MatroidGeometry

namespace TopComb.TutteHomotopy

/-! ### Homotopies and graph homomorphisms -/

/-- Homotopies are preserved by injective graph homomorphisms. -/
theorem homotopic_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G →g G')
    (hf : Function.Injective f) {𝒞 : Set G'.Subgraph} {u v : V} {p q : G.Walk u v}
    (h : WalkHomotopic (CellLoop {C : G.Subgraph | C.map f ∈ 𝒞}) p q) :
    WalkHomotopic (CellLoop 𝒞) (p.map f) (q.map f) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel _ _ h =>
    obtain ⟨p, r, q, hr⟩ := h
    rw [Walk.map_append, Walk.map_append, Walk.map_append]
    refine .rel _ _ ⟨_, _, _, ?_⟩
    cases hr with
    | backtrack h => exact .backtrack (f.map_adj h)
    | cycle w hw h =>
      exact .cycle _ (hw.map hf) (by rw [Walk.toSubgraph_map]; exact h)

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-! ### The Tutte graph and its cells -/

/-- The copoints that do not contain the point `a`. -/
abbrev PointCopoint (a : L) : Type _ := {X : L // IsCoatom X ∧ ¬ a ≤ X}

/-- **The Tutte graph** of the geometric lattice `L` and the point `a`. -/
def pointGraph (a : L) : SimpleGraph (PointCopoint a) where
  Adj X Y := X ≠ Y ∧ rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : L) ∧
    ∃ p, IsAtom p ∧ p ≠ a ∧ ¬ p ≤ X.1 ∧ ¬ p ≤ Y.1
  symm := ⟨fun X Y h => ⟨h.1.symm, by rw [inf_comm]; exact h.2.1,
    let ⟨p, h₁, h₂, h₃, h₄⟩ := h.2.2; ⟨p, h₁, h₂, h₄, h₃⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Four copoints whose intersection `P` is a coplane, such that either the coline `P ⊔ a` is
covered by exactly two copoints or the interval `[P, ⊤]` is isomorphic to the lattice of flats of
the Fano matroid without one point. -/
def IsPlanarSquare (a X Y Z T : L) : Prop :=
  rk (X ⊓ Y ⊓ Z ⊓ T) + 3 = rk (⊤ : L) ∧ ({H | X ⊓ Y ⊓ Z ⊓ T ⊔ a ⋖ H}.ncard = 2 ∨
    ∃ x : Fin 7, Nonempty (Set.Icc (X ⊓ Y ⊓ Z ⊓ T) ⊤ ≃o Flats (fano ＼ {x})))

/-- The triangles of the Tutte graph whose intersection has corank at most three. -/
def triangleCycles (a : L) : Set (pointGraph a).Subgraph :=
  {C | ∃ (X Y Z : PointCopoint a) (h₁ : (pointGraph a).Adj X Y) (h₂ : (pointGraph a).Adj Y Z)
    (h₃ : (pointGraph a).Adj Z X), rk (⊤ : L) ≤ rk (X.1 ⊓ Y.1 ⊓ Z.1) + 3 ∧
      C = (triangle h₁ h₂ h₃).toSubgraph}

/-- The squares of the Tutte graph that satisfy a condition on their four copoints. -/
def squareCycles (a : L) (R : L → L → L → L → Prop) : Set (pointGraph a).Subgraph :=
  {C | ∃ (X Y Z T : PointCopoint a) (h₁ : (pointGraph a).Adj X Y) (h₂ : (pointGraph a).Adj Y Z)
    (h₃ : (pointGraph a).Adj Z T) (h₄ : (pointGraph a).Adj T X), X ≠ Z ∧ Y ≠ T ∧
      R X.1 Y.1 Z.1 T.1 ∧ C = (square h₁ h₂ h₃ h₄).toSubgraph}

/-- The triangles whose intersection has corank at most three, and the squares that satisfy the
condition `IsPlanarSquare`. -/
def planarCycles (a : L) : Set (pointGraph a).Subgraph :=
  triangleCycles a ∪ squareCycles a (IsPlanarSquare a)

theorem isCycleFamily_triangleCycles (a : L) : IsCycleFamily (triangleCycles a) := by
  rintro C ⟨X, Y, Z, h₁, h₂, h₃, -, rfl⟩
  exact ⟨X, _, isCycle_triangle .., rfl⟩

theorem isCycleFamily_squareCycles (a : L) (R : L → L → L → L → Prop) :
    IsCycleFamily (squareCycles a R) := by
  rintro C ⟨X, Y, Z, T, h₁, h₂, h₃, h₄, h, h', -, rfl⟩
  exact ⟨X, _, (isCycle_square_iff ..).2 ⟨h, h'⟩, rfl⟩

theorem _root_.TopComb.PolygonComplexes.IsCycleFamily.union {V : Type*} {G : SimpleGraph V}
    {𝒞 𝒟 : Set G.Subgraph} (h : IsCycleFamily 𝒞) (h' : IsCycleFamily 𝒟) :
    IsCycleFamily (𝒞 ∪ 𝒟) := fun C hC => hC.elim (h C) (h' C)

theorem isCycleFamily_planarCycles (a : L) : IsCycleFamily (planarCycles a) :=
  (isCycleFamily_triangleCycles a).union (isCycleFamily_squareCycles a _)

variable [Finite L] [IsUpperModularLattice L] [IsAtomistic L] {a : L}

/-! ### The Fano plane without one point -/

section SixPoints

variable {P A B C D u c α₁ α₂ β₁ β₂ : L}

/-- Two different coatoms have at most one common point above a flat of corank three. -/
theorem coatom_eq_of_two {K K' : L} (hr : rk P + 3 = rk (⊤ : L)) (hK : P ⋖ K) (hK' : P ⋖ K')
    (hne : K ≠ K') (hA : IsCoatom A) (hB : IsCoatom B) (h₁ : K ≤ A) (h₂ : K' ≤ A) (h₃ : K ≤ B)
    (h₄ : K' ≤ B) : A = B := by
  have h := rk_sup_of_covBy hK hK' hne
  have hc : IsCoatom (K ⊔ K') := isCoatom_iff_rk.2 (by omega)
  rw [← coatom_eq_of_le hc hA (sup_le h₁ h₂), coatom_eq_of_le hc hB (sup_le h₃ h₄)]

/-- Six points `u`, `c`, `α₁`, `α₂`, `β₁`, `β₂` above a flat `P` of corank three with the four lines
`{u, α₁, α₂}`, `{u, β₁, β₂}`, `{c, α₁, β₁}`, `{c, α₂, β₂}` form a Fano plane without one point. -/
theorem nonempty_orderIso_of_six_points (hr : rk P + 3 = rk (⊤ : L)) (hA : IsCoatom A)
    (hB : IsCoatom B) (hC : IsCoatom C) (hD : IsCoatom D) (hAB : A ≠ B) (hCD : C ≠ D)
    (hu : P ⋖ u) (hc : P ⋖ c) (h₁ : P ⋖ α₁) (h₂ : P ⋖ α₂) (h₃ : P ⋖ β₁) (h₄ : P ⋖ β₂)
    (uA : u ≤ A) (uB : u ≤ B) (cC : c ≤ C) (cD : c ≤ D) (α₁A : α₁ ≤ A) (α₂A : α₂ ≤ A)
    (β₁B : β₁ ≤ B) (β₂B : β₂ ≤ B) (α₁C : α₁ ≤ C) (α₂D : α₂ ≤ D) (β₁C : β₁ ≤ C) (β₂D : β₂ ≤ D)
    (cA : ¬ c ≤ A) (cB : ¬ c ≤ B) (hα₁ : u ≠ α₁) (hα₂ : u ≠ α₂) (hβ₁ : u ≠ β₁) (hβ₂ : u ≠ β₂)
    (hall : ∀ K, P ⋖ K → K = u ∨ K = c ∨ K = α₁ ∨ K = α₂ ∨ K = β₁ ∨ K = β₂) :
    Nonempty (Set.Icc P ⊤ ≃o Flats (fano ＼ {0})) := by
  have cα₁ : c ≠ α₁ := fun e => cA (e ▸ α₁A)
  have cα₂ : c ≠ α₂ := fun e => cA (e ▸ α₂A)
  have cβ₁ : c ≠ β₁ := fun e => cB (e ▸ β₁B)
  have cβ₂ : c ≠ β₂ := fun e => cB (e ▸ β₂B)
  have uC : ¬ u ≤ C := fun h => cA (coatom_eq_of_two hr hu h₁ hα₁ hA hC uA α₁A h α₁C ▸ cC)
  have uD : ¬ u ≤ D := fun h => cA (coatom_eq_of_two hr hu h₂ hα₂ hA hD uA α₂A h α₂D ▸ cD)
  have α₁B : ¬ α₁ ≤ B := fun h => hAB (coatom_eq_of_two hr hu h₁ hα₁ hA hB uA α₁A uB h)
  have α₂B : ¬ α₂ ≤ B := fun h => hAB (coatom_eq_of_two hr hu h₂ hα₂ hA hB uA α₂A uB h)
  have β₁A : ¬ β₁ ≤ A := fun h => hAB (coatom_eq_of_two hr hu h₃ hβ₁ hA hB uA h uB β₁B)
  have β₂A : ¬ β₂ ≤ A := fun h => hAB (coatom_eq_of_two hr hu h₄ hβ₂ hA hB uA h uB β₂B)
  have α₁D : ¬ α₁ ≤ D := fun h => hCD (coatom_eq_of_two hr hc h₁ cα₁ hC hD cC α₁C cD h)
  have α₂C : ¬ α₂ ≤ C := fun h => hCD (coatom_eq_of_two hr hc h₂ cα₂ hC hD cC h cD α₂D)
  have β₁D : ¬ β₁ ≤ D := fun h => hCD (coatom_eq_of_two hr hc h₃ cβ₁ hC hD cC β₁C cD h)
  have β₂C : ¬ β₂ ≤ C := fun h => hCD (coatom_eq_of_two hr hc h₄ cβ₂ hC hD cC h cD β₂D)
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin 7 → L, φ = ![⊥, u, α₁, c, α₂, β₁, β₂] := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin 7 → L, H = ![⊥, A, C, D, ⊥, B, ⊥] := ⟨_, rfl⟩
  have φ₁ : φ 1 = u := by simp [hφ]
  have φ₂ : φ 2 = α₁ := by simp [hφ]
  have φ₃ : φ 3 = c := by simp [hφ]
  have φ₄ : φ 4 = α₂ := by simp [hφ]
  have φ₅ : φ 5 = β₁ := by simp [hφ]
  have φ₆ : φ 6 = β₂ := by simp [hφ]
  have H₁ : H 1 = A := by simp [hH]
  have H₂ : H 2 = C := by simp [hH]
  have H₃ : H 3 = D := by simp [hH]
  have H₅ : H 5 = B := by simp [hH]
  have six : ∀ {Q : Fin 7 → Prop}, Q 1 → Q 2 → Q 3 → Q 4 → Q 5 → Q 6 → ∀ e, e ≠ 0 → Q e := by
    intro Q q₁ q₂ q₃ q₄ q₅ q₆ e he
    fin_cases e
    exacts [absurd rfl he, q₁, q₂, q₃, q₄, q₅, q₆]
  have four : ∀ {Q : Fin 7 → Prop}, Q 1 → Q 2 → Q 3 → Q 5 → ∀ i, 0 ∉ fanoLine i → Q i := by
    intro Q q₁ q₂ q₃ q₅ i hi
    fin_cases i
    exacts [absurd (by decide) hi, q₁, q₂, q₃, absurd (by decide) hi, q₅, absurd (by decide) hi]
  have table : ∀ i, 0 ∉ fanoLine i → ∀ e, e ≠ 0 → (φ e ≤ H i ↔ e ∈ fanoLine i) := by
    refine four ?_ ?_ ?_ ?_ <;> refine six ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [φ₁, φ₂, φ₃, φ₄, φ₅, φ₆, H₁, H₂, H₃, H₅] <;>
      first
        | exact iff_of_true (by assumption) (by decide)
        | exact iff_of_false (by assumption) (by decide)
  have dist : ∀ e f : Fin 7, e ≠ 0 → f ≠ 0 →
      (∀ i, 0 ∉ fanoLine i → (e ∈ fanoLine i ↔ f ∈ fanoLine i)) → e = f := by decide
  refine nonempty_orderIso_fano_delete hr φ H (six ?_ ?_ ?_ ?_ ?_ ?_) (fun e f he hf hef =>
    dist e f he hf fun i hi => ?_) (fun K hK => ?_) (four ?_ ?_ ?_ ?_) fun i e hi he =>
      table i hi e he
  any_goals simpa only [φ₁, φ₂, φ₃, φ₄, φ₅, φ₆, H₁, H₂, H₃, H₅]
  · rw [← table i hi e he, ← table i hi f hf, hef]
  · rcases hall K hK with h | h | h | h | h | h
    exacts [⟨1, by decide, h.trans φ₁.symm⟩, ⟨3, by decide, h.trans φ₃.symm⟩,
      ⟨2, by decide, h.trans φ₂.symm⟩, ⟨4, by decide, h.trans φ₄.symm⟩,
      ⟨5, by decide, h.trans φ₅.symm⟩, ⟨6, by decide, h.trans φ₆.symm⟩]

end SixPoints

/-! ### Squares of the third kind -/

open PointDeletion

/-- **Squares of the third kind** for the modular cut of the flats above `a` satisfy the condition
`IsPlanarSquare`. -/
theorem isPlanarSquare_of_isThirdKind (htop : IsOff a (⊤ : L)) {X Y Z T : OffCoatom (pointCut a)}
    (hXY : (tutteGraph (pointCut a)).Adj X Y) (hYZ : (tutteGraph (pointCut a)).Adj Y Z)
    (hZT : (tutteGraph (pointCut a)).Adj Z T) (hTX : (tutteGraph (pointCut a)).Adj T X)
    (h : IsThirdKind (pointCut a) X.1 Y.1 Z.1 T.1) :
    IsPlanarSquare a X.1.1 Y.1.1 Z.1.1 T.1.1 := by
  obtain ⟨hr, A, B, hA, hB, hAΓ, hBΓ, k₁A, k₃A, k₂B, k₄B, hall⟩ := h
  have hPc : (X.1 ⊓ Y.1 ⊓ Z.1 ⊓ T.1).1 = X.1.1 ⊓ Y.1.1 ⊓ Z.1.1 ⊓ T.1.1 := by
    have e₁ : (X.1 ⊓ Y.1).1 = X.1.1 ⊓ Y.1.1 := coe_inf_of_not_le X.2.2
    have n₁ : ¬ a ≤ (X.1 ⊓ Y.1).1 := fun h' => X.2.2 ((h'.trans e₁.le).trans inf_le_left)
    have e₂ : (X.1 ⊓ Y.1 ⊓ Z.1).1 = (X.1 ⊓ Y.1).1 ⊓ Z.1.1 := coe_inf_of_not_le n₁
    have n₂ : ¬ a ≤ (X.1 ⊓ Y.1 ⊓ Z.1).1 := fun h' => n₁ ((h'.trans e₂.le).trans inf_le_left)
    rw [coe_inf_of_not_le n₂, e₂, e₁]
  have hPi : Indecomposable (X.1 ⊓ Y.1 ⊓ Z.1 ⊓ T.1) :=
    ((indecomposable_of_adj hXY).inf (indecomposable_of_isCoatom Z.2.1)
      fun hc => hYZ.2.2 (hc.mono inf_le_right le_rfl)).inf (indecomposable_of_isCoatom T.2.1)
      fun hc => hZT.2.2 (hc.mono inf_le_right le_rfl)
  obtain ⟨P, hP⟩ : ∃ P, P = X.1 ⊓ Y.1 ⊓ Z.1 ⊓ T.1 := ⟨_, rfl⟩
  rw [← hP] at hr hall hPi hPc
  have PX : P ≤ X.1 := hP ▸ inf_le_left.trans (inf_le_left.trans inf_le_left)
  have PY : P ≤ Y.1 := hP ▸ inf_le_left.trans (inf_le_left.trans inf_le_right)
  have PZ : P ≤ Z.1 := hP ▸ inf_le_left.trans inf_le_right
  have PT : P ≤ T.1 := hP ▸ inf_le_right
  have hr' : rk P.1 + 3 = rk (⊤ : L) := by
    rw [← rk_pointDeletion, ← rk_top_pointDeletion htop, hr]
  have cov : ∀ {K : PointDeletion a}, P ≤ K → rk K + 2 = rk (⊤ : PointDeletion a) → P.1 ⋖ K.1 :=
    fun h₁ h₂ => covBy_iff.1 (covBy_iff_rk.2 ⟨h₁, by omega⟩)
  have coat : ∀ {H : PointDeletion a}, IsCoatom H → IsCoatom H.1 := fun h =>
    (isCoatom_pointDeletion htop).1 h
  have two : ∀ {K K' H H' : PointDeletion a}, P ≤ K → rk K + 2 = rk (⊤ : PointDeletion a) →
      P ≤ K' → rk K' + 2 = rk (⊤ : PointDeletion a) → K ≠ K' → IsCoatom H → IsCoatom H' →
      K ≤ H → K' ≤ H → K ≤ H' → K' ≤ H' → H = H' := fun h₁ h₂ h₃ h₄ hne h₅ h₆ h₇ h₈ h₉ h₁₀ =>
    Subtype.ext (coatom_eq_of_two hr' (cov h₁ h₂) (cov h₃ h₄) (fun e => hne (Subtype.ext e))
      (coat h₅) (coat h₆) h₇ h₈ h₉ h₁₀)
  -- the four points of the square
  obtain ⟨K₁, e₁⟩ : ∃ K, K = X.1 ⊓ Y.1 := ⟨_, rfl⟩
  obtain ⟨K₂, e₂⟩ : ∃ K, K = Y.1 ⊓ Z.1 := ⟨_, rfl⟩
  obtain ⟨K₃, e₃⟩ : ∃ K, K = Z.1 ⊓ T.1 := ⟨_, rfl⟩
  obtain ⟨K₄, e₄⟩ : ∃ K, K = T.1 ⊓ X.1 := ⟨_, rfl⟩
  have r₁ := hXY.2.1
  have r₂ := hYZ.2.1
  have r₃ := hZT.2.1
  have r₄ := hTX.2.1
  have p₁ : P ≤ K₁ := e₁ ▸ le_inf PX PY
  have p₂ : P ≤ K₂ := e₂ ▸ le_inf PY PZ
  have p₃ : P ≤ K₃ := e₃ ▸ le_inf PZ PT
  have p₄ : P ≤ K₄ := e₄ ▸ le_inf PT PX
  have K₁X : K₁ ≤ X.1 := e₁ ▸ inf_le_left
  have K₁Y : K₁ ≤ Y.1 := e₁ ▸ inf_le_right
  have K₂Y : K₂ ≤ Y.1 := e₂ ▸ inf_le_left
  have K₂Z : K₂ ≤ Z.1 := e₂ ▸ inf_le_right
  have K₃Z : K₃ ≤ Z.1 := e₃ ▸ inf_le_left
  have K₃T : K₃ ≤ T.1 := e₃ ▸ inf_le_right
  have K₄T : K₄ ≤ T.1 := e₄ ▸ inf_le_left
  have K₄X : K₄ ≤ X.1 := e₄ ▸ inf_le_right
  rw [← e₁] at r₁ k₁A
  rw [← e₂] at r₂ k₂B
  rw [← e₃] at r₃ k₃A
  rw [← e₄] at r₄ k₄B
  have n₁₃ : K₁ ≠ K₃ := fun e => by
    have := rk_le (hP ▸ le_inf (le_inf (le_inf K₁X K₁Y) (e ▸ K₃Z)) (e ▸ K₃T) : K₁ ≤ P)
    omega
  have n₂₄ : K₂ ≠ K₄ := fun e => by
    have := rk_le (hP ▸ le_inf (le_inf (le_inf (e ▸ K₄X) K₂Y) K₂Z) (e ▸ K₄T) : K₂ ≤ P)
    omega
  have hAB : A ≠ B := by
    rintro rfl
    by_cases h₁₂ : K₁ = K₂
    · exact Z.2.2 (two p₂ r₂ p₃ r₃ (fun e => n₁₃ (h₁₂.trans e)) hA Z.2.1 k₂B k₃A K₂Z K₃Z ▸ hAΓ)
    · exact Y.2.2 (two p₁ r₁ p₂ r₂ h₁₂ hA Y.2.1 k₁A k₂B K₁Y K₂Y ▸ hAΓ)
  have cA := coat hA
  have cB := coat hB
  have hAB' : A.1 ≠ B.1 := fun e => hAB (Subtype.ext e)
  have haP : ¬ a ≤ P.1 := fun h' => X.2.2 (h'.trans PX)
  have hPA : P ≤ A := p₁.trans k₁A
  have hPB : P ≤ B := p₂.trans k₂B
  have uA : P.1 ⊔ a ≤ A.1 := sup_le hPA hAΓ
  have uB : P.1 ⊔ a ≤ B.1 := sup_le hPB hBΓ
  -- `P ⊔ a` covers `P`
  have hu : P.1 ⋖ P.1 ⊔ a := by
    have h₁ := rk_lt (left_lt_sup.2 haP)
    have h₂ := rk_lt (uA.lt_of_ne fun e => hAB' (coatom_eq_of_le cA cB (e ▸ uB)))
    have h₃ := isCoatom_iff_rk.1 cA
    exact covBy_iff_rk.2 ⟨le_sup_left, by omega⟩
  have ru := rk_of_covBy hu
  refine ⟨by rw [← hPc, hr'], ?_⟩
  rw [← hPc]
  by_cases hH : ∀ H, P.1 ⊔ a ⋖ H → H = A.1 ∨ H = B.1
  · left
    rw [Set.ncard_eq_two]
    refine ⟨A.1, B.1, hAB', Set.ext fun H => ⟨hH H, ?_⟩⟩
    have h₁ := isCoatom_iff_rk.1 cA
    have h₂ := isCoatom_iff_rk.1 cB
    rintro (rfl | rfl)
    · exact covBy_iff_rk.2 ⟨uA, by omega⟩
    · exact covBy_iff_rk.2 ⟨uB, by omega⟩
  right
  push Not at hH
  obtain ⟨H, huH, hHA, hHB⟩ := hH
  have cH : IsCoatom H := isCoatom_iff_rk.2 (by have := rk_of_covBy huH; omega)
  -- a further point on the line `H`
  obtain ⟨p, hp, hpH, hpu⟩ := TutteHomotopy.exists_atom_of_lt huH.lt
  have hpa : p ≠ a := fun e => hpu (e.le.trans le_sup_right)
  have hpP : ¬ p ≤ P.1 := fun h' => hpu (h'.trans le_sup_left)
  have hcP : P.1 ⋖ P.1 ⊔ p := covBy_sup_atom hp hpP
  obtain ⟨c, hc⟩ : ∃ c : PointDeletion a, c.1 = P.1 ⊔ p :=
    ⟨⟨P.1 ⊔ p, P.2.sup (isOff_of_isAtom hp hpa)⟩, rfl⟩
  have Pc : P ≤ c := le_iff.2 (hc ▸ le_sup_left)
  have rc : rk c + 2 = rk (⊤ : PointDeletion a) := by
    have := rk_of_covBy hcP
    rw [rk_pointDeletion, hc, rk_top_pointDeletion htop]
    omega
  have notLe : ∀ {V : PointDeletion a}, IsCoatom V.1 → P.1 ⊔ a ≤ V.1 → H ≠ V.1 → ¬ c ≤ V := by
    intro V cV uV hne h'
    have h₁ := inf_eq_of_corank_two (by omega) cH cV hne huH.le uV
    exact hpu (h₁ ▸ le_inf hpH ((le_sup_right.trans hc.ge).trans h'))
  have ncA : ¬ c ≤ A := notLe cA uA hHA
  have ncB : ¬ c ≤ B := notLe cB uB hHB
  have hcd : Decomposable c := by
    by_contra h'
    exact (hall c h' rc Pc).elim ncA ncB
  obtain ⟨C, D, hC, hD, hCD, hinf, -, -⟩ := hcd.exists_coatoms rc
  have cC : c ≤ C := hinf ▸ inf_le_left
  have cD : c ≤ D := hinf ▸ inf_le_right
  have hCD' : C.1 ≠ D.1 := fun e => hCD (Subtype.ext e)
  have onLine : ∀ {K}, P ≤ K → rk K + 2 = rk (⊤ : PointDeletion a) → K ≤ C ∨ K ≤ D :=
    fun h₁ h₂ => le_or_le_of_corank_three hr hcd rc Pc hC hD hCD cC cD h₁ h₂
  have onAB : ∀ {K}, P ≤ K → rk K + 2 = rk (⊤ : PointDeletion a) → K ≠ c → K ≤ A ∨ K ≤ B :=
    fun h₁ h₂ hne => hall _ (indecomposable_of_corank_three hPi hr hcd rc Pc h₁ h₂ hne) h₂ h₁
  -- the points of the square lie on both lines through `c`
  have key : ∀ {α₁ α₂ β₁ β₂ : PointDeletion a}, P ≤ α₁ → P ≤ α₂ → P ≤ β₁ → P ≤ β₂ →
      rk α₁ + 2 = rk (⊤ : PointDeletion a) → rk α₂ + 2 = rk (⊤ : PointDeletion a) →
      rk β₁ + 2 = rk (⊤ : PointDeletion a) → rk β₂ + 2 = rk (⊤ : PointDeletion a) →
      ¬ a ≤ α₁.1 → ¬ a ≤ α₂.1 → ¬ a ≤ β₁.1 → ¬ a ≤ β₂.1 → α₁ ≤ A → α₂ ≤ A → β₁ ≤ B → β₂ ≤ B →
      α₁ ≤ C → α₂ ≤ D → β₁ ≤ C → β₂ ≤ D →
      ∃ x : Fin 7, Nonempty (Set.Icc P.1 ⊤ ≃o Flats (fano ＼ {x})) := by
    intro α₁ α₂ β₁ β₂ P₁ P₂ P₃ P₄ s₁ s₂ s₃ s₄ n₁ n₂ n₃ n₄ A₁ A₂ B₁ B₂ C₁ D₁ C₂ D₂
    have hrα : ∀ {K V W : PointDeletion a}, rk K + 2 = rk (⊤ : PointDeletion a) → IsCoatom V →
        IsCoatom W → V ≠ W → K ≤ V → K ≤ W → ∀ {K'}, rk K' + 2 = rk (⊤ : PointDeletion a) →
        K' ≤ V → K' ≤ W → K'.1 = K.1 := by
      intro K V W hK hV hW hVW h₁ h₂ K' h₃ h₄ h₅
      have h₆ : K' ≤ K := inf_eq_of_corank_two hK hV hW hVW h₁ h₂ ▸ le_inf h₄ h₅
      have h₇ : K' = K := eq_of_rk_le h₆ (by omega)
      rw [h₇]
    have AC : A ≠ C := fun e => ncA (e ▸ cC)
    have AD : A ≠ D := fun e => ncA (e ▸ cD)
    have BC : B ≠ C := fun e => ncB (e ▸ cC)
    have BD : B ≠ D := fun e => ncB (e ▸ cD)
    have hne : ∀ {K : PointDeletion a}, ¬ a ≤ K.1 → P.1 ⊔ a ≠ K.1 := fun h' e =>
      h' (e ▸ le_sup_right)
    refine ⟨0, nonempty_orderIso_of_six_points hr' cA cB (coat hC) (coat hD) hAB' hCD' hu
      (cov Pc rc) (cov P₁ s₁) (cov P₂ s₂) (cov P₃ s₃) (cov P₄ s₄) uA uB cC cD A₁ A₂ B₁ B₂ C₁ D₁ C₂
      D₂ ncA ncB (hne n₁) (hne n₂) (hne n₃) (hne n₄) fun K hK => ?_⟩
    by_cases haK : a ≤ K
    · exact .inl ((hK.eq_or_eq le_sup_left (sup_le hK.le haK)).resolve_left
        fun e => haP (e ▸ le_sup_right)).symm
    refine .inr ?_
    obtain ⟨K', rfl⟩ : ∃ K' : PointDeletion a, K'.1 = K := ⟨⟨K, isOff_of_not_le haK⟩, rfl⟩
    have PK' : P ≤ K' := hK.le
    have rK' : rk K' + 2 = rk (⊤ : PointDeletion a) := by
      rw [rk_of_covBy (covBy_iff.2 hK)]
      omega
    by_cases hKc : K' = c
    · exact .inl (congrArg Subtype.val hKc)
    refine .inr ?_
    rcases onAB PK' rK' hKc with h₁ | h₁ <;> rcases onLine PK' rK' with h₂ | h₂
    · exact .inl (hrα s₁ hA hC AC A₁ C₁ rK' h₁ h₂)
    · exact .inr (.inl (hrα s₂ hA hD AD A₂ D₁ rK' h₁ h₂))
    · exact .inr (.inr (.inl (hrα s₃ hB hC BC B₁ C₂ rK' h₁ h₂)))
    · exact .inr (.inr (.inr (hrα s₄ hB hD BD B₂ D₂ rK' h₁ h₂)))
  have m₁ : ¬ a ≤ K₁.1 := fun h' => X.2.2 (h'.trans K₁X)
  have m₂ : ¬ a ≤ K₂.1 := fun h' => Y.2.2 (h'.trans K₂Y)
  have m₃ : ¬ a ≤ K₃.1 := fun h' => Z.2.2 (h'.trans K₃Z)
  have m₄ : ¬ a ≤ K₄.1 := fun h' => T.2.2 (h'.trans K₄T)
  have sepA : ∀ {V}, IsCoatom V → c ≤ V → K₁ ≤ V → K₃ ≤ V → False := fun hV cV h₁ h₃ =>
    ncA (two p₁ r₁ p₃ r₃ n₁₃ hA hV k₁A k₃A h₁ h₃ ▸ cV)
  have sepB : ∀ {V}, IsCoatom V → c ≤ V → K₂ ≤ V → K₄ ≤ V → False := fun hV cV h₁ h₃ =>
    ncB (two p₂ r₂ p₄ r₄ n₂₄ hB hV k₂B k₄B h₁ h₃ ▸ cV)
  rcases onLine p₁ r₁ with l₁ | l₁ <;> rcases onLine p₂ r₂ with l₂ | l₂
  · exact key p₁ p₃ p₂ p₄ r₁ r₃ r₂ r₄ m₁ m₃ m₂ m₄ k₁A k₃A k₂B k₄B l₁
      ((onLine p₃ r₃).resolve_left (sepA hC cC l₁)) l₂ ((onLine p₄ r₄).resolve_left (sepB hC cC l₂))
  · exact key p₁ p₃ p₄ p₂ r₁ r₃ r₄ r₂ m₁ m₃ m₄ m₂ k₁A k₃A k₄B k₂B l₁
      ((onLine p₃ r₃).resolve_left (sepA hC cC l₁))
      ((onLine p₄ r₄).resolve_right (sepB hD cD l₂)) l₂
  · exact key p₃ p₁ p₂ p₄ r₃ r₁ r₂ r₄ m₃ m₁ m₂ m₄ k₃A k₁A k₂B k₄B
      ((onLine p₃ r₃).resolve_right (sepA hD cD l₁)) l₁ l₂
      ((onLine p₄ r₄).resolve_left (sepB hC cC l₂))
  · exact key p₃ p₁ p₄ p₂ r₃ r₁ r₄ r₂ m₃ m₁ m₄ m₂ k₃A k₁A k₄B k₂B
      ((onLine p₃ r₃).resolve_right (sepA hD cD l₁)) l₁
      ((onLine p₄ r₄).resolve_right (sepB hD cD l₂)) l₂

/-! ### The passage between the two lattices -/

/-- The coatoms outside of the modular cut as copoints of `L`. -/
def toCopoint (htop : IsOff a (⊤ : L)) (X : OffCoatom (pointCut a)) : PointCopoint a :=
  ⟨X.1.1, (isCoatom_pointDeletion htop).1 X.2.1, X.2.2⟩

/-- The copoints that do not contain `a` as coatoms of the lattice without the point `a`. -/
def ofCopoint (htop : IsOff a (⊤ : L)) (X : PointCopoint a) : OffCoatom (pointCut a) :=
  ⟨⟨X.1, isOff_of_not_le X.2.2⟩, (isCoatom_pointDeletion htop).2 X.2.1, X.2.2⟩

omit [IsAtomistic L] in
theorem toCopoint_injective (htop : IsOff a (⊤ : L)) :
    Function.Injective (toCopoint htop) := fun X Y h => by
  have h' : X.1.1 = Y.1.1 := congrArg (fun Z : PointCopoint a => Z.1) h
  exact Subtype.ext (Subtype.ext h')

theorem adj_toCopoint_iff (htop : IsOff a (⊤ : L)) {X Y : OffCoatom (pointCut a)} :
    (pointGraph a).Adj (toCopoint htop X) (toCopoint htop Y) ↔
      (tutteGraph (pointCut a)).Adj X Y := by
  refine and_congr (toCopoint_injective htop).ne_iff (and_congr ?_ ?_)
  · rw [rk_pointDeletion, rk_top_pointDeletion htop, coe_inf_of_not_le X.2.2]
    rfl
  · rw [covering_iff]
    push Not
    rfl

/-- The passage to `L` as a homomorphism of graphs. -/
def toCopointHom (htop : IsOff a (⊤ : L)) : tutteGraph (pointCut a) →g pointGraph a :=
  ⟨toCopoint htop, (adj_toCopoint_iff htop).2⟩

/-- The passage from `L` as a homomorphism of graphs. -/
def ofCopointHom (htop : IsOff a (⊤ : L)) : pointGraph a →g tutteGraph (pointCut a) :=
  ⟨ofCopoint htop, fun {X Y} h =>
    (adj_toCopoint_iff htop (X := ofCopoint htop X) (Y := ofCopoint htop Y)).1 h⟩

/-- Two walks in the Tutte graph of `L` and `a` are homotopic if the corresponding walks in the
Tutte graph of the modular cut are homotopic. -/
theorem homotopic_of_pointCut (htop : IsOff a (⊤ : L)) {𝒞 : Set (pointGraph a).Subgraph}
    (h : ∀ {X Y : OffCoatom (pointCut a)} (p q : (tutteGraph (pointCut a)).Walk X Y),
      WalkHomotopic (CellLoop {C | C.map (toCopointHom htop) ∈ 𝒞}) p q)
    {X Y : PointCopoint a} (p q : (pointGraph a).Walk X Y) :
    WalkHomotopic (CellLoop 𝒞) p q := by
  have key : ∀ {X Y : PointCopoint a} (p : (pointGraph a).Walk X Y),
      (p.map (ofCopointHom htop)).map (toCopointHom htop) = p := by
    intro X Y p
    induction p with
    | nil => rfl
    | cons h p ih => exact congrArg (Walk.cons h) ih
  have := homotopic_map (toCopointHom htop) (toCopoint_injective htop)
    (h (p.map (ofCopointHom htop)) (q.map (ofCopointHom htop)))
  rwa [key, key] at this

theorem rk_inf_toCopoint (htop : IsOff a (⊤ : L)) {X Y Z : OffCoatom (pointCut a)}
    (h : rk (⊤ : PointDeletion a) ≤ rk (X.1 ⊓ Y.1 ⊓ Z.1) + 3) :
    rk (⊤ : L) ≤ rk (X.1.1 ⊓ Y.1.1 ⊓ Z.1.1) + 3 := by
  have e₁ : (X.1 ⊓ Y.1).1 = X.1.1 ⊓ Y.1.1 := coe_inf_of_not_le X.2.2
  have n₁ : ¬ a ≤ (X.1 ⊓ Y.1).1 := fun h' => X.2.2 ((h'.trans e₁.le).trans inf_le_left)
  rwa [rk_pointDeletion (X.1 ⊓ Y.1 ⊓ Z.1), rk_top_pointDeletion htop, coe_inf_of_not_le n₁, e₁] at h

/-- The cells of the Tutte complex of `L` and `a` contain the elementary cycles of the first three
kinds for the modular cut. -/
theorem containsPlanarCycles (htop : IsOff a (⊤ : L)) {𝒞 : Set (pointGraph a).Subgraph}
    (h𝒞 : planarCycles a ⊆ 𝒞) :
    ContainsPlanarCycles (pointCut a) {C | C.map (toCopointHom htop) ∈ 𝒞} where
  triangle X Y Z h₁ h₂ h₃ hr := by
    refine h𝒞 (.inl ⟨_, _, _, (toCopointHom htop).map_adj h₁, (toCopointHom htop).map_adj h₂,
      (toCopointHom htop).map_adj h₃, rk_inf_toCopoint htop hr, ?_⟩)
    exact (Walk.toSubgraph_map _ _).symm
  square X Y Z T h₁ h₂ h₃ h₄ hXZ hYT h := by
    refine h𝒞 (.inr ⟨_, _, _, _, (toCopointHom htop).map_adj h₁, (toCopointHom htop).map_adj h₂,
      (toCopointHom htop).map_adj h₃, (toCopointHom htop).map_adj h₄,
      (toCopoint_injective htop).ne hXZ, (toCopoint_injective htop).ne hYT,
      isPlanarSquare_of_isThirdKind htop h₁ h₂ h₃ h₄ h, ?_⟩)
    exact (Walk.toSubgraph_map _ _).symm

end TopComb.TutteHomotopy
