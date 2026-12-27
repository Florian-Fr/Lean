module

public import TopComb.SelectionStructures.Matching
public import TopComb.SelectionStructures.Stair
public import TopComb.Combinatorics.Chessboard.Connectivity

/-!
# Connectivity of chessboard complexes of boards that contain a stair

Let `T` be a finite set of squares `(a, b)` of a board with rows `A` and columns `B`. The chessboard
complex of `T` consists of the nonempty sets of squares of `T` with at most one square in every row
and every column. It is the matching complex of the bipartite graph with the edges `T`, and here it
is used in the form `matchingOn squareEdge T`.

* `isConnBelow_of_containsStair`: **if `T` contains a stair for `D`, except for the squares in at
  most `e ≤ D` rows and at most `e` columns, then the chessboard complex of `T` is
  `(D - e - 1)`-connected.**
* `isLinkConnected_of_containsStair`: if `T` contains an `(a, b, d + 1)`-stair, then the link of
  every placement `σ` of at most `d` rooks on `T` is `(d - 1 - |σ|)`-connected.

This replaces a theorem of G. M. Ziegler, *Shellability of chessboard complexes*, Israel J. Math. 87
(1994), 97–110, on the vertex-decomposability of the skeleta of such complexes, which is used in
P. Soberón, *KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832.

The proof is an induction on `D` and `D - e`. Let `x` be the first square of the stair. If `x` is in
one of the `e` rows and `e` columns, and this remains true after a rotation of the board, then `T`
contains a stair for `D - 1` except for `e - 1` rows and columns. Otherwise consider first the board
in which `x` is the only square in its row and its column. Its complex is a cone. Then the other
squares of the stair in the row and the column of `x` are added. The squares that are not attacked
by such a square contain a stair for `D - 1` except for `e` rows and columns. Finally the remaining
squares of `T` are added. The squares that are not attacked by one of them contain the stair for `D`
except for `e + 1` rows and columns.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopologicalSpace

namespace TopComb.SelectionStructures

variable {A B : Type*}

/-- The square `(a, b)` of a board as an edge of the complete bipartite graph on `A` and `B`. -/
def squareEdge (v : A × B) : Finset (A ⊕ B) := Finset.disjSum {v.1} {v.2}

theorem squareEdge_nonempty (v : A × B) : (squareEdge v).Nonempty :=
  ⟨.inl v.1, by simp [squareEdge]⟩

theorem disjoint_squareEdge {v w : A × B} :
    Disjoint (squareEdge v) (squareEdge w) ↔ v.1 ≠ w.1 ∧ v.2 ≠ w.2 := by
  simp [squareEdge, disjoint_left]

/-- The faces of the chessboard complex of `T`. -/
theorem mem_matchingOn_squareEdge {T σ : Finset (A × B)} : σ ∈ matchingOn squareEdge T ↔
    σ.Nonempty ∧ σ ⊆ T ∧ Set.InjOn Prod.fst (σ : Set (A × B)) ∧
      Set.InjOn Prod.snd (σ : Set (A × B)) := by
  rw [mem_inducedComplex, mem_matchingComplex, and_assoc]
  refine and_congr_right fun _ => ?_
  rw [and_comm]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun v hv w hw he => ?_, fun v hv w hw he => ?_⟩,
    fun h v hv w hw hvw => disjoint_squareEdge.2 ⟨fun he => hvw (h.1 hv hw he),
      fun he => hvw (h.2 hv hw he)⟩⟩
  · by_contra hvw
    exact (disjoint_squareEdge.1 (h hv hw hvw)).1 he
  · by_contra hvw
    exact (disjoint_squareEdge.1 (h hv hw hvw)).2 he

/-- The chessboard complex of a finite board is the matching complex of the complete bipartite
graph. -/
theorem matchingComplex_squareEdge {A B : Type} [Fintype A] [Fintype B] :
    matchingComplex (squareEdge : A × B → Finset (A ⊕ B)) =
      Chessboard.rookPre (Equiv.refl (A × B)) univ univ := by
  rw [← inducedComplex_univ (matchingComplex squareEdge)]
  refine SetLike.ext fun σ => ?_
  rw [mem_matchingOn_squareEdge, Chessboard.mem_rookPre]
  simp

variable [DecidableEq A] [DecidableEq B]

/-- **The main step.** The first square `(f 0, g 0)` of the stair is not in the rows `R` and the
columns `C`. -/
private theorem isConnBelow_of_corner {D e m a b α β : ℕ} {f : ℕ → A} {g : ℕ → B} {R : Finset A}
    {C : Finset B} {T : Finset (A × B)} (h : IsStairIn D e a b α β f g R C T) (hR : f 0 ∉ R)
    (hC : g 0 ∉ C)
    (ih₁ : ∀ T' : Finset (A × B), ContainsStair D (e + 1) T' →
      IsConnBelow m (Nerve.Poly (matchingOn squareEdge T')))
    (ih₂ : ∀ D' (T' : Finset (A × B)), D = D' + 1 → ContainsStair D' e T' →
      IsConnBelow m (Nerve.Poly (matchingOn squareEdge T'))) :
    IsConnBelow (m + 1) (Nerve.Poly (matchingOn squareEdge T)) := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := h.index
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hx : (f 0, g 0) ∈ T := h.mem 0 0 ⟨ha, hb, by omega, by omega⟩ hR hC
  -- the squares of the copy of the stair
  let S : Finset (A × B) := T.filter fun v => ∃ i j, InStair a b α β i j ∧ v = (f i, g j)
  -- the board in which the first square is alone in its row and its column
  let T₀ : Finset (A × B) := insert (f 0, g 0) (T.filter fun v => v.1 ≠ f 0 ∧ v.2 ≠ g 0)
  have hT₀ : T₀ ⊆ T := insert_subset hx (filter_subset _ _)
  refine isConnBelow_matchingOn_of_subset squareEdge_nonempty (S₀ := T₀ ∪ S)
    (union_subset hT₀ (filter_subset _ _)) ?_ fun T' hT' _ v hv hvT' => ?_
  · refine isConnBelow_matchingOn_of_subset squareEdge_nonempty subset_union_left
      (isConnBelow_matchingOn_of_forall_disjoint (mem_insert_self _ _) (fun v hv hvx =>
        disjoint_squareEdge.2 (mem_filter.1 ((mem_insert.1 hv).resolve_left hvx)).2) _)
      fun T' hT' _ v hv hvT' => ?_
    obtain ⟨hvT, i, j, hij, rfl⟩ := mem_filter.1
      ((mem_union.1 hv).resolve_left fun h => hvT' (hT' h))
    have hvT₀ : (f i, g j) ∉ T₀ := fun h => hvT' (hT' h)
    have key : ∀ I J : Finset ℕ, 0 ∈ I → 0 ∈ J → i ∈ I → j ∈ J →
        (T.filter fun v => (∀ i < a, i ∈ I → v.1 ≠ f i) ∧ ∀ j < b, j ∈ J → v.2 ≠ g j) ⊆
          T'.filter fun v => Disjoint (squareEdge v) (squareEdge (f i, g j)) := by
      intro I J h0I h0J hiI hjJ w hw
      obtain ⟨hwT, hwI, hwJ⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨hT' (mem_insert_of_mem (mem_filter.2 ⟨hwT, hwI 0 ha h0I, hwJ 0 hb h0J⟩)),
        disjoint_squareEdge.2 ⟨hwI i hij.1 hiI, hwJ j hij.2.1 hjJ⟩⟩
    obtain ⟨hia, hjb, hi, hj⟩ := hij
    have hne : i ≠ 0 ∨ j ≠ 0 := by
      by_contra! h'
      obtain ⟨rfl, rfl⟩ := h'
      exact hvT₀ (mem_insert_self _ _)
    have h0 : i = 0 ∨ j = 0 := by
      by_contra! h'
      refine hvT₀ (mem_insert_of_mem (mem_filter.2 ⟨hvT, fun he => h'.1 ?_, fun he => h'.2 ?_⟩))
      · exact h.injOn_row hia ha he
      · exact h.injOn_col hjb hb he
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    rcases h0 with rfl | rfl
    · exact ih₂ D _ rfl ((h.containsStair_filter (h.index.corner (by omega) j)).mono
        (key _ _ (by simp) (by simp) (by simp) (by simp)))
    · exact ih₂ D _ rfl ((h.containsStair_filter (h.index.symm.corner (by omega) i).symm).mono
        (key _ _ (by simp) (by simp) (by simp) (by simp)))
  · have hS : ContainsStair D e T' := by
      refine ⟨a, b, α, β, f, g, R, C, h.index, h.injOn_row, h.injOn_col, fun i j hij hi hj => ?_,
        h.card_row, h.card_col⟩
      exact hT' (mem_union_right _ (mem_filter.2 ⟨h.mem i j hij hi hj, i, j, hij, rfl⟩))
    refine ih₁ _ ((hS.filter {v.1} {v.2} (n := 1) (by simp) (by simp)).mono fun w hw => ?_)
    obtain ⟨hwT, hw⟩ := mem_filter.1 hw
    rw [mem_singleton, mem_singleton] at hw
    exact mem_filter.2 ⟨hwT, disjoint_squareEdge.2 hw⟩

/-- **Boards that contain a stair.** Let `T` contain a copy of an `(a, b, D + 1)`-stair, except for
the squares in at most `e ≤ D` rows and at most `e` columns. Then the chessboard complex of `T` is
`(D - e - 1)`-connected. -/
theorem isConnBelow_of_containsStair {D e m : ℕ} (hD : D = e + m) {T : Finset (A × B)}
    (h : ContainsStair D e T) : IsConnBelow m (Nerve.Poly (matchingOn squareEdge T)) := by
  induction D generalizing e m T with
  | zero =>
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    obtain ⟨a, b, α, β, f, g, R, C, h, hR, hC⟩ | ⟨_, _, h, -⟩ := h.corner_or le_rfl
    · obtain ⟨h₁, h₂, h₃⟩ := h.index
      exact (isConnBelow_zero _).2 (nonempty_poly_matchingOn
        (h.mem 0 0 ⟨by omega, by omega, by omega, by omega⟩ hR hC))
    · exact (Nat.succ_ne_zero _ h.symm).elim
  | succ D ihD =>
    induction m generalizing e T with
    | zero =>
      obtain ⟨a, b, α, β, f, g, R, C, h, hR, hC⟩ | ⟨D', e', hD', rfl, h⟩ :=
        h.corner_or (by omega)
      · obtain ⟨h₁, h₂, h₃⟩ := h.index
        exact (isConnBelow_zero _).2 (nonempty_poly_matchingOn
          (h.mem 0 0 ⟨by omega, by omega, by omega, by omega⟩ hR hC))
      · obtain rfl : D = D' := by omega
        exact ihD (by omega) h
    | succ m ihm =>
      obtain ⟨a, b, α, β, f, g, R, C, h, hR, hC⟩ | ⟨D', e', hD', rfl, h⟩ :=
        h.corner_or (by omega)
      · refine isConnBelow_of_corner h hR hC (fun T' hT' => ihm (by omega) hT')
          fun D' T' hD' hT' => ?_
        obtain rfl : D = D' := by omega
        exact ihD (by omega) hT'
      · obtain rfl : D = D' := by omega
        exact ihD (by omega) h

/-- **Links in chessboard complexes of boards that contain a stair.** Let `T` contain a copy of an
`(a, b, d + 1)`-stair. Then the link of every placement `σ` of at most `d` rooks on `T`, `σ = ∅`
included, is `(d - 1 - |σ|)`-connected. -/
theorem isLinkConnected_of_containsStair {d : ℕ} {T : Finset (A × B)} (h : ContainsStair d 0 T) :
    IsLinkConnected d (matchingOn squareEdge T) := by
  intro σ hσ hσd
  rw [link_matchingOn squareEdge_nonempty hσ]
  have := h.filter (σ.image Prod.fst) (σ.image Prod.snd) card_image_le card_image_le
  rw [zero_add] at this
  refine isConnBelow_of_containsStair (D := d) (e := #σ) (by omega) (this.mono fun v hv => ?_)
  obtain ⟨hvT, h₁, h₂⟩ := mem_filter.1 hv
  refine mem_filter.2 ⟨hvT, fun w hw => disjoint_squareEdge.2 ⟨fun he => h₁ ?_, fun he => h₂ ?_⟩⟩
  · exact he ▸ mem_image_of_mem _ hw
  · exact he ▸ mem_image_of_mem _ hw

end TopComb.SelectionStructures
