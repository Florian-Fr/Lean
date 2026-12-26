module

public import TopComb.CubeComplexes.SimplyConnectedSquare
public import TopComb.CubeComplexes.WordGroup
public import TopComb.CubeComplexes.FixedCube
public import Mathlib.Algebra.Group.Action.Defs

/-!
# The Cayley complex of the group of words

Let `S` be a square complex and `S.WordGroup` the group of the homotopy classes of words in its
oriented edges. The *Cayley complex* `S.cayley` has the elements of the group as vertices, an edge
from `g` to `g [e]` for every oriented edge `e`, and the squares of `S` at every vertex. If `S` has
one vertex, this is the universal cover of `S`.

* `SquareComplex.cayley_isSimplyConnected`: the Cayley complex is simply connected.
* `SquareComplex.IsNonpositivelyCurved.cayley`: it is nonpositively curved if `S` is.
* `SquareComplex.isMedianGraph_cayley`: **the Cayley graph of the group of words of a nonpositively
  curved square complex is a median graph.**
* `SquareComplex.exists_labels`: the cubes in the Cayley graph correspond to sets of edges any two
  of which form a square.
* `SquareComplex.exists_cubeMap_of_finite`: a finite subgroup leaves a cube of the Cayley graph
  invariant.

## References

* M. Sageev, *CAT(0) cube complexes and groups*, lecture notes.
-/

@[expose] public section

namespace TopComb.CubeComplexes.SquareComplex

variable {V E : Type*} {S : SquareComplex V E}

open WordGroup

variable (S) in
/-- **The Cayley complex** of the group of words: its oriented edges are the pairs `(g, e)`, which
lead from `g` to `g [e]`. -/
def cayley : SquareComplex S.WordGroup (S.WordGroup × E) where
  src p := p.1
  tgt p := p.1 * ofWord S [p.2]
  rev p := (p.1 * ofWord S [p.2], S.rev p.2)
  rev_rev p := by rw [ofWord_rev, mul_inv_cancel_right, S.rev_rev]
  src_rev _ := rfl
  flip p q p' q' := S.flip p.2 q.2 p'.2 q'.2 ∧ p'.1 = p.1 ∧ q.1 = p.1 * ofWord S [p.2] ∧
    q'.1 = p'.1 * ofWord S [p'.2]
  tgt_eq_src_of_flip h := h.2.2.1.symm
  src_eq_src_of_flip h := h.2.1.symm
  flip_symm h := ⟨S.flip_symm h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩
  flip_rotate := by
    rintro ⟨g, e⟩ ⟨g₁, f⟩ ⟨g₂, e'⟩ ⟨g₃, f'⟩ ⟨h, h₁, h₂, h₃⟩
    dsimp only at *
    subst h₁ h₂ h₃
    refine ⟨S.flip_rotate h, rfl, ?_, ?_⟩
    · rw [ofWord_rev, mul_inv_cancel_right]
    · rw [mul_assoc, mul_assoc, ofWord_mul_of_flip h]

theorem cayley_flip {p q p' q' : S.WordGroup × E} : S.cayley.flip p q p' q' ↔
    S.flip p.2 q.2 p'.2 q'.2 ∧ p'.1 = p.1 ∧ q.1 = p.1 * ofWord S [p.2] ∧
      q'.1 = p'.1 * ofWord S [p'.2] := Iff.rfl

/-- The Cayley complex of a nonpositively curved square complex is nonpositively curved. -/
theorem IsNonpositivelyCurved.cayley (hS : S.IsNonpositivelyCurved) :
    S.cayley.IsNonpositivelyCurved where
  ne_of_flip := by rintro p q p' _ h rfl; exact hS.ne_of_flip h.1 rfl
  unique_of_flip := by
    rintro p q ⟨g₁, e₁⟩ ⟨g₂, f₁⟩ ⟨g₃, e₂⟩ ⟨g₄, f₂⟩ ⟨h, h₁, -, h₂⟩ ⟨h', h₃, -, h₄⟩
    obtain ⟨h₅, h₆⟩ := hS.unique_of_flip h h'
    dsimp only at *
    subst h₅ h₆ h₂ h₄ h₁ h₃
    exact ⟨rfl, rfl⟩
  cube := by
    rintro ⟨g₁, a⟩ ⟨g₂, f⟩ ⟨g₃, a'⟩ ⟨g₄, f'⟩ ⟨g₅, b⟩ ⟨g₆, e⟩ ⟨g₇, b'⟩ ⟨g₈, e'⟩ ⟨g₉, f''⟩
      ⟨h, h₁, h₂, h₃⟩ ⟨h', h₁', h₂', h₃'⟩ ⟨h'', h₁'', -, h₃''⟩
    obtain ⟨c, d, d', k, k', k''⟩ := hS.cube h h' h''
    dsimp only at *
    refine ⟨(g₅, c), (g₅ * ofWord S [c], d), (g₅ * ofWord S [c], d'), ⟨k, h₁'.symm, ?_, rfl⟩,
      ⟨k', rfl, ?_, rfl⟩, ⟨k'', rfl, ?_, ?_⟩⟩
    · exact h₁.symm.trans h₃'
    · exact h₁''.trans h₂'
    · change g₂ = g₅ * ofWord S [c] * ofWord S [d]
      rw [h₂, ← h₁, h₃', h₁', mul_assoc, mul_assoc, ofWord_mul_of_flip k]
    · change g₉ = g₅ * ofWord S [c] * ofWord S [d']
      rw [h₃'', h₁'', h₂', mul_assoc, mul_assoc, ofWord_mul_of_flip k']

/-- The path in the Cayley complex that starts at `g` and is labelled by a word. -/
def liftWord (g : S.WordGroup) : List E → List (S.WordGroup × E)
  | [] => []
  | e :: w => (g * ofWord S w, e) :: liftWord g w

theorem isPath_liftWord (g : S.WordGroup) (w : List E) :
    S.cayley.IsPath g (liftWord g w) (g * ofWord S w) := by
  induction w with
  | nil => rw [ofWord_nil, mul_one]; exact .nil
  | cons e w ih => rw [ofWord_cons, ← mul_assoc]; exact .cons (e := (g * ofWord S w, e)) ih

/-- A path in the Cayley complex is determined by its start and its labels. -/
theorem IsPath.eq_liftWord {g h : S.WordGroup} {w : List (S.WordGroup × E)}
    (hw : S.cayley.IsPath g w h) :
    w = liftWord g (w.map Prod.snd) ∧ h = g * ofWord S (w.map Prod.snd) := by
  induction hw with
  | nil => exact ⟨rfl, by rw [List.map_nil, ofWord_nil, mul_one]⟩
  | @cons w e _ ih =>
    obtain ⟨h₁, h₂⟩ := ih
    change e.1 = _ at h₂
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, liftWord, ← h₂, ← h₁]
    · rw [List.map_cons, ofWord_cons, ← mul_assoc, ← h₂]; rfl

/-- Homotopies of words lift to the Cayley complex. -/
theorem PathHomotopic.liftWord {w w' : List E} (h : S.PathHomotopic w w') (g : S.WordGroup) :
    S.cayley.PathHomotopic (liftWord g w) (liftWord g w') := by
  induction h with
  | rel w w' h =>
    induction h with
    | @flip e f e' f' h w =>
      refine .rel _ _ (HomotopyStep.flip (S := S.cayley) (e := (g * ofWord S w, e))
        (f := (g * ofWord S (e :: w), f)) (e' := (g * ofWord S w, e'))
        (f' := (g * ofWord S (e' :: w), f')) ⟨h, rfl, ?_, ?_⟩ (SquareComplex.liftWord g w))
      · change g * ofWord S (e :: w) = _; rw [ofWord_cons, ← mul_assoc]
      · change g * ofWord S (e' :: w) = _; rw [ofWord_cons, ← mul_assoc]
    | backtrack e w =>
      have := PathHomotopic.backtrack (S := S.cayley) (g * ofWord S w, e)
        (SquareComplex.liftWord g w)
      change S.cayley.PathHomotopic ((g * ofWord S (e :: w), S.rev e) :: _) _
      rw [ofWord_cons, ← mul_assoc]
      exact this
    | @cons e w w' h ih =>
      change S.cayley.PathHomotopic ((g * ofWord S w, e) :: _) ((g * ofWord S w', e) :: _)
      rw [show ofWord S w = ofWord S w' from ofWord_eq_ofWord.2 (.rel _ _ h)]
      exact ih.cons _
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The Cayley complex is simply connected.** -/
theorem cayley_isSimplyConnected : S.cayley.IsSimplyConnected where
  nonempty := ⟨1⟩
  exists_isPath g h := by
    obtain ⟨w, hw⟩ := ofWord_surjective (g⁻¹ * h)
    have := isPath_liftWord g w
    rw [hw, mul_inv_cancel_left] at this
    exact ⟨_, this⟩
  pathHomotopic := by
    intro g h w w' hw hw'
    obtain ⟨h₁, h₂⟩ := hw.eq_liftWord
    obtain ⟨h₁', h₂'⟩ := hw'.eq_liftWord
    rw [h₁, h₁']
    exact PathHomotopic.liftWord (ofWord_eq_ofWord.1 (mul_left_cancel (h₂.symm.trans h₂'))) g

variable (S) in
/-- **The Cayley graph** of the group of words, with the edges of `S` as generators. -/
def cayleyGraph : SimpleGraph S.WordGroup := S.cayley.skeleton

theorem cayleyGraph_adj {g h : S.WordGroup} :
    S.cayleyGraph.Adj g h ↔ g ≠ h ∧ ∃ e, h = g * ofWord S [e] := by
  constructor
  · rintro ⟨hne, ⟨g, e⟩, rfl, rfl⟩; exact ⟨hne, e, rfl⟩
  · rintro ⟨hne, e, rfl⟩; exact ⟨hne, (g, e), rfl, rfl⟩

/-- **The Cayley graph of the group of words of a nonpositively curved square complex is a median
graph.** -/
theorem isMedianGraph_cayley (hS : S.IsNonpositivelyCurved) : IsMedianGraph S.cayleyGraph :=
  isMedianGraph_skeleton hS.cayley cayley_isSimplyConnected

/-- Left multiplication preserves the Cayley graph. -/
theorem cayleyGraph_adj_mul (k : S.WordGroup) {g h : S.WordGroup} (hgh : S.cayleyGraph.Adj g h) :
    S.cayleyGraph.Adj (k * g) (k * h) := by
  obtain ⟨hne, e, rfl⟩ := cayleyGraph_adj.1 hgh
  exact cayleyGraph_adj.2 ⟨fun h => hne (mul_left_cancel h), e, (mul_assoc _ _ _).symm⟩

section Nonpositive

variable (hS : S.IsNonpositivelyCurved)

include hS

/-- Different oriented edges are different elements of the group. -/
theorem ofWord_singleton_injective : Function.Injective fun e : E => ofWord S [e] := by
  intro e e' h
  have := eq_of_src_eq_of_tgt_eq hS.cayley cayley_isSimplyConnected (e := ((1 : S.WordGroup), e))
    (e' := (1, e')) rfl (congrArg (1 * ·) h)
  exact congrArg Prod.snd this

theorem ofWord_singleton_ne_one (e : E) : ofWord S [e] ≠ 1 := fun h =>
  src_ne_tgt hS.cayley cayley_isSimplyConnected ((1 : S.WordGroup), e) (by
    change 1 = 1 * ofWord S [e]; rw [h, mul_one])

theorem cayleyGraph_adj_iff {g h : S.WordGroup} :
    S.cayleyGraph.Adj g h ↔ ∃ e, h = g * ofWord S [e] := by
  rw [cayleyGraph_adj]
  refine and_iff_right_of_imp ?_
  rintro ⟨e, rfl⟩ h
  exact ofWord_singleton_ne_one hS e (by simpa using h.symm)

/-- A square in the Cayley graph comes from a square of `S`. -/
theorem flip_of_mul_eq {g : S.WordGroup} {a b c d : E} (hac : a ≠ c)
    (hne : ofWord S [a] * ofWord S [b] ≠ 1)
    (h : g * ofWord S [a] * ofWord S [b] = g * ofWord S [c] * ofWord S [d]) : S.flip a b c d := by
  have hG := isMedianGraph_cayley hS
  have h₁ (x : S.WordGroup) (e : E) : S.cayleyGraph.Adj x (x * ofWord S [e]) :=
    (cayleyGraph_adj_iff hS).2 ⟨e, rfl⟩
  have hd₁ (e : E) := SimpleGraph.dist_eq_one_iff_adj.2 (h₁ g e)
  have hd₂ : S.cayleyGraph.dist g (g * ofWord S [a] * ofWord S [b]) = 2 :=
    hG.dist_eq_two (h₁ g a).symm (h₁ (g * ofWord S [a]) b) fun h => hne (by
      rw [mul_assoc] at h; simpa using h.symm)
  obtain ⟨⟨u, p⟩, ⟨u', p'⟩, ⟨hf, hu, hu₁, hu₂⟩, hd⟩ := exists_flip_of_dist hS.cayley
    cayley_isSimplyConnected (x := g) (f := (g * ofWord S [a], b)) (f' := (g * ofWord S [c], d))
    (fun h => hac (ofWord_singleton_injective hS (mul_left_cancel (congrArg Prod.fst h)))) h
    ((congrArg (· + 1) (hd₁ a)).trans hd₂.symm) ((congrArg (· + 1) (hd₁ c)).trans hd₂.symm)
  have hd' : S.cayleyGraph.dist g u + 1 = S.cayleyGraph.dist g (g * ofWord S [a]) := hd
  have hgu : g = u := hG.connected.dist_eq_zero_iff.1 (by rw [hd₁] at hd'; omega)
  dsimp only at *
  subst hu hgu
  rw [ofWord_singleton_injective hS (mul_left_cancel hu₁),
    ofWord_singleton_injective hS (mul_left_cancel hu₂)]
  exact hf

/-- **Labels of cubes.** The edges of a cube in the Cayley graph at a vertex `φ ∅` that lead to the
vertices `φ {i}` have labels `e i`; any two of them span a square of `S`. -/
theorem exists_labels {ι : Type*} [DecidableEq ι] {φ : Finset ι → S.WordGroup}
    (hφ : IsCubeMap S.cayleyGraph φ) : ∃ e : ι → E, (∀ i, φ {i} = φ ∅ * ofWord S [e i]) ∧
      ∀ i j, i ≠ j → ∃ a b, S.flip (e i) a (e j) b := by
  have h₁ (A : Finset ι) (i : ι) (hi : i ∉ A) : ∃ e, φ (insert i A) = φ A * ofWord S [e] :=
    (cayleyGraph_adj_iff hS).1 (hφ.adj A i hi).symm
  choose e he using fun i => h₁ ∅ i (Finset.notMem_empty i)
  have he' (i : ι) : φ {i} = φ ∅ * ofWord S [e i] := he i
  refine ⟨e, he', fun i j hij => ?_⟩
  obtain ⟨a, ha⟩ := h₁ {i} j (by simpa using hij.symm)
  obtain ⟨b, hb⟩ := h₁ {j} i (by simpa using hij)
  rw [he'] at ha hb
  rw [Finset.pair_comm] at hb
  refine ⟨a, b, flip_of_mul_eq hS (g := φ ∅) (fun h => ?_) (fun h => ?_) (ha.symm.trans hb)⟩
  · have := hφ.injective ((he' i).trans (h ▸ (he' j).symm))
    exact hij (Finset.singleton_injective this)
  · rw [mul_assoc, h, mul_one] at ha
    exact Finset.insert_ne_empty _ _ (hφ.injective ha)

/-- **Finite subgroups.** A finite subgroup `H` of the group of words leaves a cube `φ` in the
Cayley graph invariant. -/
theorem exists_cubeMap_of_finite (H : Subgroup S.WordGroup) [Finite H] :
    ∃ (n : ℕ) (φ : Finset (Fin n) → S.WordGroup), IsCubeMap S.cayleyGraph φ ∧
      ∀ h ∈ H, ∀ A, ∃ B, h * φ A = φ B := by
  obtain ⟨C, ⟨n, φ, hφ, rfl⟩, hC⟩ := (isMedianGraph_cayley hS).exists_invariant_cube_of_finite
    (Γ := H) fun k _ _ hxy => cayleyGraph_adj_mul k.1 hxy
  refine ⟨n, φ, hφ, fun h hh A => ?_⟩
  have : h * φ A ∈ Set.range φ := (hC ⟨h, hh⟩).subset ⟨φ A, ⟨A, rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := this
  exact ⟨B, hB.symm⟩

end Nonpositive

end TopComb.CubeComplexes.SquareComplex
