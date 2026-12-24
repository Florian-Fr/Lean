module

public import TopComb.HomPlus.TorusFront
public import TopComb.Nerve.CellCollapse
public import Mathlib.Order.Hom.Basic

/-!
# The cubical complex of torus fronts

* `HasLegs g S`: the horizontal legs of the front `S` have length at least `g`. The length of a leg
  is the number of its vertices, and legs of length `1` are included.
* `frontComplex m n g`: **the complex of torus fronts** with `m` northbound and `n` eastbound edges
  whose horizontal legs have length at least `g`, as a set of flips. It contains all faces of its
  cells (`isLowerSet_frontComplex`), and its vertices are the fronts
  (`vertex_mem_frontComplex_iff`).
* `Flip.dim`: the dimension, the number of the corners of a flip.
* `Flip.facesIso`: the faces of a flip form the face poset of a cube.
* `collapsesTo_fullSub_of_cellCollapsesTo`: collapses of cells give collapses of the barycentric
  subdivisions.

The space of such a complex is the polyhedron of the order complex of its cells, that is, of the
barycentric subdivision of the cubical complex.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 20.16, p. 361.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront

variable {m n g : ℕ}

/-! ### Horizontal legs -/

section Legs

variable {N : ℕ} {S : Finset (ZMod N)} {b : ℤ → ℤ}

/-- **The length of the horizontal leg** that follows the northbound edge `e`, that is, the number
of its vertices. If the next northbound edge is `e + j`, these are the vertices `e + 1, …, e + j`.
Legs of length `1` are included. -/
noncomputable def legLength (S : Finset (ZMod N)) (e : ZMod N) : ℕ :=
  sInf {j : ℕ | 0 < j ∧ e + j ∈ S}

/-- All horizontal legs of the front have length at least `g`. -/
def HasLegs (g : ℕ) (S : Finset (ZMod N)) : Prop := ∀ e ∈ S, g ≤ legLength S e

/-- The horizontal legs have length at least `g` if and only if the distance between a northbound
edge and the next one is at least `g`. -/
theorem hasLegs_iff [NeZero N] :
    HasLegs g S ↔ ∀ e ∈ S, ∀ j : ℕ, 0 < j → j < g → e + j ∉ S := by
  refine forall₂_congr fun e he => ⟨fun h j hj hjg hS => ?_, fun h => ?_⟩
  · exact hjg.not_ge (h.trans (Nat.sInf_le ⟨hj, hS⟩))
  · refine le_csInf ⟨N, Nat.pos_of_neZero N, by simpa using he⟩ fun j hj => ?_
    by_contra hjg
    exact h j hj.1 (not_le.1 hjg) hj.2

/-- There is no condition on the legs for `g = 1`. -/
theorem hasLegs_of_le_one [NeZero N] (hg : g ≤ 1) : HasLegs g S :=
  hasLegs_iff.2 fun _ _ j hj hjg => by omega

/-- The horizontal legs have length at least `g` if and only if the height increases by at most `1`
in `g` steps. -/
theorem IsHeight.hasLegs_iff [NeZero N] (h : IsHeight S b) :
    HasLegs g S ↔ ∀ i, b (i + g) ≤ b i + 1 := by
  rw [TorusFront.hasLegs_iff]
  constructor
  · intro hS i
    have key : ∀ j : ℕ, j ≤ g → b (i + j) = b i ∨ b (i + j) = b i + 1 ∧
        ∃ k : ℕ, k < j ∧ ((i + k : ℤ) : ZMod N) ∈ S := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        rw [Nat.cast_succ, ← add_assoc, h]
        rcases ih (by omega) with h' | ⟨h', k, hk, hkS⟩
        · by_cases hS' : ((i + j : ℤ) : ZMod N) ∈ S
          · exact Or.inr ⟨by rw [ite_eq_left hS', h'], j, by omega, hS'⟩
          · exact Or.inl (by rw [ite_eq_right hS', h', add_zero])
        · have := hS _ hkS (j - k) (by omega) (by omega)
          rw [Nat.cast_sub hk.le] at this
          have h₁ : ((i + j : ℤ) : ZMod N) ∉ S := by
            convert this using 2
            push_cast
            ring
          exact Or.inr ⟨by rw [ite_eq_right h₁, h', add_zero], k, by omega, hkS⟩
    rcases key g le_rfl with h' | ⟨h', -⟩ <;> omega
  · intro hb e he j hj hjg hS
    obtain ⟨i, rfl⟩ := exists_int e
    have h₁ := (h.mem_iff i).1 he
    have h₂ := (h.mem_iff (i + j)).1 (by simpa using hS)
    have h₃ := h.mono (show i + 1 ≤ i + j by omega)
    have h₄ := h.mono (show i + j + 1 ≤ i + g by omega)
    have := hb i
    omega

end Legs

/-! ### The complex -/

variable (m n g) in
/-- **The cubical complex of torus fronts** with `m` northbound and `n` eastbound edges whose
horizontal legs have length at least `g`. Its cells are the flips all of whose members satisfy this
condition on the legs, and one cell is a face of another if it is smaller in the order of
`Flip m n`. -/
def frontComplex : Set (Flip m n) := {F | ∀ S ∈ F.members, HasLegs g S}

namespace Flip

variable {F G : Flip m n} {a b a' b' c : ℤ → ℤ}

/-- **The dimension of a flip** is the number of its corners. -/
def dim (F : Flip m n) : ℕ := #F.corners

variable [NeZero (m + n)]

/-- The condition on the legs in terms of height functions. -/
theorem IsLift.mem_frontComplex_iff (h : F.IsLift a b) : F ∈ frontComplex m n g ↔
    ∀ c : ℤ → ℤ, (∀ i, c (i + (m + n : ℕ)) = c i + m) → (∀ i, a i ≤ c i) → (∀ i, c i ≤ b i) →
      ∀ i, c (i + g) ≤ c i + 1 := by
  constructor
  · intro hF c hc hac hcb
    obtain ⟨K, hK, rfl⟩ := h.exists_subset hc hac hcb
    have h₁ := h.isHeight_flipAt hK
    exact h₁.hasLegs_iff.1 (hF _ (mem_members.2 ⟨K, hK, rfl⟩))
  · intro hc S hS
    obtain ⟨c, hS, hc₁, hc₂, hc₃⟩ := h.mem_members_iff.1 hS
    exact hS.hasLegs_iff.2 (hc c hc₁ hc₂ hc₃)

/-- Each pair of periodic functions `a ≤ b` between the two functions of a lift of `G` is a lift of
a face of `G`. -/
theorem IsLift.exists_face (h : G.IsLift a' b') (hb : ∀ i, b (i + (m + n : ℕ)) = b i + m)
    (ha : ∀ i, a (i + (m + n : ℕ)) = a i + m) (hab : ∀ i, a i ≤ b i) (ha' : ∀ i, a' i ≤ a i)
    (hb' : ∀ i, b i ≤ b' i) : ∃ F ≤ G, F.IsLift a b := by
  obtain ⟨F, hF⟩ := exists_flip_isLift hb ha hab
    (fun i => ((hb' i).trans (h.high_le_low_succ i)).trans (ha' _))
    fun i => ((hb' _).trans (h.high_succ_le_low i)).trans (by linarith [ha' i])
  exact ⟨F, hF.le_of h ha' hb', hF⟩

/-- The members of a face are members of the flip. -/
theorem members_subset (h : F ≤ G) : F.members ⊆ G.members := by
  obtain ⟨a, b, hG⟩ := G.exists_isLift
  obtain ⟨a', b', hF, h₁, h₂⟩ := hG.exists_below h
  intro S hS
  obtain ⟨c, hc, h₃, h₄, h₅⟩ := hF.mem_members_iff.1 hS
  exact hG.mem_members_iff.2 ⟨c, hc, h₃, fun i => (h₁ i).trans (h₄ i),
    fun i => (h₅ i).trans (h₂ i)⟩

omit [NeZero (m + n)] in
theorem dim_le (h : F ≤ G) : F.dim ≤ G.dim := card_le_card h.1

instance : Finite (Flip m n) :=
  .of_injective (fun F : Flip m n => (F.north, F.corners)) fun _ _ h =>
    Flip.ext (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2

end Flip

theorem isLowerSet_frontComplex [NeZero (m + n)] : IsLowerSet (frontComplex m n g) :=
  fun _ _ h hF S hS => hF S (Flip.members_subset h hS)

/-! ### The vertices -/

/-- **The vertex of a front**: the flip without corners. -/
def vertex (S : Finset (ZMod (m + n))) (h : #S = m) : Flip m n := ⟨S, h, ∅, by simp⟩

theorem members_vertex {S : Finset (ZMod (m + n))} (h : #S = m) : (vertex S h).members = {S} := by
  simp [vertex, Flip.members]

/-- The vertices of the complex are the fronts whose horizontal legs have length at least `g`. -/
theorem vertex_mem_frontComplex_iff {S : Finset (ZMod (m + n))} (h : #S = m) :
    vertex S h ∈ frontComplex m n g ↔ HasLegs g S := by
  simp [frontComplex, members_vertex]

/-- The flips of dimension `0` are the vertices. -/
theorem dim_eq_zero_iff {F : Flip m n} : F.dim = 0 ↔ F = vertex F.north F.card_north := by
  rw [Flip.dim, card_eq_zero, Flip.ext_iff]
  exact (and_iff_right rfl).symm

/-- A front is a member of a flip if and only if its vertex is a face of the flip. -/
theorem vertex_le_iff [NeZero (m + n)] {S : Finset (ZMod (m + n))} (h : #S = m) {F : Flip m n} :
    vertex S h ≤ F ↔ S ∈ F.members := by
  refine ⟨fun hle => Flip.members_subset hle (by simp [members_vertex]), fun hS => ?_⟩
  obtain ⟨K, hK, rfl⟩ := Flip.mem_members.1 hS
  exact ⟨empty_subset _, K, hK, disjoint_empty_right _, rfl⟩

/-! ### Cells are cubes -/

namespace Flip

variable {F G H : Flip m n} {a b a' b' : ℤ → ℤ}

/-- The position of a face `F` of a flip `G` as a function on the vertices of the front: at each
corner of `G` the face contains the northwestern position (`true`), the southeastern position
(`false`), or both. -/
def positions (G F : Flip m n) (i : ZMod (m + n)) : Finset Bool :=
  if i ∈ F.corners then univ else if i ∈ G.corners ∧ i ∈ F.north then {false} else {true}

theorem positions_nonempty (i : ZMod (m + n)) : (positions G F i).Nonempty := by
  rw [positions]; split_ifs <;> simp

theorem true_mem_positions (h : G.IsLift a' b') (hF : F.IsLift a b) (h₁ : ∀ i, a' i ≤ a i)
    (h₂ : ∀ i, b i ≤ b' i) (i : ℤ) : true ∈ positions G F i ↔ b i = b' i := by
  have h₃ := hF.le i
  have h₄ := h.le_add_one i
  have h₅ := h₁ i
  have h₆ := h₂ i
  rw [positions]
  split_ifs with h₇ h₈
  · rw [hF.mem_corners] at h₇
    simp only [mem_univ, true_iff]
    omega
  · obtain ⟨h₈, h₉⟩ := h₈
    rw [hF.height.mem_iff] at h₉
    have := h₂ (i + 1)
    have := (h.height.notMem_iff i).1 (G.isNW _ h₈).2
    simp only [mem_singleton, Bool.true_eq_false, false_iff]
    omega
  · simp only [mem_singleton, true_iff]
    by_cases h₉ : (i : ZMod (m + n)) ∈ G.corners
    · have h₁₀ := (hF.height.notMem_iff i).1 fun h => h₈ ⟨h₉, h⟩
      have h₁₁ := G.add_one_notMem_corners h₉
      rw [← Int.cast_one, ← Int.cast_add, h.notMem_corners] at h₁₁
      have := (h.height.notMem_iff i).1 (G.isNW _ h₉).2
      have := h₁ (i + 1)
      have := hF.le (i + 1)
      omega
    · rw [h.notMem_corners] at h₉
      omega

theorem false_mem_positions (h : G.IsLift a' b') (hF : F.IsLift a b) (h₁ : ∀ i, a' i ≤ a i)
    (h₂ : ∀ i, b i ≤ b' i) (i : ℤ) : false ∈ positions G F i ↔ a i = b' i - 1 := by
  have h₃ := true_mem_positions h hF h₁ h₂ i
  have h₄ := hF.mem_corners i
  have h₅ := h.le_add_one i
  have h₆ := h₁ i
  have h₇ := h₂ i
  have h₈ := hF.notMem_corners i
  rw [positions] at h₃ ⊢
  split_ifs at h₃ ⊢ with h₉ h₁₀
  · have := h₄.1 h₉
    simp only [mem_univ, true_iff] at h₃ ⊢
    omega
  · have := h₈.1 h₉
    simp only [mem_singleton, Bool.true_eq_false, false_iff, true_iff] at h₃ ⊢
    omega
  · have := h₈.1 h₉
    simp only [mem_singleton, Bool.false_eq_true, false_iff, true_iff] at h₃ ⊢
    omega

variable [NeZero (m + n)]

theorem positions_le_iff (hF : F ≤ G) (hH : H ≤ G) :
    positions G F ≤ positions G H ↔ F ≤ H := by
  obtain ⟨a, b, hG⟩ := G.exists_isLift
  obtain ⟨a₁, b₁, hF, h₁, h₂⟩ := hG.exists_below hF
  obtain ⟨a₂, b₂, hH, h₃, h₄⟩ := hG.exists_below hH
  rw [hG.le_iff_of_between hF hH h₁ h₂ h₃ h₄]
  constructor
  · intro hle
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      have := h₁ i <;> have := h₂ i <;> have := h₃ i <;> have := h₄ i <;>
      have := hG.le_add_one i <;> have := hF.le i <;> have := hH.le i
    · have := @hle (i : ZMod (m + n)) false
      rw [false_mem_positions hG hF h₁ h₂, false_mem_positions hG hH h₃ h₄] at this
      omega
    · have := @hle (i : ZMod (m + n)) true
      rw [true_mem_positions hG hF h₁ h₂, true_mem_positions hG hH h₃ h₄] at this
      omega
  · rintro ⟨h₅, h₆⟩ z x hx
    obtain ⟨i, rfl⟩ := exists_int z
    have := h₅ i
    have := h₆ i
    have := h₃ i
    have := h₄ i
    have := hG.le_add_one i
    cases x
    · rw [false_mem_positions hG hF h₁ h₂] at hx
      rw [false_mem_positions hG hH h₃ h₄]
      omega
    · rw [true_mem_positions hG hF h₁ h₂] at hx
      rw [true_mem_positions hG hH h₃ h₄]
      omega

omit [NeZero (m + n)] in
theorem positions_of_notMem (hF : F ≤ G) {i : ZMod (m + n)} (hi : i ∉ G.corners) :
    positions G F i = {true} := by
  rw [positions, ite_eq_right fun h => hi (hF.1 h), ite_eq_right fun h => hi h.1]

theorem exists_positions_eq (c : G.corners → Finset Bool) (hc : ∀ i, (c i).Nonempty) :
    ∃ F ≤ G, ∀ i : G.corners, positions G F i = c i := by
  classical
  obtain ⟨a, b, hG⟩ := G.exists_isLift
  let d : Bool → ZMod (m + n) → Prop := fun x z => ∃ h : z ∈ G.corners, x ∉ c ⟨z, h⟩
  -- the two height functions of the face
  let b₁ : ℤ → ℤ := fun i => b i - if d true i then 1 else 0
  let a₁ : ℤ → ℤ := fun i => a i + if d false i then 1 else 0
  have hb₁ : ∀ i, b₁ i = b i - if d true i then 1 else 0 := fun _ => rfl
  have ha₁ : ∀ i, a₁ i = a i + if d false i then 1 else 0 := fun _ => rfl
  have hd : ∀ (x : Bool) (i : ℤ), d x i → a i = b i - 1 := fun x i h => (hG.mem_corners i).1 h.1
  have hn : ∀ i : ℤ, ¬ (d true i ∧ d false i) := by
    rintro i ⟨⟨h, h₁⟩, _, h₂⟩
    obtain ⟨x, hx⟩ := hc ⟨i, h⟩
    cases x
    · exact h₂ hx
    · exact h₁ hx
  have hle : ∀ i, a₁ i ≤ b₁ i := fun i => by
    have h₁ := hd true i
    have h₂ := hd false i
    have h₃ := hn i
    have := hG.le i
    rw [ha₁, hb₁]
    split_ifs <;> simp_all
  obtain ⟨F, hF, hF'⟩ := hG.exists_face (a := a₁) (b := b₁)
    (fun i => by
      rw [hb₁, hb₁, hG.high_add, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
      ring)
    (fun i => by
      rw [ha₁, ha₁, hG.low_add, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
      ring) hle (fun i => by rw [ha₁]; split_ifs <;> omega)
    fun i => by rw [hb₁]; split_ifs <;> omega
  have h₁ : ∀ i, a i ≤ a₁ i := fun i => by rw [ha₁]; split_ifs <;> omega
  have h₂ : ∀ i, b₁ i ≤ b i := fun i => by rw [hb₁]; split_ifs <;> omega
  refine ⟨F, hF, fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨i, rfl⟩ := exists_int z
  have h₃ := (hG.mem_corners i).1 hz
  ext x
  cases x
  · rw [false_mem_positions hG hF' h₁ h₂, ha₁]
    split_ifs with h
    · obtain ⟨_, h⟩ := h
      exact iff_of_false (by omega) h
    · exact iff_of_true (by omega) (by_contra fun h' => h ⟨hz, h'⟩)
  · rw [true_mem_positions hG hF' h₁ h₂, hb₁]
    split_ifs with h
    · obtain ⟨_, h⟩ := h
      exact iff_of_false (by omega) h
    · exact iff_of_true (by omega) (by_contra fun h' => h ⟨hz, h'⟩)

variable (G) in
/-- **The faces of a flip form the face poset of a cube** with one coordinate for each corner: a
face of the cube is a product of nonempty subsets of a set with two elements. -/
noncomputable def facesIso : {F : Flip m n // F ≤ G} ≃o
    {c : G.corners → Finset Bool // ∀ i, (c i).Nonempty} :=
  RelIso.ofSurjective (RelEmbedding.ofMapRelIff
    (fun F => ⟨fun i => positions G F.1 i, fun i => positions_nonempty i.1⟩) (by
      rintro ⟨F, hF⟩ ⟨H, hH⟩
      refine Iff.trans ?_ (positions_le_iff hF hH)
      refine ⟨fun h z => ?_, fun h i => h i⟩
      by_cases hz : z ∈ G.corners
      · exact h ⟨z, hz⟩
      · rw [positions_of_notMem hF hz, positions_of_notMem hH hz])) (by
    rintro ⟨c, hc⟩
    obtain ⟨F, hF, h⟩ := exists_positions_eq c hc
    exact ⟨⟨F, hF⟩, Subtype.ext (funext h)⟩)

end Flip

/-! ### Collapses of cubes and collapses of the barycentric subdivision -/

section Collapse

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve

variable [NeZero (m + n)]

/-- **A sequence of collapses of a complex of flips is a sequence of collapses of its barycentric
subdivision**, the order complex of the set of cells. -/
theorem collapsesTo_fullSub_of_cellCollapsesTo {C D : Set (Flip m n)} (hC : IsLowerSet C)
    (h : CellCollapsesTo C D) :
    CollapsesTo (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex C)
      (fullSub (orderComplex (Flip m n)).toPreAbstractSimplicialComplex D) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | @head C C' hstep _ ih =>
    obtain ⟨τ, σ, hfree, rfl⟩ := hstep
    let e : {c // c ∈ C ∧ c ≤ σ} ≃o {c : σ.corners → Finset Bool //
        (∀ i, (c i).Nonempty) ∧ c ≤ fun _ => univ} :=
      ((Set.orderIsoOfEq {c | c ∈ C ∧ c ≤ σ} {c | c ≤ σ}
        (Set.ext fun c => and_iff_right_of_imp fun h => hC h hfree.upper_mem)).trans
          (Flip.facesIso σ)).trans
        (Set.orderIsoOfEq {c : σ.corners → Finset Bool | ∀ i, (c i).Nonempty}
          {c | (∀ i, (c i).Nonempty) ∧ c ≤ fun _ => univ}
          (Set.ext fun c => (and_iff_left fun i => subset_univ _).symm))
    refine (collapsesTo_fullSub_of_isFreeCellPair_of_orderIso (Set.toFinite _) hfree _ e).trans
      (ih ?_)
    exact fun a b hba ha => ⟨hC hba ha.1, fun h => ha.2 (h.trans hba)⟩

end Collapse

end TopComb.TorusFront
