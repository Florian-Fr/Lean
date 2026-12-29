module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TopComb.Arrangement.HyperplaneMatroid
public import TopComb.Index.CrossIndex

/-!
# Lower bounds on the dimension of graph representations over any field

An *independent representation* of a graph `G` over a matroid `M` assigns to each vertex an element
of `M` that does not lie in the span of the elements of the adjacent vertices. The cross-index of
the complex `Hom(K₂, G)` bounds the rank of `M` from below. This gives lower bounds on the
orthogonality dimension of `G` and on the minrank of the complement of `G` over any field.

* `exists_complete_bipartite`: **the theorem on complete bipartite subgraphs.** Let `G` be a finite
  graph with an edge and let `t = Xind(Hom(K₂, G)) + 2`. For each independent representation of `G`
  there is a complete bipartite subgraph with sides of the sizes `⌊t / 2⌋` and `⌈t / 2⌉` such that
  the elements of the vertices on each side are independent.
* `half_crossIndex_add_two_le_rank`: the rank of the matroid is at least
  `Xind(Hom(K₂, G)) / 2 + 2`.
* `crossIndex_add_two_le_orthogonalityDim`: the orthogonality dimension of `G` over any field is at
  least `Xind(Hom(K₂, G)) + 2`.
* `crossIndex_add_two_le_of_colorable`: the chromatic number of `G` has the same lower bound.
* `half_crossIndex_add_two_le_minrank_compl`: the minrank of the complement of `G` over any field is
  at least `Xind(Hom(K₂, G)) / 2 + 2`.
* `minrank_compl_eq`: the minrank of the complement of `G` over a field is the least dimension of an
  independent representation of `G` over the field.

For the first statement label a pair `(X, Y)` of `Hom(K₂, G)` with the sum of the ranks of the
elements of `X` and of the elements of `Y`, and let the sign tell which of the two spans comes first
in a linear order in which spans of smaller rank come first. Fan's lemma for the cross-index
(`TopComb.CrossIndex.exists_alternating_chain`) gives a chain of pairs with alternating signs, along
which both ranks have to grow.

## References

* M. Alishahi, F. Meunier, *Topological bounds for graph representations over any field*,
  arXiv:1909.06823.
-/

@[expose] public section

open Set TopComb.CrossIndex

namespace TopComb.GraphRepresentations

variable {V α : Type*} {G : SimpleGraph V}

/-! ### Independent representations over matroids -/

/-- An independent representation of the graph `G` over the matroid `M`: each vertex gets an element
of `M` that is not in the span of the elements of its neighbours. -/
def IsIndependentRep (G : SimpleGraph V) (M : Matroid α) (x : V → α) : Prop :=
  ∀ v, x v ∈ M.E ∧ x v ∉ M.closure (x '' G.neighborSet v)

section Matroid

variable (M : Matroid α) (x : V → α)

/-- The rank of the elements assigned to a finite set of vertices. -/
noncomputable def rk (X : Finset V) : ℕ := (M.eRk (x '' X)).toNat

theorem coe_rk (X : Finset V) : (rk M x X : ℕ∞) = M.eRk (x '' X) :=
  ENat.natCast_toNat (Matroid.eRk_ne_top_iff.2 (M.isRkFinite_of_finite (X.finite_toSet.image x)))

variable {M x}

theorem rk_mono {X X' : Finset V} (h : X ⊆ X') : rk M x X ≤ rk M x X' := by
  have := M.eRk_mono (image_mono (f := x) (Finset.coe_subset.2 h))
  rw [← coe_rk, ← coe_rk] at this
  exact_mod_cast this

theorem closure_eq_of_rk_eq {X X' : Finset V} (h : X ⊆ X') (hr : rk M x X = rk M x X') :
    M.closure (x '' X) = M.closure (x '' X') := by
  have hfin := M.isRkFinite_of_finite (X.finite_toSet.image x)
  refine hfin.closure_eq_closure_of_subset_of_eRk_ge_eRk (image_mono (Finset.coe_subset.2 h)) ?_
  rw [← coe_rk, ← coe_rk, hr]

/-- A set of vertices of rank at least `n` contains `n` vertices with independent elements. -/
theorem exists_indep_subset {X : Finset V} {n : ℕ} (h : n ≤ rk M x X) :
    ∃ X' ⊆ X, X'.card = n ∧ InjOn x X' ∧ M.Indep (x '' X') := by
  classical
  obtain ⟨I, hIX, hI, hIn⟩ := Matroid.le_eRk_iff.1
    (show (n : ℕ∞) ≤ M.eRk (x '' X) by rw [← coe_rk]; exact_mod_cast h)
  obtain ⟨Z, hZX, hZ, hZI⟩ := SurjOn.exists_subset_injOn_image_eq (f := x)
    (s := (↑X : Set V)) (t := I) hIX
  have hfin : Z.Finite := X.finite_toSet.subset hZX
  refine ⟨hfin.toFinset, fun v hv ↦ hZX (hfin.mem_toFinset.1 hv), ?_, ?_, ?_⟩
  · have h₁ : Z.encard = n := by rw [← hIn, ← hZI, hZ.encard_image]
    rw [hfin.encard_eq_coe_toFinset_card] at h₁
    exact_mod_cast h₁
  · simpa using hZ
  · simpa [hZI] using hI

variable (M x) in
/-- The span of the elements of `X` comes before the span of the elements of `Y` in a linear order
in which spans of smaller rank come first. -/
def Before (X Y : Finset V) : Prop :=
  rk M x X < rk M x Y ∨ rk M x X = rk M x Y ∧
    WellOrderingRel (M.closure (x '' X)) (M.closure (x '' Y))

theorem Before.rk_le {X Y : Finset V} (h : Before M x X Y) : rk M x X ≤ rk M x Y := by
  rcases h with h | h
  exacts [h.le, h.1.le]

theorem Before.asymm {X Y : Finset V} (h : Before M x X Y) : ¬Before M x Y X := by
  rintro (h' | ⟨h', h''⟩) <;> rcases h with h | ⟨h, h₂⟩
  · omega
  · omega
  · omega
  · exact asymm_of WellOrderingRel h₂ h''

theorem before_or {X Y : Finset V} (h : M.closure (x '' X) ≠ M.closure (x '' Y)) :
    Before M x X Y ∨ Before M x Y X := by
  rcases lt_trichotomy (rk M x X) (rk M x Y) with h' | h' | h'
  · exact .inl (.inl h')
  · rcases trichotomous_of WellOrderingRel (M.closure (x '' X)) (M.closure (x '' Y)) with
      h'' | h'' | h''
    exacts [.inl (.inr ⟨h', h''⟩), absurd h'' h, .inr (.inr ⟨h'.symm, h''⟩)]
  · exact .inr (.inl h')

variable (hx : IsIndependentRep G M x)
include hx

theorem IsIndependentRep.notMem_closure {v : V} {Y : Finset V} (h : ∀ w ∈ Y, G.Adj v w) :
    x v ∉ M.closure (x '' Y) := fun hv ↦
  (hx v).2 (M.closure_subset_closure (image_mono fun w hw ↦ h w hw) hv)

/-- The two sides of a pair have different spans. -/
theorem IsIndependentRep.closure_ne (q : HomPair G) :
    M.closure (x '' q.left) ≠ M.closure (x '' q.right) := fun h ↦ by
  obtain ⟨v, hv⟩ := q.left_nonempty
  refine hx.notMem_closure (fun w hw ↦ q.adj hv hw) (h ▸ ?_)
  exact M.mem_closure_of_mem' (mem_image_of_mem x hv) (hx v).1

theorem IsIndependentRep.rk_pos {X : Finset V} (hX : X.Nonempty) : 0 < rk M x X := by
  obtain ⟨v, hv⟩ := hX
  by_contra! h
  have h₀ : M.eRk (x '' X) = 0 := by rw [← coe_rk]; exact_mod_cast Nat.le_zero.1 h
  refine hx.notMem_closure (v := v) (Y := ∅) (by simp) ?_
  simpa [Matroid.loops] using (Matroid.eRk_eq_zero_iff'.1 h₀) ⟨mem_image_of_mem x hv, (hx v).1⟩

open Classical in
/-- **The theorem on complete bipartite subgraphs**, Theorem 1 of M. Alishahi, F. Meunier,
*Topological bounds for graph representations over any field*, arXiv:1909.06823. Let `G` be a finite
graph with an edge and let `t = Xind(Hom(K₂, G)) + 2`, that is, `t = crossLevels + 1`. For every
independent representation of `G` over a matroid `M` there is a complete bipartite subgraph with
sides `X` and `Y` of the sizes `⌊t / 2⌋` and `⌈t / 2⌉` such that the elements of the vertices on
each side are independent. -/
theorem IsIndependentRep.exists_complete_bipartite [Finite V] (hG : ∃ v w, G.Adj v w) :
    ∃ X Y : Finset V, X.card = (crossLevels (HomPair.swap (G := G)) + 1) / 2 ∧
      Y.card = (crossLevels (HomPair.swap (G := G)) + 2) / 2 ∧ (∀ v ∈ X, ∀ w ∈ Y, G.Adj v w) ∧
      (InjOn x X ∧ M.Indep (x '' X)) ∧ InjOn x Y ∧ M.Indep (x '' Y) := by
  have := HomPair.nonempty_iff.2 hG
  have hpos := crossLevels_pos (HomPair.strictMono_swap (G := G)) HomPair.swap_swap
    HomPair.not_le_swap
  let φ : HomPair G → ℤ := fun q ↦ if Before M x q.left q.right then
    (rk M x q.left + rk M x q.right : ℤ) else -(rk M x q.left + rk M x q.right : ℤ)
  have hrk : ∀ q : HomPair G, 0 < rk M x q.left ∧ 0 < rk M x q.right := fun q ↦
    ⟨hx.rk_pos q.left_nonempty, hx.rk_pos q.right_nonempty⟩
  have habs : ∀ q, |φ q| = rk M x q.left + rk M x q.right := fun q ↦ by
    have := hrk q
    simp only [φ]
    split_ifs
    · exact abs_of_pos (by omega)
    · rw [abs_neg]
      exact abs_of_pos (by omega)
  have hφ0 : ∀ q, φ q ≠ 0 := fun q ↦ abs_pos.1 (by have := hrk q; rw [habs]; omega)
  have hφν : ∀ q : HomPair G, φ q.swap = -φ q := fun q ↦ by
    change (if Before M x q.right q.left then (rk M x q.right + rk M x q.left : ℤ) else
      -(rk M x q.right + rk M x q.left : ℤ)) = -φ q
    rcases before_or (hx.closure_ne q) with h | h
    · simp only [φ, h, h.asymm, ite_true, ite_false, add_comm]
    · simp only [φ, h, h.asymm, ite_true, ite_false, add_comm, neg_neg]
  have hle : ∀ p q : HomPair G, p ≤ q → |φ p| ≤ |φ q| := fun p q h ↦ by
    have h₁ := rk_mono (M := M) (x := x) (HomPair.le_def.1 h).1
    have h₂ := rk_mono (M := M) (x := x) (HomPair.le_def.1 h).2
    rw [habs, habs]
    omega
  have hne : ∀ p q : HomPair G, p ≤ q → φ p ≠ -φ q := fun p q h heq ↦ by
    have h₁ := rk_mono (M := M) (x := x) (HomPair.le_def.1 h).1
    have h₂ := rk_mono (M := M) (x := x) (HomPair.le_def.1 h).2
    have h₃ : |φ p| = |φ q| := by rw [heq, abs_neg]
    rw [habs, habs] at h₃
    have h₄ : rk M x p.left = rk M x q.left := by omega
    have h₅ : rk M x p.right = rk M x q.right := by omega
    have h₆ : Before M x p.left p.right ↔ Before M x q.left q.right := by
      rw [Before, Before, h₄, h₅, closure_eq_of_rk_eq (HomPair.le_def.1 h).1 h₄,
        closure_eq_of_rk_eq (HomPair.le_def.1 h).2 h₅]
    have h₇ : φ p = φ q := by
      by_cases hq : Before M x q.left q.right
      · simp only [φ, h₆.2 hq, hq, ite_true, h₄, h₅]
      · simp only [φ, mt h₆.1 hq, hq, ite_false, h₄, h₅]
    have := hφ0 q
    omega
  obtain ⟨c, hc, hcs, hci⟩ := exists_alternating_chain HomPair.strictMono_swap HomPair.swap_swap
    hφ0 hφν hle hne
  have hsign : ∀ i : Fin (crossLevels (HomPair.swap (G := G))),
      (Even i.val → rk M x (c i).right ≤ rk M x (c i).left) ∧
        (Odd i.val → rk M x (c i).left ≤ rk M x (c i).right) := fun i ↦ by
    have h₁ := hcs i
    have h₂ := hrk (c i)
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · rw [hi.add_one.neg_one_pow] at h₁
      rcases before_or (hx.closure_ne (c i)) with h | h
      · simp only [φ, h, ite_true] at h₁
        omega
      · exact h.rk_le
    · rw [hi.add_one.neg_one_pow] at h₁
      rcases before_or (hx.closure_ne (c i)) with h | h
      · exact h.rk_le
      · simp only [φ, h.asymm, ite_false] at h₁
        omega
  have hgrow : ∀ i j, i < j → rk M x (c i).left + rk M x (c i).right <
      rk M x (c j).left + rk M x (c j).right := fun i j hij ↦ by
    have h := hci hij
    have h' : ∀ i, (-1) ^ (i.val + 1) * φ (c i) = |φ (c i)| := fun i ↦ by
      rw [← abs_of_pos (hcs i), abs_mul, abs_pow]
      simp
    simp only [h', habs] at h
    omega
  -- the ranks of both sides grow along the chain
  have key : ∀ (j : ℕ) (hj : j < crossLevels (HomPair.swap (G := G))),
      (j + 2) / 2 ≤ rk M x (c ⟨j, hj⟩).left ∧ (j + 3) / 2 ≤ rk M x (c ⟨j, hj⟩).right := by
    intro j
    induction j with
    | zero => exact fun hj ↦ hrk _
    | succ j ih =>
      intro hj
      have h₁ := ih (by omega)
      have h₂ := hgrow ⟨j, by omega⟩ ⟨j + 1, hj⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
      have h₃ := HomPair.le_def.1
        (hc.monotone (Fin.mk_le_mk.2 (Nat.le_succ j) : (⟨j, by omega⟩ : Fin _) ≤ ⟨j + 1, hj⟩))
      have h₄ := rk_mono (M := M) (x := x) h₃.1
      have h₅ := rk_mono (M := M) (x := x) h₃.2
      have h₆ := hsign ⟨j, by omega⟩
      have h₇ := hsign ⟨j + 1, hj⟩
      rcases Nat.even_or_odd j with h | h
      · have h₈ := h₆.1 h
        have h₉ := h₇.2 h.add_one
        obtain ⟨k, rfl⟩ := h
        omega
      · have h₈ := h₆.2 h
        have h₉ := h₇.1 h.add_one
        obtain ⟨k, rfl⟩ := h
        omega
  obtain ⟨h₁, h₂⟩ := key (crossLevels (HomPair.swap (G := G)) - 1) (by omega)
  obtain ⟨X, hX, hXc, hXi⟩ := exists_indep_subset h₁
  obtain ⟨Y, hY, hYc, hYi⟩ := exists_indep_subset h₂
  exact ⟨X, Y, by omega, by omega, fun v hv w hw ↦ HomPair.adj _ (hX hv) (hY hw), hXi, hYi⟩

/-- The bound on the rank in Theorem 1 of M. Alishahi, F. Meunier, *Topological bounds for graph
representations over any field*, arXiv:1909.06823: a matroid with an independent representation of a
finite graph `G` with an edge has rank at least `⌈t / 2⌉ + 1`, where `t = Xind(Hom(K₂, G)) + 2`. -/
theorem IsIndependentRep.crossLevels_le_eRank [Finite V] (hG : ∃ v w, G.Adj v w) :
    (((crossLevels (HomPair.swap (G := G)) + 2) / 2 + 1 : ℕ) : ℕ∞) ≤ M.eRank := by
  have := HomPair.nonempty_iff.2 hG
  have hpos := crossLevels_pos (HomPair.strictMono_swap (G := G)) HomPair.swap_swap
    HomPair.not_le_swap
  obtain ⟨X, Y, hX, hY, hadj, -, hYinj, hYi⟩ := hx.exists_complete_bipartite hG
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < X.card by omega)
  have hvY := hx.notMem_closure (hadj v hv)
  have h₁ : M.Indep (insert (x v) (x '' Y)) :=
    (hYi.notMem_closure_iff (hx v).1).1 hvY |>.1
  have h₂ := h₁.encard_le_eRank
  rw [encard_insert_of_notMem fun h ↦ hvY (M.mem_closure_of_mem' h (hx v).1), hYinj.encard_image,
    encard_coe_eq_coe_finsetCard, hY] at h₂
  exact_mod_cast h₂

/-- The bound on the rank in Theorem 1 of M. Alishahi, F. Meunier, *Topological bounds for graph
representations over any field*, arXiv:1909.06823, as printed: `rk M ≥ Xind(Hom(K₂, G)) / 2 + 2`.
The statement is about matroids of finite rank `n`; there is nothing to prove for infinite rank. -/
theorem IsIndependentRep.half_crossIndex_add_two_le_rank [Finite V] (hG : ∃ v w, G.Adj v w) {n : ℕ}
    (hn : M.eRank = n) : (crossIndex (HomPair.swap (G := G)) : ℚ) / 2 + 2 ≤ n := by
  have h := hx.crossLevels_le_eRank hG
  rw [hn] at h
  have h' : (crossLevels (HomPair.swap (G := G)) + 2) / 2 + 1 ≤ n := by exact_mod_cast h
  have h'' : ((crossLevels (HomPair.swap (G := G)) + 3 : ℕ) : ℚ) ≤ (2 * n : ℕ) := by
    exact_mod_cast (by omega : crossLevels (HomPair.swap (G := G)) + 3 ≤ 2 * n)
  push_cast [crossIndex] at h'' ⊢
  linarith

end Matroid

/-! ### Independent representations over vector spaces -/

section Field

/-- An independent representation of the graph `G` over the vector space `W`: no vector lies in the
linear span of the vectors of the adjacent vertices. -/
def IsLinearIndependentRep (F : Type*) [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    (G : SimpleGraph V) (x : V → W) : Prop :=
  ∀ v, x v ∉ Submodule.span F (x '' G.neighborSet v)

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]

/-- An independent representation over a vector space is an independent representation over the
linear matroid of the vectors. -/
theorem IsLinearIndependentRep.isIndependentRep [Finite V] {x : V → W}
    (hx : IsLinearIndependentRep F G x) : IsIndependentRep G (linearMatroid (k := F) x) id :=
  fun v ↦ ⟨mem_univ v, fun h ↦ hx v (by simpa using mem_closure_linearMatroid_iff.1 h)⟩

/-- An injective linear map preserves independent representations. -/
theorem IsLinearIndependentRep.map {W' : Type*} [AddCommGroup W'] [Module F W'] {x : V → W}
    (hx : IsLinearIndependentRep F G x) (f : W →ₗ[F] W') (hf : Function.Injective f) :
    IsLinearIndependentRep F G (f ∘ x) := fun v h ↦ hx v <| by
  rw [image_comp, Submodule.span_image] at h
  obtain ⟨y, hy, hyv⟩ := h
  exact hf hyv ▸ hy

/-- The dimension of an independent representation of a finite graph with an edge over a vector
space is at least `⌈t / 2⌉ + 1`, where `t = Xind(Hom(K₂, G)) + 2`. -/
theorem IsLinearIndependentRep.crossLevels_le [Finite V] {s : ℕ} {x : V → Fin s → F}
    (hx : IsLinearIndependentRep F G x) (hG : ∃ v w, G.Adj v w) :
    (crossLevels (HomPair.swap (G := G)) + 2) / 2 + 1 ≤ s := by
  have h := hx.isIndependentRep.crossLevels_le_eRank hG
  obtain ⟨B, hB⟩ := (linearMatroid (k := F) x).exists_isBase
  have hBi : LinearIndepOn F x B := linearMatroid_indep_iff.1 hB.indep
  have := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ s := by simpa using hBi.fintype_card_le_finrank
  rw [← hB.encard_eq_eRank, ← coe_fintypeCard] at h
  exact (by exact_mod_cast h : _ ≤ Fintype.card B).trans hcard

/-! ### Orthogonal representations -/

/-- An orthogonal representation of `G` over `F` of dimension `s` with respect to the form `⟨y, z⟩ =
∑ i, y i * σ (z i)`: the form does not vanish on the pairs `(x v, x v)`, and it vanishes on the
pairs `(x v, x w)` for the edges `vw`. For the identity `σ` this is the standard symmetric form, and
for the complex numbers and the conjugation it is the Hermitian form. -/
def IsOrthogonalRep (σ : F ≃+* F) (G : SimpleGraph V) {s : ℕ} (x : V → Fin s → F) : Prop :=
  (∀ v, x v ⬝ᵥ (σ ∘ x v) ≠ 0) ∧ ∀ v w, G.Adj v w → x v ⬝ᵥ (σ ∘ x w) = 0

/-- **The orthogonality dimension** of the finite graph `G` over the field `F`: the least dimension
of an orthogonal representation. The automorphism `σ` specifies the form `∑ i, y i * σ (z i)`; the
standard choice is `RingEquiv.refl F`. -/
noncomputable def orthogonalityDim (σ : F ≃+* F) (G : SimpleGraph V) : ℕ :=
  sInf {s | ∃ x : V → Fin s → F, IsOrthogonalRep σ G x}

variable {σ : F ≃+* F}

/-- An orthogonal representation is an independent representation. -/
theorem IsOrthogonalRep.isLinearIndependentRep {s : ℕ} {x : V → Fin s → F}
    (hx : IsOrthogonalRep σ G x) : IsLinearIndependentRep F G x := fun v h ↦ hx.1 v <| by
  have hker : Submodule.span F (x '' G.neighborSet v) ≤
      LinearMap.ker ((dotProductBilin F F).flip (σ ∘ x v)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hx.2 w v hw.symm
  exact hker h

/-- A proper colouring with `s` colours gives an orthogonal representation by unit vectors. -/
theorem isOrthogonalRep_of_coloring (σ : F ≃+* F) {s : ℕ} (c : G.Coloring (Fin s)) :
    IsOrthogonalRep σ G fun v ↦ Pi.single (c v) (1 : F) := by
  refine ⟨fun v ↦ by simp, fun v w h ↦ ?_⟩
  simp [Pi.single_eq_of_ne (c.valid h)]

theorem exists_isOrthogonalRep [Finite V] (σ : F ≃+* F) (G : SimpleGraph V) :
    ∃ (s : ℕ) (x : V → Fin s → F), IsOrthogonalRep σ G x := by
  have := Fintype.ofFinite V
  exact ⟨_, _, isOrthogonalRep_of_coloring σ (G.colorable_of_fintype).some⟩

/-- The orthogonality dimension is at most the number of colours of a proper colouring. -/
theorem orthogonalityDim_le_of_colorable (σ : F ≃+* F) {s : ℕ} (h : G.Colorable s) :
    orthogonalityDim σ G ≤ s :=
  Nat.sInf_le ⟨_, isOrthogonalRep_of_coloring σ h.some⟩

/-- Independent vectors `x v`, `v ∈ X`, and `x w`, `w ∈ Y`, with `⟨x v, x w⟩ = 0` for `v ∈ X` and
`w ∈ Y` exist only in dimension at least `|X| + |Y|`. -/
theorem card_add_card_le {s : ℕ} {x : V → Fin s → F} {X Y : Finset V}
    (hX : LinearIndepOn F x X) (hY : LinearIndepOn F x Y)
    (h : ∀ v ∈ X, ∀ w ∈ Y, x v ⬝ᵥ (σ ∘ x w) = 0) : X.card + Y.card ≤ s := by
  let A : Matrix X (Fin s) F := Matrix.of fun v ↦ x v
  let B : Matrix Y (Fin s) F := Matrix.of fun w ↦ σ ∘ x w
  have hA : A.rank = X.card := by
    rw [LinearIndependent.rank_matrix (M := A) hX, Fintype.card_coe]
  have hB' : LinearIndependent F B.row := by
    have hY' := Fintype.linearIndependent_iff.1 (show LinearIndependent F fun w : Y ↦ x w from hY)
    refine Fintype.linearIndependent_iff.2 fun g hg w ↦ ?_
    have := hY' (fun w ↦ σ.symm (g w)) (by
      ext i
      have h₁ := congrArg σ.symm (congrFun hg i)
      simpa [B] using h₁) w
    simpa using this
  have hB : B.transpose.rank = Y.card := by
    rw [Matrix.rank_transpose, LinearIndependent.rank_matrix hB', Fintype.card_coe]
  have hAB : A * B.transpose = 0 := by
    ext v w
    exact h v v.2 w w.2
  have := Matrix.rank_mul_ge A B.transpose
  rwa [hAB, Matrix.rank_zero, hA, hB, zero_add, Fintype.card_fin] at this

/-- **The cross-index bounds the orthogonality dimension**, Corollary 2 of M. Alishahi, F. Meunier,
*Topological bounds for graph representations over any field*, arXiv:1909.06823. For every finite
graph `G` with a vertex and every field `F` the orthogonality dimension of `G` over `F` is at least
`Xind(Hom(K₂, G)) + 2`. The statement holds for every form `∑ i, y i * σ (z i)` given by an
automorphism `σ` of the field, in particular for the standard symmetric form and for the Hermitian
form over the complex numbers. -/
theorem crossIndex_add_two_le_orthogonalityDim [Finite V] [Nonempty V] (σ : F ≃+* F)
    (G : SimpleGraph V) :
    crossIndex (HomPair.swap (G := G)) + 2 ≤ orthogonalityDim σ G := by
  obtain ⟨x, hx⟩ : ∃ x : V → Fin (orthogonalityDim σ G) → F, IsOrthogonalRep σ G x :=
    Nat.sInf_mem (s := {s | ∃ x : V → Fin s → F, IsOrthogonalRep σ G x})
      (exists_isOrthogonalRep σ G)
  generalize orthogonalityDim σ G = s at x hx
  suffices h : crossLevels (HomPair.swap (G := G)) + 1 ≤ s by
    rw [crossIndex]
    omega
  by_cases hG : ∃ v w, G.Adj v w
  · obtain ⟨X, Y, hX, hY, hadj, ⟨-, hXi⟩, -, hYi⟩ :=
      hx.isLinearIndependentRep.isIndependentRep.exists_complete_bipartite hG
    rw [image_id, linearMatroid_indep_iff] at hXi hYi
    have := card_add_card_le (σ := σ) hXi hYi fun v hv w hw ↦ hx.2 v w (hadj v hv w hw)
    omega
  · have : IsEmpty (HomPair G) := not_nonempty_iff.1 (mt HomPair.nonempty_iff.1 hG)
    rw [crossLevels_eq_zero]
    obtain ⟨v⟩ := ‹Nonempty V›
    by_contra! hs
    obtain rfl : s = 0 := by omega
    exact hx.1 v (by simp [dotProduct])

/-- The cross-index bound for the chromatic number, due to G. Simonyi, C. Tardif and A. Zsbán, as it
follows from Corollary 2 of arXiv:1909.06823: a finite graph with a vertex that has a proper
colouring with `n` colours satisfies `Xind(Hom(K₂, G)) + 2 ≤ n`. -/
theorem crossIndex_add_two_le_of_colorable [Finite V] [Nonempty V] {n : ℕ} (h : G.Colorable n) :
    crossIndex (HomPair.swap (G := G)) + 2 ≤ n :=
  (crossIndex_add_two_le_orthogonalityDim (RingEquiv.refl ℚ) G).trans
    (by exact_mod_cast orthogonalityDim_le_of_colorable _ h)

/-! ### The minrank -/

/-- The matrix `A` represents the graph `G`: the diagonal entries are nonzero, and the entries of
distinct nonadjacent vertices are zero. -/
def Represents (G : SimpleGraph V) (A : Matrix V V F) : Prop :=
  (∀ v, A v v ≠ 0) ∧ ∀ v w, v ≠ w → ¬G.Adj v w → A v w = 0

/-- **The minrank** of a finite graph `G` over the field `F`: the least rank of a matrix that
represents `G`. -/
noncomputable def minrank (F : Type*) [Field F] [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {r | ∃ A : Matrix V V F, Represents G A ∧ A.rank = r}

variable [Fintype V]

/-- The rows of a matrix that represents the complement of `G` are an independent representation of
`G` over the row space. -/
theorem Represents.exists_isLinearIndependentRep {A : Matrix V V F} (hA : Represents Gᶜ A) :
    ∃ x : V → Fin A.rank → F, IsLinearIndependentRep F G x := by
  let R := Submodule.span F (range A.row)
  have hR : Module.finrank F R = A.rank := A.rank_eq_finrank_span_row.symm
  let e : R ≃ₗ[F] (Fin A.rank → F) := LinearEquiv.ofFinrankEq _ _ (by simp [hR])
  let y : V → R := fun v ↦ ⟨A.row v, Submodule.subset_span (mem_range_self v)⟩
  refine ⟨e ∘ y, IsLinearIndependentRep.map (fun v hv ↦ hA.1 v ?_) e.toLinearMap e.injective⟩
  have hker : Submodule.span F (y '' G.neighborSet v) ≤
      LinearMap.ker ((LinearMap.proj v : (V → F) →ₗ[F] F).comp R.subtype) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw : G.Adj v w := hw
    exact hA.2 w v hw.ne' (by simp [hw.symm])
  exact hker hv

/-- An independent representation of `G` of dimension `s` gives a matrix of rank at most `s` that
represents the complement of `G`. -/
theorem IsLinearIndependentRep.exists_represents {s : ℕ} {x : V → Fin s → F}
    (hx : IsLinearIndependentRep F G x) :
    ∃ A : Matrix V V F, Represents Gᶜ A ∧ A.rank ≤ s := by
  choose f hfx hf using fun v ↦ Submodule.exists_le_ker_of_notMem (hx v)
  let B : Matrix V (Fin s) F := Matrix.of x
  let C : Matrix (Fin s) V F := Matrix.of fun i v ↦ f v (Pi.single i 1)
  have hBC : ∀ v w, (B * C) v w = f w (x v) := fun v w ↦ by
    have hsum := congrArg (f w) (Finset.univ_sum_single (x v))
    rw [map_sum] at hsum
    rw [← hsum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Pi.single i (x v i) : Fin s → F) = x v i • Pi.single i 1 := by
      ext j
      simp [Pi.single_apply]
    rw [hi, map_smul, smul_eq_mul]
    rfl
  refine ⟨B * C, ⟨fun v ↦ ?_, fun v w hne h ↦ ?_⟩, ?_⟩
  · rw [hBC]
    exact hfx v
  · rw [hBC]
    have hvw : G.Adj v w := by simpa [hne] using h
    exact hf w (Submodule.subset_span ⟨v, hvw.symm, rfl⟩)
  · exact (Matrix.rank_mul_le_left B C).trans ((Matrix.rank_le_card_width B).trans
      (Fintype.card_fin s).le)

/-- **The minrank of the complement and independent representations**, Lemma 5 of M. Alishahi, F.
Meunier, *Topological bounds for graph representations over any field*, arXiv:1909.06823: the least
`s` for which the finite graph `G` has an independent representation over `F ^ s` is the minrank of
the complement of `G` over `F`. -/
theorem minrank_compl_eq (F : Type*) [Field F] (G : SimpleGraph V) :
    minrank F Gᶜ = sInf {s | ∃ x : V → Fin s → F, IsLinearIndependentRep F G x} := by
  classical
  have hne : ∃ s, ∃ x : V → Fin s → F, IsLinearIndependentRep F G x := by
    obtain ⟨s, x, hx⟩ := exists_isOrthogonalRep (RingEquiv.refl F) G
    exact ⟨s, x, hx.isLinearIndependentRep⟩
  obtain ⟨A, hA, -⟩ := hne.choose_spec.choose_spec.exists_represents
  refine le_antisymm (le_csInf hne fun s ⟨x, hx⟩ ↦ ?_)
    (le_csInf ⟨_, A, hA, rfl⟩ ?_)
  swap
  · rintro _ ⟨A, hA, rfl⟩
    exact Nat.sInf_le hA.exists_isLinearIndependentRep
  obtain ⟨A, hA, hr⟩ := hx.exists_represents
  exact (Nat.sInf_le (s := {r | ∃ A : Matrix V V F, Represents Gᶜ A ∧ A.rank = r})
    ⟨A, hA, rfl⟩).trans hr

/-- **The cross-index bounds the minrank of the complement**, Corollary 3 of M. Alishahi,
F. Meunier, *Topological bounds for graph representations over any field*, arXiv:1909.06823: for
every finite graph `G` with an edge and every field `F`, the minrank of the complement of `G` over
`F` is at least `Xind(Hom(K₂, G)) / 2 + 2`. -/
theorem half_crossIndex_add_two_le_minrank_compl (F : Type*) [Field F] (hG : ∃ v w, G.Adj v w) :
    (crossIndex (HomPair.swap (G := G)) : ℚ) / 2 + 2 ≤ minrank F Gᶜ := by
  obtain ⟨x, hx⟩ : ∃ x : V → Fin (minrank F Gᶜ) → F, IsLinearIndependentRep F G x := by
    obtain ⟨s, x, hx⟩ := exists_isOrthogonalRep (RingEquiv.refl F) G
    rw [minrank_compl_eq]
    exact Nat.sInf_mem (s := {s | ∃ x : V → Fin s → F, IsLinearIndependentRep F G x})
      ⟨s, x, hx.isLinearIndependentRep⟩
  have h := hx.crossLevels_le hG
  have h' : ((crossLevels (HomPair.swap (G := G)) + 3 : ℕ) : ℚ) ≤ (2 * minrank F Gᶜ : ℕ) := by
    exact_mod_cast (by omega : crossLevels (HomPair.swap (G := G)) + 3 ≤ 2 * minrank F Gᶜ)
  push_cast [crossIndex] at h' ⊢
  linarith

end Field

end TopComb.GraphRepresentations
