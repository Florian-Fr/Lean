module

public import TopComb.Basic.Action
public import TopComb.Index.FlagComplex
public import TopComb.FairDivision.Basic
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chessboard complexes (Definition 5.1, Example 5.2 of arXiv:2310.17065)

* `chessboard R C`: the chessboard complex on the board `R × C` (Definition 5.1): the sets of
  squares with no two in a common row or column, that is, the matchings of the complete bipartite
  graph on `R` and `C`; `Δ_{m,n}` is `chessboard (Fin m) (Fin n)`;
* `example_5_2`: the nonempty faces of `Δ_{2,3}`, and `example_5_2_cycle`: its `1`-skeleton
  `chessboardGraph` is the `6`-cycle;
* the geometric realization `chessboardSpace R C ⊆ ℝ^{R × C}` (the points of the standard
  simplex whose support is a face), the boundary and
  barycenter, and the actions of an additive group `A` by shifting the rows (`rowShift`), the
  columns (`colShift`) or the coordinates of `ℝ^A` (`shiftFun`);
* `vertexLinearExt φ`: the linear extension of a vertex map `φ` to the simplex (Mathlib's
  `FunOnFinite.map`);
* `exists_embedding_of_mem_chessboard`: a face of a chessboard with at most as many rows as
  columns lies in the graph of an injection from the rows to the columns.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

/-! ### Definition 5.1 -/

/-- **Definition 5.1** of arXiv:2310.17065: the chessboard complex on the board `R × C`. A set
of squares is a face if any two of its squares lie in different rows and different columns. The
chessboard complex `Δ_{m,n}` of the paper is `chessboard (Fin m) (Fin n)`. -/
def chessboard (R C : Type*) : Set (Finset (R × C)) :=
  {σ | ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2}

theorem mem_chessboard {R C : Type*} {σ : Finset (R × C)} :
    σ ∈ chessboard R C ↔ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2 :=
  Iff.rfl

instance {R C : Type*} [DecidableEq R] [DecidableEq C] :
    DecidablePred (· ∈ chessboard R C) := fun σ => by
  unfold chessboard
  infer_instance

/-- The chessboard complex is closed under taking subsets. -/
theorem chessboard_mono {R C : Type*} {σ τ : Finset (R × C)} (hτ : τ ∈ chessboard R C)
    (h : σ ⊆ τ) : σ ∈ chessboard R C :=
  fun x hx y hy => hτ x (h hx) y (h hy)

/-- Two squares of a face in the same row are equal. -/
theorem eq_of_mem_chessboard_fst {R C : Type*} {σ : Finset (R × C)} (hσ : σ ∈ chessboard R C)
    {x y : R × C} (hx : x ∈ σ) (hy : y ∈ σ) (h : x.1 = y.1) : x = y := by
  by_contra hxy
  exact (hσ x hx y hy hxy).1 h

/-- Two squares of a face in the same column are equal. -/
theorem eq_of_mem_chessboard_snd {R C : Type*} {σ : Finset (R × C)} (hσ : σ ∈ chessboard R C)
    {x y : R × C} (hx : x ∈ σ) (hy : y ∈ σ) (h : x.2 = y.2) : x = y := by
  by_contra hxy
  exact (hσ x hx y hy hxy).2 h

/-! ### Example 5.2 -/

/-- **Example 5.2** of arXiv:2310.17065: the nonempty faces of `Δ_{2,3}`, its six vertices and
six edges (rows and columns are numbered from `0`). -/
theorem example_5_2 :
    univ.filter (fun σ : Finset (Fin 2 × Fin 3) => σ.Nonempty ∧ σ ∈ chessboard (Fin 2) (Fin 3)) =
      {{(0, 0)}, {(0, 1)}, {(0, 2)}, {(1, 0)}, {(1, 1)}, {(1, 2)},
        {(0, 0), (1, 1)}, {(0, 0), (1, 2)}, {(0, 1), (1, 0)}, {(0, 1), (1, 2)},
        {(0, 2), (1, 0)}, {(0, 2), (1, 1)}} := by
  decide

/-- The `1`-skeleton of a chessboard complex: two squares are adjacent if they lie in different
rows and different columns. -/
def chessboardGraph (R C : Type*) : SimpleGraph (R × C) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {R C : Type*} [DecidableEq R] [DecidableEq C] :
    DecidableRel (chessboardGraph R C).Adj := fun x y => by
  unfold chessboardGraph
  infer_instance

/-- The edges of `chessboardGraph R C` are the two-element faces of `chessboard R C`. -/
theorem chessboardGraph_adj_iff {R C : Type*} [DecidableEq R] [DecidableEq C] {x y : R × C} :
    (chessboardGraph R C).Adj x y ↔ x ≠ y ∧ {x, y} ∈ chessboard R C := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (congrArg Prod.fst h), ?_⟩
    simp only [mem_chessboard, mem_insert, mem_singleton]
    rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.symm⟩
    · exact absurd rfl hab
  · rintro ⟨hxy, h⟩
    exact h x (by simp) y (by simp) hxy

/-- The cycle `(0,0), (1,2), (0,1), (1,0), (0,2), (1,1)` of Example 5.2. -/
def example52Cycle : Fin 6 ≃ Fin 2 × Fin 3 :=
  Equiv.ofBijective ![(0, 0), (1, 2), (0, 1), (1, 0), (0, 2), (1, 1)] (by decide)

/-- **Example 5.2** of arXiv:2310.17065: the `1`-skeleton of `Δ_{2,3}` is a `6`-cycle. -/
theorem example_5_2_cycle :
    Nonempty (SimpleGraph.cycleGraph 6 ≃g chessboardGraph (Fin 2) (Fin 3)) :=
  ⟨⟨example52Cycle, by
    intro a b
    rw [SimpleGraph.cycleGraph_adj]
    revert a b
    decide⟩⟩

/-! ### Geometric realization, simplices and actions -/

/-! The standard simplex `Δ_{|A|−1} = {y ≥ 0 | ∑ y = 1} ⊆ ℝ^A`, whose points are the
probability measures on `A`, is the library's `TopComb.simplex A`. -/

/-- The boundary `∂Δ_{|A|−1}`: the points of the simplex with a vanishing coordinate. -/
def simplexBoundary (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {y | y ∈ simplex A ∧ ∃ a, y a = 0}

/-- The barycenter of `Δ_{|A|−1}`, the uniform probability measure on `A`: the library's
`TopComb.FairDivision.barycenter A`. -/
abbrev simplexBarycenter (A : Type*) [Fintype A] : A → ℝ :=
  FairDivision.barycenter A

/-- The geometric realization of the chessboard complex on `R × C`: the points of the standard
simplex of `ℝ^{R × C}` whose support is a face. -/
def chessboardSpace (R C : Type*) [Fintype R] [Fintype C] : Set (R × C → ℝ) :=
  Realization (chessboard R C)

/-- The shift `(a • y)(b) = y (b − a)` of functions on an additive group; for a probability
measure `μ` on `A` this is `μ + a`. -/
def shiftFun {A : Type*} [AddGroup A] (a : A) (y : A → ℝ) : A → ℝ :=
  fun b => y (b - a)

/-- The action of `A` on `ℝ^{A × C}` by shifting the rows. -/
def rowShift {A C : Type*} [AddGroup A] (a : A) (x : A × C → ℝ) : A × C → ℝ :=
  fun v => x (v.1 - a, v.2)

/-- The action of `A` on `ℝ^{R × A}` by shifting the columns. -/
def colShift {R A : Type*} [AddGroup A] (a : A) (x : R × A → ℝ) : R × A → ℝ :=
  fun v => x (v.1, v.2 - a)

theorem shiftFun_add {A : Type*} [AddCommGroup A] (a b : A) (y : A → ℝ) :
    shiftFun (a + b) y = shiftFun a (shiftFun b y) := by
  funext c
  simp only [shiftFun, sub_sub]

theorem shiftFun_zero {A : Type*} [AddGroup A] (y : A → ℝ) : shiftFun 0 y = y := by
  funext c
  simp [shiftFun]

theorem sum_shiftFun {A : Type*} [AddGroup A] [Fintype A] (a : A) (y : A → ℝ) :
    ∑ b, shiftFun a y b = ∑ b, y b :=
  Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl

theorem shiftFun_mem_simplex {A : Type*} [AddGroup A] [Fintype A] (a : A) {y : A → ℝ}
    (hy : y ∈ simplex A) : shiftFun a y ∈ simplex A :=
  ⟨fun b => hy.1 _, by rw [sum_shiftFun]; exact hy.2⟩

theorem shiftFun_mem_simplexBoundary {A : Type*} [AddGroup A] [Fintype A] (a : A) {y : A → ℝ}
    (hy : y ∈ simplexBoundary A) : shiftFun a y ∈ simplexBoundary A := by
  obtain ⟨hy, b, hb⟩ := hy
  exact ⟨shiftFun_mem_simplex a hy, b + a, by simpa [shiftFun] using hb⟩

theorem simplexBarycenter_pos {A : Type*} [Fintype A] [Nonempty A] (a : A) :
    0 < simplexBarycenter A a :=
  inv_pos.2 (by exact_mod_cast Fintype.card_pos)

theorem simplexBarycenter_not_mem_simplexBoundary {A : Type*} [Fintype A] [Nonempty A] :
    simplexBarycenter A ∉ simplexBoundary A := by
  rintro ⟨-, a, ha⟩
  exact (simplexBarycenter_pos a).ne' ha

theorem sum_simplexBarycenter {A : Type*} [Fintype A] [Nonempty A] :
    ∑ a, simplexBarycenter A a = 1 := by
  simp only [simplexBarycenter, FairDivision.barycenter, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem simplexBarycenter_mem_simplex {A : Type*} [Fintype A] [Nonempty A] :
    simplexBarycenter A ∈ simplex A :=
  ⟨fun a => (simplexBarycenter_pos a).le, sum_simplexBarycenter⟩

theorem shiftFun_simplexBarycenter {A : Type*} [AddGroup A] [Fintype A] (a : A) :
    shiftFun a (simplexBarycenter A) = simplexBarycenter A :=
  rfl

/-! ### Linear extensions of vertex maps -/

/-- The linear extension `x ↦ ∑_v x_v e_{φ(v)}` of a vertex map `φ : V → A` to the simplex on
`A`: the geometric realization of the simplicial map given by `φ` from a complex on `V` to the
full simplex on `A`. This is Mathlib's `FunOnFinite.map φ` on `ℝ`-valued functions. -/
abbrev vertexLinearExt {V A : Type*} [Finite V] [Finite A] (φ : V → A) : (V → ℝ) → A → ℝ :=
  FunOnFinite.map φ

theorem vertexLinearExt_eq_sum {V A : Type*} [Fintype V] [Finite A] [DecidableEq A] (φ : V → A)
    (x : V → ℝ) : vertexLinearExt φ x = ∑ v, x v • Pi.single (φ v) (1 : ℝ) := by
  funext c
  rw [vertexLinearExt, FunOnFinite.map_apply_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_filter]
  exact sum_congr rfl fun v _ => by simp only [eq_comm]

theorem continuous_vertexLinearExt {V A : Type*} [Finite V] [Finite A] (φ : V → A) :
    Continuous (vertexLinearExt φ) :=
  FunOnFinite.continuous_map ℝ φ

theorem vertexLinearExt_mem {V A : Type*} [Fintype V] [Fintype A] [DecidableEq A] (φ : V → A)
    {x : V → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1) : vertexLinearExt φ x ∈ simplex A := by
  rw [vertexLinearExt_eq_sum]
  refine ⟨fun c => ?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_nonneg fun v _ => mul_nonneg (h0 v) (by rw [Pi.single_apply]; split_ifs <;> simp)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, Pi.single_apply, sum_ite_eq', mem_univ, ite_true, mul_one]
    exact h1

/-! ### Points of the realization -/

section Space

variable {R C : Type*} [Fintype R] [Fintype C]

theorem mem_chessboardSpace {x : R × C → ℝ} :
    x ∈ chessboardSpace R C ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ supp x ∈ chessboard R C :=
  Iff.rfl

/-- Two squares in the support of a point of the realization in the same row are equal. -/
theorem eq_of_ne_zero_fst {x : R × C → ℝ} (hx : x ∈ chessboardSpace R C) {v w : R × C}
    (hv : x v ≠ 0) (hw : x w ≠ 0) (h : v.1 = w.1) : v = w :=
  eq_of_mem_chessboard_fst hx.2.2 (mem_supp.2 hv) (mem_supp.2 hw) h

/-- Two squares in the support of a point of the realization in the same column are equal. -/
theorem eq_of_ne_zero_snd {x : R × C → ℝ} (hx : x ∈ chessboardSpace R C) {v w : R × C}
    (hv : x v ≠ 0) (hw : x w ≠ 0) (h : v.2 = w.2) : v = w :=
  eq_of_mem_chessboard_snd hx.2.2 (mem_supp.2 hv) (mem_supp.2 hw) h

/-- A point of `ℝ^{R × C}` which is nonnegative, has total mass `1`, and whose support has no two
squares in a common row or column, lies in the realization. -/
theorem mem_chessboardSpace_of {x : R × C → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1)
    (hrow : ∀ v w, x v ≠ 0 → x w ≠ 0 → v.1 = w.1 → v = w)
    (hcol : ∀ v w, x v ≠ 0 → x w ≠ 0 → v.2 = w.2 → v = w) : x ∈ chessboardSpace R C := by
  refine ⟨h0, h1, fun v hv w hw hvw => ⟨fun h => hvw ?_, fun h => hvw ?_⟩⟩
  · exact hrow v w (mem_supp.1 hv) (mem_supp.1 hw) h
  · exact hcol v w (mem_supp.1 hv) (mem_supp.1 hw) h

theorem rowShift_mem_chessboardSpace {A : Type*} [AddGroup A] [Fintype A] (a : A)
    {x : A × C → ℝ} (hx : x ∈ chessboardSpace A C) : rowShift a x ∈ chessboardSpace A C := by
  refine mem_chessboardSpace_of (fun v => hx.1 _) ?_ (fun v w hv hw h => ?_)
    (fun v w hv hw h => ?_)
  · rw [← hx.2.1]
    exact Fintype.sum_equiv ((Equiv.subRight a).prodCongr (Equiv.refl C)) _ _ fun _ => rfl
  · have := eq_of_ne_zero_fst hx hv hw (by simp [h])
    simp only [Prod.mk.injEq, sub_left_inj] at this
    exact Prod.ext this.1 this.2
  · have := eq_of_ne_zero_snd hx hv hw (by simpa using h)
    simp only [Prod.mk.injEq, sub_left_inj] at this
    exact Prod.ext this.1 this.2

theorem colShift_mem_chessboardSpace {A : Type*} [AddGroup A] [Fintype A] (a : A)
    {x : R × A → ℝ} (hx : x ∈ chessboardSpace R A) : colShift a x ∈ chessboardSpace R A := by
  refine mem_chessboardSpace_of (fun v => hx.1 _) ?_ (fun v w hv hw h => ?_)
    (fun v w hv hw h => ?_)
  · rw [← hx.2.1]
    exact Fintype.sum_equiv ((Equiv.refl R).prodCongr (Equiv.subRight a)) _ _ fun _ => rfl
  · have := eq_of_ne_zero_fst hx hv hw (by simpa using h)
    simp only [Prod.mk.injEq, sub_left_inj] at this
    exact Prod.ext this.1 this.2
  · have := eq_of_ne_zero_snd hx hv hw (by simp [h])
    simp only [Prod.mk.injEq, sub_left_inj] at this
    exact Prod.ext this.1 this.2

end Space

/-! ### Faces in the graph of an injection -/

/-- A face of the chessboard on `R × C`, `|R| ≤ |C|`, extends to a face with a square in every
row. -/
theorem exists_superset_mem_chessboard {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq C] (hcard : Fintype.card R ≤ Fintype.card C) :
    ∀ (k : ℕ) (σ : Finset (R × C)), σ ∈ chessboard R C → Fintype.card R = #σ + k →
      ∃ τ ∈ chessboard R C, σ ⊆ τ ∧ ∀ i : R, ∃ c, (i, c) ∈ τ := by
  intro k
  induction k with
  | zero =>
    intro σ hσ hk
    refine ⟨σ, hσ, subset_rfl, fun i => ?_⟩
    have hinj : Set.InjOn Prod.fst (σ : Set (R × C)) :=
      fun x hx y hy h => eq_of_mem_chessboard_fst hσ hx hy h
    have himg : σ.image Prod.fst = univ :=
      eq_univ_of_card _ (by rw [card_image_of_injOn hinj]; omega)
    obtain ⟨v, hv, hvi⟩ := mem_image.1 (himg ▸ mem_univ i)
    exact ⟨v.2, by rw [← hvi]; exact hv⟩
  | succ k ih =>
    intro σ hσ hk
    have hinj1 : Set.InjOn Prod.fst (σ : Set (R × C)) :=
      fun x hx y hy h => eq_of_mem_chessboard_fst hσ hx hy h
    have hinj2 : Set.InjOn Prod.snd (σ : Set (R × C)) :=
      fun x hx y hy h => eq_of_mem_chessboard_snd hσ hx hy h
    obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := σ.image Prod.fst) (t := univ)
      (by rw [card_image_of_injOn hinj1, card_univ]; omega)
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (s := σ.image Prod.snd) (t := univ)
      (by rw [card_image_of_injOn hinj2, card_univ]; omega)
    have hnot : (i, c) ∉ σ := fun h => hi (mem_image_of_mem _ h)
    have hσ' : insert (i, c) σ ∈ chessboard R C := by
      intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact ⟨fun h => hi (mem_image.2 ⟨y, hy, h.symm⟩),
          fun h => hc (mem_image.2 ⟨y, hy, h.symm⟩)⟩
      · exact ⟨fun h => hi (mem_image.2 ⟨x, hx, h⟩), fun h => hc (mem_image.2 ⟨x, hx, h⟩)⟩
      · exact hσ x hx y hy hxy
    obtain ⟨τ, hτ, hστ, hall⟩ := ih _ hσ' (by rw [card_insert_of_notMem hnot]; omega)
    exact ⟨τ, hτ, (subset_insert _ _).trans hστ, hall⟩

/-- A face of the chessboard on `R × C`, `|R| ≤ |C|`, lies in the graph of an injection
`R ↪ C`. -/
theorem exists_embedding_of_mem_chessboard {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] {σ : Finset (R × C)} (hσ : σ ∈ chessboard R C)
    (hcard : Fintype.card R ≤ Fintype.card C) :
    ∃ π : R ↪ C, ∀ v ∈ σ, π v.1 = v.2 := by
  have hle : #σ ≤ Fintype.card R := by
    have hinj : Set.InjOn Prod.fst (σ : Set (R × C)) :=
      fun x hx y hy h => eq_of_mem_chessboard_fst hσ hx hy h
    rw [← card_image_of_injOn hinj]
    exact card_le_univ _
  obtain ⟨τ, hτ, hστ, hall⟩ :=
    exists_superset_mem_chessboard hcard _ σ hσ (Nat.add_sub_of_le hle).symm
  choose π hπ using hall
  refine ⟨⟨π, fun i j h => ?_⟩, fun v hv => ?_⟩
  · have := eq_of_mem_chessboard_snd hτ (hπ i) (hπ j) h
    exact congrArg Prod.fst this
  · have := eq_of_mem_chessboard_fst hτ (hπ v.1) (hστ hv) rfl
    exact congrArg Prod.snd this

/-- A point of the realization of a chessboard complex is supported on the graph of an
injection `π : R ↪ C`, if `|R| ≤ |C|`; then sums over squares are sums over the graph of `π`. -/
theorem exists_embedding_of_mem_chessboardSpace {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] {x : R × C → ℝ} (hx : x ∈ chessboardSpace R C)
    (hcard : Fintype.card R ≤ Fintype.card C) :
    ∃ π : R ↪ C, ∀ {M : Type*} [AddCommMonoid M] [Module ℝ M] (F : R × C → M),
      ∑ v, x v • F v = ∑ i, x (i, π i) • F (i, π i) := by
  obtain ⟨π, hπ⟩ := exists_embedding_of_mem_chessboard hx.2.2 hcard
  refine ⟨π, fun F => ?_⟩
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (π i)]
  · intro c _ hc
    by_cases h : x (i, c) = 0
    · simp [h]
    · exact absurd (hπ (i, c) (mem_supp.2 h)).symm hc
  · simp

end ZeroSumRamsey

end
