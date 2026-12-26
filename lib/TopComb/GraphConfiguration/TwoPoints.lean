module

public import TopComb.GraphConfiguration.Abrams
public import TopComb.GraphConfiguration.Expansion

/-!
# Two points on a simple graph

For two points on a finite graph without loops and multiple edges no subdivision is needed: the
inclusion of the discretized configuration space, which is the union of the products of two disjoint
closed cells, into the configuration space is a homotopy equivalence. This is the case `n = 2` of
Abrams's theorem.

The proof works for all sets of points in a simplex that contain with every point all points of
smaller support, hence for the polyhedra of finite simplicial complexes. If `x ≠ y` have the
barycentric coordinates `x i` and `y i`, then the minima `min (x i) (y i)` are subtracted from both
points, and both points are divided by the sum of their coordinates.

## Main results

* `TopComb.exists_homotopyEquiv_disjoint_support`: the pairs of points with disjoint supports are a
  deformation retract of the pairs of different points.
* `TopComb.Multigraph.exists_homotopyEquiv_discretized_two`: **Abrams's theorem for two points** on
  a graph without loops and multiple edges.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
-/

@[expose] public section

noncomputable section

open Set Topology TopComb.InverseBundle
open scoped ContinuousMap

namespace TopComb

/-! ### Pairs of points in a simplex -/

section Simplex

variable {ι : Type*} [Fintype ι]

/-- The points of the simplex with the vertex set `ι`, given by their coordinates. -/
abbrev simplexPoints (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The common part of two points: the minima of the coordinates. -/
def commonPart (x : Fin 2 → ι → ℝ) (i : ι) : ℝ := min (x 0 i) (x 1 i)

/-- Both points without the part `s` of the common part, scaled to the sum of coordinates `1`. -/
def separate (s : ℝ) (x : Fin 2 → ι → ℝ) (a : Fin 2) (i : ι) : ℝ :=
  (x a i - s * commonPart x i) / (1 - s * ∑ j, commonPart x j)

variable {S : Set (ι → ℝ)} {x : Fin 2 → ι → ℝ}

omit [Fintype ι] in
theorem commonPart_le (x : Fin 2 → ι → ℝ) (a : Fin 2) (i : ι) : commonPart x i ≤ x a i := by
  fin_cases a
  exacts [min_le_left _ _, min_le_right _ _]

theorem sum_commonPart_lt (h : ∀ a, x a ∈ simplexPoints ι) (hx : x 0 ≠ x 1) :
    ∑ i, commonPart x i < 1 := by
  by_contra! h1
  have key : ∀ a, x a = commonPart x := fun a => by
    have h2 : ∑ i, (x a i - commonPart x i) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => sub_nonneg.2 (commonPart_le x a i))
      rw [Finset.sum_sub_distrib, (h a).2]
      linarith
    funext i
    exact sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      sub_nonneg.2 (commonPart_le x a i)).1 h2 i (Finset.mem_univ i))
  exact hx ((key 0).trans (key 1).symm)

theorem commonPart_nonneg (h : ∀ a, x a ∈ simplexPoints ι) (i : ι) : 0 ≤ commonPart x i :=
  le_min ((h 0).1 i) ((h 1).1 i)

theorem separate_denom_pos (h : ∀ a, x a ∈ simplexPoints ι) (hx : x 0 ≠ x 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 - s * ∑ i, commonPart x i := by
  have h1 := sum_commonPart_lt h hx
  have h2 : 0 ≤ ∑ i, commonPart x i := Finset.sum_nonneg fun i _ => commonPart_nonneg h i
  nlinarith [mul_le_of_le_one_left h2 hs.2]

theorem separate_mem_simplexPoints (h : ∀ a, x a ∈ simplexPoints ι) (hx : x 0 ≠ x 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (a : Fin 2) : separate s x a ∈ simplexPoints ι := by
  have h1 := separate_denom_pos h hx hs
  refine ⟨fun i => div_nonneg ?_ h1.le, ?_⟩
  · have h2 := commonPart_le x a i
    have h3 := mul_le_of_le_one_left (commonPart_nonneg h i) hs.2
    linarith
  · simp only [separate]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, (h a).2, ← Finset.mul_sum, div_self h1.ne']

theorem separate_eq_zero (h : ∀ a, x a ∈ simplexPoints ι) (s : ℝ) {a : Fin 2} {i : ι}
    (hi : x a i = 0) : separate s x a i = 0 := by
  have h1 : commonPart x i = 0 :=
    le_antisymm ((commonPart_le x a i).trans_eq hi) (commonPart_nonneg h i)
  rw [separate, hi, h1, mul_zero, sub_zero, zero_div]

theorem separate_ne (h : ∀ a, x a ∈ simplexPoints ι) (hx : x 0 ≠ x 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : separate s x 0 ≠ separate s x 1 := fun h' => hx <| by
  funext i
  have h1 := (div_left_inj₀ (separate_denom_pos h hx hs).ne').1 (congrFun h' i)
  linarith

/-- **Pairs of different points and pairs with disjoint supports.** Let `S` be a subset of a simplex
that contains with every point all points whose support is not larger. Then the inclusion of the
pairs of points of `S` with disjoint supports into the pairs of different points of `S` is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_disjoint_support (hS : S ⊆ simplexPoints ι)
    (hS' : ∀ p ∈ S, ∀ q ∈ simplexPoints ι, (∀ i, p i = 0 → q i = 0) → q ∈ S)
    (hsub : {x : Fin 2 → ι → ℝ | (∀ a, x a ∈ S) ∧ ∀ i, x 0 i = 0 ∨ x 1 i = 0} ⊆
      {x | (∀ a, x a ∈ S) ∧ x 0 ≠ x 1}) :
    ∃ e : {x : Fin 2 → ι → ℝ | (∀ a, x a ∈ S) ∧ ∀ i, x 0 i = 0 ∨ x 1 i = 0} ≃ₕ
      {x : Fin 2 → ι → ℝ | (∀ a, x a ∈ S) ∧ x 0 ≠ x 1},
      e.toFun = ⟨inclusion hsub, continuous_inclusion hsub⟩ := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Fin 2 → ι → ℝ, (∀ a, x a ∈ S) → x 0 ≠ x 1 →
      ∀ a, separate s x a ∈ S := fun s hs x hx hx' a =>
    hS' _ (hx a) _ (separate_mem_simplexPoints (fun a => hS (hx a)) hx' hs a)
      fun i hi => separate_eq_zero (fun a => hS (hx a)) s hi
  refine exists_homotopyEquiv_of_deformation hsub separate ?_ (fun x _ => ?_)
    (fun s hs x hx => ⟨hmem s hs x hx.1 hx.2, separate_ne (fun a => hS (hx.1 a)) hx.2 hs⟩)
    (fun s hs x hx => ⟨hmem s hs x hx.1 (hsub hx).2, fun i => ?_⟩)
    fun x hx => ⟨hmem 1 (by simp) x hx.1 hx.2, fun i => ?_⟩
  · refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun i => ContinuousOn.div ?_ ?_
      fun p hp => (separate_denom_pos (fun a => hS (hp.2.1 a)) hp.2.2 hp.1).ne'
    · unfold commonPart
      fun_prop
    · unfold commonPart
      fun_prop
  · funext a i
    simp [separate]
  · exact (hx.2 i).imp (separate_eq_zero (fun a => hS (hx.1 a)) s)
      (separate_eq_zero (fun a => hS (hx.1 a)) s)
  · rcases min_choice (x 0 i) (x 1 i) with h | h
    · left
      rw [separate, commonPart, h, one_mul, sub_self, zero_div]
    · right
      rw [separate, commonPart, h, one_mul, sub_self, zero_div]

end Simplex

namespace Multigraph

universe u v

variable {V : Type u} {E : Type v} {Γ : Multigraph V E}

/-! ### Barycentric coordinates on a graph -/

/-- **Barycentric coordinates** of a point of a graph without loops. -/
def bary (x : Γ.Realization) (v : V) : ℝ := 1 - vertexDist (fun _ => 1) v x

theorem bary_nonneg (x : Γ.Realization) (v : V) : 0 ≤ bary x v :=
  sub_nonneg.2 (vertexDist_le_one _ _ _)

theorem bary_eq_one_iff {x : Γ.Realization} {v : V} : bary x v = 1 ↔ x = vertex v := by
  refine ⟨fun h => ?_, fun h => by rw [h, bary, vertexDist_self, sub_zero]⟩
  by_contra h'
  have := vertexDist_pos (fun _ => le_rfl) h'
  rw [bary] at h
  linarith

theorem bary_vertex_of_ne {u v : V} (h : u ≠ v) : bary (vertex u : Γ.Realization) v = 0 := by
  rw [bary, vertexDist_vertex_of_ne _ h, sub_self]

theorem bary_char_of_ne {e : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : V}
    (h0 : Γ.ends e false ≠ v) (h1 : Γ.ends e true ≠ v) : bary (Γ.char e t) v = 0 := by
  rw [bary, vertexDist_char (fun _ => le_rfl) _ _ ht]
  simp [edgeDist, h0, h1]

theorem bary_char_false {e : E} (he : Γ.ends e false ≠ Γ.ends e true) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : bary (Γ.char e t) (Γ.ends e false) = 1 - t := by
  rw [bary, vertexDist_char (fun _ => le_rfl) _ _ ht]
  simp [edgeDist, he.symm, ht.2]

theorem bary_char_true {e : E} (he : Γ.ends e false ≠ Γ.ends e true) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : bary (Γ.char e t) (Γ.ends e true) = t := by
  rw [bary, vertexDist_char (fun _ => le_rfl) _ _ ht]
  simp [edgeDist, he, ht.1]

theorem continuous_bary : Continuous (bary : Γ.Realization → V → ℝ) :=
  continuous_pi fun v => continuous_const.sub (continuous_vertexDist (fun _ => le_rfl) v)

/-- A graph without loops and multiple edges. -/
structure IsSimple (Γ : Multigraph V E) : Prop where
  /-- There are no loops. -/
  ne : ∀ e, Γ.ends e false ≠ Γ.ends e true
  /-- There are no multiple edges. -/
  injective : Function.Injective fun e => s(Γ.ends e false, Γ.ends e true)

theorem bary_mem_simplexPoints [Fintype V] (hΓ : Γ.IsSimple) (x : Γ.Realization) :
    bary x ∈ simplexPoints V := by
  refine ⟨bary_nonneg x, ?_⟩
  rcases eq_vertex_or_eq_char x with ⟨u, rfl⟩ | ⟨e, t, ht, rfl⟩
  · rw [Finset.sum_eq_single u (fun v _ h => bary_vertex_of_ne h.symm)
      fun h => absurd (Finset.mem_univ _) h, bary_eq_one_iff.2 rfl]
  · have ht' := Ioo_subset_Icc_self ht
    classical
    rw [← Finset.sum_subset (Finset.subset_univ {Γ.ends e false, Γ.ends e true}) fun v _ hv => ?_,
      Finset.sum_pair (hΓ.ne e), bary_char_false (hΓ.ne e) ht', bary_char_true (hΓ.ne e) ht',
      sub_add_cancel]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact bary_char_of_ne ht' (Ne.symm hv.1) (Ne.symm hv.2)

theorem ends_eq_of_bary_ne_zero {e : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : V}
    (h : bary (Γ.char e t) v ≠ 0) : v = Γ.ends e false ∨ v = Γ.ends e true := by
  by_contra! h'
  exact h (bary_char_of_ne ht h'.1.symm h'.2.symm)

theorem injective_bary (hΓ : Γ.IsSimple) : Function.Injective (bary : Γ.Realization → V → ℝ) := by
  intro x y h
  rcases eq_vertex_or_eq_char x with ⟨u, rfl⟩ | ⟨e, t, ht, rfl⟩
  · exact (bary_eq_one_iff.1 (h ▸ bary_eq_one_iff.2 rfl)).symm
  rcases eq_vertex_or_eq_char y with ⟨u, rfl⟩ | ⟨e', t', ht', rfl⟩
  · exact bary_eq_one_iff.1 (h ▸ bary_eq_one_iff.2 rfl)
  have ht1 := Ioo_subset_Icc_self ht
  have ht2 := Ioo_subset_Icc_self ht'
  have h1 := bary_char_false (hΓ.ne e) ht1
  have h2 := bary_char_true (hΓ.ne e) ht1
  rw [h] at h1 h2
  have h3 := ends_eq_of_bary_ne_zero ht2 (h1.trans_ne (sub_pos.2 ht.2).ne')
  have h4 := ends_eq_of_bary_ne_zero ht2 (h2.trans_ne ht.1.ne')
  have h5 : e = e' := hΓ.injective <| by
    have := hΓ.ne e
    simp only [Sym2.eq_iff]
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · exact absurd (h3.trans h4.symm) this
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4⟩
    · exact absurd (h3.trans h4.symm) this
  subst h5
  rw [bary_char_true (hΓ.ne e) ht2] at h2
  rw [h2]

/-- Every point of the simplex with smaller support is a point of the graph. -/
theorem mem_range_bary [Fintype V] (hΓ : Γ.IsSimple) (x : Γ.Realization) {q : V → ℝ}
    (hq : q ∈ simplexPoints V) (h : ∀ v, bary x v = 0 → q v = 0) :
    q ∈ range (bary : Γ.Realization → V → ℝ) := by
  rcases eq_vertex_or_eq_char x with ⟨u, rfl⟩ | ⟨e, t, ht, rfl⟩
  · refine ⟨vertex u, funext fun v => ?_⟩
    have h1 : ∀ v, v ≠ u → q v = 0 := fun v hv => h v (bary_vertex_of_ne hv.symm)
    by_cases hv : v = u
    · subst hv
      rw [bary_eq_one_iff.2 rfl, ← hq.2]
      exact Finset.sum_eq_single v (fun w _ => h1 w) fun h => absurd (Finset.mem_univ _) h
    · rw [h1 v hv, bary_vertex_of_ne (Ne.symm hv)]
  · have h1 : ∀ v, v ≠ Γ.ends e false → v ≠ Γ.ends e true → q v = 0 := fun v h0 h1 =>
      h v (bary_char_of_ne (Ioo_subset_Icc_self ht) h0.symm h1.symm)
    have h2 : q (Γ.ends e false) + q (Γ.ends e true) = 1 := by
      classical
      rw [← hq.2, ← Finset.sum_pair (hΓ.ne e)]
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact h1 v hv.1 hv.2
    have h3 : q (Γ.ends e true) ∈ Icc (0 : ℝ) 1 := ⟨hq.1 _, by linarith [hq.1 (Γ.ends e false)]⟩
    refine ⟨Γ.char e (q (Γ.ends e true)), funext fun v => ?_⟩
    by_cases h4 : v = Γ.ends e false
    · rw [h4, bary_char_false (hΓ.ne e) h3]
      linarith
    by_cases h5 : v = Γ.ends e true
    · rw [h5, bary_char_true (hΓ.ne e) h3]
    · rw [h1 v h4 h5, bary_char_of_ne h3 (Ne.symm h4) (Ne.symm h5)]

/-- The closed cells of two points are disjoint exactly if their supports are disjoint. -/
theorem disjoint_closedCell_one_iff {x y : Γ.Realization} :
    Disjoint (closedCell (fun _ => 1) x) (closedCell (fun _ => 1) y) ↔
      ∀ v, bary x v = 0 ∨ bary y v = 0 := by
  have key : ∀ (x : Γ.Realization) v, bary x v = 0 ↔ ¬vertexDist (fun _ => 1) v x < 1 :=
    fun x v => by
      rw [bary, sub_eq_zero, not_lt]
      exact ⟨fun h => h.le, fun h => le_antisymm h (vertexDist_le_one _ _ _)⟩
  rw [disjoint_closedCell_iff fun _ => le_rfl]
  simp only [key, ← not_and_or]
  refine and_iff_left_of_imp fun h e hx hy => absurd ?_ (h (Γ.ends e false))
  constructor
  · rw [vertexDist_lt_iff hx le_rfl]
    exact ⟨false, rfl, by simpa [endDist] using (coord_mem hx).2⟩
  · rw [vertexDist_lt_iff hy le_rfl]
    exact ⟨false, rfl, by simpa [endDist] using (coord_mem hy).2⟩

/-- **Abrams's theorem for two points.** Let `Γ` be a finite graph without loops and multiple edges.
The union of the products of two disjoint closed cells of `Γ` is the discretized configuration space
of two points for the graph without subdivision. Its inclusion into the space of two ordered points
on the graph is a homotopy equivalence. -/
theorem exists_homotopyEquiv_discretized_two [Finite V] [Finite E] (hΓ : Γ.IsSimple) :
    ∃ e : Γ.discretizedConfiguration (fun _ => 1) 2 ≃ₕ OrderedConfiguration Γ.Realization 2,
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩ := by
  let _ := Fintype.ofFinite V
  let S : Set (V → ℝ) := range (bary : Γ.Realization → V → ℝ)
  have hS : S ⊆ simplexPoints V := by
    rintro _ ⟨x, rfl⟩
    exact bary_mem_simplexPoints hΓ x
  have hsub : {x : Fin 2 → V → ℝ | (∀ a, x a ∈ S) ∧ ∀ i, x 0 i = 0 ∨ x 1 i = 0} ⊆
      {x | (∀ a, x a ∈ S) ∧ x 0 ≠ x 1} := fun x hx => ⟨hx.1, fun h => by
    have h1 : x 0 = 0 := funext fun i => (hx.2 i).elim id fun h' => (congrFun h i).trans h'
    have h2 := (hS (hx.1 0)).2
    simp [h1] at h2⟩
  obtain ⟨e, he⟩ := exists_homotopyEquiv_disjoint_support hS (by
    rintro _ ⟨x, rfl⟩ q hq h
    exact mem_range_bary hΓ x hq h) hsub
  let φ : Γ.Realization ≃ₜ S :=
    (continuous_bary.isClosedEmbedding (injective_bary hΓ)).isEmbedding.toHomeomorph
  have hφ : ∀ x, (φ x : V → ℝ) = bary x := fun _ => rfl
  let g : OrderedConfiguration Γ.Realization 2 ≃ₜ
      {x : Fin 2 → V → ℝ | (∀ a, x a ∈ S) ∧ x 0 ≠ x 1} :=
    { toFun := fun x => ⟨fun a => bary (x.point a), fun a => mem_range_self _, fun h =>
        absurd (x.point_injective (injective_bary hΓ h)) (by decide)⟩
      invFun := fun x => ⟨fun a => φ.symm ⟨x.1 a, x.2.1 a⟩, fun a b h => by
        have h1 : x.1 a = x.1 b := congrArg Subtype.val (φ.symm.injective h)
        have h2 := x.2.2
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd h1 h2 | exact absurd h1.symm h2⟩
      left_inv := fun x => Subtype.ext (funext fun a => φ.symm_apply_apply (x.point a))
      right_inv := fun x => Subtype.ext (funext fun a =>
        congrArg Subtype.val (φ.apply_symm_apply ⟨x.1 a, x.2.1 a⟩))
      continuous_toFun := (continuous_pi fun a => continuous_bary.comp
        (OrderedConfiguration.continuous_point a)).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun a => φ.symm.continuous.comp
        (((continuous_apply a).comp continuous_subtype_val).subtype_mk _)) _ }
  have hg : ∀ x : OrderedConfiguration Γ.Realization 2,
      x ∈ Γ.discretizedConfiguration (fun _ => 1) 2 ↔
        ((g x : Fin 2 → V → ℝ) ∈
          {x : Fin 2 → V → ℝ | (∀ a, x a ∈ S) ∧ ∀ i, x 0 i = 0 ∨ x 1 i = 0}) := by
    intro x
    constructor
    · exact fun h => ⟨(g x).2.1, disjoint_closedCell_one_iff.1 (h 0 1 (by decide))⟩
    · intro h i j hij
      have h1 := disjoint_closedCell_one_iff.2 h.2
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact h1 | exact h1.symm
  let g' : Γ.discretizedConfiguration (fun _ => 1) 2 ≃ₜ
      {x : Fin 2 → V → ℝ | (∀ a, x a ∈ S) ∧ ∀ i, x 0 i = 0 ∨ x 1 i = 0} :=
    { toFun := fun x => ⟨g x.1, (hg x.1).1 x.2⟩
      invFun := fun x => ⟨g.symm ⟨x.1, hsub x.2⟩, (hg _).2 (by
        rw [g.apply_symm_apply]
        exact x.2)⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (show (g (g.symm ⟨x.1, hsub x.2⟩)).1 = x.1 by
        rw [g.apply_symm_apply])
      continuous_toFun := (continuous_subtype_val.comp
        (g.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (g.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  refine ⟨(g'.toHomotopyEquiv.trans e).trans g.symm.toHomotopyEquiv, ContinuousMap.ext fun x => ?_⟩
  change g.symm (e.toFun (g' x)) = x.1
  rw [he, Homeomorph.symm_apply_eq]
  rfl

end Multigraph

end TopComb
