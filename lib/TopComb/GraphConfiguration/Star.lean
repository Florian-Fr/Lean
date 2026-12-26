module

public import TopComb.CW.SphereWedgeCount
public import TopComb.GraphConfiguration.EulerCharacteristic
public import TopComb.GraphConfiguration.IntervalCircle
public import TopComb.GraphConfiguration.Leaves

/-!
# Points on a star

If at most one vertex of a finite graph has degree at least two, then every path-connected
configuration space of points on the graph is homotopy equivalent to a wedge of circles, and the
number of the circles is given by the Euler characteristic. An application are the points on a star.

## Main results

* `TopComb.Multigraph.nonempty_homotopyEquiv_sphereBouquet_configuration`: the wedge of circles.
* `TopComb.Multigraph.pathConnectedSpace_configuration_star`: the space of `n` ordered points on a
  star with at least three legs is path-connected.
* `TopComb.Multigraph.eulerChar_configuration_two`: the Euler characteristic of the space of two
  ordered points on a finite graph.
* `TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star_of_le`: the space of `n ≥ 2` ordered
  points on a star with `k ≥ 3` legs is homotopy equivalent to a wedge of
  `1 + (n (k - 2) - (k - 1)) (n + k - 2)! / (k - 1)!` circles.
* `TopComb.Multigraph.nonempty_homotopyEquiv_configuration_star`: for two points these are
  `k ^ 2 - 3 k + 1` circles.
* `TopComb.Multigraph.nonempty_homotopyEquiv_configuration_tripod`: the space of two points on a
  star with three legs is homotopy equivalent to a circle.

## References

* A. Abrams, *Configuration spaces and braid groups of graphs*, Ph.D. thesis, Berkeley, 2000.
* R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv:math/9905023.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TauCeti.AbstractSimplicialComplex TopComb.InverseBundle
  AbstractSimplicialComplex
open scoped ContinuousMap PowerSeries

namespace TopComb.Multigraph

universe u v

/-! ### Graphs with one branch point -/

/-- **Wedges of circles.** If at most one vertex of a finite graph has degree at least two, then a
path-connected space of `n` ordered points on the graph is homotopy equivalent to a wedge of `m`
circles, where `χ = 1 - m` is its Euler characteristic. -/
theorem nonempty_homotopyEquiv_sphereBouquet_configuration {V E : Type} [Finite V] [Finite E]
    (Γ : Multigraph V E) (hΓ : {v | 2 ≤ Γ.degree v}.ncard ≤ 1) (n m : ℕ)
    [PathConnectedSpace (OrderedConfiguration Γ.Realization n)]
    (hm : TauCeti.eulerChar (OrderedConfiguration Γ.Realization n) = 1 - m) :
    Nonempty (OrderedConfiguration Γ.Realization n ≃ₕ TopCat.sphereBouquet m 1) := by
  let K := orderComplex (Pattern.leafFree Γ n)
  let : LinearOrder (Pattern.leafFree Γ n) := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex K
  have := finite_realizationCWComplex K
  obtain ⟨e⟩ := nonempty_homotopyEquiv_orderComplex_leafFree Γ n
  have h1 : PathConnectedSpace K.Realization := e.pathConnectedSpace
  have h2 : cwEulerChar (univ : Set K.Realization) = 1 - m := by
    rw [← eulerChar_eq_cwEulerChar (Homeomorph.Set.univ K.Realization).symm.toHomotopyEquiv,
      ← e.eulerChar_eq, hm]
  obtain ⟨e'⟩ := (nonempty_homotopyEquiv_sphereBouquet_iff (X := K.Realization) (k := m) (d := 1)
    (fun i hi => ⟨fun c => by
      have h3 := (realizationCellEquiv K i c).2
      have h4 := card_le_of_mem_orderComplex_leafFree (realizationCellEquiv K i c).1.2
      omega⟩) (connGE_zero_iff.2 h1)).2 (by rw [h2]; ring)
  exact ⟨e.trans e'⟩

/-! ### Stars -/

/-- **The star with `k` legs.** The centre is `none`, and the leg `i` ends at the vertex
`some i`. -/
def starGraph (k : ℕ) : Multigraph (Option (Fin k)) (Fin k) :=
  ⟨fun i b => bif b then some i else none⟩

variable {k : ℕ}

theorem degree_starGraph_none : (starGraph k).degree none = k := by
  let e : {h : Fin k × Bool // (starGraph k).ends h.1 h.2 = none} ≃ Fin k :=
    { toFun := fun h => h.1.1
      invFun := fun i => ⟨(i, false), rfl⟩
      left_inv := by
        rintro ⟨⟨i, b⟩, h⟩
        cases b
        · rfl
        · cases h
      right_inv := fun _ => rfl }
  rw [degree, Nat.card_congr e, Nat.card_fin]

theorem degree_starGraph_some (i : Fin k) : (starGraph k).degree (some i) = 1 := by
  rw [degree, Nat.card_eq_one_iff_exists]
  refine ⟨⟨(i, true), rfl⟩, ?_⟩
  rintro ⟨⟨j, b⟩, h⟩
  cases b
  · cases h
  · cases h
    rfl

theorem ncard_degree_starGraph : {v | 2 ≤ (starGraph k).degree v}.ncard ≤ 1 := by
  refine (ncard_le_ncard (t := {none}) (fun v hv => ?_)).trans_eq (ncard_singleton _)
  cases v with
  | none => rfl
  | some i =>
    rw [mem_ofPred_eq, degree_starGraph_some] at hv
    omega

/-- The points on the legs of a star. -/
theorem starGraph_char_eq_iff {i j : Fin k} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (starGraph k).char i s = (starGraph k).char j t ↔ (i = j ∧ s = t) ∨ (s = 0 ∧ t = 0) := by
  have key : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∧ (starGraph k).char i t = .vertex none ∨
      t = 1 ∧ (starGraph k).char i t = .vertex (some i) ∨ t ∈ Ioo (0 : ℝ) 1 := by
    intro i t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · exact Or.inl ⟨rfl, char_zero _⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · exact Or.inr (Or.inl ⟨rfl, char_one _⟩)
    · exact Or.inr (Or.inr ⟨h0, h1⟩)
  constructor
  · intro h
    rcases key i s hs with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | h1 <;>
      rcases key j t ht with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | h2
    · exact Or.inr ⟨rfl, rfl⟩
    · rw [h1, h2] at h; cases vertex_injective h
    · rw [h1] at h; exact absurd h.symm (char_ne_vertex h2 _)
    · rw [h1, h2] at h; cases vertex_injective h
    · rw [h1, h2] at h
      exact Or.inl ⟨Option.some_injective _ (vertex_injective h), rfl⟩
    · rw [h1] at h; exact absurd h.symm (char_ne_vertex h2 _)
    · rw [h2] at h; exact absurd h (char_ne_vertex h1 _)
    · rw [h2] at h; exact absurd h (char_ne_vertex h1 _)
    · exact Or.inl ((char_eq_char_iff h1 h2).1 h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [char_zero, char_zero]
      rfl

theorem exists_eq_char_starGraph (hk : 0 < k) (x : (starGraph k).Realization) :
    ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, x = (starGraph k).char i t := by
  rcases eq_vertex_or_eq_char x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
  · cases v with
    | none => exact ⟨⟨0, hk⟩, 0, by simp, (char_zero _).symm⟩
    | some i => exact ⟨i, 1, by simp, (char_one _).symm⟩
  · exact ⟨e, t, Ioo_subset_Icc_self ht, rfl⟩

/-! ### Moving the points on a star -/

section Connected

variable {n : ℕ}

/-- The injective maps into a star. -/
abbrev starInjective (k n : ℕ) : Set (Fin n → (starGraph k).Realization) :=
  {x | Function.Injective x}

/-- One point moves along a leg. -/
theorem joinedIn_update {y : Fin n → (starGraph k).Realization} {i : Fin n}
    (hy : ∀ j j', j ≠ i → j' ≠ i → y j = y j' → j = j') {b : Fin k} {s t : ℝ}
    (h : ∀ r ∈ uIcc s t, ∀ j, j ≠ i → y j ≠ (starGraph k).char b r) :
    JoinedIn (starInjective k n) (Function.update y i ((starGraph k).char b s))
      (Function.update y i ((starGraph k).char b t)) := by
  have h1 : JoinedIn (uIcc s t) s t :=
    ((convex_uIcc s t).isPathConnected ⟨s, left_mem_uIcc⟩).joinedIn _ left_mem_uIcc _ right_mem_uIcc
  refine (h1.map (f := fun r => Function.update y i ((starGraph k).char b r))
    ((continuous_const.update i (continuous_char b)).continuousOn)).mono ?_
  rintro _ ⟨r, hr, rfl⟩ j j' hjj'
  dsimp only at hjj'
  by_cases hj : j = i <;> by_cases hj' : j' = i
  · rw [hj, hj']
  · rw [hj, Function.update_self, Function.update_of_ne hj'] at hjj'
    exact absurd hjj'.symm (h r hr j' hj')
  · rw [hj', Function.update_self, Function.update_of_ne hj] at hjj'
    exact absurd hjj' (h r hr j hj)
  · rw [Function.update_of_ne hj, Function.update_of_ne hj'] at hjj'
    exact hy j j' hj hj' hjj'

/-- Legs and heights of `n` different points of a star that are not at the centre. -/
structure IsPlacement (a : Fin n → Fin k) (s : Fin n → ℝ) : Prop where
  mem : ∀ i, s i ∈ Ioc (0 : ℝ) 1
  ne : ∀ i j, i ≠ j → a i = a j → s i ≠ s j

/-- The configuration with given legs and heights. -/
def placed (a : Fin n → Fin k) (s : Fin n → ℝ) (i : Fin n) : (starGraph k).Realization :=
  (starGraph k).char (a i) (s i)

variable {a : Fin n → Fin k} {s : Fin n → ℝ}

theorem placed_eq_char_iff (h : IsPlacement a s) {i : Fin n} {b : Fin k} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : placed a s i = (starGraph k).char b r ↔ a i = b ∧ s i = r := by
  rw [placed, starGraph_char_eq_iff (Ioc_subset_Icc_self (h.mem i)) hr]
  exact or_iff_left fun h' => (h.mem i).1.ne' h'.1

theorem IsPlacement.injective (h : IsPlacement a s) : Function.Injective (placed a s) := by
  intro i j hij
  by_contra hne
  have h1 := (placed_eq_char_iff h (Ioc_subset_Icc_self (h.mem j))).1 hij
  exact h.ne i j hne h1.1 h1.2

theorem placed_update (i : Fin n) (b : Fin k) (u : ℝ) :
    placed (Function.update a i b) (Function.update s i u) =
      Function.update (placed a s) i ((starGraph k).char b u) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [placed]
  · simp [placed, hj]

/-- There is space next to the centre. -/
theorem exists_height (h : ∀ j, 0 < s j) : ∃ u ∈ Ioc (0 : ℝ) 1, ∀ j, u < s j := by
  have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ j, u < s j :=
    Filter.eventually_all.2 fun j => nhdsWithin_le_nhds (eventually_lt_nhds (h j))
  obtain ⟨u, hu, hu'⟩ := (h1.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact ⟨u, hu', hu⟩

/-- **A move.** The point of a leg that is closest to the centre moves to another leg. -/
theorem exists_move (h : IsPlacement a s) {i : Fin n} (hi : ∀ j, j ≠ i → a j = a i → s i < s j)
    (b : Fin k) : ∃ u, IsPlacement (Function.update a i b) (Function.update s i u) ∧
      (∀ j, u < s j) ∧ JoinedIn (starInjective k n) (placed a s)
        (placed (Function.update a i b) (Function.update s i u)) := by
  obtain ⟨u, hu, hu'⟩ := exists_height fun j => (h.mem j).1
  refine ⟨u, ⟨fun j => ?_, fun j j' hj hjj' => ?_⟩, hu', ?_⟩
  · by_cases hj : j = i
    · rw [hj, Function.update_self]
      exact hu
    · rw [Function.update_of_ne hj]
      exact h.mem j
  · by_cases h1 : j = i <;> by_cases h2 : j' = i
    · exact absurd (h1.trans h2.symm) hj
    · rw [h1, Function.update_self, Function.update_of_ne h2]
      exact (hu' j').ne
    · rw [h2, Function.update_self, Function.update_of_ne h1]
      exact (hu' j).ne'
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hjj' ⊢
      exact h.ne j j' hj hjj'
  · have hinj : ∀ j j', j ≠ i → j' ≠ i → placed a s j = placed a s j' → j = j' :=
      fun j j' _ _ h' => h.injective h'
    have h1 : JoinedIn (starInjective k n)
        (Function.update (placed a s) i ((starGraph k).char (a i) (s i)))
        (Function.update (placed a s) i ((starGraph k).char (a i) 0)) := by
      refine joinedIn_update hinj fun r hr j hj h' => ?_
      rw [uIcc_of_ge (h.mem i).1.le] at hr
      have h2 := (placed_eq_char_iff h ⟨hr.1, hr.2.trans (h.mem i).2⟩).1 h'
      exact absurd (hi j hj h2.1) (h2.2.trans_le hr.2).not_gt
    have h2 : JoinedIn (starInjective k n) (Function.update (placed a s) i ((starGraph k).char b 0))
        (Function.update (placed a s) i ((starGraph k).char b u)) := by
      refine joinedIn_update hinj fun r hr j hj h' => ?_
      rw [uIcc_of_le hu.1.le] at hr
      have h2 := (placed_eq_char_iff h ⟨hr.1, hr.2.trans hu.2⟩).1 h'
      exact absurd (hu' j) (h2.2.trans_le hr.2).not_gt
    rw [show (starGraph k).char (a i) (s i) = placed a s i from rfl, Function.update_eq_self] at h1
    rw [show (starGraph k).char b 0 = (starGraph k).char (a i) 0 by rw [char_zero, char_zero]; rfl]
      at h2
    rw [placed_update]
    exact h1.trans h2

/-- The first point of a leg. -/
theorem exists_first (h : IsPlacement a s) (T : Finset (Fin n)) (hT : T.Nonempty) (b : Fin k)
    (hTb : ∀ j ∈ T, a j = b) (hT' : ∀ j ∈ T, ∀ j', a j' = b → s j' < s j → j' ∈ T) :
    ∃ i ∈ T, ∀ j, j ≠ i → a j = a i → s i < s j := by
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image s hT
  refine ⟨i, hi, fun j hj hji => ?_⟩
  by_contra h'
  have h1 : s j < s i := lt_of_le_of_ne (not_lt.1 h') (h.ne j i hj hji)
  exact (hmin j (hT' i hi j (hji.trans (hTb i hi)) h1)).not_gt h1

/-- All points can leave the leg `b`. -/
theorem exists_leave (h : IsPlacement a s) {b c : Fin k} (hc : c ≠ b) :
    ∃ a' s', IsPlacement a' s' ∧ (∀ j, a' j ≠ b) ∧
      JoinedIn (starInjective k n) (placed a s) (placed a' s') := by
  obtain ⟨m, hm⟩ : ∃ m, (Finset.univ.filter fun j => a j = b).card = m := ⟨_, rfl⟩
  induction m generalizing a s with
  | zero =>
    refine ⟨a, s, h, fun j hj => ?_, JoinedIn.refl h.injective⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
    exact hm (Finset.mem_univ j) hj
  | succ m ih =>
    obtain ⟨i, hi, hi'⟩ := exists_first h (Finset.univ.filter fun j => a j = b)
      (Finset.card_pos.1 (by omega)) b (by simp) (fun j _ j' h' _ => by simpa using h')
    have hib : a i = b := (Finset.mem_filter.1 hi).2
    obtain ⟨u, h1, -, h2⟩ := exists_move h hi' c
    obtain ⟨a', s', h3, h4, h5⟩ := ih h1 (by
      have h6 : (Finset.univ.filter fun j => Function.update a i c j = b) =
          (Finset.univ.filter fun j => a j = b).erase i := by
        ext j
        by_cases hj : j = i
        · simp [hj, hc]
        · simp [hj]
      rw [h6, Finset.card_erase_of_mem hi, hm, Nat.add_sub_cancel])
    exact ⟨a', s', h3, h4, h2.trans h5⟩

/-- The points between the point `m` and the centre can move to the leg `c`; the points on the other
legs are not moved. -/
theorem exists_clear (h : IsPlacement a s) (m : Fin n) {b c : Fin k} (hcm : c ≠ a m) (hcb : c ≠ b)
    (hb : a m ≠ b) :
    ∃ a' s', IsPlacement a' s' ∧ a' m = a m ∧ (∀ j, j ≠ m → a' j = a m → s' m < s' j) ∧
      (∀ j, a j = b → a' j = b ∧ s' j = s j) ∧ (∀ j, a j ≠ b → a' j ≠ b) ∧
      JoinedIn (starInjective k n) (placed a s) (placed a' s') := by
  obtain ⟨p, hp⟩ : ∃ p, (Finset.univ.filter fun j => a j = a m ∧ s j < s m).card = p := ⟨_, rfl⟩
  induction p generalizing a s with
  | zero =>
    refine ⟨a, s, h, rfl, fun j hj hjm => ?_, fun j hj => ⟨hj, rfl⟩, fun j hj => hj,
      JoinedIn.refl h.injective⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hp
    exact lt_of_le_of_ne (not_lt.1 fun h' => hp (Finset.mem_univ j) ⟨hjm, h'⟩)
      (h.ne m j hj.symm hjm.symm)
  | succ p ih =>
    obtain ⟨i, hi, hi'⟩ := exists_first h (Finset.univ.filter fun j => a j = a m ∧ s j < s m)
      (Finset.card_pos.1 (by omega)) (a m) (fun j hj => (Finset.mem_filter.1 hj).2.1)
      fun j hj j' h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨h1, h2.trans hj.2⟩
    have hi2 := (Finset.mem_filter.1 hi).2
    have him : m ≠ i := fun h' => hi2.2.ne (by rw [h'])
    obtain ⟨u, h1, -, h2⟩ := exists_move h hi' c
    have ham : Function.update a i c m = a m := Function.update_of_ne him _ _
    have hsm : Function.update s i u m = s m := Function.update_of_ne him _ _
    obtain ⟨a', s', h3, h4, h5, h6, h7, h8⟩ := ih h1 (by rwa [ham]) (by rwa [ham]) (by
      have h6 : (Finset.univ.filter fun j => Function.update a i c j = Function.update a i c m ∧
          Function.update s i u j < Function.update s i u m) =
          (Finset.univ.filter fun j => a j = a m ∧ s j < s m).erase i := by
        rw [ham, hsm]
        ext j
        by_cases hj : j = i
        · simp [hj, hcm]
        · simp [hj]
      rw [h6, Finset.card_erase_of_mem hi, hp, Nat.add_sub_cancel])
    rw [ham] at h4 h5
    refine ⟨a', s', h3, h4, h5, fun j hj => ?_, fun j hj => h7 j ?_, h2.trans h8⟩
    · have hji : j ≠ i := fun h' => hb (hi2.1.symm.trans (h' ▸ hj))
      have h9 := h6 j (by rwa [Function.update_of_ne hji])
      rwa [Function.update_of_ne hji] at h9
    · by_cases hji : j = i
      · rwa [hji, Function.update_self]
      · rwa [Function.update_of_ne hji]

/-- With three legs the points can be sorted on one of them. -/
theorem exists_sorted (hk : 3 ≤ k) (h : IsPlacement a s) (b : Fin k) :
    ∃ s', IsPlacement (fun _ => b) s' ∧ (∀ i j, i < j → s' j < s' i) ∧
      JoinedIn (starInjective k n) (placed a s) (placed (fun _ => b) s') := by
  have hex : ∀ x y : Fin k, ∃ c, c ≠ x ∧ c ≠ y := fun x y => by
    obtain ⟨c, hc⟩ : ∃ c, c ∉ ({x, y} : Finset (Fin k)) := by
      by_contra! hl
      have h1 := Finset.card_le_card
        (fun l _ => hl l : Finset.univ ⊆ ({x, y} : Finset (Fin k)))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_le_two (a := x) (b := y)
      omega
    exact ⟨c, by simpa [not_or] using hc⟩
  have key : ∀ m ≤ n, ∃ a' s', IsPlacement a' s' ∧ (∀ i : Fin n, i.1 < m → a' i = b) ∧
      (∀ i : Fin n, m ≤ i.1 → a' i ≠ b) ∧ (∀ i j : Fin n, i < j → j.1 < m → s' j < s' i) ∧
      JoinedIn (starInjective k n) (placed a s) (placed a' s') := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨c, hc, -⟩ := hex b b
      obtain ⟨a', s', h1, h2, h3⟩ := exists_leave h hc
      exact ⟨a', s', h1, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => h2 i,
        fun i j _ hj => absurd hj (Nat.not_lt_zero _), h3⟩
    | succ m ih =>
      intro hm
      obtain ⟨a₁, s₁, h1, h2, h3, h4, h5⟩ := ih (by omega)
      let i : Fin n := ⟨m, hm⟩
      have hib : a₁ i ≠ b := h3 i le_rfl
      obtain ⟨c, hc, hc'⟩ := hex (a₁ i) b
      obtain ⟨a₂, s₂, g1, g2, g3, g4, g5, g6⟩ := exists_clear h1 i hc hc' hib
      obtain ⟨u, f1, f2, f3⟩ := exists_move g1 (i := i) (by rwa [g2]) b
      have hne : ∀ j : Fin n, j.1 < m → j ≠ i := fun j hj h' => by
        rw [h'] at hj
        exact lt_irrefl _ hj
      refine ⟨_, _, f1, fun j hj => ?_, fun j hj => ?_, fun j j' hjj' hj' => ?_,
        (h5.trans g6).trans f3⟩
      · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h' | h'
        · rw [Function.update_of_ne (hne j h')]
          exact (g4 j (h2 j h')).1
        · rw [show j = i from Fin.ext h', Function.update_self]
      · have h' : j ≠ i := fun h' => by
          rw [h'] at hj
          exact absurd hj (Nat.not_succ_le_self m)
        rw [Function.update_of_ne h']
        exact g5 j (h3 j (by omega))
      · have h6 : j.1 < m := (Fin.lt_def.1 hjj').trans_le (Nat.lt_succ_iff.1 hj')
        rw [Function.update_of_ne (hne j h6)]
        rcases (Nat.lt_succ_iff.1 hj').lt_or_eq with h' | h'
        · rw [Function.update_of_ne (hne j' h'), (g4 j (h2 j h6)).2, (g4 j' (h2 j' h')).2]
          exact h4 j j' hjj' h'
        · rw [show j' = i from Fin.ext h', Function.update_self]
          exact f2 j
  obtain ⟨a', s', h1, h2, -, h4, h5⟩ := key n le_rfl
  obtain rfl : a' = fun _ => b := funext fun i => h2 i i.2
  exact ⟨s', h1, fun i j hij => h4 i j hij j.2, h5⟩

/-- Two sorted configurations on a leg are joined by a path. -/
theorem joinedIn_sorted {b : Fin k} {s' : Fin n → ℝ} (h : IsPlacement (fun _ => b) s)
    (h' : IsPlacement (fun _ => b) s') (hs : ∀ i j, i < j → s j < s i)
    (hs' : ∀ i j, i < j → s' j < s' i) :
    JoinedIn (starInjective k n) (placed (fun _ => b) s) (placed (fun _ => b) s') := by
  let T : Set (Fin n → ℝ) := {t | (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ ∀ i j, i < j → t j < t i}
  have hT : Convex ℝ T := by
    rintro t ht t' ht' α β hα hβ hαβ
    refine ⟨fun i => convex_Ioc 0 1 (ht.1 i) (ht'.1 i) hα hβ hαβ, fun i j hij => ?_⟩
    have h1 := ht.2 i j hij
    have h2 := ht'.2 i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hα.eq_or_lt with rfl | h3
    · rw [zero_add] at hαβ
      subst hαβ
      simpa using h2
    · nlinarith [mul_lt_mul_of_pos_left h1 h3, mul_le_mul_of_nonneg_left h2.le hβ]
  refine ((hT.isPathConnected ⟨s, h.mem, hs⟩).joinedIn s ⟨h.mem, hs⟩ s' ⟨h'.mem, hs'⟩ |>.map
    (f := placed fun _ => b) (continuous_pi fun i =>
      (continuous_char b).comp (continuous_apply i)).continuousOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine IsPlacement.injective ⟨ht.1, fun i j hij _ => ?_⟩
  rcases lt_or_gt_of_ne hij with h1 | h1
  exacts [(ht.2 i j h1).ne', (ht.2 j i h1).ne]

/-- The points of a configuration can leave the centre. -/
theorem exists_placed (hk : 0 < k) {x : Fin n → (starGraph k).Realization}
    (hx : Function.Injective x) :
    ∃ a s, IsPlacement (k := k) a s ∧ JoinedIn (starInjective k n) x (placed a s) := by
  choose a s hs hxs using fun i => exists_eq_char_starGraph hk (x i)
  have hne : ∀ i j, i ≠ j → a i = a j → s i ≠ s j := fun i j hij h1 h2 =>
    hij (hx (by rw [hxs i, hxs j, h1, h2]))
  by_cases h0 : ∃ i, s i = 0
  · obtain ⟨i, hi⟩ := h0
    have hpos : ∀ j, j ≠ i → 0 < s j := fun j hj => (hs j).1.lt_of_ne fun h' => hj (hx (by
      rw [hxs i, hxs j, ← h', hi, char_zero, char_zero]
      rfl))
    obtain ⟨u, hu, hu'⟩ := exists_height (s := Function.update s i 1) fun j => by
      by_cases hj : j = i
      · simp [hj]
      · rw [Function.update_of_ne hj]
        exact hpos j hj
    have hu2 : ∀ j, j ≠ i → u < s j := fun j hj => by
      have := hu' j
      rwa [Function.update_of_ne hj] at this
    refine ⟨a, Function.update s i u, ⟨fun j => ?_, fun j j' hjj' h1 => ?_⟩, ?_⟩
    · by_cases hj : j = i
      · rwa [hj, Function.update_self]
      · rw [Function.update_of_ne hj]
        exact ⟨hpos j hj, (hs j).2⟩
    · by_cases h2 : j = i <;> by_cases h3 : j' = i
      · exact absurd (h2.trans h3.symm) hjj'
      · rw [h2, Function.update_self, Function.update_of_ne h3]
        exact (hu2 j' h3).ne
      · rw [h3, Function.update_self, Function.update_of_ne h2]
        exact (hu2 j h2).ne'
      · rw [Function.update_of_ne h2, Function.update_of_ne h3]
        exact hne j j' hjj' h1
    · have h1 : JoinedIn (starInjective k n) (Function.update x i ((starGraph k).char (a i) 0))
          (Function.update x i ((starGraph k).char (a i) u)) := by
        refine joinedIn_update (fun j j' _ _ h' => hx h') fun r hr j hj h' => ?_
        rw [uIcc_of_le hu.1.le] at hr
        rw [hxs j, starGraph_char_eq_iff (hs j) ⟨hr.1, hr.2.trans hu.2⟩] at h'
        rcases h' with h' | h'
        · exact absurd (hu2 j hj) (h'.2.trans_le hr.2).not_gt
        · exact (hpos j hj).ne' h'.1
      have h2 : placed a (Function.update s i u) =
          Function.update x i ((starGraph k).char (a i) u) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [placed]
        · simp [placed, hj, hxs j]
      rw [h2]
      rwa [← hi, ← hxs i, Function.update_eq_self] at h1
  · have h1 : x = placed a s := funext hxs
    refine ⟨a, s, ⟨fun i => ⟨(hs i).1.lt_of_ne fun h' => h0 ⟨i, h'.symm⟩, (hs i).2⟩, hne⟩, ?_⟩
    rw [← h1]
    exact JoinedIn.refl hx

/-- **The points on a star with at least three legs can be permuted**: the space of `n` ordered
points on the star is path-connected. -/
theorem pathConnectedSpace_configuration_star (hk : 3 ≤ k) (n : ℕ) :
    PathConnectedSpace (OrderedConfiguration (starGraph k).Realization n) := by
  let b : Fin k := ⟨0, by omega⟩
  let s₀ : Fin n → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hs₀ : ∀ i j, i < j → s₀ j < s₀ i := fun i j hij =>
    one_div_lt_one_div_of_lt (by positivity) (by
      have : (i : ℝ) < j := by exact_mod_cast hij
      linarith)
  have h₀ : IsPlacement (fun _ => b) s₀ := by
    refine ⟨fun i => ⟨by positivity, ?_⟩, fun i j hij _ => ?_⟩
    · exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i.1]) (by positivity)
    · rcases lt_or_gt_of_ne hij with h1 | h1
      exacts [(hs₀ i j h1).ne', (hs₀ j i h1).ne]
  refine isPathConnected_iff_pathConnectedSpace.1 (?_ : IsPathConnected (starInjective k n))
  refine ⟨_, h₀.injective, fun {x} hx => JoinedIn.symm ?_⟩
  obtain ⟨a, s, h1, h2⟩ := exists_placed (by omega) hx
  obtain ⟨s', h3, h4, h5⟩ := exists_sorted hk h1 b
  exact (h2.trans h5).trans (joinedIn_sorted h3 h₀ h4 hs₀)

end Connected

/-! ### The Euler characteristic -/

theorem coeff_one_sub_X_pow (k : ℕ) : PowerSeries.coeff 0 ((1 - PowerSeries.X : ℤ⟦X⟧) ^ k) = 1 ∧
    PowerSeries.coeff 1 ((1 - PowerSeries.X : ℤ⟦X⟧) ^ k) = -k ∧
    2 * PowerSeries.coeff 2 ((1 - PowerSeries.X : ℤ⟦X⟧) ^ k) = k * (k - 1) := by
  induction k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [pow_succ, mul_sub, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_sub, h0, PowerSeries.coeff_zero_mul_X, sub_zero]
    · rw [map_sub, h1, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_mul_X, h0]
      push_cast
      ring
    · rw [map_sub, show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_mul_X, h1, mul_sub, h2]
      push_cast
      ring

/-- The first coefficients of a product of linear factors. -/
theorem coeff_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    PowerSeries.coeff 0 (∏ i ∈ s, (1 + PowerSeries.C (a i) * PowerSeries.X : ℤ⟦X⟧)) = 1 ∧
    PowerSeries.coeff 1 (∏ i ∈ s, (1 + PowerSeries.C (a i) * PowerSeries.X : ℤ⟦X⟧)) =
      ∑ i ∈ s, a i ∧
    2 * PowerSeries.coeff 2 (∏ i ∈ s, (1 + PowerSeries.C (a i) * PowerSeries.X : ℤ⟦X⟧)) =
      (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | insert i s hi ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, add_mul, one_mul,
      mul_right_comm, mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, h0, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_mul_X, mul_zero, add_zero]
    · rw [map_add, h1, PowerSeries.coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl,
        PowerSeries.coeff_succ_mul_X, h0]
      ring
    · rw [map_add, PowerSeries.coeff_C_mul, show (2 : ℕ) = 1 + 1 from rfl,
        PowerSeries.coeff_succ_mul_X, h1, mul_add, h2]
      ring

/-- The sum of the degrees is twice the number of edges. -/
theorem sum_degree {V : Type u} {E : Type v} [Fintype V] [Fintype E] (Γ : Multigraph V E) :
    ∑ v, Γ.degree v = 2 * Fintype.card E := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv fun h : E × Bool => Γ.ends h.1 h.2)
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool, mul_comm] at h
  rw [← h]
  exact Finset.sum_congr rfl fun v _ => Nat.card_eq_fintype_card

/-- **The Euler characteristic of the space of two ordered points on a graph** is
`χ ^ 2 + |E| - ∑ v, (deg v - 1) ^ 2`, where `χ = |V| - |E|`. -/
theorem eulerChar_configuration_two {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    (Γ : Multigraph V E) :
    TauCeti.eulerChar (OrderedConfiguration Γ.Realization 2) =
      (Fintype.card V - Fintype.card E : ℤ) ^ 2 + Fintype.card E -
        ∑ v, (Γ.degree v - 1 : ℤ) ^ 2 := by
  have h := mk_eulerChar_mul_one_sub_pow Γ
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨h0, h1, h2⟩ := coeff_one_sub_X_pow (Fintype.card E)
  obtain ⟨g0, g1, g2⟩ := coeff_prod_one_add Finset.univ fun v => (1 - Γ.degree v : ℤ)
  have hd : ∑ v, (1 - Γ.degree v : ℤ) = Fintype.card V - 2 * Fintype.card E := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_degree]
    simp
  have hq : ∑ v, (1 - Γ.degree v : ℤ) ^ 2 = ∑ v, (Γ.degree v - 1 : ℤ) ^ 2 :=
    Finset.sum_congr rfl fun v _ => by ring
  rw [hd] at g1 g2
  rw [hq] at g2
  rw [← h] at g0 g1 g2
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.map_singleton, Finset.map_cons, Finset.sum_singleton,
    PowerSeries.coeff_mk, Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map,
    Function.Embedding.refl_apply, Nat.succ_eq_add_one, zero_add, Nat.reduceAdd, h0, h1,
    mul_one] at g0 g1 g2
  rw [g0] at g1 g2
  have e3 : TauCeti.eulerChar (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 1))
      (OrderedConfiguration Γ.Realization 1)) = Fintype.card V - Fintype.card E := by linarith
  rw [e3] at g2
  rw [eulerChar_configuration_eq_factorial_mul, show Nat.factorial 2 = 2 from rfl]
  push_cast
  linear_combination g2 - h2

/-- **The Euler characteristic of the space of two points on a star** with `k` legs. -/
theorem eulerChar_configuration_star (k : ℕ) :
    TauCeti.eulerChar (OrderedConfiguration (starGraph k).Realization 2) = 3 * k - k ^ 2 := by
  rw [eulerChar_configuration_two, Fintype.sum_option]
  simp only [degree_starGraph_none, degree_starGraph_some, Fintype.card_option, Fintype.card_fin]
  push_cast
  simp
  ring

theorem degree_loopGraph : loopGraph.degree () = 2 := by
  have e : {h : Unit × Bool // loopGraph.ends h.1 h.2 = ()} ≃ Bool :=
    (Equiv.subtypeUnivEquiv fun _ => rfl).trans (Equiv.punitProd Bool)
  rw [degree, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem eulerChar_configuration_loopGraph :
    TauCeti.eulerChar (OrderedConfiguration loopGraph.Realization 1) = 0 := by
  have h := mk_eulerChar_mul_one_sub_pow loopGraph
  rw [Nat.card_unique, pow_one, Fintype.prod_unique, show (default : Unit) = () from rfl,
    degree_loopGraph, mul_sub, mul_one] at h
  have e0 := congrArg (PowerSeries.coeff 0) h
  have e1 := congrArg (PowerSeries.coeff 1) h
  simp only [map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_zero_mul_X,
    PowerSeries.coeff_one] at e0
  rw [map_sub, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_mul_X, map_add,
    PowerSeries.coeff_C_mul] at e1
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_X] at e1
  norm_num at e0 e1
  rw [eulerChar_configuration_eq_factorial_mul, Nat.factorial_one, Nat.cast_one, one_mul]
  linarith

/-- The circle is a wedge of one circle. -/
theorem nonempty_homotopyEquiv_circle_sphereBouquet :
    Nonempty (Circle ≃ₕ TopCat.sphereBouquet 1 1) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_loopGraph 0
  have : Unique (Fin (Nat.factorial 0)) := inferInstanceAs (Unique (Fin 1))
  let e' : OrderedConfiguration loopGraph.Realization 1 ≃ₕ Circle :=
    e.trans (Homeomorph.prodUnique Circle (Fin (Nat.factorial 0))).toHomotopyEquiv
  have h1 : PathConnectedSpace (OrderedConfiguration loopGraph.Realization 1) :=
    e'.symm.pathConnectedSpace
  have h2 : {v | 2 ≤ loopGraph.degree v}.ncard ≤ 1 :=
    (ncard_le_ncard (subset_univ _)).trans (by simp [ncard_univ])
  obtain ⟨e''⟩ := nonempty_homotopyEquiv_sphereBouquet_configuration loopGraph h2 1 1
    (by rw [eulerChar_configuration_loopGraph]; norm_num)
  exact ⟨e'.symm.trans e''⟩

/-- **The Euler characteristic of the space of `n` points on a star** with `d + 1` legs, multiplied
by `d!`. -/
theorem factorial_mul_eulerChar_configuration_star (d p : ℕ) :
    (d.factorial : ℤ) * TauCeti.eulerChar
        (OrderedConfiguration (starGraph (d + 1)).Realization (p + 1)) =
      (d + p).factorial * (p + 1 - d * p) := by
  have h := mk_eulerChar_mul_one_sub_pow (starGraph (d + 1))
  simp only [Fintype.prod_option, degree_starGraph_none, degree_starGraph_some, Nat.cast_one,
    sub_self, map_zero, zero_mul, add_zero, Finset.prod_const_one, mul_one, Nat.card_fin] at h
  have h1 := congrArg (· * (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (d + 1)) h
  rw [mul_assoc, ← mul_pow, mul_comm (1 - PowerSeries.X), PowerSeries.mk_one_mul_one_sub_eq_one,
    one_pow, mul_one, PowerSeries.mk_one_pow_eq_mk_choose_add] at h1
  have h2 := congrArg (PowerSeries.coeff (p + 1)) h1
  rw [PowerSeries.coeff_mk, add_mul, one_mul, mul_right_comm, mul_assoc, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X] at h2
  simp only [PowerSeries.coeff_mk] at h2
  rw [eulerChar_configuration_eq_factorial_mul, h2]
  have h3 : ((d + p).choose d * d.factorial * p.factorial : ℤ) = (d + p).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d p)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h4 : ((d + (p + 1)).choose d * d.factorial * (p + 1).factorial : ℤ) =
      (d + (p + 1)).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d (p + 1))
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  rw [← add_assoc, Nat.factorial_succ (d + p)] at h4
  rw [Nat.factorial_succ p] at h4 ⊢
  push_cast at h3 h4 ⊢
  linear_combination h4 - d * (p + 1) * h3

/-- **Points on a star** (R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*,
1999, arXiv:math/9905023, Proposition 4.1). The space of `n ≥ 2` ordered points on a star with
`k ≥ 3` legs is homotopy equivalent to a wedge of
`1 + (n (k - 2) - (k - 1)) (n + k - 2)! / (k - 1)!` circles. -/
theorem nonempty_homotopyEquiv_configuration_star_of_le (hk : 3 ≤ k) {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (OrderedConfiguration (starGraph k).Realization n ≃ₕ TopCat.sphereBouquet
      (1 + (n * (k - 2) - (k - 1)) * ((n + k - 2).factorial / (k - 1).factorial)) 1) := by
  have := pathConnectedSpace_configuration_star hk n
  refine nonempty_homotopyEquiv_sphereBouquet_configuration _ ncard_degree_starGraph n _ ?_
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 + 1 := ⟨k - 3, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 + 1 := ⟨n - 2, by omega⟩
  have h := factorial_mul_eulerChar_configuration_star (d + 2) (p + 1)
  have h1 : (d + 2).factorial * ((d + 2 + (p + 1)).factorial / (d + 2).factorial) =
      (d + 2 + (p + 1)).factorial :=
    Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (Nat.le_add_right _ _))
  have h2 : p + 1 + 1 + (d + 2 + 1) - 2 = d + 2 + (p + 1) := by omega
  have h3 : ((p + 1 + 1) * (d + 2 + 1 - 2) - (d + 2 + 1 - 1) : ℕ) = p * d + p + d := by
    rw [show d + 2 + 1 - 2 = d + 1 by omega, show d + 2 + 1 - 1 = d + 2 by omega,
      show (p + 1 + 1) * (d + 1) = p * d + p + d + (d + 2) by ring, Nat.add_sub_cancel]
  rw [h2, h3, show d + 2 + 1 - 1 = d + 2 by omega]
  have h4 : ((d + 2).factorial : ℤ) ≠ 0 := by exact_mod_cast (d + 2).factorial_ne_zero
  refine mul_left_cancel₀ h4 ?_
  rw [h]
  have h5 : ((d + 2).factorial : ℤ) * ((d + 2 + (p + 1)).factorial / (d + 2).factorial : ℕ) =
      (d + 2 + (p + 1)).factorial := by exact_mod_cast h1
  push_cast at h5 ⊢
  linear_combination (p * d + p + d : ℤ) * h5

/-- **Two points on a star.** The space of two ordered points on a star with `k ≥ 3` legs is
homotopy equivalent to a wedge of `k ^ 2 - 3 k + 1` circles. -/
theorem nonempty_homotopyEquiv_configuration_star (hk : 3 ≤ k) :
    Nonempty (OrderedConfiguration (starGraph k).Realization 2 ≃ₕ
      TopCat.sphereBouquet (k ^ 2 - 3 * k + 1) 1) := by
  have := pathConnectedSpace_configuration_star hk 2
  refine nonempty_homotopyEquiv_sphereBouquet_configuration _ ncard_degree_starGraph 2 _ ?_
  have h : 3 * k ≤ k ^ 2 := by nlinarith
  rw [eulerChar_configuration_star]
  push_cast [h]
  ring

/-- **Two points on a star with three legs**: the space of two ordered points is homotopy equivalent
to a circle. -/
theorem nonempty_homotopyEquiv_configuration_tripod :
    Nonempty (OrderedConfiguration (starGraph 3).Realization 2 ≃ₕ Circle) :=
  ⟨(nonempty_homotopyEquiv_configuration_star le_rfl).some.trans
    nonempty_homotopyEquiv_circle_sphereBouquet.some.symm⟩

end TopComb.Multigraph
