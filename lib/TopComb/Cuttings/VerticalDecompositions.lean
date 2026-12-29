module

public import TopComb.Cuttings.Trapezoids

@[expose] public section

/-!
# Vertical decompositions of the plane

Let `X` be a closed set in the plane, for example the union of finitely many lines or of finitely
many polygonal lines, and let `V` be a finite set of points of `X`, the vertices. From each vertex
vertical segments are drawn upwards and downwards until they meet `X` again, or to infinity. The
closures of the components of the rest of the plane are the regions of the **vertical
decomposition**.

A system of chains consists of continuous functions `φ 0 ≤ φ 1 ≤ … ≤ φ (m - 1)` of one real variable
that are affine near each point outside of finite sets `N 0, …, N (m - 1)`. If `X` is the union of
the graphs and `V` consists of the points `(c, φ i c)` with `c ∈ N i`, then the regions are
generalized trapezoids. Each of them lies between two consecutive chains `φ (s - 1)` and `φ s`,
where `φ (-1)` and `φ m` are to be read as `-∞` and `+∞`.

## Main definitions

* `wall X v`: the points that are connected with `v` by a vertical segment that meets `X` at most in
  its endpoints.
* `skeleton X V`: the union of `X` and the walls of the points of `V`.
* `verticalDecomposition X V`: **the vertical decomposition**, the set of the closures of the
  components of the complement of the skeleton.
* `ChainSystem`: systems of chains; `ChainSystem.decomposition` is the vertical decomposition.
* `ChainSystem.cuts s`: the abscissas of the vertices that lie on `φ (s - 1)` or on `φ s`.

## Main results

* `ChainSystem.exists_eq_trapezoid`: **the regions are trapezoids**, with the description of the
  sides.
* `ChainSystem.ncard_decomposition_le`: at most `∑ s ≤ m, (|cuts s| + 1)` regions.
* `ChainSystem.exists_mem_decomposition`: the regions cover the plane.
* `disjoint_interior_of_mem_verticalDecomposition`: different regions have disjoint interiors, if
  the regions are convex.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.7 and 6.5.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

/-! ### Walls and regions -/

/-- **The wall of a vertex** `v`: the vertical segment through `v` that is extended upwards and
downwards until it meets the set `X`, or to infinity. A point `q` on the vertical line through `v`
belongs to it if no point of `X` lies strictly between `v` and `q`. -/
def wall (X : Set (ℝ × ℝ)) (v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 = v.1 ∧ ∀ y, (v.2 < y ∧ y < q.2) ∨ (q.2 < y ∧ y < v.2) → (v.1, y) ∉ X}

/-- **The skeleton** of the vertical decomposition: the set `X` and the walls of the vertices. -/
def skeleton (X V : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := X ∪ ⋃ v ∈ V, wall X v

/-- **The vertical decomposition** of the plane for a set `X` and a set `V` of vertices: its regions
are the closures of the connected components of the complement of `X` and of the walls. -/
def verticalDecomposition (X V : Set (ℝ × ℝ)) : Set (Set (ℝ × ℝ)) :=
  {Δ | ∃ p ∉ skeleton X V, Δ = closure (connectedComponentIn (skeleton X V)ᶜ p)}

variable {X V : Set (ℝ × ℝ)} {p q : ℝ × ℝ}

theorem mem_skeleton : p ∈ skeleton X V ↔ p ∈ X ∨ ∃ v ∈ V, p ∈ wall X v := by
  simp [skeleton]

/-- **A criterion for components**: an open connected set `O` outside of `K` that contains all its
limit points outside of `K` is a component of the complement of `K`. -/
theorem connectedComponentIn_compl_eq {K O : Set (ℝ × ℝ)} (hO : IsOpen O) (hc : IsPreconnected O)
    (hd : Disjoint O K) (hcl : ∀ q ∈ closure O, q ∉ K → q ∈ O) (hp : p ∈ O) :
    connectedComponentIn Kᶜ p = O := by
  have hsub : O ⊆ Kᶜ := fun x hx hK => disjoint_left.1 hd hx hK
  refine Subset.antisymm ?_ (hc.subset_connectedComponentIn hp hsub)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hO
    ⟨p, mem_connectedComponentIn (hsub hp), hp⟩ fun q hq => hcl q hq.1 ?_
  exact connectedComponentIn_subset _ _ hq.2

/-- If the components are described by open convex sets, different regions have disjoint
interiors. -/
theorem disjoint_interior_of_mem_verticalDecomposition
    (hV : ∀ p ∉ skeleton X V, IsOpen (connectedComponentIn (skeleton X V)ᶜ p) ∧
      Convex ℝ (connectedComponentIn (skeleton X V)ᶜ p)) :
    (verticalDecomposition X V).PairwiseDisjoint interior := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
  have key : ∀ p ∉ skeleton X V, interior (closure (connectedComponentIn (skeleton X V)ᶜ p)) =
      connectedComponentIn (skeleton X V)ᶜ p := fun p hp => by
    obtain ⟨h1, h2⟩ := hV p hp
    rw [h2.interior_closure_eq_interior_of_nonempty_interior, h1.interior_eq]
    rw [h1.interior_eq]
    exact ⟨p, mem_connectedComponentIn hp⟩
  change Disjoint (interior _) (interior _)
  rw [key p hp, key q hq, disjoint_left]
  intro x hx hx'
  exact hne (by rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx'])

/-! ### Lines and functions that are locally affine -/

/-- Two lines that agree close to a point are equal. -/
theorem eq_of_lineHeight_eventuallyEq {ℓ ℓ' : ℝ × ℝ} {x : ℝ}
    (h : lineHeight ℓ =ᶠ[𝓝 x] lineHeight ℓ') : ℓ = ℓ' := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h
  have h2 := h1 (y := x) (by simpa)
  have h3 := h1 (y := x + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith)
  simp only [lineHeight] at h2 h3
  have h4 : ℓ.1 = ℓ'.1 := by
    have : (ℓ.1 - ℓ'.1) * (ε / 2) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith))
  exact Prod.ext h4 (by rw [h4] at h2; linarith)

/-- **Locally affine functions**: a function that agrees close to every point of an interval with
some line agrees close to all these points with the same line. -/
theorem exists_line_of_forall_eventuallyEq {φ : ℝ → ℝ} {I : Set ℝ} (hI : IsPreconnected I)
    (h : ∀ x ∈ I, ∃ ℓ, φ =ᶠ[𝓝 x] lineHeight ℓ) : ∃ ℓ, ∀ x ∈ I, φ =ᶠ[𝓝 x] lineHeight ℓ := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  obtain ⟨ℓ, hℓ⟩ := h x₀ hx₀
  refine ⟨ℓ, ?_⟩
  have h1 : IsOpen {x | φ =ᶠ[𝓝 x] lineHeight ℓ} := isOpen_setOfPred_eventually_nhds
  refine hI.subset_of_closure_inter_subset h1 ⟨x₀, hx₀, hℓ⟩ fun x hx => ?_
  obtain ⟨ℓ', hℓ'⟩ := h x hx.2
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hx.1 _ (eventually_eventually_nhds.2 hℓ')
  have h2 : ℓ' = ℓ := eq_of_lineHeight_eventuallyEq (x := z)
    ((show φ =ᶠ[𝓝 z] lineHeight ℓ' from hz).symm.trans hz')
  exact h2 ▸ hℓ'

/-! ### Systems of chains -/

/-- **A system of chains**: `m` continuous functions `φ 0 ≤ … ≤ φ (m - 1)`, such that `φ i` is
affine near each point outside of the finite set `N i`. The points `(c, φ i c)` with `c ∈ N i` are
the vertices of the chain `φ i`. -/
structure ChainSystem where
  /-- The number of the chains. -/
  m : ℕ
  /-- The chains, as graphs of functions; only the indices `i < m` matter. -/
  φ : ℕ → ℝ → ℝ
  /-- The abscissas of the vertices. -/
  N : ℕ → Finset ℝ
  /-- The chains are ordered from below to above. -/
  mono : ∀ i j, i ≤ j → j < m → ∀ x, φ i x ≤ φ j x
  /-- The chains are continuous. -/
  continuous : ∀ i < m, Continuous (φ i)
  /-- The chains are affine between the vertices. -/
  exists_line : ∀ i < m, ∀ x ∉ N i, ∃ ℓ, φ i =ᶠ[𝓝 x] lineHeight ℓ

namespace ChainSystem

variable (C : ChainSystem)

/-- The union of the chains. -/
def carrier : Set (ℝ × ℝ) := {p | ∃ i < C.m, C.φ i p.1 = p.2}

/-- The vertices of the chains. -/
def vertices : Set (ℝ × ℝ) := {p | ∃ i < C.m, p.1 ∈ C.N i ∧ C.φ i p.1 = p.2}

/-- **The vertical decomposition of a system of chains**. -/
def decomposition : Set (Set (ℝ × ℝ)) := verticalDecomposition C.carrier C.vertices

/-- The point `p` lies strictly between the chains `φ (s - 1)` and `φ s`. -/
def InStrip (s : ℕ) (p : ℝ × ℝ) : Prop :=
  (∀ i, i + 1 = s → C.φ i p.1 < p.2) ∧ (s < C.m → p.2 < C.φ s p.1)

open scoped Classical in
/-- The abscissas of the vertices that lie on the chain `φ (s - 1)` or on the chain `φ s`. The
walls of these vertices divide the region between the two chains. -/
def cuts (s : ℕ) : Finset ℝ :=
  {c ∈ (Finset.range C.m).biUnion C.N | ∃ i < C.m, c ∈ C.N i ∧
    ((∃ j, j + 1 = s ∧ C.φ i c = C.φ j c) ∨ (s < C.m ∧ C.φ i c = C.φ s c))}

variable {C} {s : ℕ} {c x : ℝ}

theorem mem_cuts : c ∈ C.cuts s ↔ ∃ i < C.m, c ∈ C.N i ∧
    ((∃ j, j + 1 = s ∧ C.φ i c = C.φ j c) ∨ (s < C.m ∧ C.φ i c = C.φ s c)) := by
  classical
  unfold cuts
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨i, hi, hc, -⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hc⟩

theorem mem_cuts_of_lt (hs : s < C.m) (hc : c ∈ C.N s) : c ∈ C.cuts s :=
  mem_cuts.2 ⟨s, hs, hc, .inr ⟨hs, rfl⟩⟩

theorem mem_cuts_succ {i : ℕ} (hi : i < C.m) (hc : c ∈ C.N i) : c ∈ C.cuts (i + 1) :=
  mem_cuts.2 ⟨i, hi, hc, .inl ⟨i, rfl, rfl⟩⟩

/-- Every point outside of the chains lies between two consecutive chains. -/
theorem exists_inStrip (hp : p ∉ C.carrier) : ∃ s ≤ C.m, C.InStrip s p := by
  classical
  by_cases h : ∃ i, i < C.m ∧ p.2 < C.φ i p.1
  · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun i hi => ?_, fun _ => (Nat.find_spec h).2⟩
    have h1 : i < C.m := by have := (Nat.find_spec h).1; omega
    have h2 := Nat.find_min h (m := i) (by omega)
    push Not at h2
    exact (h2 h1).lt_of_ne fun h3 => hp ⟨i, h1, h3⟩
  · push Not at h
    refine ⟨C.m, le_rfl, fun i hi => ?_, fun h => absurd h (lt_irrefl _)⟩
    exact (h i (by omega)).lt_of_ne fun h3 => hp ⟨i, by omega, h3⟩

theorem InStrip.lt_of_lt (h : C.InStrip s p) (hs : s ≤ C.m) {i : ℕ} (hi : i < s) :
    C.φ i p.1 < p.2 :=
  (C.mono i (s - 1) (by omega) (by omega) _).trans_lt (h.1 _ (by omega))

theorem InStrip.lt_of_le (h : C.InStrip s p) {i : ℕ} (hi : s ≤ i) (him : i < C.m) :
    p.2 < C.φ i p.1 :=
  (h.2 (by omega)).trans_le (C.mono s i hi him _)

theorem InStrip.notMem_carrier (h : C.InStrip s p) (hs : s ≤ C.m) : p ∉ C.carrier := by
  rintro ⟨i, hi, h1⟩
  rcases lt_or_ge i s with h2 | h2
  · exact (h.lt_of_lt hs h2).ne h1
  · exact (h.lt_of_le h2 hi).ne' h1

theorem InStrip.unique (h : C.InStrip s p) (hs : s ≤ C.m) {s' : ℕ} (h' : C.InStrip s' p)
    (hs' : s' ≤ C.m) : s = s' := by
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact absurd (h'.lt_of_lt hs' h1) (h.2 (by omega)).not_gt
  · exact h1
  · exact absurd (h.lt_of_lt hs h1) (h'.2 (by omega)).not_gt

/-- A point between two chains lies on a wall if and only if its abscissa is one of the cuts. -/
theorem InStrip.mem_skeleton_iff (h : C.InStrip s p) (hs : s ≤ C.m) :
    p ∈ skeleton C.carrier C.vertices ↔ p.1 ∈ C.cuts s := by
  rw [mem_skeleton, or_iff_right (h.notMem_carrier hs), mem_cuts]
  constructor
  · rintro ⟨v, ⟨i, hi, hc, hv⟩, h1, h2⟩
    refine ⟨i, hi, h1 ▸ hc, ?_⟩
    rw [h1, hv]
    rcases lt_or_ge i s with h3 | h3
    · left
      refine ⟨s - 1, by omega, ?_⟩
      have h4 := C.mono i (s - 1) (by omega) (by omega) v.1
      rw [hv] at h4
      refine h4.eq_of_not_lt fun h5 => h2 _ (.inl ⟨h5, ?_⟩) ⟨s - 1, by omega, rfl⟩
      rw [← h1]
      exact h.1 _ (by omega)
    · right
      refine ⟨by omega, ?_⟩
      have h4 := C.mono s i h3 hi v.1
      rw [hv] at h4
      refine (h4.eq_of_not_lt fun h5 => h2 _ (.inr ⟨?_, h5⟩) ⟨s, by omega, rfl⟩).symm
      rw [← h1]
      exact h.2 (by omega)
  · rintro ⟨i, hi, hc, h1⟩
    refine ⟨(p.1, C.φ i p.1), ⟨i, hi, hc, rfl⟩, rfl, ?_⟩
    rintro y hy ⟨j, hj, h2⟩
    simp only at h2 hy
    subst h2
    rcases h1 with ⟨k, hk, h1⟩ | ⟨h3, h1⟩
    · have h4 := h.1 k hk
      rcases hy with hy | hy
      · rcases lt_or_ge j s with h5 | h5
        · exact absurd (C.mono j k (by omega) (by omega) p.1) (not_le.2 (h1 ▸ hy.1))
        · exact absurd (h.lt_of_le h5 hj) hy.2.not_gt
      · exact absurd (h4.trans hy.1) (not_lt.2 (h1 ▸ hy.2.le))
    · have h4 := h.2 h3
      rcases hy with hy | hy
      · exact absurd (hy.2.trans h4) (not_lt.2 (h1 ▸ hy.1.le))
      · rcases lt_or_ge j s with h5 | h5
        · exact absurd (h.lt_of_lt hs h5) hy.1.not_gt
        · exact absurd (C.mono s j h5 hj p.1) (not_le.2 (h1 ▸ hy.2))

/-- The region between the chains `φ (s - 1)` and `φ s` over the interval of the abscissas on the
same side of all cuts as `x₀`. -/
def region (C : ChainSystem) (s : ℕ) (x₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | C.InStrip s q ∧ ∀ c ∈ C.cuts s, (c < x₀ ∧ c < q.1) ∨ (x₀ < c ∧ q.1 < c)}

/-- The next element of a finite set to the left of `x₀`. -/
private theorem exists_left (F : Finset ℝ) (x₀ : ℝ) : ∃ L : Option ℝ,
    (∀ c ∈ L, c ∈ F ∧ c < x₀) ∧ ∀ x, (∀ c ∈ L, c < x) ↔ ∀ c ∈ F, c < x₀ → c < x := by
  classical
  by_cases h : (F.filter (· < x₀)).Nonempty
  · refine ⟨some ((F.filter (· < x₀)).max' h), fun c hc => ?_, fun x => ?_⟩
    · obtain rfl := Option.mem_some_iff.1 hc
      exact Finset.mem_filter.1 (Finset.max'_mem _ h)
    · simp [Finset.max'_lt_iff]
  · refine ⟨none, by simp, fun x => ?_⟩
    simp only [Option.mem_def, reduceCtorEq, false_implies, implies_true, true_iff]
    exact fun c hc h1 => absurd ⟨c, Finset.mem_filter.2 ⟨hc, h1⟩⟩ h

private theorem exists_right (F : Finset ℝ) (x₀ : ℝ) : ∃ R : Option ℝ,
    (∀ c ∈ R, c ∈ F ∧ x₀ < c) ∧ ∀ x, (∀ c ∈ R, x < c) ↔ ∀ c ∈ F, x₀ < c → x < c := by
  classical
  by_cases h : (F.filter (x₀ < ·)).Nonempty
  · refine ⟨some ((F.filter (x₀ < ·)).min' h), fun c hc => ?_, fun x => ?_⟩
    · obtain rfl := Option.mem_some_iff.1 hc
      exact Finset.mem_filter.1 (Finset.min'_mem _ h)
    · simp [Finset.lt_min'_iff]
  · refine ⟨none, by simp, fun x => ?_⟩
    simp only [Option.mem_def, reduceCtorEq, false_implies, implies_true, true_iff]
    exact fun c hc h1 => absurd ⟨c, Finset.mem_filter.2 ⟨hc, h1⟩⟩ h

/-- The open interval with the ends `L` and `R`. -/
def between (L R : Option ℝ) : Set ℝ := {x | (∀ c ∈ L, c < x) ∧ ∀ c ∈ R, x < c}

theorem ordConnected_between (L R : Option ℝ) : (between L R).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨fun c hc => (hx.1 c hc).trans_le hz.1,
    fun c hc => hz.2.trans_lt (hy.2 c hc)⟩⟩

theorem isPreconnected_between (L R : Option ℝ) : IsPreconnected (between L R) :=
  (ordConnected_between L R).isPreconnected

/-- **The regions of a system of chains are open trapezoids.** The vertical sides belong to cuts,
the lower side lies on the chain `φ (s - 1)`, the upper side on the chain `φ s`, and there is no cut
strictly between the vertical sides. -/
theorem exists_region_eq (hs : s ≤ C.m) {x₀ : ℝ} (hx₀ : x₀ ∉ C.cuts s) :
    ∃ (L R : Option ℝ) (g h : Option (ℝ × ℝ)), C.region s x₀ = openTrapezoid L R g h ∧
      x₀ ∈ between L R ∧ (∀ c ∈ L, c ∈ C.cuts s) ∧ (∀ c ∈ R, c ∈ C.cuts s) ∧
      (∀ x ∈ between L R, x ∉ C.cuts s) ∧
      (g = none ↔ s = 0) ∧ (h = none ↔ s = C.m) ∧
      (∀ ℓ ∈ g, ∀ i, i + 1 = s → ∀ x ∈ between L R, C.φ i =ᶠ[𝓝 x] lineHeight ℓ) ∧
      ∀ ℓ ∈ h, ∀ x ∈ between L R, C.φ s =ᶠ[𝓝 x] lineHeight ℓ := by
  obtain ⟨L, hL, hL'⟩ := exists_left (C.cuts s) x₀
  obtain ⟨R, hR, hR'⟩ := exists_right (C.cuts s) x₀
  have hI : ∀ x, x ∈ between L R ↔ ∀ c ∈ C.cuts s, (c < x₀ ∧ c < x) ∨ (x₀ < c ∧ x < c) := by
    intro x
    refine (and_congr (hL' x) (hR' x)).trans ⟨fun h c hc => ?_, fun h => ⟨fun c hc h1 => ?_,
      fun c hc h1 => ?_⟩⟩
    · rcases lt_trichotomy c x₀ with h1 | rfl | h1
      exacts [.inl ⟨h1, h.1 c hc h1⟩, absurd hc hx₀, .inr ⟨h1, h.2 c hc h1⟩]
    · exact ((h c hc).resolve_right fun h2 => lt_asymm h1 h2.1).2
    · exact ((h c hc).resolve_left fun h2 => lt_asymm h1 h2.1).2
  have hx₀' : x₀ ∈ between L R := (hI x₀).2 fun c hc =>
    (lt_or_gt_of_ne (ne_of_mem_of_not_mem hc hx₀)).imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩
  have hcut : ∀ x ∈ between L R, x ∉ C.cuts s := fun x hx hx' =>
    (((hI x).1 hx x hx').elim (fun h => h.2) fun h => h.2).false
  -- the lower side
  have hg : ∃ g : Option (ℝ × ℝ), (g = none ↔ s = 0) ∧
      ∀ ℓ ∈ g, ∀ i, i + 1 = s → ∀ x ∈ between L R, C.φ i =ᶠ[𝓝 x] lineHeight ℓ := by
    rcases s with _ | i
    · exact ⟨none, by simp, by simp⟩
    · obtain ⟨ℓ, hℓ⟩ := exists_line_of_forall_eventuallyEq (φ := C.φ i)
        (isPreconnected_between L R) fun x hx =>
          C.exists_line i (by omega) x fun h => hcut x hx (mem_cuts_succ (by omega) h)
      refine ⟨some ℓ, by simp, fun ℓ' hℓ' j hj => ?_⟩
      obtain rfl := Option.mem_some_iff.1 hℓ'
      obtain rfl : j = i := by omega
      exact hℓ
  have hh : ∃ h : Option (ℝ × ℝ), (h = none ↔ s = C.m) ∧
      ∀ ℓ ∈ h, ∀ x ∈ between L R, C.φ s =ᶠ[𝓝 x] lineHeight ℓ := by
    rcases hs.eq_or_lt with rfl | h1
    · exact ⟨none, by simp, by simp⟩
    · obtain ⟨ℓ, hℓ⟩ := exists_line_of_forall_eventuallyEq (φ := C.φ s)
        (isPreconnected_between L R) fun x hx =>
          C.exists_line s h1 x fun h => hcut x hx (mem_cuts_of_lt h1 h)
      refine ⟨some ℓ, by simpa using h1.ne, fun ℓ' hℓ' => ?_⟩
      obtain rfl := Option.mem_some_iff.1 hℓ'
      exact hℓ
  obtain ⟨g, hg0, hg⟩ := hg
  obtain ⟨h, hh0, hh⟩ := hh
  refine ⟨L, R, g, h, ?_, hx₀', fun c hc => (hL c hc).1, fun c hc => (hR c hc).1, hcut, hg0, hh0,
    hg, hh⟩
  ext q
  simp only [region, mem_ofPred_eq, ← hI, mem_openTrapezoid, ← and_assoc]
  change _ ↔ (q.1 ∈ between L R ∧ _) ∧ _
  rw [and_assoc, and_comm, and_congr_right_iff]
  intro hq
  refine and_congr ⟨fun h1 ℓ hℓ => ?_, fun h1 i hi => ?_⟩ ⟨fun h1 ℓ hℓ => ?_, fun h1 h2 => ?_⟩
  · have h2 : s ≠ 0 := fun h0 => by rw [hg0.2 h0] at hℓ; simp at hℓ
    rw [← (hg ℓ hℓ (s - 1) (by omega) q.1 hq).self_of_nhds]
    exact h1 _ (by omega)
  · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 fun h0 => by have := hg0.1 h0; omega
    rw [(hg ℓ hℓ i hi q.1 hq).self_of_nhds]
    exact h1 ℓ hℓ
  · have h2 : s ≠ C.m := fun h0 => by rw [hh0.2 h0] at hℓ; simp at hℓ
    rw [← (hh ℓ hℓ q.1 hq).self_of_nhds]
    exact h1 (by omega)
  · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 fun h0 => h2.ne (hh0.1 h0)
    rw [(hh ℓ hℓ q.1 hq).self_of_nhds]
    exact h1 ℓ hℓ

/-- **The components** of the complement of the skeleton. -/
theorem connectedComponentIn_eq_region (hs : s ≤ C.m) (h : C.InStrip s p)
    (hp : p.1 ∉ C.cuts s) :
    connectedComponentIn (skeleton C.carrier C.vertices)ᶜ p = C.region s p.1 := by
  obtain ⟨L, R, g, h', hr, hx₀, -⟩ := exists_region_eq hs hp
  refine connectedComponentIn_compl_eq (hr ▸ isOpen_openTrapezoid)
    (hr ▸ convex_openTrapezoid.isPreconnected) ?_ (fun q hq hqK => ?_)
    ⟨h, fun c hc => (lt_or_gt_of_ne (ne_of_mem_of_not_mem hc hp)).imp (fun h => ⟨h, h⟩)
      fun h => ⟨h, h⟩⟩
  · rw [disjoint_left]
    rintro q ⟨hq, hq'⟩ hqK
    exact ((hq' _ ((hq.mem_skeleton_iff hs).1 hqK)).elim (fun h => h.2) fun h => h.2).false
  · have hqX : q ∉ C.carrier := fun h => hqK (mem_skeleton.2 (.inl h))
    -- the weak inequalities
    have h1 : InStrip C s q := by
      refine ⟨fun i hi => ?_, fun hsm => ?_⟩
      · have h2 : IsClosed {q : ℝ × ℝ | C.φ i q.1 ≤ q.2} :=
          isClosed_le ((C.continuous i (by omega)).comp continuous_fst) continuous_snd
        have h3 : C.φ i q.1 ≤ q.2 := closure_minimal (fun q hq => (hq.1.1 i hi).le) h2 hq
        exact h3.lt_of_ne fun h4 => hqX ⟨i, by omega, h4⟩
      · have h2 : IsClosed {q : ℝ × ℝ | q.2 ≤ C.φ s q.1} :=
          isClosed_le continuous_snd ((C.continuous s hsm).comp continuous_fst)
        have h3 : q.2 ≤ C.φ s q.1 := closure_minimal (fun q hq => (hq.1.2 hsm).le) h2 hq
        exact h3.lt_of_ne fun h4 => hqX ⟨s, hsm, h4.symm⟩
    refine ⟨h1, fun c hc => ?_⟩
    have hne : q.1 ≠ c := fun h2 => hqK ((h1.mem_skeleton_iff hs).2 (h2 ▸ hc))
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hc hp) with h2 | h2
    · have h3 : c ≤ q.1 := closure_minimal (t := {q : ℝ × ℝ | c ≤ q.1})
        (fun q hq => ((hq.2 c hc).resolve_right fun h3 => lt_asymm h2 h3.1).2.le)
        (isClosed_le continuous_const continuous_fst) hq
      exact .inl ⟨h2, h3.lt_of_ne hne.symm⟩
    · have h3 : q.1 ≤ c := closure_minimal (t := {q : ℝ × ℝ | q.1 ≤ c})
        (fun q hq => ((hq.2 c hc).resolve_left fun h3 => lt_asymm h2 h3.1).2.le)
        (isClosed_le continuous_fst continuous_const) hq
      exact .inr ⟨h2, h3.lt_of_ne hne⟩

/-- The regions of the decomposition, given by a strip and a point outside of the cuts. -/
theorem mem_decomposition_iff {Δ : Set (ℝ × ℝ)} : Δ ∈ C.decomposition ↔
    ∃ s ≤ C.m, ∃ p, C.InStrip s p ∧ p.1 ∉ C.cuts s ∧ Δ = closure (C.region s p.1) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨s, hs, h⟩ := exists_inStrip fun h => hp (mem_skeleton.2 (.inl h))
    have h1 := fun h1 => hp ((h.mem_skeleton_iff hs).2 h1)
    exact ⟨s, hs, p, h, h1, by rw [connectedComponentIn_eq_region hs h h1]⟩
  · rintro ⟨s, hs, p, h, h1, rfl⟩
    exact ⟨p, fun h2 => h1 ((h.mem_skeleton_iff hs).1 h2),
      by rw [connectedComponentIn_eq_region hs h h1]⟩

/-- **The regions of the vertical decomposition are generalized trapezoids** with interior points.
A region lies between the chains `φ (s - 1)` and `φ s`; the vertical sides belong to cuts, and
strictly between them there is no cut, so the two chains are affine there. -/
theorem exists_eq_trapezoid {Δ : Set (ℝ × ℝ)} (hΔ : Δ ∈ C.decomposition) :
    ∃ s ≤ C.m, ∃ (L R : Option ℝ) (g h : Option (ℝ × ℝ)), Δ = trapezoid L R g h ∧
      interior Δ = openTrapezoid L R g h ∧ (openTrapezoid L R g h).Nonempty ∧
      (∀ q ∈ interior Δ, C.InStrip s q) ∧
      (∀ c ∈ L, c ∈ C.cuts s) ∧ (∀ c ∈ R, c ∈ C.cuts s) ∧
      (∀ x ∈ between L R, x ∉ C.cuts s) ∧
      (g = none ↔ s = 0) ∧ (h = none ↔ s = C.m) ∧
      (∀ ℓ ∈ g, ∀ i, i + 1 = s → ∀ x ∈ between L R, C.φ i =ᶠ[𝓝 x] lineHeight ℓ) ∧
      ∀ ℓ ∈ h, ∀ x ∈ between L R, C.φ s =ᶠ[𝓝 x] lineHeight ℓ := by
  obtain ⟨s, hs, p, hp, hp', rfl⟩ := mem_decomposition_iff.1 hΔ
  obtain ⟨L, R, g, h, hr, hx₀, hL, hR, h1, h2, h3, h4, h5⟩ := exists_region_eq hs hp'
  have hne : (openTrapezoid L R g h).Nonempty := by
    rw [← hr]
    exact ⟨p, hp, fun c hc => (lt_or_gt_of_ne (ne_of_mem_of_not_mem hc hp')).imp
      (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩⟩
  have hi : interior (closure (C.region s p.1)) = openTrapezoid L R g h := by
    rw [hr, closure_openTrapezoid hne, interior_trapezoid hne]
  refine ⟨s, hs, L, R, g, h, by rw [hr, closure_openTrapezoid hne], hi, hne, fun q hq => ?_, hL, hR,
    h1, h2, h3, h4, h5⟩
  rw [hi, ← hr] at hq
  exact hq.1

/-- **The number of regions** is finite and at most `∑ s ≤ m, (|cuts s| + 1)`. -/
theorem finite_decomposition_and_ncard_le (C : ChainSystem) : C.decomposition.Finite ∧
    C.decomposition.ncard ≤ ∑ s ∈ Finset.range (C.m + 1), ((C.cuts s).card + 1) := by
  classical
  -- a region is determined by the strip and the number of the cuts to the left
  let P : ℕ × ℕ → Set (ℝ × ℝ) → Prop := fun k Δ => ∃ x₀ ∉ C.cuts k.1,
    ((C.cuts k.1).filter (· < x₀)).card = k.2 ∧ Δ = closure (C.region k.1 x₀)
  have huniq : ∀ k Δ Δ', P k Δ → P k Δ' → Δ = Δ' := by
    rintro ⟨s, j⟩ _ _ ⟨x, hx, hxj, rfl⟩ ⟨y, hy, hyj, rfl⟩
    have h1 : (C.cuts s).filter (· < x) = (C.cuts s).filter (· < y) := by
      rcases le_total x y with h | h
      · exact Finset.eq_of_subset_of_card_le
          (Finset.monotone_filter_right _ fun c _ hc => lt_of_lt_of_le hc h) (hyj.trans hxj.symm).le
      · exact (Finset.eq_of_subset_of_card_le
          (Finset.monotone_filter_right _ fun c _ hc => lt_of_lt_of_le hc h)
          (hxj.trans hyj.symm).le).symm
    have h2 : ∀ c ∈ C.cuts s, c < x ↔ c < y := fun c hc => by
      have h3 := congrArg (c ∈ ·) h1
      simpa [hc] using h3
    have h3 : ∀ c ∈ C.cuts s, x < c ↔ y < c := fun c hc => by
      have h4 : c ≠ x := ne_of_mem_of_not_mem hc hx
      have h5 : c ≠ y := ne_of_mem_of_not_mem hc hy
      rw [← not_iff_not, not_lt, not_lt, h4.le_iff_lt, h5.le_iff_lt]
      exact h2 c hc
    congr 1
    ext q
    refine and_congr_right fun _ => forall₂_congr fun c hc => ?_
    rw [h2 c hc, h3 c hc]
  let K : Finset (ℕ × ℕ) := (Finset.range (C.m + 1)).biUnion fun s =>
    (Finset.range ((C.cuts s).card + 1)).image (Prod.mk s)
  let F : ℕ × ℕ → Set (ℝ × ℝ) := fun k => if h : ∃ Δ, P k Δ then h.choose else ∅
  have hsub : C.decomposition ⊆ (K.image F : Finset (Set (ℝ × ℝ))) := by
    intro Δ hΔ
    obtain ⟨s, hs, p, hp, hp', rfl⟩ := mem_decomposition_iff.1 hΔ
    have h1 : P (s, ((C.cuts s).filter (· < p.1)).card) (closure (C.region s p.1)) :=
      ⟨p.1, hp', rfl, rfl⟩
    have h3 : (s, ((C.cuts s).filter (· < p.1)).card) ∈ K :=
      Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 (Nat.lt_succ_of_le hs),
        Finset.mem_image_of_mem _ (Finset.mem_range.2
          (Nat.lt_succ_of_le (Finset.card_filter_le _ _)))⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, h3, ?_⟩)
    have h2 : ∃ Δ, P (s, ((C.cuts s).filter (· < p.1)).card) Δ := ⟨_, h1⟩
    simp only [F, h2, dite_true]
    exact huniq _ _ _ h2.choose_spec h1
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_))
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem finite_decomposition (C : ChainSystem) : C.decomposition.Finite :=
  C.finite_decomposition_and_ncard_le.1

theorem ncard_decomposition_le (C : ChainSystem) :
    C.decomposition.ncard ≤ ∑ s ∈ Finset.range (C.m + 1), ((C.cuts s).card + 1) :=
  C.finite_decomposition_and_ncard_le.2

/-- **The number of regions for disjoint chains**: if no two chains meet, then there are at most
`2 v + m + 1` regions, where `v` is the number of the vertices and `m` the number of the chains. -/
theorem ncard_decomposition_le_of_lt (C : ChainSystem)
    (hlt : ∀ i j, i < j → j < C.m → ∀ x, C.φ i x < C.φ j x) :
    C.decomposition.ncard ≤ 2 * ∑ j ∈ Finset.range C.m, (C.N j).card + C.m + 1 := by
  have hinj : ∀ i j, i < C.m → j < C.m → ∀ x, C.φ i x = C.φ j x → i = j := fun i j hi hj x h => by
    rcases lt_trichotomy i j with h1 | h1 | h1
    exacts [absurd h (hlt i j h1 hj x).ne, h1, absurd h (hlt j i h1 hi x).ne']
  let A : ℕ → ℕ := fun s => if s = 0 then 0 else (C.N (s - 1)).card
  let B : ℕ → ℕ := fun s => if s < C.m then (C.N s).card else 0
  have h1 : ∀ s ∈ Finset.range (C.m + 1), (C.cuts s).card + 1 ≤ A s + B s + 1 := by
    intro s hs
    have hs : s ≤ C.m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    refine Nat.succ_le_succ ?_
    have h2 : C.cuts s ⊆ (if s = 0 then ∅ else C.N (s - 1)) ∪ if s < C.m then C.N s else ∅ := by
      intro c hc
      obtain ⟨i, hi, hci, ⟨j, hj, h⟩ | ⟨hsm, h⟩⟩ := mem_cuts.1 hc
      · obtain rfl := hinj i j hi (by omega) c h
        refine Finset.mem_union_left _ ?_
        subst hj
        simpa using hci
      · obtain rfl := hinj i s hi hsm c h
        refine Finset.mem_union_right _ ?_
        simpa [hsm] using hci
    refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · simp only [A]
      split <;> simp
    · simp only [B]
      split <;> simp
  refine C.ncard_decomposition_le.trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_succ' A,
    Finset.sum_range_succ B, Finset.sum_const, Finset.card_range]
  have h2 : ∑ s ∈ Finset.range C.m, A (s + 1) = ∑ j ∈ Finset.range C.m, (C.N j).card := by
    simp [A]
  have h3 : ∑ s ∈ Finset.range C.m, B s = ∑ j ∈ Finset.range C.m, (C.N j).card :=
    Finset.sum_congr rfl fun s hs => by simp [B, Finset.mem_range.1 hs]
  rw [h2, h3]
  simp only [A, B, lt_irrefl, ite_true, ite_false, smul_eq_mul, mul_one]
  ring

/-- **The regions cover the plane.** -/
theorem exists_mem_decomposition (C : ChainSystem) (p : ℝ × ℝ) : ∃ Δ ∈ C.decomposition, p ∈ Δ := by
  classical
  have hcl : IsClosed (⋃ Δ ∈ C.decomposition, Δ) :=
    C.finite_decomposition.isClosed_biUnion fun Δ hΔ => by
      obtain ⟨p, -, rfl⟩ := hΔ
      exact isClosed_closure
  suffices h : p ∈ closure (skeleton C.carrier C.vertices)ᶜ by
    have h1 : p ∈ ⋃ Δ ∈ C.decomposition, Δ := by
      refine closure_minimal (fun q hq => ?_) hcl h
      exact mem_iUnion₂.2 ⟨_, ⟨q, hq, rfl⟩, subset_closure (mem_connectedComponentIn hq)⟩
    simpa using h1
  -- close to `p` there are points outside of the chains and of the walls
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
  let F : Finset ℝ := (Finset.range C.m).biUnion C.N
  obtain ⟨x, hxA, hx⟩ := (infinite_of_mem_nhds _ hA).exists_notMem_finset F
  obtain ⟨y, hyB, hy⟩ := (infinite_of_mem_nhds _ hB).exists_notMem_finset
    ((Finset.range C.m).image fun i => C.φ i x)
  refine ⟨(x, y), hAB ⟨hxA, hyB⟩, fun h => ?_⟩
  rcases mem_skeleton.1 h with ⟨i, hi, h1⟩ | ⟨v, ⟨i, hi, h1, -⟩, h2, -⟩
  · exact hy (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, h1⟩)
  · exact hx (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, (show x = v.1 from h2) ▸ h1⟩)

/-- **Different regions have disjoint interiors.** -/
theorem pairwiseDisjoint_decomposition (C : ChainSystem) :
    C.decomposition.PairwiseDisjoint interior := by
  refine disjoint_interior_of_mem_verticalDecomposition fun p hp => ?_
  obtain ⟨s, hs, h⟩ := exists_inStrip fun h => hp (mem_skeleton.2 (.inl h))
  have h1 : p.1 ∉ C.cuts s := fun h1 => hp ((h.mem_skeleton_iff hs).2 h1)
  obtain ⟨L, R, g, h', hr, -⟩ := exists_region_eq hs h1
  rw [connectedComponentIn_eq_region hs h h1, hr]
  exact ⟨isOpen_openTrapezoid, convex_openTrapezoid⟩

end ChainSystem

end TopComb.Cuttings
