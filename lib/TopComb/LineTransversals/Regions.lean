module

public import TopComb.FairDivision.KKM
public import TopComb.LineTransversals.CircleLines
public import Mathlib.Topology.ShrinkingLemma

/-!
# Regions of the disk cut out by the chords of a point of the simplex

Let `d + 1 = 2 * m`. A point `x` of the simplex with the `d + 1` vertices `0, …, d` divides a
circle into arcs with the angles `2π x₀, …, 2π x_d`, starting at the angle `φ`. Its end points
`θ₀, θ₁, …` define the chords `[θ_k, θ_{k+m}]`, that is, `m` lines. The region `region c r φ m x i`
of the arc `[θ_i, θ_{i+1}]` consists of the points on the outer side of the chords `[θ_i, θ_{i+m}]`
and `[θ_{i+1}, θ_{i+1+m}]`.

## Main results

* `colorful_kkm_isOpen`: Gale's colorful KKM theorem for open covers, quoted as Theorem 1.2 in
  arXiv:2103.05565.
* `exists_lines_or_regions`: for families `F₀, …, F_d` of compact connected sets in an open disk,
  either the `m` lines of some point of the simplex meet all members of some `F_j`, or there is a
  point `x` such that every region of `x` contains a member of a different family.

The construction is that of D. McGinnis and S. Zerbib, arXiv:2103.05565.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace TopComb.LineTransversals

open TopComb.FairDivision

variable {d : ℕ}

/-- Gale's **colorful KKM theorem** for open sets: if for each `i` every point `x` of the simplex
lies in an open set `D i j` with `0 < x j`, then some point of the simplex lies in `D i (τ i)` for
all `i`, for a permutation `τ`. -/
theorem colorful_kkm_isOpen (D : Fin (d + 1) → Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hopen : ∀ i j, IsOpen (D i j))
    (hD : ∀ i, ∀ x ∈ simplex (Fin (d + 1)), ∃ j, x ∈ D i j ∧ 0 < x j) :
    ∃ x ∈ simplex (Fin (d + 1)), ∃ τ : Equiv.Perm (Fin (d + 1)), ∀ i, x ∈ D i (τ i) := by
  have hcl : IsClosed (simplex (Fin (d + 1))) :=
    (isClosed_Ici (a := (0 : Fin (d + 1) → ℝ))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have h : ∀ i, ∃ C : Fin (d + 1) → Set (Fin (d + 1) → ℝ),
      simplex (Fin (d + 1)) ⊆ ⋃ j, C j ∧ (∀ j, IsClosed (C j)) ∧
        ∀ j, C j ⊆ D i j ∩ {x | 0 < x j} := fun i =>
    exists_subset_iUnion_closed_subset hcl
      (fun j => (hopen i j).inter (isOpen_lt continuous_const (continuous_apply j)))
      (fun _ _ => Set.toFinite _) fun x hx => mem_iUnion.2 (hD i x hx)
  choose C hcov hCcl hCD using h
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm C fun i => (isKKMCover_iff _).2 ⟨hCcl i, fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov i hx)
    exact ⟨j, hj, (hCD i j hj).2⟩⟩
  exact ⟨x, hx, τ, fun i => (hCD i _ (hτ i)).1⟩

/-- The angle `φ + 2π (x₀ + … + x_{k-1})`, with the indices of `x` modulo `d + 1`. -/
def arcAngle (φ : ℝ) (x : Fin (d + 1) → ℝ) (k : ℕ) : ℝ :=
  φ + 2 * Real.pi * ∑ j ∈ Finset.range k, x (Fin.ofNat (d + 1) j)

@[simp] theorem arcAngle_zero (φ : ℝ) (x : Fin (d + 1) → ℝ) : arcAngle φ x 0 = φ := by
  simp [arcAngle]

@[fun_prop] theorem continuous_arcAngle (φ : ℝ) (k : ℕ) :
    Continuous fun x : Fin (d + 1) → ℝ => arcAngle φ x k := by
  unfold arcAngle
  fun_prop

theorem arcAngle_succ (φ : ℝ) (x : Fin (d + 1) → ℝ) (k : ℕ) :
    arcAngle φ x (k + 1) = arcAngle φ x k + 2 * Real.pi * x (Fin.ofNat (d + 1) k) := by
  rw [arcAngle, arcAngle, Finset.sum_range_succ]
  ring

theorem monotone_arcAngle (φ : ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ simplex (Fin (d + 1))) :
    Monotone (arcAngle φ x) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [arcAngle_succ]
  have := mul_nonneg Real.two_pi_pos.le (hx.1 (Fin.ofNat (d + 1) k))
  linarith

theorem arcAngle_add_period (φ : ℝ) {x : Fin (d + 1) → ℝ} (hx : x ∈ simplex (Fin (d + 1)))
    (k : ℕ) : arcAngle φ x (k + (d + 1)) = arcAngle φ x k + 2 * Real.pi := by
  have h1 : ∑ j ∈ Finset.range (d + 1), x (Fin.ofNat (d + 1) j) = 1 := by
    rw [Finset.sum_range, ← hx.2]
    simp
  have h2 : ∀ j, x (Fin.ofNat (d + 1) (d + 1 + j)) = x (Fin.ofNat (d + 1) j) := by
    intro j
    congr 1
    ext
    simp
  rw [arcAngle, arcAngle, add_comm k, Finset.sum_range_add, h1,
    Finset.sum_congr rfl fun j _ => h2 j]
  ring

/-- The affine function of the chord from the `k`-th to the `(k + m)`-th division point of the
circle with center `c` and radius `r`. -/
def lineFun (c : Plane) (r φ : ℝ) (m : ℕ) (x : Fin (d + 1) → ℝ) (k : ℕ) (p : Plane) : ℝ :=
  chordFun c r (arcAngle φ x k) (arcAngle φ x (k + m)) p

theorem continuous_lineFun (c : Plane) (r φ : ℝ) (m k : ℕ) :
    Continuous fun q : (Fin (d + 1) → ℝ) × Plane => lineFun c r φ m q.1 k q.2 := by
  unfold lineFun
  exact Continuous.chordFun ((continuous_arcAngle φ k).comp continuous_fst)
    ((continuous_arcAngle φ (k + m)).comp continuous_fst) continuous_snd

theorem lineFun_add {m : ℕ} (hm : d + 1 = 2 * m) (c : Plane) (r φ : ℝ) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ simplex (Fin (d + 1))) (k : ℕ) (p : Plane) :
    lineFun c r φ m x (k + m) p = -lineFun c r φ m x k p := by
  rw [lineFun, lineFun, show k + m + m = k + (d + 1) by omega, arcAngle_add_period φ hx,
    chordFun_add_two_pi]

/-- The region that belongs to the arc between the division points `i` and `i + 1`. -/
def region (c : Plane) (r φ : ℝ) (m : ℕ) (x : Fin (d + 1) → ℝ) (i : ℕ) : Set Plane :=
  {p | 0 < lineFun c r φ m x i p ∧ lineFun c r φ m x (i + 1) p < 0}

/-- The region of an arc of length zero contains no point of the open disk. -/
theorem notMem_region_of_eq_zero {m : ℕ} (hm : d + 1 = 2 * m) {c : Plane} {r φ : ℝ}
    {x : Fin (d + 1) → ℝ} (hx : x ∈ simplex (Fin (d + 1))) {i : Fin (d + 1)} (hi : x i = 0)
    {p : Plane} (hp : p ∈ ball c r) : p ∉ region c r φ m x i := by
  rintro ⟨h1, h2⟩
  have hmono := monotone_arcAngle φ hx
  have h : arcAngle φ x (i + 1) = arcAngle φ x i := by
    rw [arcAngle_succ]
    simp [hi]
  have e1 : arcAngle φ x i ≤ arcAngle φ x (i + m) := hmono (by omega)
  have e2 : arcAngle φ x (i + m) ≤ arcAngle φ x (i + 1 + m) := hmono (by omega)
  have e3 : arcAngle φ x (i + 1 + m) ≤ arcAngle φ x (i + (d + 1)) := hmono (by omega)
  rw [arcAngle_add_period φ hx] at e3
  rw [lineFun, h] at h2
  have := chordFun_nonpos_of_le hp e1 e2 e3 h2
  rw [lineFun] at h1
  linarith

/-- A connected set that meets none of the `m` lines lies in one of the regions. -/
theorem exists_subset_region {m : ℕ} (hm : d + 1 = 2 * m) {c : Plane} {r φ : ℝ}
    {x : Fin (d + 1) → ℝ} (hx : x ∈ simplex (Fin (d + 1))) {S : Set Plane} (hS : IsConnected S)
    (h : ∀ k < m, ∀ p ∈ S, lineFun c r φ m x k p ≠ 0) :
    ∃ i : Fin (d + 1), S ⊆ region c r φ m x i := by
  have hcont : ∀ k, Continuous (lineFun c r φ m x k) := fun k =>
    Continuous.chordFun continuous_const continuous_const continuous_id
  have hne : ∀ k ≤ 2 * m, ∀ p ∈ S, lineFun c r φ m x k p ≠ 0 := by
    intro k hk p hp
    rcases lt_or_ge k m with hkm | hkm
    · exact h k hkm p hp
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hkm
      rw [lineFun_add hm c r φ hx, neg_ne_zero]
      rcases lt_or_ge l m with hlm | hlm
      · exact h l hlm p hp
      · obtain rfl : l = 0 + m := by omega
        rw [lineFun_add hm c r φ hx, neg_ne_zero]
        exact h 0 (by omega) p hp
  -- each function has a constant sign on `S`
  have hsign : ∀ k ≤ 2 * m, (∀ p ∈ S, 0 < lineFun c r φ m x k p) ∨
      ∀ p ∈ S, lineFun c r φ m x k p < 0 := by
    intro k hk
    have := hS.isPreconnected.subset_or_subset (isOpen_lt continuous_const (hcont k))
      (isOpen_lt (hcont k) continuous_const)
      (Set.disjoint_left.2 fun p (h1 : 0 < _) (h2 : _ < 0) => lt_asymm h1 h2)
      (fun p hp => (hne k hk p hp).lt_or_gt.symm)
    exact this
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  -- there is a descent in the sequence of signs
  obtain ⟨i, hi, h1, h2⟩ : ∃ i < 2 * m, 0 < lineFun c r φ m x i p₀ ∧
      lineFun c r φ m x (i + 1) p₀ < 0 := by
    by_contra! hno
    have hpos : ∀ a l, a + l ≤ 2 * m → 0 < lineFun c r φ m x a p₀ →
        0 < lineFun c r φ m x (a + l) p₀ := by
      intro a l
      induction l with
      | zero => exact fun _ h => h
      | succ l ih =>
        intro hl ha
        exact lt_of_le_of_ne (hno (a + l) (by omega) (ih (by omega) ha))
          (hne (a + l + 1) hl p₀ hp₀).symm
    have h0 := lineFun_add hm c r φ hx 0 p₀
    have h1 := lineFun_add hm c r φ hx (0 + m) p₀
    rcases (hne 0 (by omega) p₀ hp₀).lt_or_gt with h | h
    · have := hpos (0 + m) m (by omega) (by linarith)
      linarith
    · have := hpos 0 m (by omega) h
      linarith
  refine ⟨⟨i, by omega⟩, fun p hp => ⟨?_, ?_⟩⟩
  · rcases hsign i hi.le with h | h
    · exact h p hp
    · exact absurd (h p₀ hp₀) h1.not_gt
  · rcases hsign (i + 1) hi with h | h
    · exact absurd (h p₀ hp₀) h2.not_gt
    · exact h p hp

/-- The parameters whose region contains a given compact set form an open set. -/
theorem isOpen_setOf_subset_region (c : Plane) (r φ : ℝ) (m i : ℕ) {S : Set Plane}
    (hS : IsCompact S) : IsOpen {x : Fin (d + 1) → ℝ | S ⊆ region c r φ m x i} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hU : IsOpen {q : (Fin (d + 1) → ℝ) × Plane | q.2 ∈ region c r φ m q.1 i} :=
    (isOpen_lt continuous_const (continuous_lineFun c r φ m i)).inter
      (isOpen_lt (continuous_lineFun c r φ m (i + 1)) continuous_const)
  exact hS.eventually_forall_of_forall_eventually fun p hp => hU.mem_nhds (hx hp)

/-- Let `F₀, …, F_d` be families of compact connected sets in an open disk, `d + 1 = 2 * m`. Either
the `m` lines of a point of the simplex meet all members of one of the families, or the `2 * m`
regions of a point of the simplex contain members of `2 * m` different families. -/
theorem exists_lines_or_regions {m : ℕ} (hm : d + 1 = 2 * m) (c : Plane) (r φ : ℝ)
    (F : Fin (d + 1) → Set (Set Plane)) (hcpt : ∀ i, ∀ S ∈ F i, IsCompact S)
    (hconn : ∀ i, ∀ S ∈ F i, IsConnected S) (hball : ∀ i, ∀ S ∈ F i, S ⊆ ball c r) :
    (∃ i, ∃ x ∈ simplex (Fin (d + 1)), ∀ S ∈ F i, ∃ k < m, ∃ p ∈ S, lineFun c r φ m x k p = 0) ∨
      ∃ x ∈ simplex (Fin (d + 1)), ∃ τ : Equiv.Perm (Fin (d + 1)),
        ∀ i, ∃ S ∈ F (τ i), S ⊆ region c r φ m x i := by
  by_cases h : ∃ i, ∃ x ∈ simplex (Fin (d + 1)), ∀ S ∈ F i, ∃ k < m, ∃ p ∈ S,
      lineFun c r φ m x k p = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨x, hx, τ, hτ⟩ := colorful_kkm_isOpen
    (fun i j => ⋃ S ∈ F i, {x : Fin (d + 1) → ℝ | S ⊆ region c r φ m x j})
    (fun i j => isOpen_biUnion fun S hS => isOpen_setOf_subset_region c r φ m j (hcpt i S hS))
    (by
      intro i x hx
      obtain ⟨S, hS, hne⟩ := h i x hx
      obtain ⟨j, hj⟩ := exists_subset_region hm hx (hconn i S hS) hne
      refine ⟨j, mem_iUnion₂.2 ⟨S, hS, hj⟩, lt_of_le_of_ne (hx.1 j) fun h0 => ?_⟩
      obtain ⟨p, hp⟩ := (hconn i S hS).nonempty
      exact notMem_region_of_eq_zero hm hx h0.symm (hball i S hS hp) (hj hp))
  refine Or.inr ⟨x, hx, τ.symm, fun i => ?_⟩
  obtain ⟨S, hS, h⟩ := mem_iUnion₂.1 (hτ (τ.symm i))
  exact ⟨S, hS, by simpa using h⟩

end TopComb.LineTransversals
