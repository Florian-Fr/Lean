module

public import TopComb.Index.Genus
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Genus bounds from real fibers

For a continuous even real-valued function on a compact Hausdorff space, a uniform bound `h`
on the genera of its fibers gives a bound `2 * h` on the genus of the space. The proof uses
Tietze extension on each closed fiber and two families of disjoint open intervals in the real
line. This is the fiber-and-slab argument in M. Ullrich, arXiv:2610.33781, Proposition 4.
-/

noncomputable section
open Set Topology

namespace TopComb.Z2

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X]

/-- `k` continuous odd real coordinates with no common zero. -/
def OddCoordinates (k : ℕ) : Prop :=
  ∃ f : Fin k → C(X, ℝ), (∀ i x, f i ((-1 : ℤˣ) • x) = -f i x) ∧
    ∀ x, ∃ i, f i x ≠ 0

/-- Nonvanishing odd coordinates yield open slices. -/
theorem OddCoordinates.genusLE {k : ℕ} (h : OddCoordinates (X := X) k) : GenusLE X k := by
  obtain ⟨f, ho, hn⟩ := h
  refine ⟨fun i => {x | 0 < f i x}, fun i => isOpen_lt continuous_const (f i).continuous,
    fun i x hx hx' => ?_, fun x => ?_⟩
  · change 0 < f i x at hx
    change 0 < f i ((-1 : ℤˣ) • x) at hx'
    rw [ho] at hx'
    linarith
  · obtain ⟨i, hi⟩ := hn x
    rcases hi.lt_or_gt with hi | hi
    · exact ⟨i, Or.inr (by change 0 < f i ((-1 : ℤˣ) • x); rw [ho]; linarith)⟩
    · exact ⟨i, Or.inl hi⟩

/-- Open-slice genus and nonvanishing odd coordinates agree, including genus zero. -/
theorem genusLE_iff_oddCoordinates [NormalSpace X] [ContinuousConstSMul ℤˣ X] {k : ℕ} :
    GenusLE X k ↔ OddCoordinates (X := X) k := by
  refine ⟨fun h => ?_, OddCoordinates.genusLE⟩
  cases k with
  | zero =>
    have : IsEmpty X := genusLE_zero_iff.mp h
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, isEmptyElim⟩
  | succ d =>
    obtain ⟨f, hn, ho⟩ := h.indexLE
    refine ⟨fun i => ⟨fun x => f x i, (PiLp.continuous_apply 2 _ i).comp f.continuous⟩,
      fun i x => ?_, fun x => ?_⟩
    · change f ((-1 : ℤˣ) • x) i = -f x i
      rw [ho]; rfl
    · by_contra! hz
      have hf : f x = 0 := PiLp.ext fun i => hz i
      simpa [hf] using hn x

/-- Extension of odd coordinates from a closed invariant subspace by Tietze extension and
antisymmetrization. They retain their values on the subspace. -/
theorem exists_odd_extension [NormalSpace X] [ContinuousConstSMul ℤˣ X]
    (A : SubMulAction ℤˣ X) (hA : IsClosed (A : Set X)) (f : C(A, ℝ))
    (hf : ∀ x, f ((-1 : ℤˣ) • x) = -f x) :
    ∃ g : C(X, ℝ), (∀ x, g ((-1 : ℤˣ) • x) = -g x) ∧ ∀ x : A, g x = f x := by
  obtain ⟨g, hg⟩ := f.exists_restrict_eq hA
  let g' : C(X, ℝ) := ⟨fun x => (g x - g ((-1 : ℤˣ) • x)) / 2, by fun_prop⟩
  refine ⟨g', fun x => ?_, fun x => ?_⟩
  · change (g ((-1 : ℤˣ) • x) - g ((-1 : ℤˣ) • (-1 : ℤˣ) • x)) / 2 =
      -((g x - g ((-1 : ℤˣ) • x)) / 2)
    rw [neg_one_smul_neg_one_smul]; ring
  · have hx : g x = f x := congrArg (fun u : C(A, ℝ) => u x) hg
    have hnx : g ((-1 : ℤˣ) • (x : X)) = f ((-1 : ℤˣ) • x) :=
      congrArg (fun u : C(A, ℝ) => u ((-1 : ℤˣ) • x)) hg
    change (g x - g ((-1 : ℤˣ) • (x : X))) / 2 = f x
    rw [hx, hnx, hf]; ring

/-- A level set of a continuous even real function, with its inherited action. -/
def evenFiber (f : C(X, ℝ)) (he : ∀ x, f ((-1 : ℤˣ) • x) = f x) (y : ℝ) :
    SubMulAction ℤˣ X where
  carrier := {x | f x = y}
  smul_mem' := by
    intro g x hx
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa using hx
    · change f ((-1 : ℤˣ) • x) = y
      rw [he]; exact hx

@[simp] theorem mem_evenFiber (f : C(X, ℝ)) (he : ∀ x, f ((-1 : ℤˣ) • x) = f x)
    (y : ℝ) (x : X) : x ∈ evenFiber f he y ↔ f x = y := Iff.rfl

theorem isClosed_evenFiber (f : C(X, ℝ)) (he : ∀ x, f ((-1 : ℤˣ) • x) = f x) (y : ℝ) :
    IsClosed ((evenFiber f he y : SubMulAction ℤˣ X) : Set X) :=
  isClosed_eq f.continuous continuous_const

/-- A genus bound on one fiber extends to the inverse image of an open neighborhood of its
value. The coordinates are continuous and odd on the whole space. -/
theorem exists_coordinates_near_fiber [CompactSpace X] [T2Space X]
    [ContinuousConstSMul ℤˣ X] (f : C(X, ℝ))
    (he : ∀ x, f ((-1 : ℤˣ) • x) = f x) (y : ℝ) {k : ℕ}
    (hg : GenusLE (evenFiber f he y) k) :
    ∃ (U : Set ℝ) (g : Fin k → C(X, ℝ)), IsOpen U ∧ y ∈ U ∧
      (∀ i x, g i ((-1 : ℤˣ) • x) = -g i x) ∧
      ∀ x, f x ∈ U → ∃ i, g i x ≠ 0 := by
  classical
  let A := evenFiber f he y
  have hA : IsClosed (A : Set X) := isClosed_evenFiber f he y
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  obtain ⟨v, hvo, hvn⟩ := genusLE_iff_oddCoordinates.mp hg
  choose g hgo hgv using fun i => exists_odd_extension A hA (v i) (hvo i)
  let B : Set X := {x | ∀ i, g i x = 0}
  have hBc : IsClosed B := by
    have hB : B = ⋂ i, {x | g i x = 0} := by ext x; simp [B]
    rw [hB]
    exact isClosed_iInter fun i => isClosed_eq (g i).continuous continuous_const
  refine ⟨(f '' B)ᶜ, g, (hBc.isCompact.image f.continuous).isClosed.isOpen_compl, ?_,
    hgo, fun x hx => ?_⟩
  · rintro ⟨x, hx, hxy⟩
    have hxa : x ∈ A := hxy
    obtain ⟨i, hi⟩ := hvn ⟨x, hxa⟩
    exact hi ((hgv i ⟨x, hxa⟩).symm.trans (hx i))
  · by_contra! hz
    exact hx ⟨x, hz, rfl⟩

/-- The open intervals `(jw, (j+2)w)` form a two-colored cover of the real line. -/
theorem real_interval_grid_cover {w : ℝ} (hw : 0 < w) (t : ℝ) :
    ∃ j : ℤ, t ∈ Ioo ((j : ℝ) * w) (((j : ℝ) + 2) * w) := by
  refine ⟨⌊t / w⌋ - 1, ?_⟩
  have h₁ := Int.floor_le (t / w)
  have h₂ := Int.lt_floor_add_one (t / w)
  have h₃ : (⌊t / w⌋ : ℝ) * w ≤ t := (le_div_iff₀ hw).mp h₁
  have h₄ : t < ((⌊t / w⌋ : ℝ) + 1) * w := (div_lt_iff₀ hw).mp h₂
  constructor <;> push_cast <;> nlinarith

/-- Distinct intervals of the same parity in the grid are disjoint. -/
theorem real_interval_grid_disjoint {w : ℝ} (hw : 0 < w) {j l : ℤ}
    (hp : j % 2 = l % 2) {t : ℝ}
    (hj : t ∈ Ioo ((j : ℝ) * w) (((j : ℝ) + 2) * w))
    (hl : t ∈ Ioo ((l : ℝ) * w) (((l : ℝ) + 2) * w)) : j = l := by
  have h₁ : (j : ℝ) < (l : ℝ) + 2 := (mul_lt_mul_iff_left₀ hw).mp (hj.1.trans hl.2)
  have h₂ : (l : ℝ) < (j : ℝ) + 2 := (mul_lt_mul_iff_left₀ hw).mp (hl.1.trans hj.2)
  have h₃ : j < l + 2 := by exact_mod_cast h₁
  have h₄ : l < j + 2 := by exact_mod_cast h₂
  omega

/-- **Genus from real fibers.** A continuous even real-valued map on a compact Hausdorff
space whose fibers have genus at most `k` has domain of genus at most `2 * k`. -/
theorem genusLE_of_real_fibers [CompactSpace X] [T2Space X] [ContinuousConstSMul ℤˣ X]
    (f : C(X, ℝ)) (he : ∀ x, f ((-1 : ℤˣ) • x) = f x) {k : ℕ}
    (hf : ∀ y, GenusLE (evenFiber f he y) k) : GenusLE X (2 * k) := by
  classical
  choose U g hU hyU hgo hgn using fun y => exists_coordinates_near_fiber f he y (hf y)
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_range f.continuous) hU (fun y _ => mem_iUnion.mpr ⟨y, hyU y⟩)
  let w := δ / 3
  have hw : 0 < w := by dsimp [w]; positivity
  let J : ℤ → Set ℝ := fun j => Ioo ((j : ℝ) * w) (((j : ℝ) + 2) * w)
  have hlocal (j : ℤ) : ∃ v : Fin k → C(X, ℝ),
      (∀ i x, v i ((-1 : ℤˣ) • x) = -v i x) ∧
      ∀ x, f x ∈ J j → ∃ i, v i x ≠ 0 := by
    by_cases hj : ∃ x, f x ∈ J j
    · obtain ⟨x, hx⟩ := hj
      obtain ⟨y, hy⟩ := hLeb (f x) ⟨x, rfl⟩
      refine ⟨g y, hgo y, fun z hz => hgn y z (hy ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change (j : ℝ) * w < f x ∧ f x < ((j : ℝ) + 2) * w at hx
      change (j : ℝ) * w < f z ∧ f z < ((j : ℝ) + 2) * w at hz
      have hwd : 3 * w = δ := by dsimp [w]; ring
      constructor <;> nlinarith [hx.1, hx.2, hz.1, hz.2]
    · exact ⟨fun _ => 0, by simp, fun x hx => (hj ⟨x, hx⟩).elim⟩
  choose v hvo hvn using hlocal
  let Sl : Fin 2 × Fin k → Set X := fun p =>
    ⋃ (j : ℤ) (_ : j % 2 = (p.1.val : ℤ)), {x | f x ∈ J j ∧ 0 < v j p.2 x}
  have hSl (p : Fin 2 × Fin k) : IsOpen (Sl p) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      (isOpen_Ioo.preimage f.continuous).inter (isOpen_lt continuous_const (v j p.2).continuous)
  let e : Fin 2 × Fin k ≃ Fin (2 * k) := finProdFinEquiv
  refine ⟨fun i => Sl (e.symm i), fun i => hSl _, fun i x hx hnx => ?_, fun x => ?_⟩
  · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨l, hl, hnx⟩ := mem_iUnion₂.mp hnx
    have hxl : f x ∈ J l := by simpa only [he] using hnx.1
    have hjl : j = l := real_interval_grid_disjoint hw (hj.trans hl.symm) hx.1 hxl
    subst l
    have hpos := hnx.2
    rw [hvo] at hpos
    linarith [hx.2]
  · obtain ⟨j, hj⟩ := real_interval_grid_cover hw (f x)
    obtain ⟨i, hi⟩ := hvn j x hj
    have hp0 := Int.emod_nonneg j (by norm_num : (2 : ℤ) ≠ 0)
    have hp2 := Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 2)
    let c : Fin 2 := ⟨(j % 2).toNat, by omega⟩
    have hc : j % 2 = (c.val : ℤ) := by dsimp [c]; omega
    refine ⟨e (c, i), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rcases hi.lt_or_gt with hi | hi
    · right
      refine mem_iUnion₂.mpr ⟨j, hc, ?_, ?_⟩
      · simpa only [he] using hj
      · rw [hvo]; linarith
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, hc, hj, hi⟩)

/-- The zero set of an odd scalar function, as an invariant subspace. -/
def oddZeroSet (f : C(X, ℝ)) (ho : ∀ x, f ((-1 : ℤˣ) • x) = -f x) :
    SubMulAction ℤˣ X where
  carrier := {x | f x = 0}
  smul_mem' := by
    intro g x hx
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa using hx
    · change f ((-1 : ℤˣ) • x) = 0
      rw [ho, hx, neg_zero]

@[simp] theorem mem_oddZeroSet (f : C(X, ℝ)) (ho : ∀ x, f ((-1 : ℤˣ) • x) = -f x)
    (x : X) : x ∈ oddZeroSet f ho ↔ f x = 0 := Iff.rfl

theorem isClosed_oddZeroSet (f : C(X, ℝ)) (ho : ∀ x, f ((-1 : ℤˣ) • x) = -f x) :
    IsClosed ((oddZeroSet f ho : SubMulAction ℤˣ X) : Set X) :=
  isClosed_eq f.continuous continuous_const

/-- Removing the zero set of one odd scalar function costs at most one in genus. -/
theorem genusLE_of_odd_zeroSet [CompactSpace X] [T2Space X] [ContinuousConstSMul ℤˣ X]
    (f : C(X, ℝ)) (ho : ∀ x, f ((-1 : ℤˣ) • x) = -f x) {k : ℕ}
    (hg : GenusLE (oddZeroSet f ho) k) : GenusLE X (k + 1) := by
  let A := oddZeroSet f ho
  have hA : IsClosed (A : Set X) := isClosed_oddZeroSet f ho
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  obtain ⟨v, hvo, hvn⟩ := genusLE_iff_oddCoordinates.mp hg
  choose g hgo hgv using fun i => exists_odd_extension A hA (v i) (hvo i)
  apply OddCoordinates.genusLE
  refine ⟨Fin.cons f g, ?_, fun x => ?_⟩
  · intro i
    refine Fin.cases ho (fun j => hgo j) i
  · by_cases hx : f x = 0
    · obtain ⟨i, hi⟩ := hvn ⟨x, hx⟩
      exact ⟨i.succ, by simpa only [Fin.cons_succ, hgv i ⟨x, hx⟩] using hi⟩
    · exact ⟨0, hx⟩

end TopComb.Z2
