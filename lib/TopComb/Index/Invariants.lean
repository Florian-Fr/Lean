module

public import TopComb.Index.Connectivity
public import TopComb.Index.OrbitCover
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Data.ENat.Lattice

@[expose] public section

/-!
# The ℤ/2-index and coindex of a `ℤˣ`-space

A ℤ/2-space is a topological space with an action of the integer units `ℤˣ`, the nontrivial unit
acting as an involution; it is free when the action is (`IsCancelSMul ℤˣ X`). For such a space:

* `Z2.IndexLE X d` (`ind X ≤ d`): an equivariant map to the antipodal `d`-sphere. It is
  `IndexLE` (`Index/Basic.lean`) for the involution `x ↦ (-1 : ℤˣ) • x`.
* `Z2.CoindexGE X d` (`coind X ≥ d`): an equivariant map from the antipodal `d`-sphere; it is
  `CoindexGE` (`Index/Sphere.lean`) for the same involution.
* `Z2.ind X`, `Z2.coind X : WithBot ℕ∞`, the least `d` with `Z2.IndexLE X d` (`⊤` if there is
  none) and the largest `d` with `Z2.CoindexGE X d`; the empty space has index and coindex `⊥`,
  which stands for `-1`. The predicates determine them: `Z2.ind_le_iff`, `Z2.le_coind_iff`.
* `Z2.ofInvolution τ hi`: an involution `τ` as an action of `ℤˣ`, with the bridges
  `Z2.indexLE_ofInvolution_iff`, `Z2.coindexGE_ofInvolution_iff` to the involution forms, and
  `Z2.ofInvolution_eq_signs` to `OrbitCover.signs`.

Also, for an involution `τ`: `IndexLE.mono` (monotonicity in the dimension), `IndexLE.of_isEmpty`,
`CoindexGE.nonempty`, and Borsuk–Ulam in the form `CoindexGE.le_of_indexLE`.
-/

noncomputable section
open Set Topology
namespace TopComb

open Examples

section Involution

variable {X : Type*} [TopologicalSpace X]

/-- An index bound persists in higher dimensions: compose with an isometric linear embedding
`ℝ^{d+1} → ℝ^{e+1}`. -/
theorem IndexLE.mono {τ : X → X} {d e : ℕ} (h : IndexLE τ d) (hde : d ≤ e) : IndexLE τ e := by
  obtain ⟨u, hu, ho⟩ := h
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (d+1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (e+1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hde)
  refine ⟨⟨fun x => L (u x), L.continuous.comp u.continuous⟩, fun x => ?_, fun x => ?_⟩
  · simpa using hu x
  · simp [ho]

/-- The empty space has every index bound. -/
theorem IndexLE.of_isEmpty [IsEmpty X] (τ : X → X) (d : ℕ) : IndexLE τ d :=
  ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim, isEmptyElim⟩

/-- A space with a coindex bound is nonempty. -/
theorem CoindexGE.nonempty {τ : X → X} {d : ℕ} (h : CoindexGE τ d) : Nonempty X :=
  (sphere_nonempty d).map h.choose

/-- **Borsuk–Ulam** for an involution: `coind ≤ ind`. An equivariant map `S^m → X` followed by
an equivariant map `X → S^n` forces `m ≤ n` (`sphere_obstruction`). -/
theorem CoindexGE.le_of_indexLE {τ : X → X} {m n : ℕ} (h₁ : CoindexGE τ m) (h₂ : IndexLE τ n) :
    m ≤ n := by
  obtain ⟨f, hf⟩ := h₁
  exact sphere_obstruction (h₂.pullback f hf)

/-- The real-valued index `index τ` is at most `d` exactly when there is an equivariant map to
`S^d`. -/
theorem index_le_iff_indexLE {τ : X → X} {d : ℕ} :
    index τ ≤ ((d : ℝ) : WithTop ℝ) ↔ IndexLE τ d := by
  classical
  refine ⟨fun h => ?_, fun h => h.index_le le_rfl⟩
  by_cases hx : Nonempty X
  · by_cases he : ∃ k, IndexLE τ k
    · rw [index, ite_eq_left hx, dite_eq_left he, WithTop.coe_le_coe, Nat.cast_le] at h
      exact (Nat.find_spec he).mono h
    · rw [index, ite_eq_left hx, dite_eq_right he] at h
      exact (WithTop.coe_ne_top (top_le_iff.mp h)).elim
  · have : IsEmpty X := not_nonempty_iff.mp hx
    exact IndexLE.of_isEmpty τ d

end Involution

namespace Z2

variable {X : Type*}

/-! ### The action of `ℤˣ` -/

section Action

variable [MulAction ℤˣ X]

/-- The nontrivial unit acts as an involution. -/
theorem neg_one_smul_neg_one_smul (x : X) : (-1 : ℤˣ) • (-1 : ℤˣ) • x = x := by
  rw [smul_smul, show (-1 : ℤˣ) * -1 = 1 by decide, one_smul]

theorem involutive_neg_one_smul : Function.Involutive (fun x : X => (-1 : ℤˣ) • x) :=
  neg_one_smul_neg_one_smul

/-- The involution `x ↦ (-1 : ℤˣ) • x` as a continuous map. -/
def negOne [TopologicalSpace X] [ContinuousConstSMul ℤˣ X] : C(X, X) :=
  ⟨fun x => (-1 : ℤˣ) • x, continuous_const_smul _⟩

@[simp] theorem negOne_apply [TopologicalSpace X] [ContinuousConstSMul ℤˣ X] (x : X) :
    negOne x = (-1 : ℤˣ) • x := rfl

/-- On a free ℤ/2-space the involution has no fixed points. -/
theorem neg_one_smul_ne [IsCancelSMul ℤˣ X] (x : X) : (-1 : ℤˣ) • x ≠ x := fun h =>
  absurd (IsCancelSMul.eq_one_of_smul h) (by decide)

/-- An action of `ℤˣ` whose involution has no fixed points is free. -/
theorem isCancelSMul_of_ne (h : ∀ x : X, (-1 : ℤˣ) • x ≠ x) : IsCancelSMul ℤˣ X :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x hg => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · exact (h x hg).elim

theorem smul_eq_or (g : ℤˣ) (x : X) : g • x = x ∨ g • x = (-1 : ℤˣ) • x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact Or.inl (one_smul _ x)
  · exact Or.inr rfl

end Action

/-! ### Involutions as actions -/

section Involution

/-- An involution as an action of the integer units: `1` acts trivially, `-1` by `τ`. -/
@[instance_reducible] def ofInvolution {X : Type*} (τ : X → X) (hi : Function.Involutive τ) :
    MulAction ℤˣ X where
  smul g e := if g = 1 then e else τ e
  one_smul _ := rfl
  mul_smul := by
    intro g h e
    let f (a : ℤˣ) (x : X) := if a = 1 then x else τ x
    change f (g * h) e = f g (f h e)
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp [f, hi e]

variable {τ : X → X} (hi : Function.Involutive τ)

theorem ofInvolution_neg_one_smul (x : X) :
    letI := ofInvolution τ hi
    (-1 : ℤˣ) • x = τ x :=
  ite_eq_right (by decide)

theorem ofInvolution_neg_one_smul_eq :
    letI := ofInvolution τ hi
    (fun x : X => (-1 : ℤˣ) • x) = τ :=
  funext (ofInvolution_neg_one_smul hi)

/-- The action is the one `OrbitCover.signs` uses for the orbit cover of an involution. -/
theorem ofInvolution_eq_signs {E : Type} {τ : E → E} (hi : Function.Involutive τ) :
    ofInvolution τ hi = OrbitCover.signs τ hi := rfl

theorem continuousConstSMul_ofInvolution [TopologicalSpace X] (hc : Continuous τ) :
    letI := ofInvolution τ hi
    ContinuousConstSMul ℤˣ X := by
  let := ofInvolution τ hi
  refine ⟨fun g => ?_⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact continuous_id
  · simpa only [ofInvolution_neg_one_smul_eq hi] using hc

theorem isCancelSMul_ofInvolution (hf : ∀ x, τ x ≠ x) :
    letI := ofInvolution τ hi
    IsCancelSMul ℤˣ X := by
  let := ofInvolution τ hi
  exact isCancelSMul_of_ne fun x => by rw [ofInvolution_neg_one_smul hi]; exact hf x

end Involution

/-! ### The predicates -/

variable (X) [TopologicalSpace X] [MulAction ℤˣ X]

/-- `ind X ≤ d`: there is a continuous map `X → S^d` taking the action of `-1` to the antipodal
map. -/
abbrev IndexLE (d : ℕ) : Prop := TopComb.IndexLE (fun x : X => (-1 : ℤˣ) • x) d

/-- `coind X ≥ d`: there is a continuous map `S^d → X` taking the antipodal map to the action of
`-1`. -/
abbrev CoindexGE (d : ℕ) : Prop := TopComb.CoindexGE (fun x : X => (-1 : ℤˣ) • x) d

variable {X}

omit [MulAction ℤˣ X] in
theorem indexLE_ofInvolution_iff {τ : X → X} (hi : Function.Involutive τ) {d : ℕ} :
    letI := ofInvolution τ hi
    IndexLE X d ↔ TopComb.IndexLE τ d := by
  let := ofInvolution τ hi
  rw [IndexLE, ofInvolution_neg_one_smul_eq hi]

omit [MulAction ℤˣ X] in
theorem coindexGE_ofInvolution_iff {τ : X → X} (hi : Function.Involutive τ) {d : ℕ} :
    letI := ofInvolution τ hi
    CoindexGE X d ↔ TopComb.CoindexGE τ d := by
  let := ofInvolution τ hi
  rw [CoindexGE, ofInvolution_neg_one_smul_eq hi]

theorem IndexLE.mono {d e : ℕ} (h : IndexLE X d) (hde : d ≤ e) : IndexLE X e :=
  TopComb.IndexLE.mono h hde

theorem CoindexGE.mono {d e : ℕ} (h : CoindexGE X d) (hed : e ≤ d) : CoindexGE X e :=
  TopComb.CoindexGE.of_le h hed

theorem indexLE_of_isEmpty [IsEmpty X] (d : ℕ) : IndexLE X d := TopComb.IndexLE.of_isEmpty _ d

theorem CoindexGE.nonempty {d : ℕ} (h : CoindexGE X d) : Nonempty X := TopComb.CoindexGE.nonempty h

/-- Every nonempty ℤ/2-space has coindex at least `0`: send the two points of `S^0` to a point and
its image under `-1`. -/
theorem coindexGE_zero [ContinuousConstSMul ℤˣ X] [Nonempty X] : CoindexGE X 0 :=
  ConnectedCover.coindex_zero (τ := negOne) involutive_neg_one_smul (Classical.arbitrary X)

theorem coindexGE_zero_iff [ContinuousConstSMul ℤˣ X] : CoindexGE X 0 ↔ Nonempty X :=
  ⟨CoindexGE.nonempty, fun _ => coindexGE_zero⟩

/-! ### The numbers -/

@[simp] theorem natCast_ne_top (d : ℕ) : (d : WithBot ℕ∞) ≠ ⊤ := fun h =>
  ENat.natCast_ne_top d (WithBot.coe_eq_top.mp h)

@[simp] theorem natCast_ne_bot (d : ℕ) : (d : WithBot ℕ∞) ≠ ⊥ := WithBot.coe_ne_bot

/-- An element of `WithBot ℕ∞` is determined by the natural numbers below it. -/
theorem le_of_forall_natCast_le {a b : WithBot ℕ∞} (h : ∀ n : ℕ, (n : WithBot ℕ∞) ≤ a → n ≤ b) :
    a ≤ b := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact (ENat.WithBot.eq_top_iff_forall_ge.mpr fun n => h n le_top).ge
    | coe n => exact h n le_rfl

/-- An element of `WithBot ℕ∞` other than `⊥` is determined by the natural numbers above it. -/
theorem le_of_forall_le_natCast {a b : WithBot ℕ∞} (hb : b ≠ ⊥)
    (h : ∀ n : ℕ, b ≤ n → a ≤ n) : a ≤ b := by
  induction b using WithBot.recBotCoe with
  | bot => exact (hb rfl).elim
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => exact le_top
    | coe n => exact h n le_rfl

open Classical in
/-- The ℤ/2-index: the least `d` with `ind X ≤ d`, `⊤` if there is none, and `⊥` (standing for
`-1`) for the empty space. -/
def ind (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X] : WithBot ℕ∞ :=
  if IsEmpty X then ⊥ else if h : ∃ d, IndexLE X d then (Nat.find h : WithBot ℕ∞) else ⊤

open Classical in
/-- The ℤ/2-coindex: the largest `d` with `coind X ≥ d`, `⊤` if every `d` qualifies, and `⊥`
(standing for `-1`) for the empty space. -/
def coind (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X] : WithBot ℕ∞ :=
  if IsEmpty X then ⊥ else if h : ∃ d, ¬ CoindexGE X d then ((Nat.find h - 1 : ℕ) : WithBot ℕ∞)
    else ⊤

theorem ind_eq_bot_iff : ind X = ⊥ ↔ IsEmpty X := by
  classical
  unfold ind
  split_ifs with h₁ h₂ <;> simp [h₁]

theorem ind_le_iff {d : ℕ} : ind X ≤ d ↔ IndexLE X d := by
  classical
  unfold ind
  split_ifs with h₁ h₂
  · exact ⟨fun _ => indexLE_of_isEmpty d, fun _ => bot_le⟩
  · rw [Nat.cast_le]
    exact ⟨fun h => (Nat.find_spec h₂).mono h, fun h => Nat.find_min' h₂ h⟩
  · exact ⟨fun h => (natCast_ne_top d (top_le_iff.mp h)).elim, fun h => (h₂ ⟨d, h⟩).elim⟩

theorem natCast_le_ind_iff {d : ℕ} :
    (d : WithBot ℕ∞) ≤ ind X ↔ Nonempty X ∧ ∀ k < d, ¬ IndexLE X k := by
  classical
  unfold ind
  split_ifs with h₁ h₂
  · exact ⟨fun h => (natCast_ne_bot d (le_bot_iff.mp h)).elim,
      fun h => (not_isEmpty_iff.mpr h.1 h₁).elim⟩
  · rw [Nat.cast_le, Nat.le_find_iff]
    exact ⟨fun h => ⟨not_isEmpty_iff.mp h₁, h⟩, fun h => h.2⟩
  · exact ⟨fun _ => ⟨not_isEmpty_iff.mp h₁, fun k _ hk => h₂ ⟨k, hk⟩⟩, fun _ => le_top⟩

theorem lt_ind_iff {d : ℕ} : (d : WithBot ℕ∞) < ind X ↔ ¬ IndexLE X d := by
  rw [← ind_le_iff, not_le]

theorem ind_eq_top_iff : ind X = ⊤ ↔ Nonempty X ∧ ∀ d, ¬ IndexLE X d := by
  classical
  unfold ind
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp only [natCast_ne_top, false_iff, not_and, not_forall, not_not]
    exact fun _ => h₂
  · exact ⟨fun _ => ⟨not_isEmpty_iff.mp h₁, not_exists.mp h₂⟩, fun _ => rfl⟩

theorem coind_eq_bot_iff : coind X = ⊥ ↔ IsEmpty X := by
  classical
  unfold coind
  split_ifs with h₁ h₂ <;> simp [h₁]

/-- A coindex bound bounds the numerical coindex (no continuity of the action needed). -/
theorem CoindexGE.le_coind {d : ℕ} (h : CoindexGE X d) : (d : WithBot ℕ∞) ≤ coind X := by
  classical
  unfold coind
  split_ifs with h₁ h₂
  · exact (not_isEmpty_iff.mpr h.nonempty h₁).elim
  · rw [Nat.cast_le]
    by_contra hd
    exact Nat.find_spec h₂ (h.mono (by omega))
  · exact le_top

variable [ContinuousConstSMul ℤˣ X]

theorem le_coind_iff {d : ℕ} : (d : WithBot ℕ∞) ≤ coind X ↔ CoindexGE X d := by
  classical
  unfold coind
  split_ifs with h₁ h₂
  · refine ⟨fun h => (natCast_ne_bot d (le_bot_iff.mp h)).elim, fun h => ?_⟩
    exact (not_isEmpty_iff.mpr h.nonempty h₁).elim
  · have : Nonempty X := not_isEmpty_iff.mp h₁
    have h0 : Nat.find h₂ ≠ 0 := fun he => Nat.find_spec h₂ (he ▸ coindexGE_zero)
    rw [Nat.cast_le]
    constructor
    · intro h
      exact not_not.mp (Nat.find_min h₂ (by omega))
    · intro h
      by_contra hd
      exact Nat.find_spec h₂ (h.mono (by omega))
  · exact ⟨fun _ => not_not.mp (not_exists.mp h₂ d), fun _ => le_top⟩

theorem coind_lt_iff {d : ℕ} : coind X < d ↔ ¬ CoindexGE X d := by
  rw [← le_coind_iff, not_le]

theorem coind_eq_top_iff : coind X = ⊤ ↔ ∀ d, CoindexGE X d := by
  rw [ENat.WithBot.eq_top_iff_forall_ge]
  exact forall_congr' fun d => le_coind_iff

end Z2

end TopComb
