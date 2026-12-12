module

public import TopComb.Index.Invariants
public import TopComb.Cohomology.DoubleCover.HeightIndex
public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.Powers
public import Mathlib.Order.SuccPred.ENat

@[expose] public section

/-!
# The Stiefel–Whitney height of a free ℤ/2-space

For a ℤ/2-space `X` (in `Type`), `Z2.orbitMap X : X → X/ℤ₂` is the quotient by the action; it is a
principal `ℤˣ`-cover when `X` is Hausdorff and the action is free and continuous
(`Z2.isQuotientCoveringMap_orbitMap`). With `w = w₁` its characteristic class in `H¹(X/ℤ₂; 𝔽₂)`
(`Height.DoubleCover.w₁`; `Height.power w j` is `w^{j+1}`):

* `Z2.HeightGE X d` (`ht X ≥ d`): `X` is nonempty and `w^d ≠ 0` (`w^0 = 1`);
* `Z2.HeightLE X d` (`ht X ≤ d`): `w^{d+1} = 0`;
* `Z2.ht X : WithBot ℕ∞`, the largest `d` with `w^d ≠ 0`, `⊥` (standing for `-1`) for the empty
  space; `Z2.le_ht_iff`, `Z2.ht_le_iff`.

Both predicates are stated through the orbit cover, so they need no choice of a cover; any principal
`ℤˣ`-cover of `X` gives the same answers (`Z2.heightGE_iff_of_cover`, `Z2.heightLE_iff_of_cover`),
for example the orbit cover `OrbitCover.principal` of a free involution
(`Z2.heightGE_ofInvolution_iff`). The index bounds the height (`Z2.IndexLE.heightLE`, from
`Height.DoubleCover.power_zero_of_index`).
-/

noncomputable section
open Set Topology
namespace TopComb.Z2

open Height Height.DoubleCover

/-! ### The orbit cover -/

section Orbits

variable (X : Type*) [TopologicalSpace X] [MulAction ℤˣ X]

/-- The orbit space `X/ℤ₂` of the action. -/
abbrev Orbits := MulAction.orbitRel.Quotient ℤˣ X

/-- The quotient map `X → X/ℤ₂`. -/
def orbitMap : C(X, Orbits X) := ⟨Quotient.mk _, continuous_quot_mk⟩

variable {X}

@[simp] theorem orbitMap_apply (x : X) : orbitMap X x = Quotient.mk _ x := rfl

theorem orbitMap_smul (g : ℤˣ) (x : X) : orbitMap X (g • x) = orbitMap X x :=
  Quotient.sound ⟨g, rfl⟩

/-- The orbit map is a principal cover as soon as some map is: the conditions on the action in
`IsQuotientCoveringMap` do not involve the map. -/
theorem isQuotientCoveringMap_orbitMap_of {B : Type*} [TopologicalSpace B] {q : X → B}
    (hq : IsQuotientCoveringMap q ℤˣ) : IsQuotientCoveringMap (orbitMap X) ℤˣ where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := hq.continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint := hq.disjoint

/-- The orbit map of a free continuous action on a Hausdorff space is a principal `ℤˣ`-cover. -/
theorem isQuotientCoveringMap_orbitMap [T2Space X] [ContinuousConstSMul ℤˣ X]
    [IsCancelSMul ℤˣ X] : IsQuotientCoveringMap (orbitMap X) ℤˣ where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint x := by
    obtain ⟨U, W, hU, hW, hx, ht, dis⟩ := t2_separation (neg_one_smul_ne x).symm
    refine ⟨U ∩ (fun y => (-1 : ℤˣ) • y) ⁻¹' W,
      (hU.inter (hW.preimage (continuous_const_smul _))).mem_nhds ⟨hx, ht⟩, fun g h => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := h
      exact (disjoint_left.mp dis hz.1 hy.2).elim

end Orbits

/-! ### Comparing principal covers -/

section Compare

variable {X B B' : Type} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace B]
  [TopologicalSpace B']

/-- `w₁` vanishes on the total space of its cover. -/
theorem pull_w₁_eq_zero {p : C(X, B)} (hp : IsQuotientCoveringMap p ℤˣ) :
    TopCat.singularCohomologyMap (TopCat.ofHom p) 1 (w₁ hp) = 0 :=
  pull_class_zero hp (chosenLabel hp)

/-- A power of `w₁` vanishes for one principal `ℤˣ`-cover of `X` if it vanishes for another: the
second base maps to the first compatibly with the covers, and `w₁` is natural. -/
theorem power_w₁_eq_zero_of_cover {p : C(X, B)} (hp : IsQuotientCoveringMap p ℤˣ) {q : C(X, B')}
    (hq : IsQuotientCoveringMap q ℤˣ) {j : ℕ} (h : power (w₁ hq) j = 0) :
    power (w₁ hp) j = 0 := by
  have hf : Function.FactorsThrough q p := fun x y hxy =>
    hq.apply_eq_iff_mem_orbit.mpr (hp.apply_eq_iff_mem_orbit.mp hxy)
  let g : C(B, B') := hp.toIsQuotientMap.lift q hf
  have comm (e : X) : q e = g (p e) :=
    (DFunLike.congr_fun (hp.toIsQuotientMap.lift_comp q hf) e).symm
  have pull := w₁_natural hp hq (ContinuousMap.id X) g comm (fun _ => rfl)
  change Postnikov.pull g Height.R 1 (w₁ hq) = w₁ hp at pull
  rw [← pull, ← Geometry.height_map, h, map_zero]

theorem power_w₁_eq_zero_iff_of_cover {p : C(X, B)} (hp : IsQuotientCoveringMap p ℤˣ)
    {q : C(X, B')} (hq : IsQuotientCoveringMap q ℤˣ) (j : ℕ) :
    power (w₁ hp) j = 0 ↔ power (w₁ hq) j = 0 :=
  ⟨power_w₁_eq_zero_of_cover hq hp, power_w₁_eq_zero_of_cover hp hq⟩

end Compare

/-! ### The predicates -/

variable (X : Type) [TopologicalSpace X] [MulAction ℤˣ X]

/-- `ht X ≥ d`: the orbit map is a principal `ℤˣ`-cover, `X` is nonempty, and
`w₁^d ≠ 0` in `H^d(X/ℤ₂; 𝔽₂)` (`Height.power w j = w^{j+1}`). -/
def HeightGE (d : ℕ) : Prop :=
  ∃ hp : IsQuotientCoveringMap (orbitMap X) ℤˣ, Nonempty X ∧ ∀ j < d, power (w₁ hp) j ≠ 0

/-- `ht X ≤ d`: `w₁^{d+1} = 0` in `H^{d+1}(X/ℤ₂; 𝔽₂)` (for the orbit cover, when it is a principal
`ℤˣ`-cover). -/
def HeightLE (d : ℕ) : Prop :=
  ∀ hp : IsQuotientCoveringMap (orbitMap X) ℤˣ, power (w₁ hp) d = 0

variable {X}

theorem HeightGE.nonempty {d : ℕ} (h : HeightGE X d) : Nonempty X := h.2.1

theorem HeightGE.isQuotientCoveringMap {d : ℕ} (h : HeightGE X d) :
    IsQuotientCoveringMap (orbitMap X) ℤˣ := h.1

theorem HeightGE.mono {d k : ℕ} (h : HeightGE X d) (hk : k ≤ d) : HeightGE X k :=
  ⟨h.1, h.2.1, fun j hj => h.2.2 j (by omega)⟩

/-- **The height through any principal cover.** For a principal `ℤˣ`-cover `q : X → B` (any cover
whose fibers are the orbits), `ht X ≥ d` iff `X` is nonempty and `w₁(q)^d ≠ 0`. -/
theorem heightGE_iff_of_cover {B : Type} [TopologicalSpace B] {q : C(X, B)}
    (hq : IsQuotientCoveringMap q ℤˣ) {d : ℕ} :
    HeightGE X d ↔ Nonempty X ∧ ∀ j < d, power (w₁ hq) j ≠ 0 := by
  constructor
  · rintro ⟨hp, hn, h⟩
    exact ⟨hn, fun j hj hz => h j hj (power_w₁_eq_zero_of_cover hp hq hz)⟩
  · rintro ⟨hn, h⟩
    let hp := isQuotientCoveringMap_orbitMap_of hq
    exact ⟨hp, hn, fun j hj hz => h j hj (power_w₁_eq_zero_of_cover hq hp hz)⟩

/-- `ht X ≤ d` iff `w₁(q)^{d+1} = 0` for any principal `ℤˣ`-cover `q : X → B`. -/
theorem heightLE_iff_of_cover {B : Type} [TopologicalSpace B] {q : C(X, B)}
    (hq : IsQuotientCoveringMap q ℤˣ) {d : ℕ} : HeightLE X d ↔ power (w₁ hq) d = 0 :=
  ⟨fun h => power_w₁_eq_zero_of_cover hq _ (h (isQuotientCoveringMap_orbitMap_of hq)),
    fun h hp => power_w₁_eq_zero_of_cover hp hq h⟩

/-- **Index bounds height.** An equivariant map to `S^d` gives `w₁^{d+1} = 0`
(`Height.DoubleCover.power_zero_of_index`). -/
theorem IndexLE.heightLE {d : ℕ} (h : IndexLE X d) : HeightLE X d := fun hp =>
  power_zero_of_index hp _ (pull_w₁_eq_zero hp) h (Nat.lt_succ_self d)

theorem heightLE_of_isEmpty [IsEmpty X] (d : ℕ) : HeightLE X d :=
  (indexLE_of_isEmpty d).heightLE

theorem HeightGE.not_heightLE {d : ℕ} (h : HeightGE X (d + 1)) : ¬ HeightLE X d :=
  fun h' => h.2.2 d (Nat.lt_succ_self d) (h' h.1)

/-- Heights bounded above and below: `ht X ≥ m` and `ht X ≤ n` give `m ≤ n`. -/
theorem HeightGE.le_of_heightLE {m n : ℕ} (h₁ : HeightGE X m) (h₂ : HeightLE X n) : m ≤ n := by
  by_contra! hmn
  exact (h₁.mono (show n + 1 ≤ m by omega)).not_heightLE h₂

/-- `ht X ≤ d` is the negation of `ht X ≥ d + 1`. -/
theorem heightLE_iff_not_heightGE {d : ℕ} : HeightLE X d ↔ ¬ HeightGE X (d + 1) := by
  refine ⟨fun h h' => h'.not_heightLE h, fun h hp => ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact heightLE_of_isEmpty d hp
  · simp only [HeightGE, not_exists, not_and, not_forall, not_not] at h
    obtain ⟨j, hj, hz⟩ := h hp hX
    exact Height.persist _ hz (by omega)

variable [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]

theorem heightGE_zero_iff : HeightGE X 0 ↔ Nonempty X :=
  ⟨HeightGE.nonempty, fun h =>
    ⟨isQuotientCoveringMap_orbitMap, h, fun _ hj => absurd hj (by omega)⟩⟩

/-! ### The number -/

open Classical in
/-- The Stiefel–Whitney height (cohomological index): the largest `d` with `ht X ≥ d`, `⊤` if every
`d` qualifies, and `⊥` (standing for `-1`) for the empty space. -/
def ht (X : Type) [TopologicalSpace X] [MulAction ℤˣ X] : WithBot ℕ∞ :=
  if IsEmpty X then ⊥ else if h : ∃ d, ¬ HeightGE X d then ((Nat.find h - 1 : ℕ) : WithBot ℕ∞)
    else ⊤

omit [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] in
theorem ht_eq_bot_iff : ht X = ⊥ ↔ IsEmpty X := by
  classical
  unfold ht
  split_ifs with h₁ h₂ <;> simp [h₁]

omit [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] in
/-- A height bound bounds the numerical height (no assumption on the action needed). -/
theorem HeightGE.le_ht {d : ℕ} (h : HeightGE X d) : (d : WithBot ℕ∞) ≤ ht X := by
  classical
  unfold ht
  split_ifs with h₁ h₂
  · exact (not_isEmpty_iff.mpr h.nonempty h₁).elim
  · rw [Nat.cast_le]
    by_contra hd
    exact Nat.find_spec h₂ (h.mono (by omega))
  · exact le_top

theorem le_ht_iff {d : ℕ} : (d : WithBot ℕ∞) ≤ ht X ↔ HeightGE X d := by
  classical
  unfold ht
  split_ifs with h₁ h₂
  · refine ⟨fun h => (natCast_ne_bot d (le_bot_iff.mp h)).elim, fun h => ?_⟩
    exact (not_isEmpty_iff.mpr h.nonempty h₁).elim
  · have : Nonempty X := not_isEmpty_iff.mp h₁
    have h0 : Nat.find h₂ ≠ 0 := fun he => Nat.find_spec h₂ (he ▸ heightGE_zero_iff.mpr this)
    rw [Nat.cast_le]
    constructor
    · intro h
      exact not_not.mp (Nat.find_min h₂ (by omega))
    · intro h
      by_contra hd
      exact Nat.find_spec h₂ (h.mono (by omega))
  · exact ⟨fun _ => not_not.mp (not_exists.mp h₂ d), fun _ => le_top⟩

theorem ht_lt_iff {d : ℕ} : ht X < d ↔ ¬ HeightGE X d := by
  rw [← le_ht_iff, not_le]

theorem ht_le_iff {d : ℕ} : ht X ≤ d ↔ HeightLE X d := by
  rw [heightLE_iff_not_heightGE, ← ht_lt_iff, Nat.cast_add, Nat.cast_one,
    ENat.WithBot.lt_add_one_iff]

theorem ht_eq_top_iff : ht X = ⊤ ↔ ∀ d, HeightGE X d := by
  rw [ENat.WithBot.eq_top_iff_forall_ge]
  exact forall_congr' fun d => le_ht_iff

end TopComb.Z2

/-! ### Free involutions -/

namespace TopComb.Z2

open Height Height.DoubleCover

variable {E : Type} [TopologicalSpace E] [T2Space E]

/-- For a free involution `τ` of a Hausdorff space, regarded as an action (`ofInvolution`), the
height is computed by the orbit cover `OrbitCover.principal` of `τ`. -/
theorem heightGE_ofInvolution_iff (τ : C(E, E)) (hi : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) {d : ℕ} :
    letI := ofInvolution τ hi
    HeightGE E d ↔ Nonempty E ∧ ∀ j < d, power (w₁ (OrbitCover.principal τ hi hf)) j ≠ 0 := by
  let := ofInvolution τ hi
  exact heightGE_iff_of_cover (OrbitCover.principal τ hi hf)

theorem heightLE_ofInvolution_iff (τ : C(E, E)) (hi : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) {d : ℕ} :
    letI := ofInvolution τ hi
    HeightLE E d ↔ power (w₁ (OrbitCover.principal τ hi hf)) d = 0 := by
  let := ofInvolution τ hi
  exact heightLE_iff_of_cover (OrbitCover.principal τ hi hf)

end TopComb.Z2
