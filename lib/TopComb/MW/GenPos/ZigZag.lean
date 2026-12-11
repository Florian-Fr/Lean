module

public import TopComb.MW.GenPos.PushOff

@[expose] public section

/-!
# Zig-zag strips: PL maps on a triangulated strip (for `PushOffStmt 1`)

A *zig-zag strip* is a triangulation of a region of the plane `ℝ × ℝ` between the lines `t = 0` and
`t = 1` by triangles that each have two vertices on one line and one on the other. It is given by
its *cross-edges* `ℓ = 0, 1, …, L`: the segment from `(b ℓ, 0)` to `(c ℓ, 1)`. Consecutive
cross-edges share one endpoint, and the other endpoint moves to the right
(`TopComb.MW.ZigZag.Data.Step`). The triangle `tri ℓ` lies between the cross-edges `ℓ` and `ℓ + 1`.

Values `f ℓ` at `(b ℓ, 0)` and `g ℓ` at `(c ℓ, 1)` determine a map `TopComb.MW.ZigZag.Data.map`, affine
on each triangle (`TopComb.MW.ZigZag.Data.aff`), with the uniform formula

  `aff ℓ (θ, t) = (1 - t) • f ℓ + t • g ℓ + ((θ - xe ℓ t) / D ℓ) • V ℓ`,

where `xe ℓ t = (1 - t) b ℓ + t c ℓ` is the position of the cross-edge `ℓ` at height `t`, and
`D ℓ`, `V ℓ` are the sums of the increments of the positions and of the values (one of the two
increments vanishes at each step).

## Main results

* `TopComb.MW.ZigZag.Data.map_eq_aff`: the map agrees with `aff ℓ` on `tri ℓ`.
* `TopComb.MW.ZigZag.Data.isPiecewiseAffineOn_map`: it is piecewise affine on the strip.
* `TopComb.MW.ZigZag.Data.map_crossEdge`: on the cross-edge `ℓ` it is the affine interpolation of
  `f ℓ` and `g ℓ`.
* `TopComb.MW.ZigZag.Data.aff_injective`: `aff ℓ` is injective when the image triangle is
  nondegenerate.
* `TopComb.MW.ZigZag.Data.map_mem_convexHull`: `tri ℓ` is mapped into the convex hull of the values at
  its vertices.
-/

noncomputable section

open Set

namespace TopComb.MW

namespace ZigZag

variable {E : Type*}

/-- The data of a zig-zag strip: the cross-edge `ℓ` joins `(b ℓ, 0)` to `(c ℓ, 1)`, with the
values `f ℓ` and `g ℓ` at its ends. -/
structure Data (E : Type*) where
  /-- Bottom positions. -/
  b : ℕ → ℝ
  /-- Top positions. -/
  c : ℕ → ℝ
  /-- Bottom values. -/
  f : ℕ → E
  /-- Top values. -/
  g : ℕ → E

namespace Data

variable (Z : Data E)

/-- The step from the cross-edge `ℓ` to `ℓ + 1`: either the bottom end stays and the top end moves
right, or the top end stays and the bottom end moves right. -/
def Step (ℓ : ℕ) : Prop :=
  (Z.b (ℓ + 1) = Z.b ℓ ∧ Z.f (ℓ + 1) = Z.f ℓ ∧ Z.c ℓ < Z.c (ℓ + 1)) ∨
    (Z.c (ℓ + 1) = Z.c ℓ ∧ Z.g (ℓ + 1) = Z.g ℓ ∧ Z.b ℓ < Z.b (ℓ + 1))

/-- The position of the cross-edge `ℓ` at height `t`. -/
def xe (ℓ : ℕ) (t : ℝ) : ℝ := (1 - t) * Z.b ℓ + t * Z.c ℓ

/-- The total increment of the positions at the step `ℓ`. -/
def D (ℓ : ℕ) : ℝ := (Z.b (ℓ + 1) - Z.b ℓ) + (Z.c (ℓ + 1) - Z.c ℓ)

/-- The triangle between the cross-edges `ℓ` and `ℓ + 1`. -/
def tri (ℓ : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ Z.xe ℓ p.2 ≤ p.1 ∧ p.1 ≤ Z.xe (ℓ + 1) p.2}

/-- The strip between the cross-edges `0` and `L`. -/
def strip (L : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ Z.xe 0 p.2 ≤ p.1 ∧ p.1 ≤ Z.xe L p.2}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The total increment of the values at the step `ℓ`. -/
def V (ℓ : ℕ) : E := (Z.f (ℓ + 1) - Z.f ℓ) + (Z.g (ℓ + 1) - Z.g ℓ)

/-- The value on the cross-edge `ℓ` at height `t`. -/
def ev (ℓ : ℕ) (t : ℝ) : E := (1 - t) • Z.f ℓ + t • Z.g ℓ

/-- The affine map on the triangle `ℓ`. -/
def aff (ℓ : ℕ) : ℝ × ℝ →ᴬ[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((Z.D ℓ)⁻¹ • Z.V ℓ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (Z.g ℓ - Z.f ℓ - ((Z.c ℓ - Z.b ℓ) / Z.D ℓ) • Z.V ℓ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ℝ × ℝ) (Z.f ℓ - (Z.b ℓ / Z.D ℓ) • Z.V ℓ)

theorem aff_apply (ℓ : ℕ) (p : ℝ × ℝ) :
    Z.aff ℓ p = Z.ev ℓ p.2 + ((p.1 - Z.xe ℓ p.2) / Z.D ℓ) • Z.V ℓ := by
  simp [aff, ev, xe]
  module

open Classical in
/-- The zig-zag map: on `tri ℓ` it is `aff ℓ` (for the first such `ℓ`). -/
def map (L : ℕ) (p : ℝ × ℝ) : E :=
  if h : ∃ ℓ, ℓ < L ∧ p.1 ≤ Z.xe (ℓ + 1) p.2 then Z.aff (Nat.find h) p else 0

variable {Z}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem D_pos {ℓ : ℕ} (h : Z.Step ℓ) : 0 < Z.D ℓ := by
  rcases h with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> simp only [D] <;> linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem xe_le_xe_succ {ℓ : ℕ} (h : Z.Step ℓ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Z.xe ℓ t ≤ Z.xe (ℓ + 1) t := by
  simp only [xe]
  rcases h with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem xe_mono {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ') (hℓ' : ℓ' ≤ L) : Z.xe ℓ t ≤ Z.xe ℓ' t := by
  induction ℓ', hℓ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (by omega)).trans (xe_le_xe_succ (hstep k (by omega)) ht0 ht1)

theorem aff_xe (ℓ : ℕ) (t : ℝ) : Z.aff ℓ (Z.xe ℓ t, t) = Z.ev ℓ t := by
  rw [aff_apply]; simp

theorem aff_xe_succ {ℓ : ℕ} (h : Z.Step ℓ) (t : ℝ) :
    Z.aff ℓ (Z.xe (ℓ + 1) t, t) = Z.ev (ℓ + 1) t := by
  have hD := (D_pos h).ne'
  rw [aff_apply]
  simp only [ev, xe, V]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hD' : Z.D ℓ = Z.c (ℓ + 1) - Z.c ℓ := by simp only [D, h1]; ring
    rw [h1, h2, hD']
    have : ((1 - t) * Z.b ℓ + t * Z.c (ℓ + 1) - ((1 - t) * Z.b ℓ + t * Z.c ℓ)) /
        (Z.c (ℓ + 1) - Z.c ℓ) = t := by
      field_simp [sub_ne_zero.2 h3.ne']
      ring
    rw [this]
    module
  · have hD' : Z.D ℓ = Z.b (ℓ + 1) - Z.b ℓ := by simp only [D, h1]; ring
    rw [h1, h2, hD']
    have : ((1 - t) * Z.b (ℓ + 1) + t * Z.c ℓ - ((1 - t) * Z.b ℓ + t * Z.c ℓ)) /
        (Z.b (ℓ + 1) - Z.b ℓ) = 1 - t := by
      field_simp [sub_ne_zero.2 h3.ne']
      ring
    rw [this]
    module

/-- On a common cross-edge, consecutive affine pieces agree. -/
theorem aff_eq_aff_succ_of_eq {ℓ : ℕ} (h : Z.Step ℓ) {p : ℝ × ℝ}
    (hp : p.1 = Z.xe (ℓ + 1) p.2) : Z.aff ℓ p = Z.aff (ℓ + 1) p := by
  obtain ⟨θ, t⟩ := p
  simp only at hp
  subst hp
  rw [aff_xe_succ h, aff_xe]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem tri_subset_strip {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) {ℓ : ℕ} (hℓ : ℓ < L) :
    Z.tri ℓ ⊆ Z.strip L := fun p ⟨h0, h1, h2, h3⟩ =>
  ⟨h0, h1, (xe_mono hstep h0 h1 (Nat.zero_le ℓ) hℓ.le).trans h2,
    h3.trans (xe_mono hstep h0 h1 (by omega) le_rfl)⟩

/-- **The zig-zag map is `aff ℓ` on `tri ℓ`.** -/
theorem map_eq_aff {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) {ℓ : ℕ} (hℓ : ℓ < L) {p : ℝ × ℝ}
    (hp : p ∈ Z.tri ℓ) : Z.map L p = Z.aff ℓ p := by
  classical
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have hex : ∃ k, k < L ∧ p.1 ≤ Z.xe (k + 1) p.2 := ⟨ℓ, hℓ, h3⟩
  simp only [map, hex, ↓reduceDIte]
  set k₀ := Nat.find hex
  have hk₀ : k₀ ≤ ℓ := Nat.find_min' hex ⟨hℓ, h3⟩
  obtain ⟨-, hk₀'⟩ := Nat.find_spec hex
  -- all the pieces from `k₀` to `ℓ` agree at `p`
  have key : ∀ k, k₀ ≤ k → k ≤ ℓ → Z.aff k₀ p = Z.aff k p := by
    intro k hk hkℓ
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [ih (by omega)]
      apply aff_eq_aff_succ_of_eq (hstep k (by omega))
      refine le_antisymm ?_ ?_
      · exact hk₀'.trans (xe_mono hstep h0 h1 (by omega) (by omega))
      · exact (xe_mono hstep h0 h1 (by omega) (by omega)).trans h2
  exact key ℓ hk₀ le_rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem isConvexPolyhedron_tri (ℓ : ℕ) : TauCeti.IsConvexPolyhedron (Z.tri ℓ) := by
  let φ : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let ψ : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let one : (ℝ × ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (ℝ × ℝ) 1
  have hφ : ∀ p : ℝ × ℝ, φ p = p.1 := fun _ => rfl
  have hψ : ∀ p : ℝ × ℝ, ψ p = p.2 := fun _ => rfl
  have hone : ∀ p : ℝ × ℝ, one p = 1 := fun _ => rfl
  have h1 := TauCeti.isConvexPolyhedron_setOf_le (-ψ)
  have h2 := TauCeti.isConvexPolyhedron_setOf_le (ψ - one)
  have h3 := TauCeti.isConvexPolyhedron_setOf_le
    ((Z.b ℓ) • one + (Z.c ℓ - Z.b ℓ) • ψ - φ)
  have h4 := TauCeti.isConvexPolyhedron_setOf_le
    (φ - ((Z.b (ℓ + 1)) • one + (Z.c (ℓ + 1) - Z.b (ℓ + 1)) • ψ))
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext p
  simp only [tri, xe, mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.neg_apply,
    ContinuousAffineMap.sub_apply, ContinuousAffineMap.add_apply,
    ContinuousAffineMap.smul_apply, hφ, hψ, hone, smul_eq_mul]
  constructor
  · rintro ⟨a, b, c, d⟩; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The strip is covered by the triangles. -/
theorem strip_subset_iUnion_tri {L : ℕ} (hL : 0 < L) :
    Z.strip L ⊆ ⋃ ℓ : Fin L, Z.tri ℓ := by
  classical
  intro p ⟨h0, h1, h2, h3⟩
  have hex : ∃ k, k < L ∧ p.1 ≤ Z.xe (k + 1) p.2 :=
    ⟨L - 1, by omega, by rw [show L - 1 + 1 = L by omega]; exact h3⟩
  obtain ⟨hk, hk'⟩ := Nat.find_spec hex
  refine mem_iUnion.2 ⟨⟨Nat.find hex, hk⟩, h0, h1, ?_, hk'⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
  · simp only [hz]; exact h2
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    simp only [not_and, not_le] at this
    have h' := (this (by omega)).le
    rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h'

/-- **The zig-zag map is piecewise affine on the strip.** -/
theorem isPiecewiseAffineOn_map {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) (hL : 0 < L) :
    TauCeti.IsPiecewiseAffineOn (Z.map L) (Z.strip L) :=
  TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin L) (C := fun ℓ => Z.tri ℓ)
    (A := fun ℓ => Z.aff ℓ) (fun ℓ => isConvexPolyhedron_tri ℓ)
    (strip_subset_iUnion_tri hL) fun ℓ _ hp => map_eq_aff hstep ℓ.2 hp.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A point of the cross-edge `ℓ` lies in `tri ℓ`. -/
theorem crossEdge_mem_tri {ℓ : ℕ} (h : Z.Step ℓ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Z.xe ℓ t, t) ∈ Z.tri ℓ :=
  ⟨ht0, ht1, le_rfl, xe_le_xe_succ h ht0 ht1⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A point of the cross-edge `ℓ + 1` lies in `tri ℓ`. -/
theorem crossEdge_succ_mem_tri {ℓ : ℕ} (h : Z.Step ℓ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Z.xe (ℓ + 1) t, t) ∈ Z.tri ℓ :=
  ⟨ht0, ht1, xe_le_xe_succ h ht0 ht1, le_rfl⟩

/-- **The map on a cross-edge** is the affine interpolation of the end values. -/
theorem map_crossEdge {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) {ℓ : ℕ} (hℓ : ℓ ≤ L) (hL : 0 < L)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Z.map L (Z.xe ℓ t, t) = Z.ev ℓ t := by
  rcases Nat.lt_or_ge ℓ L with h | h
  · rw [map_eq_aff hstep h (crossEdge_mem_tri (hstep ℓ h) ht0 ht1), aff_xe]
  · obtain rfl : ℓ = L := le_antisymm hℓ h
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    rw [map_eq_aff hstep (by omega) (crossEdge_succ_mem_tri (hstep k (by omega)) ht0 ht1),
      aff_xe_succ (hstep k (by omega))]

/-- The image triangle `ℓ` is **nondegenerate**: `g ℓ - f ℓ` and `V ℓ` are linearly
independent. -/
def Nondeg (ℓ : ℕ) : Prop :=
  ∀ α β : ℝ, α • (Z.g ℓ - Z.f ℓ) + β • Z.V ℓ = 0 → α = 0 ∧ β = 0

/-- **`aff ℓ` is injective** when the image triangle is nondegenerate. -/
theorem aff_injective {ℓ : ℕ} (h : Z.Step ℓ) (hnd : Z.Nondeg ℓ) :
    Function.Injective (Z.aff ℓ) := by
  have hD := (D_pos h).ne'
  intro p p' hpp
  rw [aff_apply, aff_apply] at hpp
  simp only [ev, xe] at hpp
  have h0 : (p.2 - p'.2) • (Z.g ℓ - Z.f ℓ) +
      ((p.1 - p'.1 - (p.2 - p'.2) * (Z.c ℓ - Z.b ℓ)) / Z.D ℓ) • Z.V ℓ = 0 := by
    have := sub_eq_zero.2 hpp
    rw [← this]
    match_scalars <;> field_simp <;> ring
  obtain ⟨ha, hb⟩ := hnd _ _ h0
  have ha' : p.2 = p'.2 := sub_eq_zero.1 ha
  rw [ha', sub_self, zero_mul, sub_zero, div_eq_zero_iff, sub_eq_zero] at hb
  rcases hb with hb | hb
  · exact Prod.ext hb ha'
  · exact absurd hb hD

/-- Three-point convex combinations lie in the convex hull. -/
theorem mem_convexHull_three {a b c : E} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) : α • a + β • b + γ • c ∈ convexHull ℝ ({a, b, c} : Set E) := by
  have := (convex_convexHull ℝ ({a, b, c} : Set E)).sum_mem (t := Finset.univ)
    (w := ![α, β, γ]) (z := ![a, b, c]) (fun i _ => by fin_cases i <;> simpa)
    (by simp [Fin.sum_univ_three, hs]) (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
  simpa [Fin.sum_univ_three] using this

/-- **The image of `tri ℓ`** lies in the convex hull of the values at its vertices. -/
theorem aff_mem_convexHull {ℓ : ℕ} (h : Z.Step ℓ) {p : ℝ × ℝ} (hp : p ∈ Z.tri ℓ) :
    Z.aff ℓ p ∈ convexHull ℝ ({Z.f ℓ, Z.g ℓ, Z.f (ℓ + 1), Z.g (ℓ + 1)} : Set E) := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have hD := D_pos h
  rw [aff_apply]
  simp only [ev, V]
  set s := (p.1 - Z.xe ℓ p.2) / Z.D ℓ with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hD.le
  rcases h with ⟨hb, hf, hc⟩ | ⟨hc, hg, hb⟩
  · have hD' : Z.D ℓ = Z.c (ℓ + 1) - Z.c ℓ := by simp only [D, hb]; ring
    have hst : s ≤ p.2 := by
      rw [hs, div_le_iff₀ hD, hD']
      simp only [xe, hb] at h3 ⊢
      nlinarith
    rw [hf, sub_self, zero_add]
    have := mem_convexHull_three (a := Z.f ℓ) (b := Z.g ℓ) (c := Z.g (ℓ + 1))
      (by linarith : 0 ≤ 1 - p.2) (by linarith : 0 ≤ p.2 - s) hs0 (by ring)
    refine convexHull_mono ?_ (by convert this using 1; module)
    intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
  · have hD' : Z.D ℓ = Z.b (ℓ + 1) - Z.b ℓ := by simp only [D, hc]; ring
    have hst : s ≤ 1 - p.2 := by
      rw [hs, div_le_iff₀ hD, hD']
      simp only [xe, hc] at h3 ⊢
      nlinarith
    rw [hg, sub_self, add_zero]
    have := mem_convexHull_three (a := Z.f ℓ) (b := Z.f (ℓ + 1)) (c := Z.g ℓ)
      (by linarith : 0 ≤ 1 - p.2 - s) hs0 h0 (by ring)
    refine convexHull_mono ?_ (by convert this using 1; module)
    intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto

/-- **The map on `tri ℓ`** lands in the convex hull of the values at its vertices. -/
theorem map_mem_convexHull {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) {ℓ : ℕ} (hℓ : ℓ < L)
    {p : ℝ × ℝ} (hp : p ∈ Z.tri ℓ) :
    Z.map L p ∈ convexHull ℝ ({Z.f ℓ, Z.g ℓ, Z.f (ℓ + 1), Z.g (ℓ + 1)} : Set E) := by
  rw [map_eq_aff hstep hℓ hp]
  exact aff_mem_convexHull (hstep ℓ hℓ) hp


/-! ### Injectivity -/

/-- The image triangle `ℓ`: the convex hull of the values at the vertices of `tri ℓ`. -/
def img (ℓ : ℕ) : Set E := convexHull ℝ ({Z.f ℓ, Z.g ℓ, Z.f (ℓ + 1), Z.g (ℓ + 1)} : Set E)

/-- The admissible common part of the image triangles `ℓ < ℓ'`: the common cross-edge when they
are adjacent, the common bottom (top) value when all cross-edges between them share their bottom
(top) end, and the parts of the image of the closing cross-edge `L` (the seam) that the second
triangle touches. -/
def CF (L ℓ ℓ' : ℕ) : Set E :=
  (if ℓ' = ℓ + 1 then segment ℝ (Z.f (ℓ + 1)) (Z.g (ℓ + 1)) else ∅) ∪
    (if Z.b (ℓ + 1) = Z.b ℓ' then {Z.f (ℓ + 1)} else ∅) ∪
    (if Z.c (ℓ + 1) = Z.c ℓ' then {Z.g (ℓ + 1)} else ∅) ∪
    (if ℓ' + 1 = L then segment ℝ (Z.f L) (Z.g L) else ∅) ∪
    (if Z.b (ℓ' + 1) = Z.b L then {Z.f L} else ∅) ∪
    (if Z.c (ℓ' + 1) = Z.c L then {Z.g L} else ∅)


theorem mem_CF_adj {L ℓ : ℕ} {x : E} (h : x ∈ segment ℝ (Z.f (ℓ + 1)) (Z.g (ℓ + 1))) :
    x ∈ Z.CF L ℓ (ℓ + 1) := by
  simp only [CF, ↓reduceIte]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))

theorem mem_CF_bot {L ℓ ℓ' : ℕ} (h : Z.b (ℓ + 1) = Z.b ℓ') : Z.f (ℓ + 1) ∈ Z.CF L ℓ ℓ' := by
  simp only [CF, h, ↓reduceIte]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))

theorem mem_CF_top {L ℓ ℓ' : ℕ} (h : Z.c (ℓ + 1) = Z.c ℓ') : Z.g (ℓ + 1) ∈ Z.CF L ℓ ℓ' := by
  simp only [CF, h, ↓reduceIte]; exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))

theorem mem_CF_seam {L ℓ ℓ' : ℕ} (h : ℓ' + 1 = L) {x : E} (hx : x ∈ segment ℝ (Z.f L) (Z.g L)) :
    x ∈ Z.CF L ℓ ℓ' := by
  simp only [CF, h, ↓reduceIte]; exact Or.inl (Or.inl (Or.inr hx))

theorem mem_CF_seamBot {L ℓ ℓ' : ℕ} (h : Z.b (ℓ' + 1) = Z.b L) : Z.f L ∈ Z.CF L ℓ ℓ' := by
  simp only [CF, h, ↓reduceIte]; exact Or.inl (Or.inr rfl)

theorem mem_CF_seamTop {L ℓ ℓ' : ℕ} (h : Z.c (ℓ' + 1) = Z.c L) : Z.g L ∈ Z.CF L ℓ ℓ' := by
  simp only [CF, h, ↓reduceIte]; exact Or.inr rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem b_eq_of_b_eq {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) {ℓ ℓ' : ℕ}
    (hℓ' : ℓ' ≤ L) (h : Z.b ℓ = Z.b ℓ') : ∀ k, ℓ ≤ k → k ≤ ℓ' → Z.b k = Z.b ℓ ∧ Z.f k = Z.f ℓ := by
  have hmono : ∀ k k', k ≤ k' → k' ≤ L → Z.b k ≤ Z.b k' := fun k k' hk hk' => by
    have := xe_mono hstep le_rfl zero_le_one hk hk'
    simpa [xe] using this
  intro k hk hk'
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have h1 : Z.b (k + 1) = Z.b k := le_antisymm
      (by rw [ih1, h]; exact hmono _ _ hk' hℓ') (hmono _ _ (by omega) (by omega))
    rcases hstep k (by omega) with ⟨-, hf, -⟩ | ⟨-, -, hb⟩
    · exact ⟨h1.trans ih1, hf.trans ih2⟩
    · exact absurd h1 hb.ne'

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem c_eq_of_c_eq {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) {ℓ ℓ' : ℕ}
    (hℓ' : ℓ' ≤ L) (h : Z.c ℓ = Z.c ℓ') : ∀ k, ℓ ≤ k → k ≤ ℓ' → Z.c k = Z.c ℓ ∧ Z.g k = Z.g ℓ := by
  have hmono : ∀ k k', k ≤ k' → k' ≤ L → Z.c k ≤ Z.c k' := fun k k' hk hk' => by
    have := xe_mono hstep zero_le_one le_rfl hk hk'
    simpa [xe] using this
  intro k hk hk'
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have h1 : Z.c (k + 1) = Z.c k := le_antisymm
      (by rw [ih1, h]; exact hmono _ _ hk' hℓ') (hmono _ _ (by omega) (by omega))
    rcases hstep k (by omega) with ⟨-, -, hc⟩ | ⟨-, hg, -⟩
    · exact absurd h1 hc.ne'
    · exact ⟨h1.trans ih1, hg.trans ih2⟩

theorem segment_eq_ev (ℓ : ℕ) {x : E} (hx : x ∈ segment ℝ (Z.f ℓ) (Z.g ℓ)) :
    ∃ t ∈ Icc (0 : ℝ) 1, x = Z.ev ℓ t := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht, by rw [AffineMap.lineMap_apply_module]; rfl⟩

/-- **Injectivity criterion for zig-zag maps.** If the image triangles are nondegenerate and meet
only in their admissible common parts, the map is injective on the strip minus its right edge. -/
theorem injOn_map {L : ℕ} (hstep : ∀ ℓ < L, Z.Step ℓ) (hL : 0 < L)
    (hnd : ∀ ℓ < L, Z.Nondeg ℓ)
    (hpair : ∀ ℓ ℓ', ℓ < ℓ' → ℓ' < L → Z.img ℓ ∩ Z.img ℓ' ⊆ Z.CF L ℓ ℓ') :
    InjOn (Z.map L) {p | p ∈ Z.strip L ∧ p.1 < Z.xe L p.2} := by
  -- the general step: `p ∈ tri ℓ`, `p' ∈ tri ℓ'`, `ℓ ≤ ℓ'`
  have key : ∀ ℓ ℓ', ℓ ≤ ℓ' → ℓ' < L → ∀ p ∈ Z.tri ℓ, ∀ p' ∈ Z.tri ℓ', p'.1 < Z.xe L p'.2 →
      Z.map L p = Z.map L p' → p = p' := by
    intro ℓ ℓ' hℓℓ' hℓ' p hp p' hp' hp'L heq
    have hℓ : ℓ < L := lt_of_le_of_lt hℓℓ' hℓ'
    rw [map_eq_aff hstep hℓ hp, map_eq_aff hstep hℓ' hp'] at heq
    rcases hℓℓ'.eq_or_lt with rfl | hlt
    · exact aff_injective (hstep ℓ hℓ) (hnd ℓ hℓ) heq
    have hx : Z.aff ℓ p ∈ Z.img ℓ ∩ Z.img ℓ' :=
      ⟨aff_mem_convexHull (hstep ℓ hℓ) hp, heq ▸ aff_mem_convexHull (hstep ℓ' hℓ') hp'⟩
    have hinj := aff_injective (hstep ℓ hℓ) (hnd ℓ hℓ)
    have hinj' := aff_injective (hstep ℓ' hℓ') (hnd ℓ' hℓ')
    -- a common point `q` of the two triangles with the same image
    have common : ∀ q ∈ Z.tri ℓ, q ∈ Z.tri ℓ' → Z.aff ℓ q = Z.aff ℓ p →
        Z.aff ℓ' q = Z.aff ℓ p → p = p' := fun q _ _ h1 h2 =>
      (hinj h1).symm.trans (hinj' (h2.trans heq))
    rcases hpair ℓ ℓ' hlt hℓ' hx with ((((h | h) | h) | h) | h) | h
    · split_ifs at h with h1
      swap
      · exact (Set.notMem_empty _ h).elim
      subst h1
      obtain ⟨t, ht, hxt⟩ := segment_eq_ev (ℓ + 1) h
      refine common _ (crossEdge_succ_mem_tri (hstep ℓ hℓ) ht.1 ht.2)
        (crossEdge_mem_tri (hstep _ hℓ') ht.1 ht.2) ?_ ?_
      · rw [aff_xe_succ (hstep ℓ hℓ), hxt]
      · rw [aff_xe, hxt]
    · split_ifs at h with h1
      swap
      · exact (Set.notMem_empty _ h).elim
      rw [mem_singleton_iff] at h
      obtain ⟨-, hf⟩ := b_eq_of_b_eq hstep hℓ'.le h1 ℓ' (by omega)
        le_rfl
      have hq : (Z.xe (ℓ + 1) 0, (0 : ℝ)) = (Z.xe ℓ' 0, 0) := by simp [xe, h1]
      refine common _ (crossEdge_succ_mem_tri (hstep ℓ hℓ) le_rfl zero_le_one)
        (hq ▸ crossEdge_mem_tri (hstep _ hℓ') le_rfl zero_le_one) ?_ ?_
      · rw [aff_xe_succ (hstep ℓ hℓ), h]; simp [ev]
      · rw [hq, aff_xe, h, ← hf]; simp [ev]
    · split_ifs at h with h1
      swap
      · exact (Set.notMem_empty _ h).elim
      rw [mem_singleton_iff] at h
      obtain ⟨-, hg⟩ := c_eq_of_c_eq hstep hℓ'.le h1 ℓ' (by omega)
        le_rfl
      have hq : (Z.xe (ℓ + 1) 1, (1 : ℝ)) = (Z.xe ℓ' 1, 1) := by simp [xe, h1]
      refine common _ (crossEdge_succ_mem_tri (hstep ℓ hℓ) zero_le_one le_rfl)
        (hq ▸ crossEdge_mem_tri (hstep _ hℓ') zero_le_one le_rfl) ?_ ?_
      · rw [aff_xe_succ (hstep ℓ hℓ), h]; simp [ev]
      · rw [hq, aff_xe, h, ← hg]; simp [ev]
    · split_ifs at h with h1
      swap
      · exact (Set.notMem_empty _ h).elim
      exfalso
      obtain ⟨t, ht, hxt⟩ := segment_eq_ev L h
      have hval : Z.aff ℓ' (Z.xe L t, t) = Z.aff ℓ' p' := by
        have := aff_xe_succ (hstep ℓ' hℓ') t
        rw [h1] at this
        rw [this, ← hxt, heq]
      have := hinj' hval
      rw [← this] at hp'L
      exact lt_irrefl _ hp'L
    · split_ifs at h with h1
      swap
      · exact (Set.notMem_empty _ h).elim
      exfalso
      rw [mem_singleton_iff] at h
      obtain ⟨-, hf⟩ := b_eq_of_b_eq hstep le_rfl h1 L (by omega) le_rfl
      have hval : Z.aff ℓ' (Z.xe (ℓ' + 1) 0, 0) = Z.aff ℓ' p' := by
        rw [aff_xe_succ (hstep ℓ' hℓ'), ← heq, h]; simp [ev, ← hf]
      have := hinj' hval
      rw [← this] at hp'L
      simp [xe, h1] at hp'L
    · split_ifs at h with h1
      swap
      · exact (Set.notMem_empty _ h).elim
      exfalso
      rw [mem_singleton_iff] at h
      obtain ⟨-, hg⟩ := c_eq_of_c_eq hstep le_rfl h1 L (by omega) le_rfl
      have hval : Z.aff ℓ' (Z.xe (ℓ' + 1) 1, 1) = Z.aff ℓ' p' := by
        rw [aff_xe_succ (hstep ℓ' hℓ'), ← heq, h]; simp [ev, ← hg]
      have := hinj' hval
      rw [← this] at hp'L
      simp [xe, h1] at hp'L
  rintro p ⟨hp, hpL⟩ p' ⟨hp', hp'L⟩ heq
  obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 (strip_subset_iUnion_tri hL hp)
  obtain ⟨ℓ', hℓ'⟩ := mem_iUnion.1 (strip_subset_iUnion_tri hL hp')
  rcases le_total (ℓ : ℕ) ℓ' with h | h
  · exact key ℓ ℓ' h ℓ'.2 p hℓ p' hℓ' hp'L heq
  · exact (key ℓ' ℓ h ℓ.2 p' hℓ' p hℓ hpL heq.symm).symm

end Data

end ZigZag

end TopComb.MW
