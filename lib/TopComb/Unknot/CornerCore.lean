module

public import TopComb.Unknot.CornerGlue
public import TopComb.Unknot.ExpansionInv
public import TopComb.Unknot.LocatedCorner
public import TopComb.Unknot.SublevelBoundary

@[expose] public section

/-!
# The core of C2 for corner prisms (for S0)

The core of `ExpansionInv.lean` (`eventually_plEquiv_core`) attaches every wall `ξᵢ = 0` of the
prism. That needs the general absorption. For a *corner* prism (its height `b - a` vanishes on
the wall `ξ_{i₀} = 0`) the wall `i₀` can be left free, and the proved corner absorption applies.
This file redoes the gauges and the moving region with the wall `i₀` free:

* `gaugeFC`: `κ_F' = max (κ_C, min (τ - a, min_{i ≠ i₀} ξᵢ))`, still zero exactly on the kept part
  (`gaugeFC_eq_zero_iff`, using `a = b` on the wall `i₀`);
* `moveRegionC`, `moveCupC`: the moving region with walls `ξᵢ ≥ r / 2` attached for `i ≠ i₀` only
  (the wall `i₀` replaced by a copy of the degenerate wall `b - a ≥ r - s`).
-/

noncomputable section

open Set TauCeti Module Filter Topology

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section CornerGauges

variable {k m : ℕ} (Λ : E →ᴬ[ℝ] ((Fin (k + 1) → ℝ) × ℝ)) (ζ : E →ᴬ[ℝ] (Fin m → ℝ))
  (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (i₀ : Fin (k + 1))

/-- The functionals whose minimum separates the kept part, the free wall `i₀` omitted. -/
def gaugeKFamC : Option {i : Fin (k + 1) // i ≠ i₀} → E →ᴬ[ℝ] ℝ
  | none => pTau Λ - pOf Λ a
  | some i => pXi Λ i

/-- `κ_F' = max (κ_C, min (τ - a, min_{i ≠ i₀} ξᵢ))`. -/
def gaugeFC (y : E) : ℝ :=
  max (gaugeC Λ ζ a b y) (Finset.univ.inf' Finset.univ_nonempty fun c => gaugeKFamC Λ a i₀ c y)

theorem gaugeFC_le_iff {r : ℝ} (y : E) :
    gaugeFC Λ ζ a b i₀ y ≤ r ↔ gaugeC Λ ζ a b y ≤ r ∧
      ((Λ y).2 - a (Λ y).1 ≤ r ∨ ∃ i, i ≠ i₀ ∧ (Λ y).1 i ≤ r) := by
  rw [gaugeFC, max_le_iff]
  simp [Finset.inf'_le_iff, gaugeKFamC, Option.exists]

theorem gaugeC_le_gaugeFC (y : E) : gaugeC Λ ζ a b y ≤ gaugeFC Λ ζ a b i₀ y := le_max_left _ _

theorem isPLOn_gaugeFC (s : Set E) : TauCeti.IsPLOn (gaugeFC Λ ζ a b i₀) s :=
  isPLOn_max (isPLOn_gaugeC Λ ζ a b s)
    ((Finset.isPLOn_infAffine (E := E) Finset.univ Finset.univ_nonempty _).mono (subset_univ s))

/-- `κ_F'` vanishes exactly on the kept part, for a corner prism. -/
theorem gaugeFC_eq_zero_iff {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E}
    (hsum : ∀ y, ∑ i, (Λ y).1 i = 1)
    (hφ : ∀ p : (Fin (k + 1) → ℝ) × ℝ, ∑ i, p.1 i = 1 → Λ (φ p) = p ∧ ζ (φ p) = 0)
    (hrec : ∀ y, ζ y = 0 → y = φ (Λ y))
    (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) (y : E) :
    gaugeFC Λ ζ a b i₀ y = 0 ↔ y ∈ φ '' prismKept a b := by
  rw [← (le_trans (gaugeC_nonneg Λ ζ a b y) (gaugeC_le_gaugeFC Λ ζ a b i₀ y)).ge_iff_eq',
    gaugeFC_le_iff, show gaugeC Λ ζ a b y ≤ 0 ↔ gaugeC Λ ζ a b y = 0 from
      ⟨fun h => le_antisymm h (gaugeC_nonneg Λ ζ a b y), fun h => h.le⟩,
    gaugeC_eq_zero_iff Λ ζ a b hsum hφ hrec]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    obtain ⟨hΛ, -⟩ := hφ p hp.1.2
    rw [hΛ] at h
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rcases h with h | ⟨i, -, hi⟩
    · exact Or.inl (le_antisymm (by linarith) hp.2.1)
    · exact Or.inr ⟨i, le_antisymm hi (hp.1.1 i)⟩
  · rintro ⟨p, ⟨hp, hk⟩, rfl⟩
    obtain ⟨hΛ, -⟩ := hφ p hp.1.2
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rw [hΛ]
    rcases hk with h | ⟨i, hi⟩
    · exact Or.inl (by rw [h, sub_self])
    · by_cases hii : i = i₀
      · subst hii
        have := hdeg p.1 hp.1 hi
        exact Or.inl (by linarith [hp.2.1, hp.2.2])
      · exact Or.inr ⟨i, hii, hi.le⟩

/-- The index type of the walls of the (pre-corner) moving region, as in the core of
`ExpansionInv.lean`: the walls `ξᵢ`, the transverse box walls, and the degenerate wall. -/
abbrev RegionIdxO (k m : ℕ) : Type := Fin (k + 1) ⊕ ((Fin m ⊕ Fin m) ⊕ Unit)

/-- The walls of the moving region (attached walls rescaled by `2 / r`), as in the
core. -/
def regionWallsO (r s : ℝ) : RegionIdxO k m → E →ᴬ[ℝ] ℝ
  | Sum.inl i => (2 / r) • (pXi Λ i - ContinuousAffineMap.const ℝ E r)
  | Sum.inr (Sum.inl (Sum.inl j)) => ContinuousAffineMap.const ℝ E s - pZ ζ j
  | Sum.inr (Sum.inl (Sum.inr j)) => ContinuousAffineMap.const ℝ E s + pZ ζ j
  | Sum.inr (Sum.inr _) => pOf Λ b - pOf Λ a - ContinuousAffineMap.const ℝ E (r - s)

/-- The walls of the corner moving region: the wall `i₀` replaced by the degenerate wall. -/
def regionWallsC (r s : ℝ) (w : RegionIdxO k m) : E →ᴬ[ℝ] ℝ :=
  if w = Sum.inl i₀ then regionWallsO Λ ζ a b r s (Sum.inr (Sum.inr ()))
  else regionWallsO Λ ζ a b r s w

/-- The attached walls: `ξᵢ`, `i ≠ i₀`. -/
def attachedC : Set (RegionIdxO k m) := {w | ∃ i, i ≠ i₀ ∧ w = Sum.inl i}

/-- The corner moving region. -/
def moveRegionC (r s : ℝ) : Set E :=
  absRegionE (regionWallsC Λ ζ a b i₀ r s) (attachedC i₀) (regionTau Λ r) (regionBot Λ a r)
    (regionTop Λ b r s)

/-- Its cup. -/
def moveCupC (r s : ℝ) : Set E :=
  absCupE (regionWallsC Λ ζ a b i₀ r s) (attachedC i₀) (regionTau Λ r) (regionBot Λ a r)
    (regionTop Λ b r s)

theorem inl_mem_attachedC {i : Fin (k + 1)} (hi : i ≠ i₀) :
    (Sum.inl i : RegionIdxO k m) ∈ attachedC i₀ := ⟨i, hi, rfl⟩

theorem inl_notMem_attachedC : (Sum.inl i₀ : RegionIdxO k m) ∉ attachedC i₀ := by
  rintro ⟨i, hi, h⟩
  exact hi (Sum.inl_injective h).symm

theorem inr_notMem_attachedC (w : (Fin m ⊕ Fin m) ⊕ Unit) :
    (Sum.inr w : RegionIdxO k m) ∉ attachedC i₀ := by
  rintro ⟨i, -, h⟩
  exact Sum.inr_ne_inl h

open Classical in
/-- The wall constraints of the corner region, in coordinates. -/
theorem walls_iff {r s : ℝ} (hr : 0 < r) (y : E) :
    (∀ w, (if w ∈ attachedC (m := m) i₀ then (-1 : ℝ) else 0) ≤
        regionWallsC Λ ζ a b i₀ r s w y) ↔
      (∀ i, i ≠ i₀ → r / 2 ≤ (Λ y).1 i) ∧ (∀ j, |ζ y j| ≤ s) ∧
        r - s ≤ b (Λ y).1 - a (Λ y).1 := by
  have hdeg : ∀ y, regionWallsO Λ ζ a b r s (Sum.inr (Sum.inr ())) y =
      b (Λ y).1 - a (Λ y).1 - (r - s) := fun y => by simp [regionWallsO]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j => abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · have := h (Sum.inl i)
      simp only [inl_mem_attachedC i₀ hi, ↓reduceIte, regionWallsC, Sum.inl.injEq, hi,
        regionWallsO, ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
        ContinuousAffineMap.coe_const, Function.const_apply, pXi_apply, smul_eq_mul] at this
      exact (rescale_iff₃ hr _).1 this
    · have := h (Sum.inr (Sum.inl (Sum.inr j)))
      simp only [inr_notMem_attachedC, ↓reduceIte, regionWallsC, reduceCtorEq, regionWallsO,
        ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const, Function.const_apply,
        pZ_apply] at this
      linarith
    · have := h (Sum.inr (Sum.inl (Sum.inl j)))
      simp only [inr_notMem_attachedC, ↓reduceIte, regionWallsC, reduceCtorEq, regionWallsO,
        ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const, Function.const_apply,
        pZ_apply] at this
      linarith
    · have := h (Sum.inr (Sum.inr ()))
      simp only [inr_notMem_attachedC, ↓reduceIte, regionWallsC, reduceCtorEq, hdeg] at this
      linarith
  · rintro ⟨h1, h2, h3⟩ w
    rcases w with i | ((j | j) | u)
    · by_cases hi : i = i₀
      · subst hi
        simp only [inl_notMem_attachedC, ↓reduceIte, regionWallsC, hdeg]
        linarith
      · simp only [inl_mem_attachedC i₀ hi, ↓reduceIte, regionWallsC, Sum.inl.injEq, hi,
          regionWallsO, ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
          ContinuousAffineMap.coe_const, Function.const_apply, pXi_apply, smul_eq_mul]
        exact (rescale_iff₃ hr _).2 (h1 i hi)
    · simp only [inr_notMem_attachedC, ↓reduceIte, regionWallsC, reduceCtorEq, regionWallsO,
        ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const, Function.const_apply,
        pZ_apply]
      linarith [(abs_le.1 (h2 j)).2]
    · simp only [inr_notMem_attachedC, ↓reduceIte, regionWallsC, reduceCtorEq, regionWallsO,
        ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const, Function.const_apply,
        pZ_apply]
      linarith [(abs_le.1 (h2 j)).1]
    · simp only [inr_notMem_attachedC, ↓reduceIte, regionWallsC, reduceCtorEq, hdeg]
      linarith

/-- Membership in the corner region, in coordinates. -/
theorem mem_moveRegionC {r s : ℝ} (hr : 0 < r) (y : E) :
    y ∈ moveRegionC Λ ζ a b i₀ r s ↔ (∀ i, i ≠ i₀ → r / 2 ≤ (Λ y).1 i) ∧
      (∀ j, |ζ y j| ≤ s) ∧ r - s ≤ b (Λ y).1 - a (Λ y).1 ∧ a (Λ y).1 + r / 2 ≤ (Λ y).2 ∧
      (Λ y).2 ≤ b (Λ y).1 + s := by
  classical
  have h1 : regionBot Λ a r y - 1 ≤ regionTau Λ r y ↔ a (Λ y).1 + r / 2 ≤ (Λ y).2 := by
    simp only [regionBot, regionTau, ContinuousAffineMap.smul_apply,
      ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const, Function.const_apply,
      pOf_apply, pTau_apply, smul_eq_mul, rescale_iff₁ hr]
    constructor <;> intro h <;> linarith
  have h2 : regionTau Λ r y ≤ regionTop Λ b r s y ↔ (Λ y).2 ≤ b (Λ y).1 + s := by
    simp only [regionTop, regionTau, ContinuousAffineMap.smul_apply,
      ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const, Function.const_apply,
      pOf_apply, pTau_apply, smul_eq_mul, rescale_iff₂ hr]
  show (∀ w, _ ≤ _) ∧ _ ∧ _ ↔ _
  rw [walls_iff Λ ζ a b i₀ hr, h1, h2]
  tauto

/-- Membership in the corner cup: the region minus `ξᵢ > r` (`i ≠ i₀`), `τ > a + r`. -/
theorem mem_moveCupC {r s : ℝ} (hr : 0 < r) (y : E) :
    y ∈ moveCupC Λ ζ a b i₀ r s ↔ y ∈ moveRegionC Λ ζ a b i₀ r s ∧
      ¬ ((∀ i, i ≠ i₀ → r < (Λ y).1 i) ∧ a (Λ y).1 + r < (Λ y).2) := by
  classical
  rw [moveCupC, absCupE, ← moveRegionC, Set.mem_sdiff]
  refine and_congr_right fun hy => not_congr ?_
  rw [mem_moveRegionC Λ ζ a b i₀ hr] at hy
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hy
  have hdeg : ∀ y, regionWallsO Λ ζ a b r s (Sum.inr (Sum.inr ())) y =
      b (Λ y).1 - a (Λ y).1 - (r - s) := fun y => by simp [regionWallsO]
  have hτ : regionBot Λ a r y < regionTau Λ r y ↔ a (Λ y).1 + r < (Λ y).2 := by
    simp only [regionBot, regionTau, ContinuousAffineMap.smul_apply,
      ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const, Function.const_apply,
      pOf_apply, pTau_apply, smul_eq_mul, rescale_iff₄ hr]
  show ((∀ w, 0 ≤ _) ∧ (∀ w ∈ attachedC i₀, 0 < _) ∧ _) ↔ _
  rw [hτ]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun i hi => ?_, h3⟩
    have := h2 (Sum.inl i) (inl_mem_attachedC i₀ hi)
    simp only [regionWallsC, Sum.inl.injEq, hi, ↓reduceIte, regionWallsO,
      ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
      ContinuousAffineMap.coe_const, Function.const_apply, pXi_apply, smul_eq_mul] at this
    exact (rescale_iff₅ hr _).1 this
  · rintro ⟨h2, h3⟩
    refine ⟨fun w => ?_, fun w hw => ?_, h3⟩
    · rcases w with i | ((j | j) | u)
      · by_cases hi : i = i₀
        · subst hi
          simp only [regionWallsC, ↓reduceIte, hdeg]
          linarith
        · simp only [regionWallsC, Sum.inl.injEq, hi, ↓reduceIte, regionWallsO,
            ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
            ContinuousAffineMap.coe_const, Function.const_apply, pXi_apply, smul_eq_mul]
          exact (rescale_iff₆ hr _).2 (h2 i hi).le
      · simp only [regionWallsC, reduceCtorEq, ↓reduceIte, regionWallsO,
          ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const, Function.const_apply,
          pZ_apply]
        linarith [(abs_le.1 (hy2 j)).2]
      · simp only [regionWallsC, reduceCtorEq, ↓reduceIte, regionWallsO,
          ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_const, Function.const_apply,
          pZ_apply]
        linarith [(abs_le.1 (hy2 j)).1]
      · simp only [regionWallsC, reduceCtorEq, ↓reduceIte, hdeg]
        linarith
    · obtain ⟨i, hi, rfl⟩ := hw
      simp only [regionWallsC, Sum.inl.injEq, hi, ↓reduceIte, regionWallsO,
        ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
        ContinuousAffineMap.coe_const, Function.const_apply, pXi_apply, smul_eq_mul]
      exact (rescale_iff₅ hr _).2 (h2 i hi)

end CornerGauges

section Core

variable [FiniteDimensional ℝ E]

/-- On a corner prism, the height is `ξ_{i₀}` times its value at the vertex `i₀`. -/
theorem sub_eq_mul_of_corner {k : ℕ} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} {i₀ : Fin (k + 1)}
    (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) {x : Fin (k + 1) → ℝ}
    (hx : ∑ i, x i = 1) :
    b x - a x = x i₀ * (b (Pi.single i₀ 1) - a (Pi.single i₀ 1)) := by
  classical
  rw [affine_eq_sum_single b hx, affine_eq_sum_single a hx, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i₀]
  · ring
  · intro l _ hl
    have hsimp : (Pi.single l (1 : ℝ) : Fin (k + 1) → ℝ) ∈ modelSimplex k :=
      ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have := hdeg _ hsimp (by simp [Ne.symm hl])
    rw [this]; ring
  · simp

/-- **The core of C2 for a corner prism**: the small sublevel sets of
`min (min ψ (κ_F' / 8L)) κ_C` and of `min ψ (κ_F' / 8L)` are PL homeomorphic, by a map that is the
identity off any given open set `U` around the prism inside `int P`. -/
theorem eventually_plEquiv_core_corner {k m : ℕ} {Λ : E →ᴬ[ℝ] ((Fin (k + 1) → ℝ) × ℝ)}
    {ζ : E →ᴬ[ℝ] (Fin m → ℝ)} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} {i₀ : Fin (k + 1)}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} (had : PrismAdmissible a b)
    (hdeg : ∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x)
    (hsum : ∀ y, ∑ i, (Λ y).1 i = 1)
    (hφ : ∀ p : (Fin (k + 1) → ℝ) × ℝ, ∑ i, p.1 i = 1 → Λ (φ p) = p ∧ ζ (φ p) = 0)
    (hrec : ∀ y, ζ y = 0 → y = φ (Λ y))
    (hΛe : Λ.contLinear (φ.linear (0, 1)) = (0, 1)) (hζe : ζ.contLinear (φ.linear (0, 1)) = 0)
    {P : Set E} (hP : IsCompactPolyhedron P) {U : Set E} (hU : IsOpen U)
    (hCU : φ '' prism a b ⊆ U) (hUP : U ⊆ interior P)
    {ψ : E → ℝ} (hψ : TauCeti.IsPLOn ψ P) (hψ0 : ∀ y ∈ P, 0 ≤ ψ y)
    {L : ℝ} (hL1 : 1 ≤ L) (hLψ : ∀ y ∈ P, gaugeFC Λ ζ a b i₀ y ≤ L * (ψ y + gaugeC Λ ζ a b y))
    {κ : Type} [Fintype κ] (g : κ → E →ᴬ[ℝ] ℝ) (hg : ∀ p ∈ prism a b, ∀ c, g c (φ p) = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv
      {y ∈ P | min (min (ψ y) (gaugeFC Λ ζ a b i₀ y / (8 * L))) (gaugeC Λ ζ a b y) ≤ ε}
      {y ∈ P | min (ψ y) (gaugeFC Λ ζ a b i₀ y / (8 * L)) ≤ ε},
      (∀ y : {y ∈ P | min (min (ψ y) (gaugeFC Λ ζ a b i₀ y / (8 * L))) (gaugeC Λ ζ a b y) ≤ ε},
        (y : E) ∉ U → (Φ.toHomeomorph y : E) = y) ∧
      ∀ y : {y ∈ P | min (min (ψ y) (gaugeFC Λ ζ a b i₀ y / (8 * L))) (gaugeC Λ ζ a b y) ≤ ε},
        ((∀ c, g c (Φ.toHomeomorph y : E) = 0) ↔ ∀ c, g c (y : E) = 0) := by
  classical
  have hL : 0 < L := by linarith
  have hCP : φ '' prism a b ⊆ P := hCU.trans (hUP.trans interior_subset)
  set d := b (Pi.single i₀ 1) - a (Pi.single i₀ 1)
  set c₀ : Fin (k + 1) → ℝ := fun _ => 1 / (k + 1)
  have hc₀ : c₀ ∈ modelSimplex k := ⟨fun _ => by positivity, by simp [c₀]; field_simp⟩
  have hδ : 0 < b c₀ - a c₀ := sub_pos.2 (had.2 c₀ hc₀ fun _ => by positivity)
  have hd : 0 < d := by
    have h := sub_eq_mul_of_corner hdeg hc₀.2
    rw [h] at hδ
    exact pos_of_mul_pos_right hδ (by positivity)
  -- the sublevel sets of `κ_C` in `P` eventually lie in `U`
  have hκc : ContinuousOn (gaugeC Λ ζ a b) P := (isPLOn_gaugeC Λ ζ a b P).continuousOn
  have hsubU := eventually_sublevel_subset hP.isCompact hκc (fun y _ => gaugeC_nonneg Λ ζ a b y) hU
    fun y _ h0 => hCU ((gaugeC_eq_zero_iff Λ ζ a b hsum hφ hrec y).1 h0)
  set X₀ := min (min (1 / ((k : ℝ) + 1)) (b c₀ - a c₀)) (min (1 / (2 * ((k : ℝ) + 1))) (d / 2))
  have hX₀ : 0 < X₀ := lt_min (lt_min (by positivity) hδ) (lt_min (by positivity) (by positivity))
  set ε₀ := X₀ / (8 * L)
  have hε₀ : 0 < ε₀ := div_pos hX₀ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε₀, hsubU] with ε ⟨hε, hεε₀⟩ hεU
  set r := 8 * L * ε with hr_def
  set s := ε
  have hr : 0 < r := by positivity
  have hrX : r < X₀ := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * L)).1 hεε₀
    simp only [hr_def]; linarith
  have hrc : r < 1 / ((k : ℝ) + 1) := hrX.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrδ : r < b c₀ - a c₀ := hrX.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrk : r < 1 / (2 * ((k : ℝ) + 1)) :=
    hrX.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrd : r < d / 2 := hrX.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrs : s < r := by simp only [hr_def, s]; nlinarith
  -- the region
  set R := moveRegionC Λ ζ a b i₀ r s with hRdef
  have hRmem := mem_moveRegionC Λ ζ a b i₀ (s := s) hr
  have hRC : ∀ y ∈ R, gaugeC Λ ζ a b y ≤ s := fun y hy => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hRmem y).1 hy
    have hi₀ : 0 ≤ (Λ y).1 i₀ := by
      have h := sub_eq_mul_of_corner hdeg (hsum y)
      have hpos : 0 < (Λ y).1 i₀ * d := by rw [← h]; linarith
      exact (pos_of_mul_pos_left hpos hd.le).le
    refine (gaugeC_le_iff Λ ζ a b hε.le y).2 ⟨fun i => ?_, by linarith, h5, h2⟩
    by_cases hi : i = i₀
    · subst hi; linarith
    · linarith [h1 i hi]
  have hRF : ∀ y ∈ R, r / 2 ≤ gaugeFC Λ ζ a b i₀ y := fun y hy => by
    obtain ⟨h1, -, -, h4, -⟩ := (hRmem y).1 hy
    refine le_trans ?_ (le_max_right _ _)
    refine Finset.le_inf' _ _ fun c _ => ?_
    rcases c with _ | ⟨i, hi⟩
    · simp only [gaugeKFamC, ContinuousAffineMap.sub_apply, pTau_apply, pOf_apply]; linarith
    · exact h1 i hi
  have hsep : ∀ y ∈ R, y ∈ P → 3 * ε ≤ ψ y := fun y hy hyP => by
    have h1 := hLψ y hyP
    have h2 := hRC y hy
    have h3 := hRF y hy
    have : L * (3 * ε) ≤ L * ψ y := by simp only [hr_def, s] at h2 h3; nlinarith
    exact le_of_mul_le_mul_left this hL
  have hnotfr : ∀ y ∈ R, y ∈ P → y ∈ interior P := fun y hy hyP =>
    hUP (hεU ⟨hyP, hRC y hy⟩)
  set y₀ := φ (c₀, a c₀ + r)
  have hsc₀ : ∑ i, c₀ i = 1 := hc₀.2
  obtain ⟨hΛy₀, hζy₀⟩ : Λ y₀ = (c₀, a c₀ + r) ∧ ζ y₀ = 0 := hφ (c₀, a c₀ + r) hsc₀
  have hy₀R : y₀ ∈ R := by
    rw [hRmem, hΛy₀, hζy₀]
    refine ⟨fun i _ => ?_, fun j => by simp [hε.le], by simp only; linarith, by simp; linarith,
      by simp; linarith⟩
    show r / 2 ≤ 1 / ((k : ℝ) + 1)
    linarith
  have hy₀P : y₀ ∈ P := hCP ⟨_, ⟨hc₀, by simp; linarith, by simp; linarith⟩, rfl⟩
  have hRconv : Convex ℝ R := by
    rw [hRdef, moveRegionC, absRegionE_eq]
    exact (isConvexPolyhedron_setOf_forall _).convex
  have hP_closed := hP.isClosed
  have hRP : R ⊆ P := by
    have := hRconv.isPreconnected.subset_left_of_subset_union isOpen_interior
      hP_closed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      (fun y hy => by
        by_cases hyP : y ∈ P
        · exact Or.inl (hnotfr y hy hyP)
        · exact Or.inr hyP)
      ⟨y₀, hy₀R, hnotfr y₀ hy₀R hy₀P⟩
    exact this.trans interior_subset
  have hRU : R ⊆ U := fun y hy => hεU ⟨hRP hy, hRC y hy⟩
  have hRψ : ∀ y ∈ R, ε < ψ y := fun y hy => by
    have := hsep y hy (hRP hy); linarith
  have h8L : 0 < 8 * L := by positivity
  have hdivF : ∀ y, gaugeFC Λ ζ a b i₀ y / (8 * L) ≤ ε ↔ gaugeFC Λ ζ a b i₀ y ≤ r := fun y => by
    rw [div_le_iff₀ h8L, hr_def, mul_comm ε]
  set NY := {y ∈ P | min (ψ y) (gaugeFC Λ ζ a b i₀ y / (8 * L)) ≤ ε}
  set NX := {y ∈ P | min (min (ψ y) (gaugeFC Λ ζ a b i₀ y / (8 * L))) (gaugeC Λ ζ a b y) ≤ ε}
  have hNY : IsCompactPolyhedron NY := isCompactPolyhedron_sublevel hP
    (isPLOn_min hψ (isPLOn_const_mul (isPLOn_gaugeFC Λ ζ a b i₀ P) (1 / (8 * L)) |>.congr
      fun y _ => by simp only; ring))
    (fun y hy => le_min (hψ0 y hy) (div_nonneg (le_trans (gaugeC_nonneg Λ ζ a b y)
      (gaugeC_le_gaugeFC Λ ζ a b i₀ y)) h8L.le)) ε
  have hNX : NX = R ∪ NY := by
    ext y
    simp only [NX, NY, mem_union, mem_ofPred_eq, min_le_iff, hdivF]
    constructor
    · rintro ⟨hyP, (h | h) | h⟩
      · exact Or.inr ⟨hyP, Or.inl h⟩
      · exact Or.inr ⟨hyP, Or.inr h⟩
      · by_cases hF : gaugeFC Λ ζ a b i₀ y ≤ r
        · exact Or.inr ⟨hyP, Or.inr hF⟩
        left
        rw [gaugeFC_le_iff, not_and_or, not_or] at hF
        have hF' : ¬ (Λ y).2 - a (Λ y).1 ≤ r ∧ ∀ i, i ≠ i₀ → ¬ (Λ y).1 i ≤ r := by
          rcases hF with hF | ⟨hF1, hF2⟩
          · exact absurd (h.trans hrs.le) hF
          · exact ⟨hF1, fun i hi hle => hF2 ⟨i, hi, hle⟩⟩
        obtain ⟨h1, h2, h3, h4⟩ := (gaugeC_le_iff Λ ζ a b hε.le y).1 h
        refine (hRmem y).2 ⟨fun i hi => ?_, h4, ?_, ?_, h3⟩
        · have := not_le.1 (hF'.2 i hi); linarith
        · have := not_le.1 hF'.1; linarith
        · have := not_le.1 hF'.1; linarith
    · rintro (hy | ⟨hyP, h | h⟩)
      · exact ⟨hRP hy, Or.inr (hRC y hy)⟩
      · exact ⟨hyP, Or.inl (Or.inl h)⟩
      · exact ⟨hyP, Or.inl (Or.inr h)⟩
  have hcup : NY ∩ R = moveCupC Λ ζ a b i₀ r s := by
    ext y
    rw [mem_moveCupC Λ ζ a b i₀ hr, mem_inter_iff, and_comm]
    refine and_congr_right fun hy => ?_
    simp only [NY, mem_ofPred_eq, min_le_iff, hdivF, gaugeFC_le_iff]
    have hψy := hRψ y hy
    constructor
    · rintro ⟨-, h | ⟨-, h⟩⟩
      · exact absurd h (not_le.2 hψy)
      · rintro ⟨h1, h2⟩
        rcases h with h | ⟨i, hi, hle⟩
        · linarith
        · linarith [h1 i hi]
    · intro h
      refine ⟨hRP hy, Or.inr ⟨(hRC y hy).trans hrs.le, ?_⟩⟩
      by_contra hc
      push Not at hc
      exact h ⟨fun i hi => hc.2 i hi, by linarith [hc.1]⟩
  -- the vertical direction, rescaled
  set e' := (r / 2) • φ.linear (0, 1)
  have hΛ' : Λ e' = Λ 0 + (0, r / 2) := by
    have := Λ.map_vadd 0 e'
    rw [vadd_eq_add, add_zero, vadd_eq_add] at this
    rw [this, map_smul, hΛe]
    ext <;> simp [add_comm]
  have hζ' : ζ e' = ζ 0 := by
    have := ζ.map_vadd 0 e'
    rw [vadd_eq_add, add_zero, vadd_eq_add] at this
    rw [this, map_smul, hζe, smul_zero, zero_add]
  have he : (regionTau Λ r).contLinear e' = 1 := by
    rw [contLinear_eq_sub]
    simp only [regionTau, ContinuousAffineMap.smul_apply, pTau_apply, hΛ', Prod.snd_add,
      smul_eq_mul]
    field_simp
    ring
  have hLe0 : ∀ i, (regionWallsO Λ ζ a b r s i).contLinear e' = 0 := by
    intro i
    rw [contLinear_eq_sub]
    rcases i with i | (j | j) | _ <;>
      simp [regionWallsO, hΛ', hζ']
  have hLe : ∀ w, (regionWallsC Λ ζ a b i₀ r s w).contLinear e' = 0 := by
    intro w
    unfold regionWallsC
    split_ifs
    · exact hLe0 _
    · exact hLe0 _
  have hαe : (regionBot Λ a r).contLinear e' = 0 := by
    rw [contLinear_eq_sub]; simp [regionBot, hΛ']
  have hβe : (regionTop Λ b r s).contLinear e' = 0 := by
    rw [contLinear_eq_sub]; simp [regionTop, hΛ']
  -- the corner point
  set ξ₁ : Fin (k + 1) → ℝ :=
    fun i => 3 * r / 4 + (if i = i₀ then 1 - ((k : ℝ) + 1) * (3 * r / 4) else 0)
  have hξ₁ : ∑ i, ξ₁ i = 1 := by
    simp only [ξ₁, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    push_cast
    ring
  have hξ₁i₀ : ξ₁ i₀ = 1 - (k : ℝ) * (3 * r / 4) := by simp only [ξ₁, ↓reduceIte]; ring
  have hξ₁i : ∀ i, i ≠ i₀ → ξ₁ i = 3 * r / 4 := fun i hi => by simp [ξ₁, hi]
  set y₁ := φ (ξ₁, a ξ₁ + 3 * r / 4)
  obtain ⟨hΛy₁, hζy₁⟩ : Λ y₁ = (ξ₁, a ξ₁ + 3 * r / 4) ∧ ζ y₁ = 0 := hφ _ hξ₁
  have hk2 : (k : ℝ) * (3 * r / 4) ≤ 1 / 2 := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have h2 : r * (2 * ((k : ℝ) + 1)) < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))).1 hrk
      linarith
    nlinarith
  have hdeg₁ : r - s < b ξ₁ - a ξ₁ := by
    rw [sub_eq_mul_of_corner hdeg hξ₁, hξ₁i₀]
    nlinarith
  have hba : r < b ξ₁ - a ξ₁ := by
    rw [sub_eq_mul_of_corner hdeg hξ₁, hξ₁i₀]
    nlinarith
  have hy₁C : ∀ c, g c y₁ = 0 := by
    refine hg _ ⟨⟨fun i => ?_, hξ₁⟩, by simp only; linarith, by simp only; linarith⟩
    show 0 ≤ ξ₁ i
    by_cases hi : i = i₀
    · rw [hi, hξ₁i₀]; linarith
    · rw [hξ₁i i hi]; positivity
  have hint : ∃ y, (∀ j ∈ attachedC (m := m) i₀,
      -1 < regionWallsC Λ ζ a b i₀ r s j y ∧ regionWallsC Λ ζ a b i₀ r s j y < 0) ∧
      (∀ i ∉ attachedC (m := m) i₀, 0 < regionWallsC Λ ζ a b i₀ r s i y) ∧
      regionTau Λ r y = regionBot Λ a r y - 1 / 2 ∧ ∀ c, g c y = 0 := by
    refine ⟨y₁, fun j hj => ?_, fun w hw => ?_, ?_, hy₁C⟩
    rotate_right
    · simp only [regionTau, regionBot, ContinuousAffineMap.smul_apply, pTau_apply,
        ContinuousAffineMap.add_apply, pOf_apply, hΛy₁, ContinuousAffineMap.coe_const,
        Function.const_apply, smul_eq_mul]
      field_simp
      ring
    · obtain ⟨i, hi, rfl⟩ := hj
      simp only [regionWallsC, Sum.inl.injEq, hi, ↓reduceIte, regionWallsO,
        ContinuousAffineMap.smul_apply, ContinuousAffineMap.sub_apply,
        ContinuousAffineMap.coe_const, Function.const_apply, pXi_apply, hΛy₁, smul_eq_mul,
        hξ₁i i hi]
      constructor
      · rw [show 2 / r * (3 * r / 4 - r) = -1 / 2 by field_simp; ring]; norm_num
      · rw [show 2 / r * (3 * r / 4 - r) = -1 / 2 by field_simp; ring]; norm_num
    · rcases w with i | (j | j) | _
      · have hi : i = i₀ := by
          by_contra h
          exact hw (inl_mem_attachedC i₀ h)
        subst hi
        simp only [regionWallsC, ↓reduceIte, regionWallsO, ContinuousAffineMap.sub_apply,
          pOf_apply, hΛy₁, ContinuousAffineMap.coe_const, Function.const_apply]
        linarith
      · simp only [regionWallsC, reduceCtorEq, ↓reduceIte, regionWallsO,
          ContinuousAffineMap.sub_apply, pZ_apply, hζy₁, ContinuousAffineMap.coe_const,
          Function.const_apply, Pi.zero_apply, sub_zero]
        exact hε
      · simp only [regionWallsC, reduceCtorEq, ↓reduceIte, regionWallsO,
          ContinuousAffineMap.add_apply, pZ_apply, hζy₁, ContinuousAffineMap.coe_const,
          Function.const_apply, Pi.zero_apply, add_zero]
        exact hε
      · simp only [regionWallsC, reduceCtorEq, ↓reduceIte, regionWallsO,
          ContinuousAffineMap.sub_apply, pOf_apply, hΛy₁, ContinuousAffineMap.coe_const,
          Function.const_apply]
        linarith
  have hRclosed : IsClosed R := by
    rw [hRdef, moveRegionC, absRegionE_eq]
    exact (isConvexPolyhedron_setOf_forall _).isClosed
  have hcpt : IsCompact R := hP.isCompact.of_isClosed_subset hRclosed hRP
  have hαβ : ∀ y ∈ R, regionBot Λ a r y ≤ regionTop Λ b r s y := fun y hy => by
    obtain ⟨-, -, h3, -, -⟩ := (hRmem y).1 hy
    simp only [regionBot, regionTop, ContinuousAffineMap.smul_apply, ContinuousAffineMap.add_apply,
      pOf_apply, ContinuousAffineMap.coe_const, Function.const_apply, smul_eq_mul]
    exact (rescale_iff₂ hr _ _).2 (by linarith)
  obtain ⟨Φ, hΦid, -, hΦg⟩ := exists_plEquiv_absorb_corner (regionWallsC Λ ζ a b i₀ r s)
    (attachedC i₀) (regionTau Λ r) (regionBot Λ a r) (regionTop Λ b r s) he hLe hαe hβe g hint
    hcpt hαβ hNY hNX hcup
  exact ⟨Φ, fun y hy => hΦid y fun hyR => hy (hRU hyR), hΦg⟩

end Core

end TopComb
