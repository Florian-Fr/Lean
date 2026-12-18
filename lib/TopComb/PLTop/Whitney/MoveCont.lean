module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# Continuity of the moved sheet

The injective Whitney move (`PLTop/Whitney/InjStatement.lean`) replaces the sheet `F` on the image
of the box chart `χ : [-T, 1 + T] × B̄(0, ε₁) → ℝ^p` by the sweep `Φ`: `F' u = Φ (χ⁻¹ u)` on
`χ(K)`, `F' = F` off it. The sweep equals `F ∘ χ` outside a compact `K'` inside the open box `O`.

* `continuousOn_invFunOn_image`: the inverse of a continuous injection of a compact set is
  continuous on the image.
* `continuousOn_moved`: `F'` is continuous wherever `F` is. Near a point of `χ(O)` it is
  `Φ ∘ χ⁻¹`, and `χ(O)` is open by invariance of domain (TauCeti's
  `IsOpen.image_of_continuousOn_of_injOn`; `ℝ × ℝ^{p'}` and `ℝ^{p' + 1}` have the same dimension);
  off the compact `χ(K')` it is `F`.
* `moved_eq_of_notMem`, `moved_chart`: `F' = F` off `χ(K')`, and `F' (χ x) = Φ x` on `K`.
-/

noncomputable section

open Set Filter Topology Function

namespace TopComb

namespace InjMove

/-- **The inverse of a continuous injection of a compact set is continuous** on the image. -/
theorem continuousOn_invFunOn_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {χ : X → Y} {K : Set X} (hK : IsCompact K) (hχ : ContinuousOn χ K)
    (hinj : InjOn χ K) : ContinuousOn (invFunOn χ K) (χ '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨χ '' (C ∩ K), ((hK.inter_left hC).image_of_continuousOn
    (hχ.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hyC, x, hxK, rfl⟩
    have hx : invFunOn χ K (χ x) ∈ K := (surjOn_image χ K).mapsTo_invFunOn ⟨x, hxK, rfl⟩
    refine ⟨⟨invFunOn χ K (χ x), ⟨hyC, hx⟩, ?_⟩, x, hxK, rfl⟩
    exact (surjOn_image χ K).rightInvOn_invFunOn ⟨x, hxK, rfl⟩
  · rintro ⟨⟨x, ⟨hxC, hxK⟩, rfl⟩, -⟩
    refine ⟨?_, x, hxK, rfl⟩
    rw [hinj.leftInvOn_invFunOn hxK]
    exact hxC

variable {p' : ℕ} {V : Type*}

/-- The moved sheet: `Φ ∘ χ⁻¹` on `χ(K)`, `F` off it. -/
def moved (χ : ℝ × (Fin p' → ℝ) → Fin (p' + 1) → ℝ) (K : Set (ℝ × (Fin p' → ℝ)))
    (Φ : ℝ × (Fin p' → ℝ) → V) (F : (Fin (p' + 1) → ℝ) → V) : (Fin (p' + 1) → ℝ) → V :=
  open Classical in (χ '' K).piecewise (fun u => Φ (invFunOn χ K u)) F

/-- On the chart the moved sheet is the sweep. -/
theorem moved_chart {χ : ℝ × (Fin p' → ℝ) → Fin (p' + 1) → ℝ} {K : Set (ℝ × (Fin p' → ℝ))}
    (hinj : InjOn χ K) (Φ : ℝ × (Fin p' → ℝ) → V) (F : (Fin (p' + 1) → ℝ) → V) {x}
    (hx : x ∈ K) : moved χ K Φ F (χ x) = Φ x := by
  classical
  rw [moved, piecewise_eq_of_mem _ _ _ (mem_image_of_mem χ hx), hinj.leftInvOn_invFunOn hx]

/-- Off `χ(K')` the moved sheet is `F`, if the sweep is `F ∘ χ` on `K \ K'`. -/
theorem moved_eq_of_notMem {χ : ℝ × (Fin p' → ℝ) → Fin (p' + 1) → ℝ}
    {K K' : Set (ℝ × (Fin p' → ℝ))} (hinj : InjOn χ K) {Φ : ℝ × (Fin p' → ℝ) → V}
    {F : (Fin (p' + 1) → ℝ) → V} (hΦF : ∀ x ∈ K, x ∉ K' → Φ x = F (χ x)) {u}
    (hu : u ∉ χ '' K') : moved χ K Φ F u = F u := by
  classical
  by_cases huK : u ∈ χ '' K
  · obtain ⟨x, hx, rfl⟩ := huK
    rw [moved_chart hinj Φ F hx]
    exact hΦF x hx fun hx' => hu ⟨x, hx', rfl⟩
  · rw [moved, piecewise_eq_of_notMem _ _ _ huK]

/-- **Continuity of the moved sheet.** Let `χ` be continuous and injective on a compact `K`, with
an open `O ⊆ K` and a compact `K' ⊆ O`, let the sweep `Φ` be continuous on `K` and equal to
`F ∘ χ` on `K \ K'`. Then the moved sheet is continuous wherever `F` is. -/
theorem continuousOn_moved [TopologicalSpace V] {χ : ℝ × (Fin p' → ℝ) → Fin (p' + 1) → ℝ}
    {K O K' : Set (ℝ × (Fin p' → ℝ))} (hK : IsCompact K) (hχ : ContinuousOn χ K)
    (hinj : InjOn χ K) (hO : IsOpen O) (hOK : O ⊆ K) (hK' : IsCompact K') (hK'O : K' ⊆ O)
    {Φ : ℝ × (Fin p' → ℝ) → V} (hΦ : ContinuousOn Φ K) {F : (Fin (p' + 1) → ℝ) → V}
    (hΦF : ∀ x ∈ K, x ∉ K' → Φ x = F (χ x)) {A : Set (Fin (p' + 1) → ℝ)}
    (hF : ContinuousOn F A) : ContinuousOn (moved χ K Φ F) A := by
  classical
  intro u hu
  -- the image of the open box is open (invariance of domain)
  have hχO : IsOpen (χ '' O) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℝ × (Fin p' → ℝ)) (F := Fin (p' + 1) → ℝ) hO
      (hχ.mono hOK) (hinj.mono hOK) (by simp [Module.finrank_prod, add_comm])
  have hinv : ContinuousOn (fun u => Φ (invFunOn χ K u)) (χ '' K) :=
    hΦ.comp (continuousOn_invFunOn_image hK hχ hinj) (surjOn_image χ K).mapsTo_invFunOn
  by_cases huO : u ∈ χ '' O
  · -- near `u` the moved sheet is `Φ ∘ χ⁻¹`
    have hn : χ '' O ∈ 𝓝 u := hχO.mem_nhds huO
    have heq : (fun u => Φ (invFunOn χ K u)) =ᶠ[𝓝 u] moved χ K Φ F := by
      filter_upwards [hn] with v hv
      rw [moved, piecewise_eq_of_mem _ _ _ (image_mono hOK hv)]
    exact ((hinv.continuousAt (mem_of_superset hn (image_mono hOK))).congr heq).continuousWithinAt
  · -- off `χ(K')` the moved sheet is `F`
    have hK'c : IsClosed (χ '' K') :=
      (hK'.image_of_continuousOn (hχ.mono (hK'O.trans hOK))).isClosed
    have hu' : u ∉ χ '' K' := fun h => huO (image_mono hK'O h)
    have heq : moved χ K Φ F =ᶠ[𝓝[A] u] F := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hK'c.isOpen_compl.mem_nhds hu')] with v hv
      exact moved_eq_of_notMem hinj hΦF hv
    exact (hF u hu).congr_of_eventuallyEq heq (moved_eq_of_notMem hinj hΦF hu')

end InjMove

end TopComb
