module

public import TopComb.OddFunctionTubes.EuclideanCut
public import TopComb.InvolutionSignature.CutIndex

/-!
# The index of an involution and odd functions

The sets of `TopComb.OddFunctionTubes.TubeCut` for an odd function with a tube and a collar are cut
data in the sense of `TopComb.InvolutionSignature.Cut` (`TopComb.OddFunctionTubes.IsTubeOf.cut`),
and the classes of `low ∪ part` are detected by `core`
(`TopComb.OddFunctionTubes.IsTubeOf.exists_detects`, and
`TopComb.OddFunctionTubes.exists_euclidean_detects` for a Euclidean space).

This is the geometric part of the additivity of the index in Bredon, *Introduction to Compact
Transformation Groups*, Section VI.8.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TopComb.InvolutionSignature

open scoped ContDiff

namespace TopComb.OddFunctionTubes

namespace IsTubeOf

variable {X : Type} {P : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] {T : X → X}
  {f r : X → ℝ} {A W : P → ℝ} {k : ℝ → P → P} {τ : P → P} {e : P → X} {S a δ : ℝ}
  {c : X → ℝ → X}

/-- **The cut data of an odd function** with a tube and a collar: the sets `low = {f < g, r < a +
3}`, `part = {A + W < S} ∪ {r > a + 2}`, `core` and `fin = {r > a + 4}`. -/
def cut (h : IsTubeOf T f A W k τ e S) (hc : IsCollarOf T f r a c) (hδ : 0 < δ) (hδS : 8 * δ < S) :
    Cut X where
  T := ⟨T, hc.continuous_invol⟩
  invol := hc.invol
  fin := {x | a + 4 < r x}
  isOpen_fin := isOpen_lt continuous_const hc.continuous_level
  mapsTo_fin x hx := lt_of_lt_of_eq hx (hc.level_invol x).symm
  low := h.low r a δ
  isOpen_low := h.isOpen_low hc
  part := h.part r a
  isOpen_part := h.isOpen_part hc
  mapsTo_part := h.mapsTo_part hc
  fin_subset := h.fin_subset_part
  cover := h.cover hc hδ hδS
  core := h.core r a δ
  isOpen_core := h.isOpen_core hc
  core_disj_fin x hx := fun (hx' : a + 4 < r x) => by
    rcases hx with ⟨-, h1⟩ | ⟨-, h1⟩ <;> linarith
  core_disj_up _ hx := h.invol_notMem_low hc hx

/-- The complement of the neighbourhood of infinity is compact. -/
theorem isCompact_compl_fin (h : IsTubeOf T f A W k τ e S) (hc : IsCollarOf T f r a c) (hδ : 0 < δ)
    (hδS : 8 * δ < S) : IsCompact (h.cut hc hδ hδS).finᶜ := by
  convert hc.isCompact_le (a + 4) using 1
  exact Set.ext fun x => not_lt (a := a + 4) (b := r x)

/-- **The classes of** `low ∪ part` **are detected by** `core`, for small `δ`, if `f` is a
coordinate function near its zeros outside of the zero section of the tube. -/
theorem exists_detects (h : IsTubeOf T f A W k τ e S) (hc : IsCollarOf T f r a c)
    (hr : ∀ p, A p + W p < 4 * S → r (e p) < a)
    (hf : ∀ x, f x = 0 → 0 < h.level x →
      HasFlatChart (fun p : X × ℝ => (f p.1 : ℂ) + p.2 * Complex.I) (x, 0)) :
    ∃ δ₀, 0 < δ₀ ∧ 128 * δ₀ ≤ S ∧ ∀ δ (hδ : 0 < δ) (hδS : 8 * δ < S), δ ≤ δ₀ →
      ∀ (K : Type) [CommRing K] (m : ℕ), (h.cut hc hδ hδS).Detects K m := by
  obtain ⟨δ₀, h1, h2, h3⟩ := h.exists_homotopic_core hc hr hf
  refine ⟨δ₀, h1, h2, fun δ hδ hδS hδ' K _ m => ?_⟩
  obtain ⟨ψ, ⟨H⟩, hψ⟩ := h3 δ hδ hδ'
  exact (h.cut hc hδ hδS).detects_of_homotopy ψ H hψ m

end IsTubeOf

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E} {f : E → ℝ} {ρ R : ℝ}
  {e : totalSpace (fixedCritical J f) (normalPart J) → E} {H : E → E × E × E}

/-- **Cut data for an odd function on a Euclidean space.** Under the hypotheses of
`TopComb.OddFunctionTubes.exists_euclidean_cut` the classes of `low ∪ part` are detected by `core`,
for all small `δ`. -/
theorem exists_euclidean_detects (h : IsOddTransverse J f) (he : IsOddTube J f ρ e H) (hR : 0 < R)
    (hb : ∀ z, f z = 0 → fderiv ℝ f z = 0 → J z = z ∧ ‖z‖ < R)
    (hJn : ∀ z, R < ‖z‖ → ‖J z‖ = ‖z‖)
    (hfr : ∀ z, R ≤ ‖z‖ → ∀ t : ℝ, 1 ≤ t → f (t • z) = f z) :
    ∃ (S a δ₀ : ℝ) (ht : IsTubeOf J f fstSq sndSq shrinkTotal swapTotal e S)
      (hc : IsCollarOf J f (fun z => max ‖z‖ R) a fun z q => (q / ‖z‖) • z),
      R < a ∧ 4 * S ≤ ρ ^ 2 ∧ (∀ p, fstSq p + sndSq p < 4 * S → max ‖e p‖ R < a) ∧
      0 < δ₀ ∧ 128 * δ₀ ≤ S ∧ ∀ δ (hδ : 0 < δ) (hδS : 8 * δ < S), δ ≤ δ₀ →
        ∀ (K : Type) [CommRing K] (m : ℕ), (ht.cut hc hδ hδS).Detects K m := by
  obtain ⟨S, a, ht, h1, h2, hc, h3, δ₀, h4, h5, h6⟩ := exists_euclidean_cut h he hR hb hJn hfr
  refine ⟨S, a, δ₀, ht, hc, h1, h2, h3, h4, h5, fun δ hδ hδS hδ' K _ m => ?_⟩
  obtain ⟨ψ, ⟨G⟩, hψ⟩ := h6 δ hδ hδ'
  exact (ht.cut hc hδ _).detects_of_homotopy ψ G hψ m

end TopComb.OddFunctionTubes
