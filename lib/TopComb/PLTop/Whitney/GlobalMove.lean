module

public import TopComb.PLTop.Whitney.SheetSep
public import TopComb.PLTop.Whitney.LocalMoveStatement
public import TopComb.PLTop.Whitney.Sweep
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

/-!
# The Whitney moves of an immersion with paired double points, in chart form

2107.09816, Theorem 1.7(b), track S3, item F: a continuous map `f : M → ℝ^d`, `d = 2p`, of a
compact space whose double points come in Whitney pairs given in chart form
(`WhitneyChartPair`) is replaced by a continuous injection, assuming the PL Whitney move for cells
`WhitneyMoveCellsIn d` (`PLTop/Whitney/LocalMoveStatement.lean`).

A Whitney pair in chart form (`WhitneyChartPair.IsFor`): two charts `ψ_F`, `ψ_G` of `M` whose
unit cubes are disjoint, such that `F_s = f ∘ ψ_F` and `G_s = f ∘ ψ_G` are `C¹` on `I^p` with
injective derivatives, meet in `X = F_s u_X = G_s v_X ≠ Y = F_s u_Y = G_s v_Y`, transversally,
with opposite signs; the Whitney arcs are the segments `[u_X, u_Y]`, `[v_X, v_Y]`, and the cone
from `c` over the Whitney circle meets `f(M)` only in the circle.

* `exists_move_of_whitneyChartPair` (one pair): the sheets are replaced by PL secant
  approximations near the Whitney arcs (`exists_pl_sheet`), mixed with `F_s`, `G_s` by cut-offs,
  and the PL move is applied inside a small neighbourhood of the cone. The new map is continuous,
  equals `f` off the two chart cubes, differs from `f` only inside a given open set `O ⊇ cone`,
  and its double points are those of `f` off the cubes.
* `exists_injective_of_whitneyChartPairs` (all pairs): induction over the pairs.
-/

noncomputable section

open Set Metric Filter Topology Module

namespace TopComb

/-- A pair of double points of a map `M → ℝ^d` in chart form: two charts `eF`, `eG` of `M` on
`ℝ^p`, the preimages `u_X, u_Y` (in the chart `eF`) and `v_X, v_Y` (in `eG`), and the apex `c` of
the cone over the Whitney circle. -/
structure WhitneyChartPair (p d : ℕ) (M : Type*) [TopologicalSpace M] where
  eF : OpenPartialHomeomorph (Fin p → ℝ) M
  eG : OpenPartialHomeomorph (Fin p → ℝ) M
  uX : Fin p → ℝ
  uY : Fin p → ℝ
  vX : Fin p → ℝ
  vY : Fin p → ℝ
  c : Fin d → ℝ

namespace WhitneyChartPair

variable {p d : ℕ} {M : Type*} [TopologicalSpace M] (P : WhitneyChartPair p d M)

/-- The two chart cubes. -/
def cubes : Set M := P.eF '' unitCube p ∪ P.eG '' unitCube p

/-- The Whitney circle: the images of the Whitney arcs `[u_X, u_Y]` and `[v_X, v_Y]`. -/
def circle (f : M → Fin d → ℝ) : Set (Fin d → ℝ) :=
  (f ∘ P.eF) '' segment ℝ P.uX P.uY ∪ (f ∘ P.eG) '' segment ℝ P.vX P.vY

/-- The cone from `c` over the Whitney circle. -/
def cone (f : M → Fin d → ℝ) : Set (Fin d → ℝ) := coneOver P.c (P.circle f)

/-- `{x, y}` is one of the two double points of the pair. -/
def IsPairOf (x y : M) : Prop :=
  ({x, y} : Set M) = {P.eF P.uX, P.eG P.vX} ∨ ({x, y} : Set M) = {P.eF P.uY, P.eG P.vY}

/-- The Whitney pair `P` of the map `f`, in chart form. -/
structure IsFor (f : M → Fin d → ℝ) : Prop where
  sourceF : unitCube p ⊆ P.eF.source
  sourceG : unitCube p ⊆ P.eG.source
  disjoint : Disjoint (P.eF '' unitCube p) (P.eG '' unitCube p)
  uX_mem : P.uX ∈ interior (unitCube p)
  uY_mem : P.uY ∈ interior (unitCube p)
  vX_mem : P.vX ∈ interior (unitCube p)
  vY_mem : P.vY ∈ interior (unitCube p)
  contDiffF : ContDiffOn ℝ 1 (f ∘ P.eF) (unitCube p)
  contDiffG : ContDiffOn ℝ 1 (f ∘ P.eG) (unitCube p)
  injF : ∀ u ∈ unitCube p, Function.Injective (fderivWithin ℝ (f ∘ P.eF) (unitCube p) u)
  injG : ∀ v ∈ unitCube p, Function.Injective (fderivWithin ℝ (f ∘ P.eG) (unitCube p) v)
  eqX : f (P.eF P.uX) = f (P.eG P.vX)
  eqY : f (P.eF P.uY) = f (P.eG P.vY)
  neXY : f (P.eF P.uX) ≠ f (P.eF P.uY)
  transX : LinearMap.range (fderivWithin ℝ (f ∘ P.eF) (unitCube p) P.uX :
      (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) ⊔
    LinearMap.range (fderivWithin ℝ (f ∘ P.eG) (unitCube p) P.vX :
      (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) = ⊤
  transY : LinearMap.range (fderivWithin ℝ (f ∘ P.eF) (unitCube p) P.uY :
      (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) ⊔
    LinearMap.range (fderivWithin ℝ (f ∘ P.eG) (unitCube p) P.vY :
      (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) = ⊤
  sign : sign₂ (fderivWithin ℝ (f ∘ P.eF) (unitCube p) P.uX : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
      (fderivWithin ℝ (f ∘ P.eG) (unitCube p) P.vX : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ) =
    -sign₂ (fderivWithin ℝ (f ∘ P.eF) (unitCube p) P.uY : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
      (fderivWithin ℝ (f ∘ P.eG) (unitCube p) P.vY : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ)
  cone_inter : P.cone f ∩ range f ⊆ P.circle f

end WhitneyChartPair

theorem isCompact_segment_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    IsCompact (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem mem_thickening_of_dist_lt {E : Type*} [PseudoMetricSpace E] {X : Set E} {a b : E}
    {r s : ℝ} (hab : dist b a < s) (ha : a ∈ thickening r X) : b ∈ thickening (r + s) X := by
  obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.1 ha
  refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
  calc dist b z ≤ dist b a + dist a z := dist_triangle _ _ _
    _ < s + r := add_lt_add hab hdz
    _ = r + s := add_comm _ _

/-- **The Whitney move for one pair**, in chart form. Let `f : M → ℝ^d`, `d = p + p`, `p ≥ 3`, be
continuous on a compact Hausdorff space, with a Whitney pair `P` in chart form whose double points
are the only ones meeting the chart cubes. For every open `O` containing the cone over the Whitney
circle there is a continuous `g`, equal to `f` off the cubes, with values in `O` where it differs
from `f`, whose double points are double points of `f` off the cubes. -/
theorem exists_move_of_whitneyChartPair {p d : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] (hW : WhitneyMoveCellsIn d) (hd : p + p = d) (hp : 3 ≤ p)
    {f : M → Fin d → ℝ} (hf : Continuous f) (P : WhitneyChartPair p d M) (hP : P.IsFor f)
    (hdp : ∀ x y, x ≠ y → f x = f y → x ∈ P.cubes ∨ y ∈ P.cubes → P.IsPairOf x y)
    {O : Set (Fin d → ℝ)} (hO : IsOpen O) (hKO : P.cone f ⊆ O) :
    ∃ g : M → Fin d → ℝ, Continuous g ∧ (∀ x ∉ P.cubes, g x = f x) ∧
      (∀ x, g x = f x ∨ g x ∈ O) ∧
      ∀ x y, x ≠ y → g x = g y → f x = f y ∧ x ∉ P.cubes ∧ y ∉ P.cubes := by
  classical
  set S := unitCube p with hSdef
  set Fs := f ∘ P.eF with hFsdef
  set Gs := f ∘ P.eG with hGsdef
  set segF := segment ℝ P.uX P.uY with hsegFdef
  set segG := segment ℝ P.vX P.vY with hsegGdef
  set Ks := P.cone f with hKsdef
  have huX : P.uX ∈ S := interior_subset hP.uX_mem
  have huY : P.uY ∈ S := interior_subset hP.uY_mem
  have hvX : P.vX ∈ S := interior_subset hP.vX_mem
  have hvY : P.vY ∈ S := interior_subset hP.vY_mem
  /- chart facts -/
  have hFG : ∀ u ∈ S, ∀ v ∈ S, P.eF u ≠ P.eG v := fun u hu v hv h =>
    Set.disjoint_left.1 hP.disjoint (mem_image_of_mem _ hu) (h ▸ mem_image_of_mem _ hv)
  have hFinj : ∀ u ∈ S, ∀ u' ∈ S, P.eF u = P.eF u' → u = u' := fun u hu u' hu' h =>
    P.eF.injOn (hP.sourceF hu) (hP.sourceF hu') h
  have hGinj : ∀ v ∈ S, ∀ v' ∈ S, P.eG v = P.eG v' → v = v' := fun v hv v' hv' h =>
    P.eG.injOn (hP.sourceG hv) (hP.sourceG hv') h
  have hFc : ∀ u ∈ S, P.eF u ∈ P.cubes := fun u hu => Or.inl (mem_image_of_mem _ hu)
  have hGc : ∀ v ∈ S, P.eG v ∈ P.cubes := fun v hv => Or.inr (mem_image_of_mem _ hv)
  /- the double points through a sheet -/
  have hsideF : ∀ u ∈ S, ∀ y, f y = Fs u →
      y = P.eF u ∨ (u = P.uX ∧ y = P.eG P.vX) ∨ (u = P.uY ∧ y = P.eG P.vY) := by
    intro u hu y hy
    by_cases hyu : y = P.eF u
    · exact Or.inl hyu
    right
    rcases hdp y (P.eF u) hyu hy (Or.inr (hFc u hu)) with h | h
    · rcases Set.pair_eq_pair_iff.1 h with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact absurd h2 (hFG u hu P.vX hvX)
      · exact Or.inl ⟨hFinj u hu P.uX huX h2, h1⟩
    · rcases Set.pair_eq_pair_iff.1 h with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact absurd h2 (hFG u hu P.vY hvY)
      · exact Or.inr ⟨hFinj u hu P.uY huY h2, h1⟩
  have hsideG : ∀ v ∈ S, ∀ y, f y = Gs v →
      y = P.eG v ∨ (v = P.vX ∧ y = P.eF P.uX) ∨ (v = P.vY ∧ y = P.eF P.uY) := by
    intro v hv y hy
    by_cases hyv : y = P.eG v
    · exact Or.inl hyv
    right
    rcases hdp y (P.eG v) hyv hy (Or.inr (hGc v hv)) with h | h
    · rcases Set.pair_eq_pair_iff.1 h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · exact Or.inl ⟨hGinj v hv P.vX hvX h2, h1⟩
      · exact absurd h2.symm (hFG P.uX huX v hv)
    · rcases Set.pair_eq_pair_iff.1 h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · exact Or.inr ⟨hGinj v hv P.vY hvY h2, h1⟩
      · exact absurd h2.symm (hFG P.uY huY v hv)
  have hFsinj : InjOn Fs S := fun u hu u' hu' h => by
    rcases hsideF u' hu' (P.eF u) h with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hFinj u hu u' hu' h1
    · exact absurd h1 (hFG u hu P.vX hvX)
    · exact absurd h1 (hFG u hu P.vY hvY)
  have hGsinj : InjOn Gs S := fun v hv v' hv' h => by
    rcases hsideG v' hv' (P.eG v) h with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hGinj v hv v' hv' h1
    · exact absurd h1.symm (hFG P.uX huX v hv)
    · exact absurd h1.symm (hFG P.uY huY v hv)
  have hmeet : ∀ u ∈ S, ∀ v ∈ S, Fs u = Gs v → (u = P.uX ∧ v = P.vX) ∨ (u = P.uY ∧ v = P.vY) := by
    intro u hu v hv h
    rcases hsideF u hu (P.eG v) h.symm with h1 | ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact absurd h1.symm (hFG u hu v hv)
    · exact Or.inl ⟨h2, hGinj v hv P.vX hvX h1⟩
    · exact Or.inr ⟨h2, hGinj v hv P.vY hvY h1⟩
  have huXY : P.uX ≠ P.uY := fun h => hP.neXY (by rw [h])
  have hvXY : P.vX ≠ P.vY := fun h => hP.neXY (by rw [hP.eqX, hP.eqY, h])
  /- constants from the smooth sheets -/
  obtain ⟨cF, hcF, hcFle⟩ := exists_pos_mul_le_norm_sub hP.contDiffF hFsinj hP.injF
  obtain ⟨cG, hcG, hcGle⟩ := exists_pos_mul_le_norm_sub hP.contDiffG hGsinj hP.injG
  obtain ⟨κ, hκ, η, hη, hsep⟩ := exists_sep_perturbed hd hP.contDiffF hP.contDiffG huX huY hvX
    hvY hP.eqX hP.eqY hP.injF hP.injG hP.transX hP.transY hmeet
  have hsegFS : segF ⊆ interior S :=
    (convex_unitCube p).interior.segment_subset hP.uX_mem hP.uY_mem
  have hsegGS : segG ⊆ interior S :=
    (convex_unitCube p).interior.segment_subset hP.vX_mem hP.vY_mem
  have hsegFne : segF.Nonempty := ⟨P.uX, left_mem_segment ℝ _ _⟩
  have hsegGne : segG.Nonempty := ⟨P.vX, left_mem_segment ℝ _ _⟩
  have hFsc : ContinuousOn Fs S := hP.contDiffF.continuousOn
  have hGsc : ContinuousOn Gs S := hP.contDiffG.continuousOn
  have hcirc : IsCompact (P.circle f) :=
    ((isCompact_segment_real _ _).image_of_continuousOn
      (hFsc.mono (hsegFS.trans interior_subset))).union
    ((isCompact_segment_real _ _).image_of_continuousOn (hGsc.mono (hsegGS.trans interior_subset)))
  have hKs : IsCompact Ks := isCompact_coneOver_of_isCompact P.c hcirc
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := hKs.exists_thickening_subset_open hO hKO
  obtain ⟨δsF, hδsF, hthF⟩ :=
    (isCompact_segment_real P.uX P.uY).exists_thickening_subset_open isOpen_interior hsegFS
  obtain ⟨δsG, hδsG, hthG⟩ :=
    (isCompact_segment_real P.vX P.vY).exists_thickening_subset_open isOpen_interior hsegGS
  obtain ⟨ρ₁F, hρ₁F, hucF⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_unitCube p).uniformContinuousOn_of_continuous hFsc) (δ₂ / 2) (half_pos hδ₂)
  obtain ⟨ρ₁G, hρ₁G, hucG⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_unitCube p).uniformContinuousOn_of_continuous hGsc) (δ₂ / 2) (half_pos hδ₂)
  set m₀ := min (min δsF δsG) (min ρ₁F ρ₁G) with hm₀
  have hm₀pos : 0 < m₀ := lt_min (lt_min hδsF hδsG) (lt_min hρ₁F hρ₁G)
  set ρ := m₀ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have h3F : 3 * ρ < δsF := by
    have : m₀ ≤ δsF := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h3G : 3 * ρ < δsG := by
    have : m₀ ≤ δsG := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h2F : 2 * ρ < ρ₁F := by
    have : m₀ ≤ ρ₁F := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h2G : 2 * ρ < ρ₁G := by
    have : m₀ ≤ ρ₁G := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hintF : ∀ u, infDist u segF ≤ 3 * ρ → u ∈ interior S := fun u hu =>
    hthF ((mem_thickening_iff_infDist_lt hsegFne).2 (lt_of_le_of_lt hu h3F))
  have hintG : ∀ v, infDist v segG ≤ 3 * ρ → v ∈ interior S := fun v hv =>
    hthG ((mem_thickening_iff_infDist_lt hsegGne).2 (lt_of_le_of_lt hv h3G))
  have hcircK : P.circle f ⊆ Ks := subset_coneOver _ _
  have hnearF : ∀ u ∈ S, infDist u segF ≤ 2 * ρ → Fs u ∈ thickening (δ₂ / 2) Ks := by
    intro u hu hdu
    obtain ⟨w, hw, hdw⟩ := (infDist_lt_iff hsegFne).1 (lt_of_le_of_lt hdu h2F)
    have hwS : w ∈ S := interior_subset (hsegFS hw)
    exact mem_thickening_iff.2 ⟨Fs w, hcircK (Or.inl ⟨w, hw, rfl⟩), hucF u hu w hwS hdw⟩
  have hnearG : ∀ v ∈ S, infDist v segG ≤ 2 * ρ → Gs v ∈ thickening (δ₂ / 2) Ks := by
    intro v hv hdv
    obtain ⟨w, hw, hdw⟩ := (infDist_lt_iff hsegGne).1 (lt_of_le_of_lt hdv h2G)
    have hwS : w ∈ S := interior_subset (hsegGS hw)
    exact mem_thickening_iff.2 ⟨Gs w, hcircK (Or.inr ⟨w, hw, rfl⟩), hucG v hv w hwS hdw⟩
  /- the parts of the sheets near the Whitney arcs, and the rest of `M` -/
  set WF := {u : Fin p → ℝ | infDist u segF < ρ} with hWFdef
  set WG := {v : Fin p → ℝ | infDist v segG < ρ} with hWGdef
  have hWFS : WF ⊆ S := fun u hu => interior_subset (hintF u (by
    have : infDist u segF < ρ := hu
    linarith))
  have hWGS : WG ⊆ S := fun v hv => interior_subset (hintG v (by
    have : infDist v segG < ρ := hv
    linarith))
  have hWFo : IsOpen (P.eF '' WF) := (P.eF.isOpen_image_iff_of_subset_source
    (hWFS.trans hP.sourceF)).2 (isOpen_lt (continuous_infDist_pt _) continuous_const)
  have hWGo : IsOpen (P.eG '' WG) := (P.eG.isOpen_image_iff_of_subset_source
    (hWGS.trans hP.sourceG)).2 (isOpen_lt (continuous_infDist_pt _) continuous_const)
  set Out1 := (P.eF '' WF ∪ P.eG '' WG)ᶜ with hOut1def
  have hOut1c : IsCompact (f '' Out1) :=
    ((hWFo.union hWGo).isClosed_compl).isCompact.image hf
  have hD1 : Ks ⊆ (f '' Out1)ᶜ := by
    rintro z hz ⟨y, hy, rfl⟩
    rcases hP.cone_inter ⟨hz, mem_range_self y⟩ with ⟨u, hu, hfu⟩ | ⟨v, hv, hfv⟩
    · have huS : u ∈ S := interior_subset (hsegFS hu)
      rcases hsideF u huS y hfu.symm with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact hy (Or.inl ⟨u, show infDist u segF < ρ by rw [infDist_zero_of_mem hu]; exact hρ,
          h.symm⟩)
      · exact hy (Or.inr ⟨P.vX, show infDist P.vX segG < ρ by
          rw [infDist_zero_of_mem (left_mem_segment ℝ _ _)]; exact hρ, h.symm⟩)
      · exact hy (Or.inr ⟨P.vY, show infDist P.vY segG < ρ by
          rw [infDist_zero_of_mem (right_mem_segment ℝ _ _)]; exact hρ, h.symm⟩)
    · have hvS : v ∈ S := interior_subset (hsegGS hv)
      rcases hsideG v hvS y hfv.symm with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact hy (Or.inr ⟨v, show infDist v segG < ρ by rw [infDist_zero_of_mem hv]; exact hρ,
          h.symm⟩)
      · exact hy (Or.inl ⟨P.uX, show infDist P.uX segF < ρ by
          rw [infDist_zero_of_mem (left_mem_segment ℝ _ _)]; exact hρ, h.symm⟩)
      · exact hy (Or.inl ⟨P.uY, show infDist P.uY segF < ρ by
          rw [infDist_zero_of_mem (right_mem_segment ℝ _ _)]; exact hρ, h.symm⟩)
  obtain ⟨δD1, hδD1, hthD1⟩ :=
    hKs.exists_thickening_subset_open hOut1c.isClosed.isOpen_compl hD1
  have hIFo : IsOpen (P.eF '' interior S) := (P.eF.isOpen_image_iff_of_subset_source
    (interior_subset.trans hP.sourceF)).2 isOpen_interior
  have hIGo : IsOpen (P.eG '' interior S) := (P.eG.isOpen_image_iff_of_subset_source
    (interior_subset.trans hP.sourceG)).2 isOpen_interior
  set Out := (P.eF '' interior S ∪ P.eG '' interior S)ᶜ with hOutdef
  have hOutc : IsCompact (f '' Out) := ((hIFo.union hIGo).isClosed_compl).isCompact.image hf
  have hcubesOut : ∀ y ∉ P.cubes, y ∈ Out := by
    rintro y hy (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact hy (hFc u (interior_subset hu))
    · exact hy (hGc v (interior_subset hv))
  have hcubesOut1 : ∀ y ∉ P.cubes, y ∈ Out1 := by
    rintro y hy (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact hy (hFc u (hWFS hu))
    · exact hy (hGc v (hWGS hv))
  set TF := {u : Fin p → ℝ | infDist u segF ≤ 2 * ρ} with hTFdef
  set TG := {v : Fin p → ℝ | infDist v segG ≤ 2 * ρ} with hTGdef
  have hTFS : TF ⊆ interior S := fun u hu => hintF u (by
    have : infDist u segF ≤ 2 * ρ := hu
    linarith)
  have hTGS : TG ⊆ interior S := fun v hv => hintG v (by
    have : infDist v segG ≤ 2 * ρ := hv
    linarith)
  have hTFc : IsCompact TF := (isCompact_unitCube p).of_isClosed_subset
    (isClosed_le (continuous_infDist_pt _) continuous_const) (hTFS.trans interior_subset)
  have hTGc : IsCompact TG := (isCompact_unitCube p).of_isClosed_subset
    (isClosed_le (continuous_infDist_pt _) continuous_const) (hTGS.trans interior_subset)
  have hD2F : Fs '' TF ⊆ (f '' Out)ᶜ := by
    rintro z ⟨u, hu, rfl⟩ ⟨y, hy, hyu⟩
    rcases hsideF u (interior_subset (hTFS hu)) y hyu with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact hy (Or.inl ⟨u, hTFS hu, h.symm⟩)
    · exact hy (Or.inr ⟨P.vX, hP.vX_mem, h.symm⟩)
    · exact hy (Or.inr ⟨P.vY, hP.vY_mem, h.symm⟩)
  have hD2G : Gs '' TG ⊆ (f '' Out)ᶜ := by
    rintro z ⟨v, hv, rfl⟩ ⟨y, hy, hyv⟩
    rcases hsideG v (interior_subset (hTGS hv)) y hyv with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact hy (Or.inr ⟨v, hTGS hv, h.symm⟩)
    · exact hy (Or.inl ⟨P.uX, hP.uX_mem, h.symm⟩)
    · exact hy (Or.inl ⟨P.uY, hP.uY_mem, h.symm⟩)
  obtain ⟨rF, hrF, hthrF⟩ := (hTFc.image_of_continuousOn (hFsc.mono
    (hTFS.trans interior_subset))).exists_thickening_subset_open hOutc.isClosed.isOpen_compl hD2F
  obtain ⟨rG, hrG, hthrG⟩ := (hTGc.image_of_continuousOn (hGsc.mono
    (hTGS.trans interior_subset))).exists_thickening_subset_open hOutc.isClosed.isOpen_compl hD2G
  /- the neighbourhood `N` of the cone, and the location of the parts of the sheets inside -/
  set δ₁ := min δD1 δ₂ / 2 with hδ₁def
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁D : 2 * δ₁ ≤ δD1 := by
    have := min_le_left δD1 δ₂
    linarith
  have hδ₁₂ : 2 * δ₁ ≤ δ₂ := by
    have := min_le_right δD1 δ₂
    linarith
  set N := thickening δ₁ Ks with hNdef
  have hNO : N ⊆ O := (thickening_mono (by linarith) _).trans hδ₂O
  have hlocF : ∀ u ∈ S, Fs u ∈ thickening (2 * δ₁) Ks → u ∈ WF := by
    intro u hu h
    by_contra hWF
    have hout : P.eF u ∈ Out1 := by
      rintro (⟨u', hu', he⟩ | ⟨v', hv', he⟩)
      · exact hWF (hFinj u' (hWFS hu') u hu he ▸ hu')
      · exact hFG u hu v' (hWGS hv') he.symm
    exact hthD1 (thickening_mono hδ₁D _ h) ⟨P.eF u, hout, rfl⟩
  have hlocG : ∀ v ∈ S, Gs v ∈ thickening (2 * δ₁) Ks → v ∈ WG := by
    intro v hv h
    by_contra hWG
    have hout : P.eG v ∈ Out1 := by
      rintro (⟨u', hu', he⟩ | ⟨v', hv', he⟩)
      · exact hFG u' (hWFS hu') v hv he
      · exact hWG (hGinj v' (hWGS hv') v hv he ▸ hv')
    exact hthD1 (thickening_mono hδ₁D _ h) ⟨P.eG v, hout, rfl⟩
  /- the size of the perturbations -/
  set μ₀ := min (min cF cG) κ with hμ₀def
  have hμ₀ : 0 < μ₀ := lt_min (lt_min hcF hcG) hκ
  have hρ1 : 0 < 1 / ρ + 1 := by positivity
  set ε₁ := min (μ₀ / (4 * (1 / ρ + 1))) (min (min η δ₁) (min (min rF rG) (δ₂ / 2))) / 2
    with hε₁def
  have hε₁ : 0 < ε₁ := by
    have : 0 < min (μ₀ / (4 * (1 / ρ + 1))) (min (min η δ₁) (min (min rF rG) (δ₂ / 2))) :=
      lt_min (by positivity) (lt_min (lt_min hη hδ₁) (lt_min (lt_min hrF hrG) (half_pos hδ₂)))
    positivity
  have hε₁le : ∀ a, a ∈ ({μ₀ / (4 * (1 / ρ + 1)), η, δ₁, rF, rG, δ₂ / 2} : Set ℝ) → ε₁ < a := by
    intro a ha
    have hm : min (μ₀ / (4 * (1 / ρ + 1))) (min (min η δ₁) (min (min rF rG) (δ₂ / 2))) ≤ a := by
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_left _ _)))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _)))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have : 0 < min (μ₀ / (4 * (1 / ρ + 1))) (min (min η δ₁) (min (min rF rG) (δ₂ / 2))) :=
      lt_min (by positivity) (lt_min (lt_min hη hδ₁) (lt_min (lt_min hrF hrG) (half_pos hδ₂)))
    rw [hε₁def]
    linarith
  have hε₁η : ε₁ < η := hε₁le η (by simp)
  have hε₁δ₁ : ε₁ < δ₁ := hε₁le δ₁ (by simp)
  have hε₁rF : ε₁ < rF := hε₁le rF (by simp)
  have hε₁rG : ε₁ < rG := hε₁le rG (by simp)
  have hε₁δ₂ : ε₁ < δ₂ / 2 := hε₁le (δ₂ / 2) (by simp)
  set lam := ε₁ * (1 / ρ + 1) with hlamdef
  have hlam : lam < μ₀ := by
    have h1 := hε₁le (μ₀ / (4 * (1 / ρ + 1))) (by simp)
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [hlamdef]
    nlinarith
  have hε₁lam : ε₁ ≤ lam := by
    rw [hlamdef]
    have : 0 ≤ ε₁ * (1 / ρ) := by positivity
    nlinarith
  have hlamF : lam < cF := lt_of_lt_of_le hlam ((min_le_left _ _).trans (min_le_left _ _))
  have hlamG : lam < cG := lt_of_lt_of_le hlam ((min_le_left _ _).trans (min_le_right _ _))
  have hlamκ : lam ≤ κ := hlam.le.trans (min_le_right _ _)
  /- the PL sheets -/
  obtain ⟨F, hFpl, hFX, hFY, hFlip, hFsup⟩ :=
    exists_pl_sheet hP.contDiffF hP.uX_mem hP.uY_mem huXY hε₁
  obtain ⟨G, hGpl, hGX, hGY, hGlip, hGsup⟩ :=
    exists_pl_sheet hP.contDiffG hP.vX_mem hP.vY_mem hvXY hε₁
  have hF0X : F P.uX = Fs P.uX := by
    rw [hFX.self_of_nhds, tangentAffine_apply, sub_self, map_zero, add_zero]
  have hF0Y : F P.uY = Fs P.uY := by
    rw [hFY.self_of_nhds, tangentAffine_apply, sub_self, map_zero, add_zero]
  have hG0X : G P.vX = Gs P.vX := by
    rw [hGX.self_of_nhds, tangentAffine_apply, sub_self, map_zero, add_zero]
  have hG0Y : G P.vY = Gs P.vY := by
    rw [hGY.self_of_nhds, tangentAffine_apply, sub_self, map_zero, add_zero]
  /- mixing with the smooth sheets -/
  obtain ⟨Fm, hFm⟩ : ∃ Fm : (Fin p → ℝ) → Fin d → ℝ,
      ∀ u, Fm u = Fs u + bumpSet segF ρ u • (F u - Fs u) := ⟨_, fun _ => rfl⟩
  obtain ⟨Gm, hGm⟩ : ∃ Gm : (Fin p → ℝ) → Fin d → ℝ,
      ∀ v, Gm v = Gs v + bumpSet segG ρ v • (G v - Gs v) := ⟨_, fun _ => rfl⟩
  have hχL : ∀ (A : Set (Fin p → ℝ)) x y, |bumpSet A ρ x - bumpSet A ρ y| ≤ 1 / ρ * ‖x - y‖ :=
    fun A x y => (abs_bumpSet_sub_le A hρ x y).trans_eq (by rw [dist_eq_norm]; ring)
  have hmixL : ∀ (A : Set (Fin p → ℝ)) (H H₀ : (Fin p → ℝ) → Fin d → ℝ),
      (∀ x ∈ S, ∀ y ∈ S, ‖(H x - H₀ x) - (H y - H₀ y)‖ ≤ ε₁ * ‖x - y‖) →
      (∀ u ∈ S, ‖H u - H₀ u‖ ≤ ε₁) →
      ∀ x ∈ S, ∀ y ∈ S, ‖bumpSet A ρ x • (H x - H₀ x) - bumpSet A ρ y • (H y - H₀ y)‖ ≤
        lam * ‖x - y‖ := by
    intro A H H₀ hL hB x hx y hy
    have h := norm_smul_sub_smul_le (χ := bumpSet A ρ) (e := fun u => H u - H₀ u)
      (bumpSet_nonneg A ρ) (bumpSet_le_one A ρ) (hχL A) (by positivity) hL hB x hx y hy
    calc _ ≤ _ := h
      _ = lam * ‖x - y‖ := by rw [hlamdef]; ring
  have hmixB : ∀ (A : Set (Fin p → ℝ)) (H H₀ : (Fin p → ℝ) → Fin d → ℝ),
      (∀ u ∈ S, ‖H u - H₀ u‖ ≤ ε₁) → ∀ u ∈ S, ‖bumpSet A ρ u • (H u - H₀ u)‖ ≤ ε₁ := by
    intro A H H₀ hB u hu
    rw [norm_smul, Real.norm_of_nonneg (bumpSet_nonneg _ _ _)]
    calc _ ≤ 1 * ε₁ := mul_le_mul (bumpSet_le_one _ _ _) (hB u hu) (norm_nonneg _) zero_le_one
      _ = ε₁ := one_mul _
  have hFmL : ∀ x ∈ S, ∀ y ∈ S, ‖(Fm x - Fs x) - (Fm y - Fs y)‖ ≤ lam * ‖x - y‖ := by
    intro x hx y hy
    simpa only [hFm, add_sub_cancel_left] using hmixL segF F Fs hFlip hFsup x hx y hy
  have hGmL : ∀ x ∈ S, ∀ y ∈ S, ‖(Gm x - Gs x) - (Gm y - Gs y)‖ ≤ lam * ‖x - y‖ := by
    intro x hx y hy
    simpa only [hGm, add_sub_cancel_left] using hmixL segG G Gs hGlip hGsup x hx y hy
  have hFmB : ∀ u ∈ S, ‖Fm u - Fs u‖ ≤ ε₁ := fun u hu => by
    simpa only [hFm, add_sub_cancel_left] using hmixB segF F Fs hFsup u hu
  have hGmB : ∀ v ∈ S, ‖Gm v - Gs v‖ ≤ ε₁ := fun v hv => by
    simpa only [hGm, add_sub_cancel_left] using hmixB segG G Gs hGsup v hv
  have hFlam : ∀ x ∈ S, ∀ y ∈ S, ‖(F x - Fs x) - (F y - Fs y)‖ ≤ lam * ‖x - y‖ :=
    fun x hx y hy => (hFlip x hx y hy).trans
      (mul_le_mul_of_nonneg_right hε₁lam (norm_nonneg _))
  have hGlam : ∀ x ∈ S, ∀ y ∈ S, ‖(G x - Gs x) - (G y - Gs y)‖ ≤ lam * ‖x - y‖ :=
    fun x hx y hy => (hGlip x hx y hy).trans
      (mul_le_mul_of_nonneg_right hε₁lam (norm_nonneg _))
  have hFm1 : ∀ u, infDist u segF ≤ ρ → Fm u = F u := fun u hu => by
    rw [hFm, bumpSet_eq_one hρ hu, one_smul, add_sub_cancel]
  have hGm1 : ∀ v, infDist v segG ≤ ρ → Gm v = G v := fun v hv => by
    rw [hGm, bumpSet_eq_one hρ hv, one_smul, add_sub_cancel]
  have hFm0 : ∀ u, 2 * ρ ≤ infDist u segF → Fm u = Fs u := fun u hu => by
    rw [hFm, bumpSet_eq_zero hρ hu, zero_smul, add_zero]
  have hGm0 : ∀ v, 2 * ρ ≤ infDist v segG → Gm v = Gs v := fun v hv => by
    rw [hGm, bumpSet_eq_zero hρ hv, zero_smul, add_zero]
  /- injectivity and separation of perturbed sheets -/
  have hinjF : ∀ H : (Fin p → ℝ) → Fin d → ℝ,
      (∀ x ∈ S, ∀ y ∈ S, ‖(H x - Fs x) - (H y - Fs y)‖ ≤ lam * ‖x - y‖) → InjOn H S := by
    intro H hH
    exact (injOn_add_of_le (f := Fs) (g := fun u => H u - Fs u) hcFle hH hlamF).congr
      (fun u _ => add_sub_cancel _ _)
  have hinjG : ∀ H : (Fin p → ℝ) → Fin d → ℝ,
      (∀ x ∈ S, ∀ y ∈ S, ‖(H x - Gs x) - (H y - Gs y)‖ ≤ lam * ‖x - y‖) → InjOn H S := by
    intro H hH
    exact (injOn_add_of_le (f := Gs) (g := fun u => H u - Gs u) hcGle hH hlamG).congr
      (fun u _ => add_sub_cancel _ _)
  have hsepOf : ∀ H H' : (Fin p → ℝ) → Fin d → ℝ,
      (∀ x ∈ S, ∀ y ∈ S, ‖(H x - Fs x) - (H y - Fs y)‖ ≤ lam * ‖x - y‖) →
      (∀ x ∈ S, ∀ y ∈ S, ‖(H' x - Gs x) - (H' y - Gs y)‖ ≤ lam * ‖x - y‖) →
      (∀ u ∈ S, ‖H u - Fs u‖ ≤ ε₁) → (∀ v ∈ S, ‖H' v - Gs v‖ ≤ ε₁) →
      H P.uX = Fs P.uX → H P.uY = Fs P.uY → H' P.vX = Gs P.vX → H' P.vY = Gs P.vY →
      ∀ u ∈ S, ∀ v ∈ S, H u = H' v → (u = P.uX ∧ v = P.vX) ∨ (u = P.uY ∧ v = P.vY) := by
    intro H H' hH hH' hHb hH'b h1 h2 h3 h4 u hu v hv huv
    refine hsep (fun u => H u - Fs u) (fun v => H' v - Gs v)
      (fun x hx y hy => (hH x hx y hy).trans (mul_le_mul_of_nonneg_right hlamκ (norm_nonneg _)))
      (fun x hx y hy => (hH' x hx y hy).trans (mul_le_mul_of_nonneg_right hlamκ (norm_nonneg _)))
      (fun x hx => (hHb x hx).trans hε₁η.le) (fun x hx => (hH'b x hx).trans hε₁η.le)
      (sub_eq_zero.2 h1) (sub_eq_zero.2 h2) (sub_eq_zero.2 h3) (sub_eq_zero.2 h4) u hu v hv ?_
    have e1 : (f ∘ P.eF) u + (H u - Fs u) = H u := add_sub_cancel _ _
    have e2 : (f ∘ P.eG) v + (H' v - Gs v) = H' v := add_sub_cancel _ _
    exact e1.trans (huv.trans e2.symm)
  have hFmX : Fm P.uX = Fs P.uX := by rw [hFm, hF0X, sub_self, smul_zero, add_zero]
  have hFmY : Fm P.uY = Fs P.uY := by rw [hFm, hF0Y, sub_self, smul_zero, add_zero]
  have hGmX : Gm P.vX = Gs P.vX := by rw [hGm, hG0X, sub_self, smul_zero, add_zero]
  have hGmY : Gm P.vY = Gs P.vY := by rw [hGm, hG0Y, sub_self, smul_zero, add_zero]
  /- the PL Whitney move -/
  have hconeN : coneOver P.c (F '' segF ∪ G '' segG) ⊆ N := by
    have key : ∀ (a b : Fin d → ℝ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ‖a - b‖ ≤ ε₁ →
        b ∈ P.circle f → AffineMap.lineMap P.c a t ∈ N := by
      intro a b t ht hab hb
      refine mem_thickening_iff.2 ⟨AffineMap.lineMap P.c b t, ⟨b, hb, t, ht, rfl⟩, ?_⟩
      rw [dist_eq_norm, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
      have e : t • (a - P.c) + P.c - (t • (b - P.c) + P.c) = t • (a - b) := by
        rw [smul_sub, smul_sub, smul_sub]
        abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖a - b‖ ≤ 1 * ε₁ := mul_le_mul ht.2 hab (norm_nonneg _) zero_le_one
        _ < δ₁ := by linarith
    rintro w ⟨z, hz, t, ht, rfl⟩
    rcases hz with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · exact key _ (Fs u) t ht (hFsup u (interior_subset (hsegFS hu))) (Or.inl ⟨u, hu, rfl⟩)
    · exact key _ (Gs v) t ht (hGsup v (interior_subset (hsegGS hv))) (Or.inr ⟨v, hv, rfl⟩)
  obtain ⟨K, F', hKc, hKS, hKN, hF'c, hF'inj, hF'eq, hF'G⟩ := hW p p hd (by omega) (by omega)
    F G hFpl (hinjF F hFlam) hGpl (hinjG G hGlam) P.uX P.uY P.vX P.vY hP.uX_mem hP.uY_mem
    hP.vX_mem hP.vY_mem (by rw [hF0X, hG0X]; exact hP.eqX) (by rw [hF0Y, hG0Y]; exact hP.eqY)
    (by rw [hF0X, hF0Y]; exact hP.neXY)
    (hsepOf F G hFlam hGlam hFsup hGsup hF0X hF0Y hG0X hG0Y)
    _ _ _ _ hFX hFY hGX hGY (by simpa only [tangentAffine_linear] using hP.transX)
    (by simpa only [tangentAffine_linear] using hP.transY)
    (by simpa only [tangentAffine_linear] using hP.sign) P.c N isOpen_thickening hconeN
  have hshift : ∀ a b : Fin d → ℝ, ‖a - b‖ ≤ ε₁ → a ∈ N → b ∈ thickening (2 * δ₁) Ks := by
    intro a b hab ha
    have := mem_thickening_of_dist_lt (s := δ₁)
      (by rw [dist_eq_norm, norm_sub_rev]; linarith) ha
    rwa [show δ₁ + δ₁ = 2 * δ₁ by ring] at this
  have hKW : ∀ u ∈ K, u ∈ WF := fun u hu =>
    hlocF u (hKS hu) (hshift _ _ (hFsup u (hKS hu)) (hKN u hu).1)
  have hKρ : ∀ u ∈ K, infDist u segF ≤ ρ := fun u hu => (hKW u hu).le
  have hXK : P.uX ∈ K := by
    by_contra h
    exact hF'G P.uX huX P.vX hvX (by rw [hF'eq P.uX huX h, hF0X, hG0X]; exact hP.eqX)
  have hYK : P.uY ∈ K := by
    by_contra h
    exact hF'G P.uY huY P.vY hvY (by rw [hF'eq P.uY huY h, hF0Y, hG0Y]; exact hP.eqY)
  /- the new sheet `F''` -/
  obtain ⟨F'', hF''⟩ : ∃ F'' : (Fin p → ℝ) → Fin d → ℝ,
      ∀ u, F'' u = if u ∈ K then F' u else Fm u := ⟨_, fun _ => rfl⟩
  have hF''K : ∀ u ∈ K, F'' u = F' u := fun u hu => by rw [hF'', ite_eq_left hu]
  have hF''n : ∀ u ∉ K, F'' u = Fm u := fun u hu => by rw [hF'', ite_eq_right hu]
  -- a moved point near `F'(K)` lies near the arc, where `F_m = F`
  have hFmN : ∀ u ∈ S, Fm u ∈ N → Fm u = F u := fun u hu h =>
    hFm1 u (hlocF u hu (hshift _ _ (hFmB u hu) h)).le
  have hGmN : ∀ v ∈ S, Gm v ∈ N → Gm v = G v := fun v hv h =>
    hGm1 v (hlocG v hv (hshift _ _ (hGmB v hv) h)).le
  have hF''inj : InjOn F'' S := by
    have hmix : ∀ u ∈ S, u ∈ K → ∀ u' ∈ S, u' ∉ K → F' u = Fm u' → u = u' := by
      intro u hu hK u' hu' hK' h
      have h1 := hFmN u' hu' (h ▸ (hKN u hK).2)
      rw [h1, ← hF'eq u' hu' hK'] at h
      exact hF'inj hu hu' h
    intro u hu u' hu' h
    by_cases hK : u ∈ K <;> by_cases hK' : u' ∈ K
    · rw [hF''K u hK, hF''K u' hK'] at h
      exact hF'inj hu hu' h
    · rw [hF''K u hK, hF''n u' hK'] at h
      exact hmix u hu hK u' hu' hK' h
    · rw [hF''n u hK, hF''K u' hK'] at h
      exact (hmix u' hu' hK' u hu hK h.symm).symm
    · rw [hF''n u hK, hF''n u' hK'] at h
      exact hinjF Fm hFmL hu hu' h
  have hF''G : ∀ u ∈ S, ∀ v ∈ S, F'' u ≠ Gm v := by
    intro u hu v hv h
    by_cases hK : u ∈ K
    · rw [hF''K u hK] at h
      have h1 := hGmN v hv (h ▸ (hKN u hK).2)
      exact hF'G u hu v hv (h.trans h1)
    · rw [hF''n u hK] at h
      rcases hsepOf Fm Gm hFmL hGmL hFmB hGmB hFmX hFmY hGmX hGmY u hu v hv h with
        ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hK hXK
      · exact hK hYK
  have hFmout : ∀ u ∈ S, ∀ y ∉ P.cubes, Fm u ≠ f y := by
    intro u hu y hy h
    by_cases hT : infDist u segF ≤ 2 * ρ
    · have hmem : f y ∈ thickening rF (Fs '' TF) := mem_thickening_iff.2
        ⟨Fs u, ⟨u, hT, rfl⟩, by rw [← h, dist_eq_norm]; exact lt_of_le_of_lt (hFmB u hu) hε₁rF⟩
      exact hthrF hmem ⟨y, hcubesOut y hy, rfl⟩
    · rw [hFm0 u (not_le.1 hT).le] at h
      rcases hsideF u hu y h.symm with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
      · exact hy (h1 ▸ hFc u hu)
      · exact hy (h1 ▸ hGc P.vX hvX)
      · exact hy (h1 ▸ hGc P.vY hvY)
  have hGmout : ∀ v ∈ S, ∀ y ∉ P.cubes, Gm v ≠ f y := by
    intro v hv y hy h
    by_cases hT : infDist v segG ≤ 2 * ρ
    · have hmem : f y ∈ thickening rG (Gs '' TG) := mem_thickening_iff.2
        ⟨Gs v, ⟨v, hT, rfl⟩, by rw [← h, dist_eq_norm]; exact lt_of_le_of_lt (hGmB v hv) hε₁rG⟩
      exact hthrG hmem ⟨y, hcubesOut y hy, rfl⟩
    · rw [hGm0 v (not_le.1 hT).le] at h
      rcases hsideG v hv y h.symm with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
      · exact hy (h1 ▸ hGc v hv)
      · exact hy (h1 ▸ hFc P.uX huX)
      · exact hy (h1 ▸ hFc P.uY huY)
  have hF''out : ∀ u ∈ S, ∀ y ∉ P.cubes, F'' u ≠ f y := by
    intro u hu y hy h
    by_cases hK : u ∈ K
    · rw [hF''K u hK] at h
      have hmem : f y ∈ thickening δD1 Ks :=
        thickening_mono (by linarith) _ (h ▸ (hKN u hK).2)
      exact hthD1 hmem ⟨y, hcubesOut1 y hy, rfl⟩
    · rw [hF''n u hK] at h
      exact hFmout u hu y hy h
  /- the new map -/
  obtain ⟨g, hg⟩ : ∃ g : M → Fin d → ℝ, ∀ x, g x = if x ∈ P.eF '' S then F'' (P.eF.symm x)
      else if x ∈ P.eG '' S then Gm (P.eG.symm x) else f x := ⟨_, fun _ => rfl⟩
  have hgF : ∀ u ∈ S, g (P.eF u) = F'' u := fun u hu => by
    rw [hg, ite_eq_left (mem_image_of_mem _ hu), P.eF.left_inv (hP.sourceF hu)]
  have hgG : ∀ v ∈ S, g (P.eG v) = Gm v := fun v hv => by
    have : P.eG v ∉ P.eF '' S := fun ⟨u, hu, he⟩ => hFG u hu v hv he
    rw [hg, ite_eq_right this, ite_eq_left (mem_image_of_mem _ hv), P.eG.left_inv (hP.sourceG hv)]
  have hgO : ∀ x ∉ P.cubes, g x = f x := fun x hx => by
    rw [hg, ite_eq_right (fun h => hx (Or.inl h)), ite_eq_right (fun h => hx (Or.inr h))]
  have hcases : ∀ x : M, (∃ u ∈ S, x = P.eF u) ∨ (∃ v ∈ S, x = P.eG v) ∨ x ∉ P.cubes := by
    intro x
    by_cases hx : x ∈ P.cubes
    · rcases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr hx)
  /- injectivity -/
  have keyF : ∀ u ∈ S, ∀ y, g (P.eF u) = g y → P.eF u = y := by
    intro u hu y h
    rw [hgF u hu] at h
    rcases hcases y with ⟨u', hu', rfl⟩ | ⟨v, hv, rfl⟩ | hy
    · rw [hgF u' hu'] at h
      rw [hF''inj hu hu' h]
    · rw [hgG v hv] at h
      exact absurd h (hF''G u hu v hv)
    · rw [hgO y hy] at h
      exact absurd h (hF''out u hu y hy)
  have keyG : ∀ v ∈ S, ∀ y, g (P.eG v) = g y → P.eG v = y := by
    intro v hv y h
    rcases hcases y with ⟨u, hu, rfl⟩ | ⟨v', hv', rfl⟩ | hy
    · exact (keyF u hu _ h.symm).symm
    · rw [hgG v hv, hgG v' hv'] at h
      rw [hinjG Gm hGmL hv hv' h]
    · rw [hgG v hv, hgO y hy] at h
      exact absurd h (hGmout v hv y hy)
  have key : ∀ x ∈ P.cubes, ∀ y, g x = g y → x = y := by
    rintro x (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) y h
    · exact keyF u hu y h
    · exact keyG v hv y h
  /- continuity -/
  have hFmc : ContinuousOn Fm S := by
    have : ContinuousOn (fun u => Fs u + bumpSet segF ρ u • (F u - Fs u)) S :=
      hFsc.add (((continuous_bumpSet segF ρ).continuousOn).smul (hFpl.continuousOn.sub hFsc))
    exact this.congr fun u _ => hFm u
  have hGmc : ContinuousOn Gm S := by
    have : ContinuousOn (fun v => Gs v + bumpSet segG ρ v • (G v - Gs v)) S :=
      hGsc.add (((continuous_bumpSet segG ρ).continuousOn).smul (hGpl.continuousOn.sub hGsc))
    exact this.congr fun v _ => hGm v
  have hF''c : ContinuousOn F'' S := by
    intro u hu
    by_cases hW' : u ∈ WF
    · have heq : F'' =ᶠ[𝓝[S] u] F' := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_infDist_pt _)
          continuous_const).mem_nhds hW'), self_mem_nhdsWithin] with w hw hwS
        by_cases hK : w ∈ K
        · exact hF''K w hK
        · rw [hF''n w hK, hFm1 w (le_of_lt hw), hF'eq w hwS hK]
      exact ((hF'c u hu).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hu))
    · have hK : u ∉ K := fun h => hW' (hKW u h)
      have heq : F'' =ᶠ[𝓝[S] u] Fm := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds hK)]
          with w hw
        exact hF''n w hw
      exact ((hFmc u hu).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hu))
  have hU3o : IsOpen (P.eF '' TF ∪ P.eG '' TG)ᶜ :=
    ((hTFc.image_of_continuousOn (P.eF.continuousOn.mono
      ((hTFS.trans interior_subset).trans hP.sourceF))).union
    (hTGc.image_of_continuousOn (P.eG.continuousOn.mono
      ((hTGS.trans interior_subset).trans hP.sourceG)))).isClosed.isOpen_compl
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    -- three open sets on which `g` is continuous
    have h1 : ContinuousOn g (P.eF '' interior S) := by
      have hc : ContinuousOn (F'' ∘ P.eF.symm) (P.eF '' interior S) := by
        refine hF''c.comp (P.eF.continuousOn_symm.mono ?_) ?_
        · rintro _ ⟨u, hu, rfl⟩
          exact P.eF.map_source (hP.sourceF (interior_subset hu))
        · rintro _ ⟨u, hu, rfl⟩
          rw [P.eF.left_inv (hP.sourceF (interior_subset hu))]
          exact interior_subset hu
      refine hc.congr ?_
      rintro _ ⟨u, hu, rfl⟩
      simp only [Function.comp_apply]
      rw [hgF u (interior_subset hu), P.eF.left_inv (hP.sourceF (interior_subset hu))]
    have h2 : ContinuousOn g (P.eG '' interior S) := by
      have hc : ContinuousOn (Gm ∘ P.eG.symm) (P.eG '' interior S) := by
        refine hGmc.comp (P.eG.continuousOn_symm.mono ?_) ?_
        · rintro _ ⟨v, hv, rfl⟩
          exact P.eG.map_source (hP.sourceG (interior_subset hv))
        · rintro _ ⟨v, hv, rfl⟩
          rw [P.eG.left_inv (hP.sourceG (interior_subset hv))]
          exact interior_subset hv
      refine hc.congr ?_
      rintro _ ⟨v, hv, rfl⟩
      simp only [Function.comp_apply]
      rw [hgG v (interior_subset hv), P.eG.left_inv (hP.sourceG (interior_subset hv))]
    have h3 : ContinuousOn g (P.eF '' TF ∪ P.eG '' TG)ᶜ := by
      refine hf.continuousOn.congr fun y hy => ?_
      rcases hcases y with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | hy'
      · have hT : u ∉ TF := fun h => hy (Or.inl (mem_image_of_mem _ h))
        have hK : u ∉ K := fun h => hT (show infDist u segF ≤ 2 * ρ by linarith [hKρ u h])
        rw [hgF u hu, hF''n u hK, hFm0 u (not_le.1 hT).le]
        rfl
      · have hT : v ∉ TG := fun h => hy (Or.inr (mem_image_of_mem _ h))
        rw [hgG v hv, hGm0 v (not_le.1 hT).le]
        rfl
      · exact hgO y hy'
    rcases hcases x with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | hx
    · by_cases hi : u ∈ interior S
      · exact h1.continuousAt (hIFo.mem_nhds (mem_image_of_mem _ hi))
      · refine h3.continuousAt (hU3o.mem_nhds ?_)
        rintro (⟨u', hu', he⟩ | ⟨v', hv', he⟩)
        · have := hFinj u' (interior_subset (hTFS hu')) u hu he
          exact hi (this ▸ hTFS hu')
        · exact hFG u hu v' (interior_subset (hTGS hv')) he.symm
    · by_cases hi : v ∈ interior S
      · exact h2.continuousAt (hIGo.mem_nhds (mem_image_of_mem _ hi))
      · refine h3.continuousAt (hU3o.mem_nhds ?_)
        rintro (⟨u', hu', he⟩ | ⟨v', hv', he⟩)
        · exact hFG u' (interior_subset (hTFS hu')) v hv he
        · have := hGinj v' (interior_subset (hTGS hv')) v hv he
          exact hi (this ▸ hTGS hv')
    · refine h3.continuousAt (hU3o.mem_nhds ?_)
      rintro (⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩)
      · exact hx (hFc u' (interior_subset (hTFS hu')))
      · exact hx (hGc v' (interior_subset (hTGS hv')))
  /- the values -/
  have hgval : ∀ x, g x = f x ∨ g x ∈ O := by
    intro x
    rcases hcases x with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | hx
    · rw [hgF u hu]
      by_cases hK : u ∈ K
      · exact Or.inr (hNO (hF''K u hK ▸ (hKN u hK).2))
      · rw [hF''n u hK]
        by_cases hT : infDist u segF ≤ 2 * ρ
        · right
          have := mem_thickening_of_dist_lt (s := δ₂ / 2)
            (by rw [dist_eq_norm]; exact lt_of_le_of_lt (hFmB u hu) hε₁δ₂) (hnearF u hu hT)
          rw [add_halves] at this
          exact hδ₂O this
        · exact Or.inl (hFm0 u (not_le.1 hT).le)
    · rw [hgG v hv]
      by_cases hT : infDist v segG ≤ 2 * ρ
      · right
        have := mem_thickening_of_dist_lt (s := δ₂ / 2)
          (by rw [dist_eq_norm]; exact lt_of_le_of_lt (hGmB v hv) hε₁δ₂) (hnearG v hv hT)
        rw [add_halves] at this
        exact hδ₂O this
      · exact Or.inl (hGm0 v (not_le.1 hT).le)
    · exact Or.inl (hgO x hx)
  refine ⟨g, hgc, hgO, hgval, fun x y hxy h => ?_⟩
  have hx : x ∉ P.cubes := fun hx => hxy (key x hx y h)
  have hy : y ∉ P.cubes := fun hy => hxy (key y hy x h.symm).symm
  exact ⟨by rw [← hgO x hx, ← hgO y hy, h], hx, hy⟩

namespace WhitneyChartPair

variable {p d : ℕ} {M : Type*} [TopologicalSpace M] {P : WhitneyChartPair p d M}

theorem IsPairOf.mem_cubes {f : M → Fin d → ℝ} (hP : P.IsFor f) {x y : M} (h : P.IsPairOf x y) :
    x ∈ P.cubes ∧ y ∈ P.cubes := by
  have hFc : ∀ u ∈ interior (unitCube p), P.eF u ∈ P.cubes := fun u hu =>
    Or.inl (mem_image_of_mem _ (interior_subset hu))
  have hGc : ∀ v ∈ interior (unitCube p), P.eG v ∈ P.cubes := fun v hv =>
    Or.inr (mem_image_of_mem _ (interior_subset hv))
  have key : ∀ {a b : M}, a ∈ P.cubes → b ∈ P.cubes → ({x, y} : Set M) = {a, b} →
      x ∈ P.cubes ∧ y ∈ P.cubes := by
    intro a b ha hb he
    have hx : x ∈ ({a, b} : Set M) := he ▸ mem_insert x {y}
    have hy : y ∈ ({a, b} : Set M) := he ▸ mem_insert_of_mem x rfl
    constructor
    · rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · rcases hy with rfl | rfl
      · exact ha
      · exact hb
  rcases h with h | h
  · exact key (hFc _ hP.uX_mem) (hGc _ hP.vX_mem) h
  · exact key (hFc _ hP.uY_mem) (hGc _ hP.vY_mem) h

theorem circle_congr {f g : M → Fin d → ℝ} (hP : P.IsFor f) (hfg : ∀ x ∈ P.cubes, g x = f x) :
    P.circle g = P.circle f := by
  have hsF : segment ℝ P.uX P.uY ⊆ unitCube p :=
    (convex_unitCube p).segment_subset (interior_subset hP.uX_mem) (interior_subset hP.uY_mem)
  have hsG : segment ℝ P.vX P.vY ⊆ unitCube p :=
    (convex_unitCube p).segment_subset (interior_subset hP.vX_mem) (interior_subset hP.vY_mem)
  unfold circle
  congr 1
  · exact image_congr fun u hu => hfg _ (Or.inl (mem_image_of_mem _ (hsF hu)))
  · exact image_congr fun v hv => hfg _ (Or.inr (mem_image_of_mem _ (hsG hv)))

/-- A Whitney pair of `f` is one of `g` if `g = f` on the cubes and the cone meets `g(M)` only in
the circle. -/
theorem IsFor.congr {f g : M → Fin d → ℝ} (hP : P.IsFor f) (hfg : ∀ x ∈ P.cubes, g x = f x)
    (hcone : P.cone f ∩ range g ⊆ P.circle f) : P.IsFor g := by
  have hF : EqOn (g ∘ P.eF) (f ∘ P.eF) (unitCube p) := fun u hu =>
    hfg _ (Or.inl (mem_image_of_mem _ hu))
  have hG : EqOn (g ∘ P.eG) (f ∘ P.eG) (unitCube p) := fun v hv =>
    hfg _ (Or.inr (mem_image_of_mem _ hv))
  have hDF : ∀ u ∈ unitCube p, fderivWithin ℝ (g ∘ P.eF) (unitCube p) u =
      fderivWithin ℝ (f ∘ P.eF) (unitCube p) u := fun u hu => fderivWithin_congr hF (hF hu)
  have hDG : ∀ v ∈ unitCube p, fderivWithin ℝ (g ∘ P.eG) (unitCube p) v =
      fderivWithin ℝ (f ∘ P.eG) (unitCube p) v := fun v hv => fderivWithin_congr hG (hG hv)
  have huX := interior_subset hP.uX_mem
  have huY := interior_subset hP.uY_mem
  have hvX := interior_subset hP.vX_mem
  have hvY := interior_subset hP.vY_mem
  have hcirc := circle_congr hP hfg
  have hcone' : P.cone g = P.cone f := by unfold cone; rw [hcirc]
  refine ⟨hP.sourceF, hP.sourceG, hP.disjoint, hP.uX_mem, hP.uY_mem, hP.vX_mem, hP.vY_mem,
    hP.contDiffF.congr hF, hP.contDiffG.congr hG, fun u hu => (hDF u hu).symm ▸ hP.injF u hu,
    fun v hv => (hDG v hv).symm ▸ hP.injG v hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hF huX).trans (hP.eqX.trans (hG hvX).symm)
  · exact (hF huY).trans (hP.eqY.trans (hG hvY).symm)
  · exact fun h => hP.neXY ((hF huX).symm.trans (h.trans (hF huY)))
  · rw [hDF _ huX, hDG _ hvX]; exact hP.transX
  · rw [hDF _ huY, hDG _ hvY]; exact hP.transY
  · rw [hDF _ huX, hDG _ hvX, hDF _ huY, hDG _ hvY]; exact hP.sign
  · rw [hcone', hcirc]; exact hcone

end WhitneyChartPair

/-- **The Whitney moves of all pairs** (chart form). Let `f : M → ℝ^d`, `d = p + p`, `p ≥ 3`, be
continuous on a compact Hausdorff space, with finitely many Whitney pairs `P i` in chart form,
with pairwise disjoint cubes and pairwise disjoint cones, such that every double point of `f` is
one of the pairs. Assuming the PL Whitney move `WhitneyMoveCellsIn d`, some continuous injection
`g : M → ℝ^d` equals `f` off the cubes. -/
theorem exists_injective_of_whitneyChartPairs {p d : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] (hW : WhitneyMoveCellsIn d) (hd : p + p = d) (hp : 3 ≤ p)
    {n : ℕ} (P : Fin n → WhitneyChartPair p d M) {f : M → Fin d → ℝ} (hf : Continuous f)
    (hP : ∀ i, (P i).IsFor f)
    (hcubes : ∀ i j, i ≠ j → Disjoint (P i).cubes (P j).cubes)
    (hcones : ∀ i j, i ≠ j → Disjoint ((P i).cone f) ((P j).cone f))
    (hdp : ∀ x y, x ≠ y → f x = f y → ∃ i, (P i).IsPairOf x y) :
    ∃ g : M → Fin d → ℝ, Continuous g ∧ Function.Injective g ∧
      ∀ x, (∀ i, x ∉ (P i).cubes) → g x = f x := by
  classical
  suffices H : ∀ s : Finset (Fin n), ∀ f : M → Fin d → ℝ, Continuous f →
      (∀ i ∈ s, (P i).IsFor f) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint ((P i).cone f) ((P j).cone f)) →
      (∀ x y, x ≠ y → f x = f y → ∃ i ∈ s, (P i).IsPairOf x y) →
      ∃ g : M → Fin d → ℝ, Continuous g ∧ Function.Injective g ∧
        ∀ x, (∀ i ∈ s, x ∉ (P i).cubes) → g x = f x by
    obtain ⟨g, hg, hginj, hgf⟩ := H Finset.univ f hf (fun i _ => hP i)
      (fun i _ j _ hij => hcones i j hij)
      (fun x y hxy h => (hdp x y hxy h).imp fun i hi => ⟨Finset.mem_univ i, hi⟩)
    exact ⟨g, hg, hginj, fun x hx => hgf x fun i _ => hx i⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf _ _ hdp
    refine ⟨f, hf, fun x y h => ?_, fun _ _ => rfl⟩
    by_contra hxy
    obtain ⟨i, hi, -⟩ := hdp x y hxy h
    exact absurd hi (Finset.notMem_empty i)
  | insert i s his ih =>
    intro f hf hP' hcones' hdp'
    have hPi := hP' i (Finset.mem_insert_self i s)
    -- the cones of the other pairs, and an open set around the cone of `P i` avoiding them
    set C := ⋃ j ∈ s, (P j).cone f with hCdef
    have hCc : IsClosed C := by
      refine (s.finite_toSet.isCompact_biUnion fun j hj => ?_).isClosed
      have hPj := hP' j (Finset.mem_insert_of_mem hj)
      have hsF : segment ℝ (P j).uX (P j).uY ⊆ unitCube p := (convex_unitCube p).segment_subset
        (interior_subset hPj.uX_mem) (interior_subset hPj.uY_mem)
      have hsG : segment ℝ (P j).vX (P j).vY ⊆ unitCube p := (convex_unitCube p).segment_subset
        (interior_subset hPj.vX_mem) (interior_subset hPj.vY_mem)
      exact isCompact_coneOver_of_isCompact _
        (((isCompact_segment_real _ _).image_of_continuousOn
          (hPj.contDiffF.continuousOn.mono hsF)).union
        ((isCompact_segment_real _ _).image_of_continuousOn
          (hPj.contDiffG.continuousOn.mono hsG)))
    have hKO : (P i).cone f ⊆ Cᶜ := by
      intro z hz hzC
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzC
      have hij : i ≠ j := fun h => his (h ▸ hj)
      exact Set.disjoint_left.1 (hcones' i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem hj) hij) hz hzj
    have hdpi : ∀ x y, x ≠ y → f x = f y → x ∈ (P i).cubes ∨ y ∈ (P i).cubes →
        (P i).IsPairOf x y := by
      intro x y hxy h hxyi
      obtain ⟨j, hj, hpj⟩ := hdp' x y hxy h
      by_cases hji : j = i
      · exact hji ▸ hpj
      · have hm := hpj.mem_cubes (hP' j hj)
        rcases hxyi with hx | hy
        · exact absurd hm.1 (Set.disjoint_left.1 (hcubes i j (Ne.symm hji)) hx)
        · exact absurd hm.2 (Set.disjoint_left.1 (hcubes i j (Ne.symm hji)) hy)
    obtain ⟨g₁, hg₁, hg₁f, hg₁O, hg₁dp⟩ := exists_move_of_whitneyChartPair hW hd hp hf (P i) hPi
      hdpi hCc.isOpen_compl hKO
    -- the other pairs are pairs of `g₁`
    have hfg : ∀ j ∈ s, ∀ x ∈ (P j).cubes, g₁ x = f x := by
      intro j hj x hx
      have hij : i ≠ j := fun h => his (h ▸ hj)
      exact hg₁f x fun hxi => Set.disjoint_left.1 (hcubes i j hij) hxi hx
    have hPs : ∀ j ∈ s, (P j).IsFor g₁ := by
      intro j hj
      have hPj := hP' j (Finset.mem_insert_of_mem hj)
      refine hPj.congr (hfg j hj) ?_
      rintro z ⟨hz, x, rfl⟩
      rcases hg₁O x with h | h
      · exact hPj.cone_inter ⟨hz, h ▸ mem_range_self x⟩
      · exact absurd (mem_iUnion₂.2 ⟨j, hj, hz⟩) h
    have hconeEq : ∀ j ∈ s, (P j).cone g₁ = (P j).cone f := by
      intro j hj
      unfold WhitneyChartPair.cone
      rw [WhitneyChartPair.circle_congr (hP' j (Finset.mem_insert_of_mem hj)) (hfg j hj)]
    obtain ⟨g, hg, hginj, hgg₁⟩ := ih g₁ hg₁ hPs
      (fun j hj k hk hjk => by
        rw [hconeEq j hj, hconeEq k hk]
        exact hcones' j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
      (fun x y hxy h => by
        obtain ⟨hf', hx, hy⟩ := hg₁dp x y hxy h
        obtain ⟨j, hj, hpj⟩ := hdp' x y hxy hf'
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact absurd (hpj.mem_cubes hPi).1 hx
        · exact ⟨j, hj, hpj⟩)
    refine ⟨g, hg, hginj, fun x hx => ?_⟩
    rw [hgg₁ x fun j hj => hx j (Finset.mem_insert_of_mem hj)]
    exact hg₁f x (hx i (Finset.mem_insert_self i s))

end TopComb
