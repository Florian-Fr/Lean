module

public import TauCeti.Topology.CWComplex.Classical.FreeAction
public import TopComb.Index.CubeCarrier
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

@[expose] public section

/-!
# Equivariant maps from free cell complexes

Let a group `G` act on a Hausdorff CW complex `E` by homeomorphisms so that every element carries
each open `n`-cell onto an open `n`-cell and only `1` carries an open cell onto itself, and let `Y`
be a `G`-space. If every map from the boundary sphere of an `m`-cell to `Y` extends over the cell,
for each `m` such that `E` has `m`-cells, then there is a `G`-map `E → Y`
(`TopComb.CellAction.nonempty_equivariantMap_of_extend`). The map is built skeleton by skeleton:
on one cell of each orbit of `n`-cells the map on the boundary sphere is extended over the closed
ball and descended to the closed cell, and it is transported to the other cells of the orbit by the
unique group element carrying the chosen cell to them (TauCeti's `cellRep` and `cellElt`). The
construction follows TauCeti's `TauCeti.exists_invariant_continuousMap_one_zero`.

For an `(n - 1)`-connected `Y` and a complex without cells of dimension above `n`, the extension
hypothesis holds (`TopComb.CellAction.nonempty_equivariantMap_of_isConnBelow`). This is Lemma 6.2.2
of J. Matoušek, *Using the Borsuk–Ulam Theorem* (2003), p. 150, for cell complexes whose cell
orbits are free.
-/

noncomputable section

open Metric Set Topology Topology.RelCWComplex TauCeti
open scoped Pointwise

universe u

namespace TopComb.CellAction

/-! ### Extension over the sup-norm cube -/

/-- The coordinatewise clamp of `Fin m → ℝ` onto the closed unit ball of the sup norm. -/
def clamp {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ := fun i => max (-1) (min 1 (v i))

theorem continuous_clamp {m : ℕ} : Continuous (clamp (m := m)) := by
  unfold clamp
  fun_prop

theorem clamp_mem_closedBall {m : ℕ} (v : Fin m → ℝ) : clamp v ∈ closedBall (0 : Fin m → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_eq_self {m : ℕ} {v : Fin m → ℝ} (hv : v ∈ closedBall (0 : Fin m → ℝ) 1) :
    clamp v = v := by
  funext i
  have h := (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hv) i
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [clamp]
  rw [min_eq_right h.2, max_eq_right h.1]

/-- In an `(n - 1)`-connected space every map from the boundary sphere of the sup-norm cube of
`Fin m → ℝ`, `m ≤ n`, extends to a map on `Fin m → ℝ`. -/
theorem exists_extension_of_isConnBelow {Y : Type*} [TopologicalSpace Y] {n m : ℕ}
    (hY : TopologicalSpace.IsConnBelow n Y) (hm : m ≤ n)
    (φ : C(sphere (0 : Fin m → ℝ) 1, Y)) :
    ∃ ψ : C(Fin m → ℝ, Y), ∀ v (hv : v ∈ sphere (0 : Fin m → ℝ) 1), ψ v = φ ⟨v, hv⟩ := by
  classical
  have : Nonempty Y := hY.1
  have hT : ConnGE (univ : Set Y) ((m : ℤ) - 1) :=
    (connGE_congr (Homeomorph.Set.univ Y).toHomotopyEquiv).mpr
      (connGE_sub_one_iff.mpr (hY.mono hm))
  let g : (Fin m → ℝ) → Y := fun v =>
    if hv : v ∈ sphere (0 : Fin m → ℝ) 1 then φ ⟨v, hv⟩ else Classical.arbitrary Y
  have hg : ContinuousOn g (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine φ.continuous.congr fun v => ?_
    simp [g, Set.domRestrict]
  obtain ⟨F, hF, -, hFe⟩ :=
    exists_extension_closedBall_of_connGE hT g hg (fun _ _ => mem_univ _)
  refine ⟨⟨F ∘ clamp, hF.comp_continuous continuous_clamp clamp_mem_closedBall⟩,
    fun v hv => ?_⟩
  change F (clamp v) = φ ⟨v, hv⟩
  rw [clamp_eq_self (sphere_subset_closedBall hv), hFe hv]
  exact dite_eq_left hv

/-! ### The skeleton-by-skeleton construction -/

variable {E : Type u} [TopologicalSpace E] [T2Space E] [CWComplex (univ : Set E)]
  {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

section Stage

variable (hcell : ∀ (g : G) (n : ℕ) (i : cell (univ : Set E) n),
    ∃ j : cell (univ : Set E) n, g • openCell n i = openCell n j)
  (hfree : ∀ (g : G) (n : ℕ) (i : cell (univ : Set E) n),
    g • openCell n i = openCell n i → g = 1)

variable (G E Y) in
/-- A stage of the construction: an equivariant map on the `n`-skeleton. -/
structure EqStage (n : ℕ) where
  /-- The map on the `n`-skeleton. -/
  toFun : C(Unit × (skeletonLT (univ : Set E) n : Set E), Y)
  apply_smul (g : G) (z : E) (hz : z ∈ (skeletonLT (univ : Set E) n : Set E))
    (hgz : g • z ∈ (skeletonLT (univ : Set E) n : Set E)) :
    toFun ((), ⟨g • z, hgz⟩) = g • toFun ((), ⟨z, hz⟩)

/-- The empty `0`-skeleton carries the empty map. -/
def EqStage.zero : EqStage E G Y 0 where
  toFun := ⟨fun p => absurd p.2.2 (by simp [CWComplex.skeletonLT_zero_eq_empty]),
    continuous_of_const fun p => absurd p.2.2 (by simp [CWComplex.skeletonLT_zero_eq_empty])⟩
  apply_smul _ _ hz := absurd hz (by simp [CWComplex.skeletonLT_zero_eq_empty])

omit [ContinuousConstSMul G E] [ContinuousConstSMul G Y] in
include hfree in
/-- On an open cell, the glued map is the extension on the representative, translated. -/
private lemma apply_glued_openCell {n : ℕ}
    (ψ : cell (univ : Set E) n → C(Fin n → ℝ, Y))
    (L : (r : cell (univ : Set E) n) → C(closedCell n r, Y))
    (hL : ∀ (r : cell (univ : Set E) n) (v : closedBall (0 : Fin n → ℝ) 1),
      L r ⟨map n r v, v, v.2, rfl⟩ = ψ r v)
    (hmem : ∀ (j : cell (univ : Set E) n) (v : closedBall (0 : Fin n → ℝ) 1),
      (cellElt G j)⁻¹ • map n j v ∈ closedCell n (cellRep G j))
    (F : C(Unit × (skeletonLT (univ : Set E) ((n + 1 : ℕ) : ℕ∞) : Set E), Y))
    (hFK : ∀ (j : cell (univ : Set E) n) (z : Unit) (v : closedBall (0 : Fin n → ℝ) 1),
      F (z, ⟨map n j v, map_mem_skeletonLT_succ j (mem_closedBall_zero_iff.1 v.2)⟩) =
        cellElt G j • L (cellRep G j) ⟨(cellElt G j)⁻¹ • map n j v, hmem j v⟩)
    (j r : cell (univ : Set E) n) (hr : cellRep G j = r) (g : G)
    (hg : g • openCell n r = openCell n j) (u : Fin n → ℝ) (hu : ‖u‖ < 1)
    (hu' : g • map n r u ∈ (skeletonLT (univ : Set E) ((n + 1 : ℕ) : ℕ∞) : Set E)) :
    F ((), ⟨g • map n r u, hu'⟩) = g • ψ r u := by
  subst hr
  obtain rfl := eq_cellElt_of_smul_openCell hfree hg
  have hw : cellElt G j • map n (cellRep G j) u ∈ openCell n j :=
    hg ▸ smul_mem_smul_set ⟨u, mem_ball_zero_iff.2 hu, rfl⟩
  have hv := ball_subset_closedBall (map_symm_mem_ball n hw)
  have hF_eq :
      F ((), ⟨cellElt G j • map n (cellRep G j) u, hu'⟩) =
        F ((), ⟨map n j ((map n j).symm (cellElt G j • map n (cellRep G j) u)),
          map_mem_skeletonLT_succ j (mem_closedBall_zero_iff.1 hv)⟩) :=
    congrArg F (Prod.ext rfl (Subtype.ext (map_map_symm n hw).symm))
  rw [hF_eq, hFK j () ⟨_, hv⟩,
    ← hL (cellRep G j) ⟨u, ball_subset_closedBall (mem_ball_zero_iff.2 hu)⟩]
  congr 1
  exact congrArg (L _) (Subtype.ext (by simp [map_map_symm n hw]))

omit [ContinuousConstSMul G E] [ContinuousConstSMul G Y] in
include hcell in
/-- On the boundary sphere of an `n`-cell `j`, the translated extension of the representative
agrees with the stage. -/
private lemma EqStage.apply_descended_eq {n : ℕ} (S : EqStage E G Y n)
    (ψ : cell (univ : Set E) n → C(Fin n → ℝ, Y))
    (hψs : ∀ (r : cell (univ : Set E) n) v (hv : v ∈ sphere (0 : Fin n → ℝ) 1),
      ψ r v = S.toFun ((), ⟨map n r v, cellFrontier_subset_skeletonLT n r ⟨v, hv, rfl⟩⟩))
    (L : (r : cell (univ : Set E) n) → C(closedCell n r, Y))
    (hL : ∀ (r : cell (univ : Set E) n) (v : closedBall (0 : Fin n → ℝ) 1),
      L r ⟨map n r v, v, v.2, rfl⟩ = ψ r v)
    (hmem : ∀ (j : cell (univ : Set E) n) (v : closedBall (0 : Fin n → ℝ) 1),
      (cellElt G j)⁻¹ • map n j v ∈ closedCell n (cellRep G j))
    (j : cell (univ : Set E) n) (z : Unit) (v : closedBall (0 : Fin n → ℝ) 1)
    (hv : (v : Fin n → ℝ) ∈ sphere 0 1) :
    cellElt G j • L (cellRep G j) ⟨(cellElt G j)⁻¹ • map n j v, hmem j v⟩ =
      S.toFun (z, ⟨map n j v, cellFrontier_subset_skeletonLT n j ⟨v, hv, rfl⟩⟩) := by
  have hz : map n j v ∈ (skeletonLT (univ : Set E) n : Set E) :=
    cellFrontier_subset_skeletonLT n j ⟨v, hv, rfl⟩
  obtain ⟨u, hu, hu'⟩ := hmem j v
  have hus : u ∈ sphere (0 : Fin n → ℝ) 1 := by
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with hu1 | hu1
    · refine absurd ?_ (map_notMem_skeletonLT (cellRep G j) hu1)
      rw [hu']
      exact smul_mem_skeletonLT _ (hcell _) hz
    · exact mem_sphere_zero_iff_norm.2 hu1
  let vu : closedBall (0 : Fin n → ℝ) 1 := ⟨u, hu⟩
  have hKL : L (cellRep G j) ⟨(cellElt G j)⁻¹ • map n j v, hmem j v⟩ =
      L (cellRep G j) ⟨map n (cellRep G j) vu, vu, vu.2, rfl⟩ :=
    congrArg (L _) (Subtype.ext hu'.symm)
  have hz' : (cellElt G j)⁻¹ • map n j v ∈ (skeletonLT (univ : Set E) n : Set E) :=
    smul_mem_skeletonLT _ (hcell _) hz
  cases z
  rw [hKL, hL, hψs _ u hus]
  have h1 : S.toFun ((), ⟨map n (cellRep G j) u,
      cellFrontier_subset_skeletonLT n (cellRep G j) ⟨u, hus, rfl⟩⟩) =
      S.toFun ((), ⟨(cellElt G j)⁻¹ • map n j v, hz'⟩) :=
    congrArg S.toFun (Prod.ext rfl (Subtype.ext hu'))
  rw [h1, S.apply_smul (cellElt G j)⁻¹ _ hz hz', smul_inv_smul]

include hcell hfree in
/-- **The inductive step.** If every map from the sphere of `Fin n → ℝ` to `Y` extends over
`Fin n → ℝ` (when there are `n`-cells), an equivariant map on the `n`-skeleton extends to an
equivariant map on the `(n + 1)`-skeleton. -/
theorem EqStage.exists_succ {n : ℕ} (S : EqStage E G Y n)
    (hext : Nonempty (cell (univ : Set E) n) → ∀ φ : C(sphere (0 : Fin n → ℝ) 1, Y),
      ∃ ψ : C(Fin n → ℝ, Y), ∀ v (hv : v ∈ sphere (0 : Fin n → ℝ) 1), ψ v = φ ⟨v, hv⟩) :
    ∃ S' : EqStage E G Y (n + 1), ∀ (z : E) (hz : z ∈ (skeletonLT (univ : Set E) n : Set E)),
      S'.toFun ((), ⟨z, skeletonLT_mono (by exact_mod_cast n.le_succ) hz⟩) =
        S.toFun ((), ⟨z, hz⟩) := by
  let f : C((skeletonLT (univ : Set E) n : Set E), Y) :=
    S.toFun.comp ⟨fun z ↦ ((), z), by fun_prop⟩
  -- The map on the boundary sphere of the cell `r`.
  have hsph (r : cell (univ : Set E) n) : ∃ ψ : C(Fin n → ℝ, Y),
      ∀ v (hv : v ∈ sphere (0 : Fin n → ℝ) 1),
        ψ v = S.toFun ((), ⟨map n r v, cellFrontier_subset_skeletonLT n r ⟨v, hv, rfl⟩⟩) := by
    let φ : C(sphere (0 : Fin n → ℝ) 1, Y) :=
      f.comp ⟨fun v ↦ ⟨map n r v, cellFrontier_subset_skeletonLT n r ⟨v, v.2, rfl⟩⟩,
        (((continuousOn n r).mono sphere_subset_closedBall).comp_continuous
          continuous_subtype_val fun v ↦ v.2).subtype_mk _⟩
    obtain ⟨ψ, hψ⟩ := hext ⟨r⟩ φ
    exact ⟨ψ, fun v hv ↦ hψ v hv⟩
  choose ψ hψs using hsph
  choose L hL using fun r ↦ exists_continuousMap_closedCell_comp_map r (ψ r) f
    fun v hv ↦ hψs r v hv
  have hmem (j : cell (univ : Set E) n) (v : closedBall (0 : Fin n → ℝ) 1) :
      (cellElt G j)⁻¹ • map n j v ∈ closedCell n (cellRep G j) := by
    rw [← mem_smul_set_iff_inv_smul_mem,
      smul_closedCell_of_smul_openCell (cellElt_smul_openCell j)]
    exact ⟨v, v.2, rfl⟩
  let K (j : cell (univ : Set E) n) : C(Unit × closedBall (0 : Fin n → ℝ) 1, Y) :=
    ⟨fun p ↦ cellElt G j • L (cellRep G j) ⟨(cellElt G j)⁻¹ • map n j p.2, hmem j p.2⟩,
      (continuous_const_smul _).comp ((L (cellRep G j)).continuous.comp
        (((continuous_const_smul _).comp
          ((continuous_map_closedBall j).comp continuous_snd)).subtype_mk _))⟩
  have hK (j : cell (univ : Set E) n) (z : Unit) (v : closedBall (0 : Fin n → ℝ) 1)
      (hv : (v : Fin n → ℝ) ∈ sphere 0 1) :
      K j (z, v) = S.toFun (z, ⟨map n j v, cellFrontier_subset_skeletonLT n j ⟨v, hv, rfl⟩⟩) :=
    S.apply_descended_eq hcell ψ hψs L hL hmem j z v hv
  obtain ⟨F, hF, hFK⟩ := exists_continuousMap_prod_skeletonLT_succ S.toFun K hK
  have hFopen := apply_glued_openCell hfree ψ L hL hmem F hFK
  have hFeq {a b : E} (ha : a ∈ (skeletonLT (univ : Set E) ((n + 1 : ℕ) : ℕ∞) : Set E))
      (hb : b ∈ (skeletonLT (univ : Set E) ((n + 1 : ℕ) : ℕ∞) : Set E)) (hab : a = b) :
      F ((), ⟨a, ha⟩) = F ((), ⟨b, hb⟩) := by
    subst hab; rfl
  refine ⟨⟨F, fun g z hz hgz ↦ ?_⟩, hF ()⟩
  rcases mem_skeletonLT_or_exists_map hz with hzn | ⟨j, v, hv, hvz⟩
  · have hgzn := smul_mem_skeletonLT g (hcell g) hzn
    rw [hF () z hzn, hF () _ hgzn, S.apply_smul g z hzn hgzn]
  · obtain ⟨u, hu, rfl⟩ := exists_cellElt_smul_map (G := G) ⟨v, mem_ball_zero_iff.2 hv, hvz⟩
    obtain ⟨j', hj'⟩ := hcell g n j
    have hg' : (g * cellElt G j) • openCell n (cellRep G j) = openCell n j' := by
      rw [mul_smul, cellElt_smul_openCell, hj']
    rw [hFeq hgz (by rwa [← mul_smul] at hgz) (mul_smul g _ _).symm,
      hFopen j' _ (cellRep_eq_of_smul_openCell hj').symm _ hg' u hu,
      hFopen j _ rfl _ (cellElt_smul_openCell j) u hu, mul_smul]

end Stage

variable (hcell : ∀ (g : G) (n : ℕ) (i : cell (univ : Set E) n),
    ∃ j : cell (univ : Set E) n, g • openCell n i = openCell n j)
  (hfree : ∀ (g : G) (n : ℕ) (i : cell (univ : Set E) n),
    g • openCell n i = openCell n i → g = 1)
  (hext : ∀ n, Nonempty (cell (univ : Set E) n) → ∀ φ : C(sphere (0 : Fin n → ℝ) 1, Y),
    ∃ ψ : C(Fin n → ℝ, Y), ∀ v (hv : v ∈ sphere (0 : Fin n → ℝ) 1), ψ v = φ ⟨v, hv⟩)

include hcell hfree hext in
/-- The stages on the successive skeleta, each extending the previous one. -/
private def eqSeq : (n : ℕ) → EqStage E G Y n
  | 0 => EqStage.zero
  | n + 1 => ((eqSeq n).exists_succ hcell hfree (hext n)).choose

include hcell hfree hext in
/-- **Equivariant maps from complexes with free cell orbits.** Let `G` act on a Hausdorff CW
complex `E` by homeomorphisms so that every element carries each open `n`-cell onto an open
`n`-cell and only `1` carries an open cell onto itself. If, for every `n` such that `E` has
`n`-cells, every map from the sphere of `Fin n → ℝ` to the `G`-space `Y` extends over
`Fin n → ℝ`, then there is a `G`-map `E → Y`. -/
theorem nonempty_equivariantMap_of_extend : Nonempty (EquivariantMap G E Y) := by
  obtain ⟨F, hF⟩ := exists_continuousMap_prod_complex_of_skeletonLT (k := 0)
    (fun j ↦ (eqSeq hcell hfree hext (0 + j)).toFun)
    fun j _ z hz ↦ ((eqSeq hcell hfree hext (0 + j)).exists_succ hcell hfree
      (hext (0 + j))).choose_spec z hz
  let f : C(E, Y) := F.comp ⟨fun z ↦ ((), ⟨z, mem_univ z⟩), by fun_prop⟩
  have hf (z : E) (j : ℕ) (hz : z ∈ (skeletonLT (univ : Set E) ((0 + j : ℕ) : ℕ∞) : Set E)) :
      f z = (eqSeq hcell hfree hext (0 + j)).toFun ((), ⟨z, hz⟩) :=
    hF j () z hz
  refine ⟨⟨f, fun g z ↦ ?_⟩⟩
  obtain ⟨j, hj⟩ := exists_mem_skeletonLT_add 0 (mem_univ z)
  rw [hf z j hj, hf _ j (smul_mem_skeletonLT g (hcell g) hj), EqStage.apply_smul]

omit hext in
include hcell hfree in
/-- **Lemma 6.2.2 for complexes with free cell orbits.** If `G` acts on a Hausdorff CW complex
`E` without cells of dimension above `n` so that every element carries each open cell onto an open
cell of the same dimension and only `1` carries an open cell onto itself, then there is a `G`-map
from `E` to every `(n - 1)`-connected `G`-space `Y`. -/
theorem nonempty_equivariantMap_of_isConnBelow {n : ℕ}
    (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m))
    (hY : TopologicalSpace.IsConnBelow n Y) : Nonempty (EquivariantMap G E Y) :=
  nonempty_equivariantMap_of_extend hcell hfree fun m hm φ ↦
    exists_extension_of_isConnBelow hY
      (not_lt.1 fun h ↦ (hdim m h).false hm.some) φ

end TopComb.CellAction
