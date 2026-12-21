module

public import TopComb.HW.PWZPrep
public import TopComb.HW.PWZStmt
public import TopComb.MW.R2.Split
public import TopComb.Unknot.ExpansionInv
public import TopComb.Unknot.SublevelBall
public import TopComb.Unknot.SublevelBoundary
public import TopComb.Unknot.CornerC2
public import TopComb.Unknot.AmbientStar
public import TopComb.Unknot.ConeSkeleton
public import TopComb.Unknot.GaugeChart

@[expose] public section

/-!
# The PWZ embedding step in a ball minus a straight disk (`PWZStdWRStmt`)

**Statement** (`TopComb.HW.PWZStdWRStmt`, proved as `TopComb.HW.pwzStdWR`): the statement
`TopComb.HW.PWZStdStmt` (`HW/PWZStmt.lean`) with one more hypothesis on the range. In the cube
model
`[-1,1]^p × [-1,1]^c` with the straight disk `[-1,1]^p × 0`, a proper map
`F : [-1,1]^q → [-1,1]^{p+c} − ([-1,1]^p × 0)` that is a PL embedding on `∂[-1,1]^q` is homotopic
rel `∂`, in the complement of the disk, to a proper PL embedding, provided `q + 3 ≤ p + c`,
`p + 2q + 3 ≤ 2(p + c)` and `3q + 3 ≤ 2(p + c)`.

**Proof** (Zeeman's form of the Penrose–Whitehead–Zeeman embedding step, with the complement
`W` of the target a linear subspace of dimension `≤ p`; `TopComb.HW.pwz_core`):

1. `TopComb.HW.exists_prep`: make `F` a proper PL map `g` in general position rel `∂`; its
   singular set `S` lies in affine subspaces of dimension `k = 2q - d` (`d = p + c`).
2. `TopComb.HW.exists_cones`: the cone `C ⊇ S` from a generic apex (dimension `k + 1`,
   collapsible) and the cone `D` over `g(C)` from a generic apex `e` (dimension `k + 2`,
   collapsible). By the dimension counts `2k + 2 ≤ q`, `2(k + 1) + 2 ≤ d`, `k + q + 3 ≤ d` and
   `k + p + 3 ≤ d` (`TopComb.HW.traceGP`), `D` misses `W` and `g⁻¹(D) = C`.
3. `TopComb.HW.exists_emb_of_cones`: a neighbourhood function `ψ` of `D`; for small `ε` the
   sublevel sets `N = {ψ ≤ ε}` and `B = {ψ ∘ g ≤ ε}` are PL balls with boundaries the level sets
   (`TopComb.collapsibleSublevelBall`). Replace `g` on `B` by the cone over `g|∂B` in `N`; the
   homotopy is the straight line in the chart of `N`.

The hypothesis `3q + 3 ≤ 2(p + c)` is not in the statement `PWZStdStmt`.
It makes `D` embedded and disjoint
from `g(∂B)`; in the use for Weber's theorem (`q ≤ n`, `3n + 3 ≤ 2d`) it holds. Without it the
statement is Irwin's embedding theorem, which needs engulfing.

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHÉS 1963–66, Ch. 8.
* M. C. Irwin, *Embeddings of polyhedral manifolds*, Ann. of Math. 82 (1965), 1–14.
* A. Skopenkov, *Embedding and knotting of manifolds in Euclidean spaces*, arXiv math/0604045,
  §8 (Weber's theorem by the disjunction method).
-/

noncomputable section

open Set Metric Module Filter Topology

namespace TopComb.HW

open TopComb.MW.R2 (AgreeAlong)

variable {q d : ℕ}

/-! ### Small tools -/

/-- The inverse of a PL embedding of a cube is PL on the image. -/
theorem exists_plInv {m s : ℕ} {a : (Fin m → ℝ) → Fin s → ℝ}
    (ha : TauCeti.IsPiecewiseAffineOn a (Cube m)) (hinj : InjOn a (Cube m)) :
    ∃ b : (Fin s → ℝ) → Fin m → ℝ, TauCeti.IsPiecewiseAffineOn b (a '' Cube m) ∧
      MapsTo b (a '' Cube m) (Cube m) ∧ (∀ u ∈ Cube m, b (a u) = u) ∧
      ∀ y ∈ a '' Cube m, a (b y) = y := by
  set e := PLEquiv.ofInjOn' (isCell_closedBall m).isCompactPolyhedron ha.isPLOn hinj
    (Y := a '' Cube m) rfl with he
  obtain ⟨-, g, -, hg, -, hge⟩ := e.exists_maps
  have hmaps : MapsTo g (a '' Cube m) (Cube m) := fun y hy => by
    rw [hge ⟨y, hy⟩]; exact Subtype.coe_prop _
  have hright : ∀ y ∈ a '' Cube m, a (g y) = y := fun y hy => by
    rw [hge ⟨y, hy⟩]
    have h1 := PLEquiv.ofInjOn'_apply (isCell_closedBall m).isCompactPolyhedron ha.isPLOn hinj
      (Y := a '' Cube m) rfl (e.toHomeomorph.symm ⟨y, hy⟩)
    rw [← he] at h1
    rw [← h1, Homeomorph.apply_symm_apply]
  refine ⟨g, hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    ((isCompact_closedBall _ _).image_of_continuousOn ha.continuousOn), hmaps,
    fun u hu => hinj (hmaps (mem_image_of_mem a hu)) hu (hright _ (mem_image_of_mem a hu)),
    hright⟩

/-- Points of the open cube are PL interior points of the cube. -/
theorem isPLInteriorPoint_cube {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ ball (0 : Fin m → ℝ) 1) :
    IsPLInteriorPoint m (Cube m) x :=
  ⟨Cube m, subset_rfl, isPLBall_closedBall m, self_mem_nhdsWithin, by
    rw [plBoundary_closedBall]
    exact fun h => (mem_sphere_zero_iff_norm.1 h).not_lt (mem_ball_zero_iff.1 hx)⟩

/-- A cone lies in every convex set containing its apex and its base. -/
theorem coneSet_subset_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {X K : Set E} (hK : Convex ℝ K) (ha : a ∈ K) (hX : X ⊆ K) : coneSet a X ⊆ K := by
  rintro _ ⟨y, hy, t, ht, rfl⟩
  exact hK (hX hy) ha ht.1 (by linarith [ht.2]) (by ring)

theorem subset_coneSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) (X : Set E) :
    X ⊆ coneSet a X := fun y hy => ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩

theorem apex_mem_coneSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}
    {X : Set E} (hX : X.Nonempty) : a ∈ coneSet a X := by
  obtain ⟨y, hy⟩ := hX
  exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

section ConeMap

variable {m n : ℕ} {φ : (Fin m → ℝ) → Fin n → ℝ}

theorem coneMap_zero_apply (s : Fin m → ℝ) :
    MW.LinearFrame.coneMap 0 φ s = ‖s‖ • φ (‖s‖⁻¹ • s) := by
  simp [MW.LinearFrame.coneMap, AffineMap.lineMap_apply_module]

theorem coneMap_zero_of_mem_sphere {s : Fin m → ℝ} (hs : s ∈ sphere (0 : Fin m → ℝ) 1) :
    MW.LinearFrame.coneMap 0 φ s = φ s := by
  rw [coneMap_zero_apply, mem_sphere_zero_iff_norm.1 hs, inv_one, one_smul, one_smul]

theorem norm_coneMap_zero (hφ : MapsTo φ (sphere 0 1) (sphere 0 1)) (s : Fin m → ℝ) :
    ‖MW.LinearFrame.coneMap 0 φ s‖ = ‖s‖ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [coneMap_zero_apply]
  · have hu : ‖s‖⁻¹ • s ∈ sphere (0 : Fin m → ℝ) 1 :=
      mem_sphere_zero_iff_norm.2 (MW.LinearFrame.norm_inv_smul_of_ne hs)
    rw [coneMap_zero_apply, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (hφ hu), mul_one]

theorem injective_coneMap_zero (hφ : MapsTo φ (sphere 0 1) (sphere 0 1))
    (hφi : InjOn φ (sphere 0 1)) : Function.Injective (MW.LinearFrame.coneMap 0 φ) := by
  intro s s' h
  have hn : ‖s‖ = ‖s'‖ := by
    rw [← norm_coneMap_zero hφ s, ← norm_coneMap_zero hφ s', h]
  rcases eq_or_ne s 0 with rfl | hs
  · exact (norm_eq_zero.1 (by rw [← hn, norm_zero])).symm
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs
  have hu : ‖s‖⁻¹ • s ∈ sphere (0 : Fin m → ℝ) 1 :=
    mem_sphere_zero_iff_norm.2 (MW.LinearFrame.norm_inv_smul_of_ne hs)
  have hu' : ‖s‖⁻¹ • s' ∈ sphere (0 : Fin m → ℝ) 1 := by
    rw [hn]; exact mem_sphere_zero_iff_norm.2
      (MW.LinearFrame.norm_inv_smul_of_ne fun h0 => hs (norm_eq_zero.1 (by rw [hn, h0, norm_zero])))
  rw [coneMap_zero_apply, coneMap_zero_apply, ← hn] at h
  exact smul_right_injective _ (inv_ne_zero hpos.ne')
    (hφi hu hu' (smul_right_injective _ hpos.ne' h))

end ConeMap

/-! ### The cones -/

/-- **The two cones.** For a proper PL map `g` whose singular set is nonempty, lies in
`closedBall 0 (3/4)` and has dimension `≤ 2q - d`: a collapsible `C ⊇ S` in `closedBall 0 (3/4)`
and a collapsible `D` in the open cube, missing `W`, with `g⁻¹(D) = C`. -/
theorem exists_cones (W : Submodule ℝ (Fin d → ℝ)) {p : ℕ}
    (hW : DimLE (W : Set (Fin d → ℝ)) p) (h3 : 3 * q + 3 ≤ 2 * d) (hp : p + 2 * q + 3 ≤ 2 * d)
    {g : (Fin q → ℝ) → Fin d → ℝ} (hg : TauCeti.IsPiecewiseAffineOn g (Cube q))
    (hgZ : MapsTo g (Cube q) (Zs W)) (hgp : ∀ s ∈ Cube q, ‖g s‖ = 1 ↔ s ∈ CubeBd q)
    (hS34 : singSet g ⊆ closedBall 0 (3 / 4)) (hSdim : DimLE (singSet g) (2 * q - d))
    (hSne : (singSet g).Nonempty) :
    ∃ (C : Set (Fin q → ℝ)) (D : Set (Fin d → ℝ)), (∃ v ∈ C, Collapses C {v}) ∧
      C ⊆ closedBall 0 (3 / 4) ∧ singSet g ⊆ C ∧ (∃ e ∈ D, Collapses D {e}) ∧
      D ⊆ ball 0 1 ∧ (∀ y ∈ D, y ∉ W) ∧ ∀ s ∈ Cube q, g s ∈ D ↔ s ∈ C := by
  obtain ⟨n, P, hSP, hP⟩ := hSdim
  -- the base `T ⊇ S` of the first cone
  let T : Set (Fin q → ℝ) := ⋃ i, ((P i : Set (Fin q → ℝ)) ∩ closedBall 0 (3 / 4))
  have hTpoly : IsCompactPolyhedron T := IsCompactPolyhedron.iUnion fun i =>
    IsConvexCell.isCompactPolyhedron
      ⟨(isConvexPolyhedron_affineSubspace (P i)).inter (isCell_closedBall_zero (3 / 4)).1,
        (isCompact_closedBall _ _).inter_left (P i).isClosed_of_finiteDimensional⟩
  have hST : singSet g ⊆ T := fun s hs => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hSP hs)
    exact mem_iUnion.2 ⟨i, hi, hS34 hs⟩
  have hTk : DimLE T (2 * q - d) := ⟨n, P, fun s hs => by
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 hs
    exact mem_iUnion.2 ⟨i, hi⟩, hP⟩
  have hTne : T.Nonempty := hSne.mono hST
  have hT34 : T ⊆ closedBall 0 (3 / 4) := iUnion_subset fun _ => inter_subset_right
  obtain ⟨v, hv, -, hCcol, hCpoly, hCdim, -⟩ := traceGP q (2 * q - d) T hTpoly hTne hTk
    (by omega) 0 Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (ball 0 (3 / 4))
    isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩
  set C := coneSet v T with hC
  have hC34 : C ⊆ closedBall 0 (3 / 4) :=
    coneSet_subset_of_convex (convex_closedBall _ _) (ball_subset_closedBall hv) hT34
  have hCcube : C ⊆ Cube q := hC34.trans (closedBall_subset_closedBall (by norm_num))
  have hTC : T ⊆ C := subset_coneSet v T
  -- the base `L = g(C)` of the second cone
  set L := g '' C with hL
  have hLpoly : IsCompactPolyhedron L := hCpoly.image (hg.mono hCcube).isPLOn
  have hLne : L.Nonempty := (hTne.mono hTC).image g
  have hLdim : DimLE L (2 * q - d + 1) := DimLE.image_of_isPiecewiseAffineOn hg hCdim hCcube
  have hY0 : DimLE (g '' Cube q) q :=
    DimLE.image_of_isPiecewiseAffineOn hg ((dimLE_univ q).mono (subset_univ _) le_rfl) subset_rfl
  obtain ⟨e, he, -, hDcol, -, -, hDY⟩ := traceGP d (2 * q - d + 1) L hLpoly hLne hLdim
    (by omega) 2 ![g '' Cube q, (W : Set (Fin d → ℝ))] ![(q : ℤ), (p : ℤ)]
    (fun j => by fin_cases j; exacts [hY0, hW]) (fun j => by fin_cases j <;> simp <;> omega)
    (ball 0 1) isOpen_ball ⟨0, mem_ball_self one_pos⟩
  have hDY0 : coneSet e L ∩ g '' Cube q ⊆ L := by simpa using hDY 0
  have hDY1 : coneSet e L ∩ (W : Set (Fin d → ℝ)) ⊆ L := by simpa using hDY 1
  have hLball : L ⊆ ball 0 1 := by
    rintro _ ⟨s, hs, rfl⟩
    have hsc := hCcube hs
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne (hgZ hsc).1 fun h => ?_)
    have h1 := mem_sphere_zero_iff_norm.1 ((hgp s hsc).1 h)
    have h2 := mem_closedBall_zero_iff.1 (hC34 hs)
    linarith
  refine ⟨C, coneSet e L, ⟨v, apex_mem_coneSet hTne, hCcol⟩, hC34, hST.trans hTC,
    ⟨e, apex_mem_coneSet hLne, hDcol⟩,
    coneSet_subset_of_convex (convex_ball _ _) he hLball, fun y hy hyW => ?_, fun s hs => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := hDY1 ⟨hy, hyW⟩
    exact (hgZ (hCcube hc)).2 hyW
  · constructor
    · intro h
      obtain ⟨c, hc, hgc⟩ := hDY0 ⟨h, s, hs, rfl⟩
      by_cases hsc : s = c
      · rw [hsc]; exact hc
      · exact hST.trans hTC ⟨hs, c, hCcube hc, Ne.symm hsc, hgc⟩
    · intro h
      exact subset_coneSet e L ⟨s, h, rfl⟩

/-! ### The replacement on the small ball -/

/-- **Replacement.** Given the cones of `TopComb.HW.exists_cones`, `g` is homotopic rel `∂` in
`[-1,1]^d − W` to a proper PL embedding. -/
theorem exists_emb_of_cones (W : Submodule ℝ (Fin d → ℝ)) (hq : 1 ≤ q)
    {g : (Fin q → ℝ) → Fin d → ℝ} (hg : TauCeti.IsPiecewiseAffineOn g (Cube q))
    (hgZ : MapsTo g (Cube q) (Zs W)) (hgp : ∀ s ∈ Cube q, ‖g s‖ = 1 ↔ s ∈ CubeBd q)
    {C : Set (Fin q → ℝ)} {D : Set (Fin d → ℝ)} (hC : ∃ v ∈ C, Collapses C {v})
    (hC34 : C ⊆ closedBall 0 (3 / 4)) (hSC : singSet g ⊆ C) (hD : ∃ e ∈ D, Collapses D {e})
    (hDb : D ⊆ ball 0 1) (hDW : ∀ y ∈ D, y ∉ W) (hpre : ∀ s ∈ Cube q, g s ∈ D ↔ s ∈ C) :
    ∃ F' : (Fin q → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F' (Cube q) ∧
      InjOn F' (Cube q) ∧ EqOn F' g (CubeBd q) ∧ (∀ s ∈ Cube q, ‖F' s‖ = 1 ↔ s ∈ CubeBd q) ∧
      MapsTo F' (Cube q) (Zs W) ∧ AgreeAlong (Zs W) g F' (fun _ => g) := by
  obtain ⟨e, heD, hDcol⟩ := hD
  have hDpoly := isCompactPolyhedron_of_collapses_point hDcol
  have hDcube : D ⊆ Cube d := hDb.trans ball_subset_closedBall
  have hCball : C ⊆ ball 0 1 := hC34.trans (closedBall_subset_ball (by norm_num))
  have hCcube : C ⊆ Cube q := hCball.trans ball_subset_closedBall
  obtain ⟨ψ, hψpl, hψ0, hψz⟩ := exists_isNbhdFn (isCell_closedBall d).isCompactPolyhedron
    hDpoly hDcube
  have hψ := hψpl.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    (isCompact_closedBall (0 : Fin d → ℝ) 1)
  have hgc : MapsTo g (Cube q) (Cube d) := fun s hs => mem_closedBall_zero_iff.2 (hgZ hs).1
  have hψ' : TauCeti.IsPiecewiseAffineOn (fun s => ψ (g s)) (Cube q) := hψ.comp hg hgc
  have hψ'0 : ∀ s ∈ Cube q, 0 ≤ ψ (g s) := fun s hs => hψ0 _ (hgc hs)
  have hψ'z : ∀ s ∈ Cube q, ψ (g s) = 0 ↔ s ∈ C := fun s hs =>
    (hψz _ (hgc hs)).trans (hpre s hs)
  have hWc : IsClosed (W : Set (Fin d → ℝ)) := W.isClosed_of_finiteDimensional
  have E1 := collapsibleSublevelBall supportedC2Stmt (isPLBall_closedBall d).isPLManifold
    ⟨e, heD, hDcol⟩ hDcube (fun y hy => isPLInteriorPoint_cube (hDb hy)) hψ hψ0 hψz
  have E2 := collapsibleSublevelBall supportedC2Stmt (isPLBall_closedBall q).isPLManifold
    hC hCcube (fun s hs => isPLInteriorPoint_cube (hCball hs)) hψ' hψ'0 hψ'z
  have E3 := eventually_sublevel_subset (isCompact_closedBall (0 : Fin d → ℝ) 1)
    hψ.continuousOn hψ0 (isOpen_ball.inter hWc.isOpen_compl) fun y hy h0 =>
      ⟨hDb ((hψz y hy).1 h0), hDW y ((hψz y hy).1 h0)⟩
  have E4 := eventually_sublevel_subset (isCompact_closedBall (0 : Fin q → ℝ) 1)
    hψ'.continuousOn hψ'0 isOpen_ball fun s hs h0 => hCball ((hψ'z s hs).1 h0)
  obtain ⟨ε, ⟨⟨⟨hN, hB⟩, hNU⟩, hBb⟩, hε⟩ :=
    ((((E1.and E2).and E3).and E4).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  obtain ⟨aN, haN, haNi, haNim, haNlev⟩ := hN
  obtain ⟨aB, haB, haBi, haBim, haBlev⟩ := hB
  obtain ⟨bN, hbN, hbNm, hbNl, hbNr⟩ := exists_plInv haN haNi
  obtain ⟨bB, hbB, hbBm, hbBl, hbBr⟩ := exists_plInv haB haBi
  rw [haNim] at hbN hbNm hbNr
  rw [haBim] at hbB hbBm hbBr
  beta_reduce at hbB hbBm hbBr haBim haBlev hBb
  -- membership in the two balls
  have haNmem : ∀ u ∈ Cube d, aN u ∈ Cube d ∧ ψ (aN u) ≤ ε := fun u hu => by
    have : aN u ∈ aN '' Cube d := mem_image_of_mem aN hu
    rw [haNim] at this; exact this
  have haBmem : ∀ u ∈ Cube q, aB u ∈ Cube q ∧ ψ (g (aB u)) ≤ ε := fun u hu => by
    have : aB u ∈ aB '' Cube q := mem_image_of_mem aB hu
    rw [haBim] at this; exact this
  have hgN : ∀ s ∈ Cube q, ψ (g s) ≤ ε → g s ∈ {x ∈ Cube d | ψ x ≤ ε} := fun s hs h =>
    ⟨hgc hs, h⟩
  -- off `C`, `g` has no double points
  have hginj : ∀ s ∈ Cube q, ∀ s' ∈ Cube q, 0 < ψ (g s) → g s = g s' → s = s' := by
    intro s hs s' hs' hpos h
    by_contra hne
    have := (hψ'z s hs).2 (hSC ⟨hs, s', hs', Ne.symm hne, h.symm⟩)
    linarith
  -- the boundary map `φ : ∂[-1,1]^q → ∂[-1,1]^d`
  set φ : (Fin q → ℝ) → Fin d → ℝ := fun u => bN (g (aB u)) with hφdef
  have hφsph : MapsTo φ (sphere 0 1) (sphere 0 1) := fun u hu => by
    have huc : u ∈ Cube q := sphere_subset_closedBall hu
    have hlev : ψ (g (aB u)) = ε := (haBlev u huc).2 hu
    have hyN := hgN _ (haBmem u huc).1 (haBmem u huc).2
    have h1 := hbNr _ hyN
    refine (haNlev _ (hbNm hyN)).1 ?_
    rw [h1, hlev]
  have hgaB : TauCeti.IsPiecewiseAffineOn (fun u => g (aB u)) (Cube q) :=
    hg.comp haB fun u hu => (haBmem u hu).1
  have hφpl : TauCeti.IsPiecewiseAffineOn φ (sphere 0 1) :=
    (hbN.comp hgaB fun u hu => hgN _ (haBmem u hu).1 (haBmem u hu).2).mono
      sphere_subset_closedBall
  have hφi : InjOn φ (sphere 0 1) := by
    intro u hu u' hu' h
    have huc : u ∈ Cube q := sphere_subset_closedBall hu
    have huc' : u' ∈ Cube q := sphere_subset_closedBall hu'
    have h1 : g (aB u) = g (aB u') := by
      rw [← hbNr _ (hgN _ (haBmem u huc).1 (haBmem u huc).2),
        ← hbNr _ (hgN _ (haBmem u' huc').1 (haBmem u' huc').2)]
      exact congrArg aN h
    have hlev : ψ (g (aB u)) = ε := (haBlev u huc).2 hu
    exact haBi huc huc' (hginj _ (haBmem u huc).1 _ (haBmem u' huc').1 (by linarith) h1)
  -- the cone over `φ`
  set Ĝ := MW.LinearFrame.coneMap 0 φ with hĜ
  have hĜpl : TauCeti.IsPiecewiseAffineOn Ĝ (Cube q) :=
    MW.LinearFrame.isPiecewiseAffineOn_coneMap hq 0 hφpl
  have hĜm : MapsTo Ĝ (Cube q) (Cube d) := fun s hs => by
    rw [mem_closedBall_zero_iff, norm_coneMap_zero hφsph]; exact mem_closedBall_zero_iff.1 hs
  have hĜi : Function.Injective Ĝ := injective_coneMap_zero hφsph hφi
  -- on the level set the cone agrees with `g`
  have hlevel : ∀ s ∈ Cube q, ψ (g s) = ε → Ĝ (bB s) = bN (g s) := fun s hs hlev => by
    have hsB : s ∈ {x ∈ Cube q | ψ (g x) ≤ ε} := ⟨hs, hlev.le⟩
    have hb := hbBm hsB
    have hsph : bB s ∈ sphere (0 : Fin q → ℝ) 1 := by
      refine (haBlev _ hb).1 ?_
      rw [hbBr s hsB, hlev]
    rw [hĜ, coneMap_zero_of_mem_sphere hsph, hφdef]
    simp only
    rw [hbBr s hsB]
  -- the new map
  set F' : (Fin q → ℝ) → Fin d → ℝ :=
    fun s => if ψ (g s) - ε ≤ 0 then aN (Ĝ (bB s)) else g s with hF'
  have hF'in : ∀ s ∈ Cube q, ψ (g s) ≤ ε → F' s = aN (Ĝ (bB s)) := fun s _ h => by
    simp only [hF']
    split_ifs with h'
    · rfl
    · exact absurd (by linarith : ψ (g s) - ε ≤ 0) h'
  have hF'out : ∀ s ∈ Cube q, ε < ψ (g s) → F' s = g s := fun s _ h => by
    simp only [hF']
    split_ifs with h'
    · exact absurd h' (by linarith)
    · rfl
  have hF'N : ∀ s ∈ Cube q, ψ (g s) ≤ ε → F' s ∈ {x ∈ Cube d | ψ x ≤ ε} := fun s hs h => by
    rw [hF'in s hs h]; exact haNmem _ (hĜm (hbBm ⟨hs, h⟩))
  have hcube_poly : IsPolyhedron (Cube q) :=
    isPolyhedron_of_isConvexPolyhedron (isCell_closedBall q).1
  have hF'pl : TauCeti.IsPiecewiseAffineOn F' (Cube q) := by
    have hf : TauCeti.IsPiecewiseAffineOn (fun s => aN (Ĝ (bB s)))
        (Cube q ∩ {x | ψ (g x) - ε ≤ 0}) :=
      ((haN.comp hĜpl hĜm).comp hbB hbBm).mono fun s hs => ⟨hs.1, by
        have h2 : ψ (g s) - ε ≤ 0 := hs.2
        linarith⟩
    exact TauCeti.IsPiecewiseAffineOn.glue_le hcube_poly
      (hψ'.sub (TauCeti.isPiecewiseAffineOn_const ε _)) hf (hg.mono inter_subset_left)
      fun s hs h0 => by
        rw [hlevel s hs (by linarith), hbNr _ (hgN s hs (by linarith))]
  refine ⟨F', hF'pl, ?_, ?_, ?_, ?_, ?_⟩
  · -- injectivity
    intro s hs s' hs' h
    rcases le_or_gt (ψ (g s)) ε with h1 | h1 <;> rcases le_or_gt (ψ (g s')) ε with h2 | h2
    · rw [hF'in s hs h1, hF'in s' hs' h2] at h
      have h3 := hĜi (haNi (hĜm (hbBm ⟨hs, h1⟩)) (hĜm (hbBm ⟨hs', h2⟩)) h)
      rw [← hbBr s ⟨hs, h1⟩, ← hbBr s' ⟨hs', h2⟩, h3]
    · exfalso
      have := (hF'N s hs h1).2
      rw [h, hF'out s' hs' h2] at this
      linarith
    · exfalso
      have := (hF'N s' hs' h2).2
      rw [← h, hF'out s hs h1] at this
      linarith
    · rw [hF'out s hs h1, hF'out s' hs' h2] at h
      exact hginj s hs s' hs' (by linarith) h
  · -- equal to `g` on the boundary
    intro s hs
    have hsc : s ∈ Cube q := sphere_subset_closedBall hs
    refine hF'out s hsc (lt_of_not_ge fun h => ?_)
    have := mem_ball_zero_iff.1 (hBb ⟨hsc, h⟩)
    rw [mem_sphere_zero_iff_norm.1 hs] at this
    exact lt_irrefl _ this
  · -- properness
    intro s hs
    rcases le_or_gt (ψ (g s)) ε with h1 | h1
    · have hb := mem_ball_zero_iff.1 (hNU (hF'N s hs h1)).1
      have hb' := mem_ball_zero_iff.1 (hBb ⟨hs, h1⟩)
      refine ⟨fun h => by linarith, fun h => ?_⟩
      rw [mem_sphere_zero_iff_norm.1 h] at hb'
      exact absurd hb' (lt_irrefl _)
    · rw [hF'out s hs h1]; exact hgp s hs
  · -- values
    intro s hs
    rcases le_or_gt (ψ (g s)) ε with h1 | h1
    · have hU := hNU (hF'N s hs h1)
      exact ⟨(mem_ball_zero_iff.1 hU.1).le, hU.2⟩
    · rw [hF'out s hs h1]; exact hgZ hs
  · -- the homotopy: the straight line in the chart of `N`
    set H : ℝ → (Fin q → ℝ) → Fin d → ℝ := fun t s =>
      if ψ (g s) - ε ≤ 0 then aN ((1 - t) • bN (g s) + t • Ĝ (bB s)) else g s with hH
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Cube q, ψ (g s) ≤ ε →
        (1 - t) • bN (g s) + t • Ĝ (bB s) ∈ Cube d := fun t ht s hs h =>
      (convex_closedBall (0 : Fin d → ℝ) 1) (hbNm (hgN s hs h)) (hĜm (hbBm ⟨hs, h⟩))
        (by linarith [ht.2]) ht.1 (by ring)
    set S := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin q → ℝ) 1 with hS
    have hfc : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => ψ (g p.2) - ε) S :=
      (hψ'.continuousOn.comp (s := S) continuousOn_snd fun p hp => hp.2).sub continuousOn_const
    have hSc : IsClosed S := isClosed_Icc.prod isClosed_closedBall
    have hA₁ := hfc.preimage_isClosed_of_isClosed hSc (isClosed_Iic (a := (0 : ℝ)))
    have hA₂ := hfc.preimage_isClosed_of_isClosed hSc (isClosed_Ici (a := (0 : ℝ)))
    have hc₁ : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => H p.1 p.2)
        (S ∩ (fun p : ℝ × (Fin q → ℝ) => ψ (g p.2) - ε) ⁻¹' Iic 0) := by
      refine ContinuousOn.congr (f := fun p : ℝ × (Fin q → ℝ) =>
        aN ((1 - p.1) • bN (g p.2) + p.1 • Ĝ (bB p.2))) ?_ fun p hp => ?_
      · refine ContinuousOn.comp (t := Cube d) haN.continuousOn ?_ ?_
        swap
        · intro p hp
          exact hseg p.1 hp.1.1 p.2 hp.1.2
            (by have := hp.2; simp only [mem_preimage, mem_Iic] at this; linarith)
        refine ContinuousOn.add ?_ ?_
        · refine (continuous_const.sub continuous_fst).continuousOn.smul ?_
          refine hbN.continuousOn.comp (hg.continuousOn.comp continuousOn_snd fun p hp => hp.1.2)
            fun p hp => hgN _ hp.1.2 ?_
          have := hp.2; simp only [mem_preimage, mem_Iic] at this; linarith
        · refine continuous_fst.continuousOn.smul ?_
          refine hĜpl.continuousOn.comp ?_ fun p hp => hbBm ⟨hp.1.2, ?_⟩
          · exact hbB.continuousOn.comp continuousOn_snd fun p hp => ⟨hp.1.2, by
              have := hp.2; simp only [mem_preimage, mem_Iic] at this; linarith⟩
          · have := hp.2; simp only [mem_preimage, mem_Iic] at this; linarith
      · have := hp.2; simp only [mem_preimage, mem_Iic] at this
        simp only [hH]
        split_ifs with h'
        · rfl
        · exact absurd this h'
    have hc₂ : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => H p.1 p.2)
        (S ∩ (fun p : ℝ × (Fin q → ℝ) => ψ (g p.2) - ε) ⁻¹' Ici 0) := by
      refine ContinuousOn.congr (f := fun p : ℝ × (Fin q → ℝ) => g p.2)
        (hg.continuousOn.comp continuousOn_snd fun p hp => hp.1.2) fun p hp => ?_
      have := hp.2; simp only [mem_preimage, mem_Ici] at this
      simp only [hH]
      split_ifs with h
      · have h0 : ψ (g p.2) = ε := by linarith
        rw [hlevel p.2 hp.1.2 h0, ← add_smul, sub_add_cancel, one_smul,
          hbNr _ (hgN _ hp.1.2 h0.le)]
      · rfl
    have hcont : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => H p.1 p.2) S := by
      have := hc₁.union_of_isClosed hc₂ hA₁ hA₂
      refine this.mono fun p hp => ?_
      rcases le_total (ψ (g p.2) - ε) 0 with h | h
      · exact .inl ⟨hp, h⟩
      · exact .inr ⟨hp, h⟩
    have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (H t) (closedBall 0 1) (Zs W) := by
      intro t ht s hs
      simp only [hH]
      split_ifs with h
      · have hU := hNU (haNmem _ (hseg t ht s hs (by linarith)))
        exact ⟨(mem_ball_zero_iff.1 hU.1).le, hU.2⟩
      · exact hgZ hs
    refine (MW.R2.AgreeAlong.of_homotopy hcont hmaps).congr (fun s hs => ?_) (fun s hs => ?_)
      fun t ht s hs => ?_
    · simp only [hH]
      split_ifs with h
      · rw [sub_zero, one_smul, zero_smul, add_zero, hbNr _ (hgN s hs (by linarith))]
      · rfl
    · simp only [hH, hF']
      split_ifs with h
      · rw [sub_self, zero_smul, zero_add, one_smul]
      · rfl
    · have hsc : s ∈ Cube q := sphere_subset_closedBall hs
      have hout : ε < ψ (g s) := lt_of_not_ge fun h => by
        have := mem_ball_zero_iff.1 (hBb ⟨hsc, h⟩)
        rw [mem_sphere_zero_iff_norm.1 hs] at this
        exact lt_irrefl _ this
      simp only [hH]
      split_ifs with h'
      · exact absurd h' (by linarith)
      · rfl

/-! ### The core theorem and the cube model -/

/-- **PWZ in the complement of a linear subspace.** `W ⊆ ℝ^d` a linear subspace of dimension
`≤ p`, `3q + 3 ≤ 2d`, `p + 2q + 3 ≤ 2d`. A proper map `F : [-1,1]^q → [-1,1]^d − W`, a PL embedding
on `∂`, is homotopic rel `∂` in `[-1,1]^d − W` to a proper PL embedding. -/
theorem pwz_core (W : Submodule ℝ (Fin d → ℝ)) {p : ℕ} (hW : DimLE (W : Set (Fin d → ℝ)) p)
    (h3 : 3 * q + 3 ≤ 2 * d) (hp : p + 2 * q + 3 ≤ 2 * d)
    {F : (Fin q → ℝ) → Fin d → ℝ} (hFc : ContinuousOn F (Cube q))
    (hFZ : MapsTo F (Cube q) (Zs W)) (hFp : ∀ s ∈ Cube q, ‖F s‖ = 1 ↔ s ∈ CubeBd q)
    (hFpl : TauCeti.IsPiecewiseAffineOn F (CubeBd q)) (hFi : InjOn F (CubeBd q)) :
    ∃ F' : (Fin q → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn F' (Cube q) ∧
      InjOn F' (Cube q) ∧ EqOn F' F (CubeBd q) ∧ (∀ s ∈ Cube q, ‖F' s‖ = 1 ↔ s ∈ CubeBd q) ∧
      MapsTo F' (Cube q) (Zs W) ∧ AgreeAlong (Zs W) F F' (fun _ => F) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- the cube `[-1,1]^0` is a point
    refine ⟨F, ?_, fun s _ s' _ _ => Subsingleton.elim s s', fun _ _ => rfl, hFp, hFZ,
      agreeAlong_segment hFc hFc (fun t _ s hs => ?_) fun _ _ => rfl⟩
    · exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ (Fin 0 → ℝ) (F 0)) _).congr fun s _ => by
          rw [Subsingleton.elim s 0]; rfl
    · have : (1 - t) • F s + t • F s = F s := by module
      rw [this]; exact hFZ hs
  obtain ⟨g, hg, hgF, hgZ, hgp, hS34, hSdim, hFg⟩ := exists_prep W hq hFc hFZ hFp hFpl hFi
  rcases (singSet g).eq_empty_or_nonempty with hS | hSne
  · refine ⟨g, hg, fun s hs s' hs' h => ?_, hgF, hgp, hgZ, hFg⟩
    by_contra hne
    have : s ∈ singSet g := ⟨hs, s', hs', Ne.symm hne, h.symm⟩
    rw [hS] at this; exact this
  obtain ⟨C, D, hC, hC34, hSC, hD, hDb, hDW, hpre⟩ :=
    exists_cones W hW h3 hp hg hgZ hgp hS34 hSdim hSne
  obtain ⟨F', hF'pl, hF'i, hF'g, hF'p, hF'Z, hgF'⟩ :=
    exists_emb_of_cones W hq hg hgZ hgp hC hC34 hSC hD hDb hDW hpre
  exact ⟨F', hF'pl, hF'i, fun s hs => (hF'g hs).trans (hgF hs), hF'p, hF'Z,
    agreeAlong_trans hFg hgF' fun s hs => (hgF hs).symm⟩

/-- The splitting `ℝ^{p+c} ≅ ℝ^p × ℝ^c` as a continuous linear equivalence. -/
def splitL (p c : ℕ) : (Fin (p + c) → ℝ) ≃L[ℝ] (Fin p → ℝ) × (Fin c → ℝ) where
  toFun := MW.R2.split
  invFun w := MW.R2.append w.1 w.2
  map_add' := MW.R2.split_add
  map_smul' := MW.R2.split_smul
  left_inv := MW.R2.append_split
  right_inv w := by simp
  continuous_toFun := MW.R2.continuous_split
  continuous_invFun := MW.R2.continuous_append

/-- **`PWZStdStmt` in the range `3q + 3 ≤ 2(p + c)`.** `TopComb.HW.PWZStdStmt`
(`HW/PWZStmt.lean`) with the additional hypothesis `3q + 3 ≤ 2(p + c)`, which the proof by cones
from generic apexes needs: in `[-1,1]^p × [-1,1]^c` with the straight disk `[-1,1]^p × 0`, a proper
map `F : [-1,1]^q → [-1,1]^{p+c} − ([-1,1]^p × 0)` that is a PL embedding on `∂[-1,1]^q` is
homotopic rel `∂`, in the complement of the disk, to a proper PL embedding. In the use for
Weber's theorem (`q ≤ n`, `3n + 3 ≤ 2(p + c)`) the additional hypothesis holds. -/
def PWZStdWRStmt : Prop :=
  ∀ p q c : ℕ, q + 3 ≤ p + c → p + 2 * q + 3 ≤ 2 * (p + c) → 3 * q + 3 ≤ 2 * (p + c) →
  ∀ F : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ), ContinuousOn F (MW.R2.Cube q) →
    MapsTo F (MW.R2.Cube q) {y | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} →
    (∀ s ∈ MW.R2.Cube q, ‖F s‖ = 1 ↔ s ∈ MW.R2.CubeBd q) →
    TauCeti.IsPiecewiseAffineOn F (MW.R2.CubeBd q) → InjOn F (MW.R2.CubeBd q) →
    ∃ F' : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ),
      TauCeti.IsPiecewiseAffineOn F' (MW.R2.Cube q) ∧ InjOn F' (MW.R2.Cube q) ∧
      EqOn F' F (MW.R2.CubeBd q) ∧ (∀ s ∈ MW.R2.Cube q, ‖F' s‖ = 1 ↔ s ∈ MW.R2.CubeBd q) ∧
      MapsTo F' (MW.R2.Cube q) {y | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} ∧
      AgreeAlong {y : (Fin p → ℝ) × (Fin c → ℝ) | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} F F' (fun _ => F)

/-- **`PWZStdWRStmt` holds.** -/
theorem pwzStdWR : PWZStdWRStmt := by
  intro p q c _ hp h3 F hFc hFZ hFp hFpl hFi
  set e := splitL p c with he
  -- the straight disk as a linear subspace of `ℝ^{p+c}`
  set W : Submodule ℝ (Fin (p + c) → ℝ) :=
    LinearMap.ker ((LinearMap.snd ℝ (Fin p → ℝ) (Fin c → ℝ)).comp (e : _ →ₗ[ℝ] _)) with hWdef
  have hmemW : ∀ y, y ∈ W ↔ (e y).2 = 0 := fun y => by simp [hWdef]
  have hW : DimLE (W : Set (Fin (p + c) → ℝ)) p := by
    let A : (Fin p → ℝ) →ᵃ[ℝ] (Fin (p + c) → ℝ) :=
      (e.symm.toContinuousLinearMap.toLinearMap.comp (LinearMap.inl ℝ _ _)).toAffineMap
    refine ((dimLE_univ p).image A).mono (fun y hy => ⟨(e y).1, mem_univ _, ?_⟩) le_rfl
    have h0 := (hmemW y).1 hy
    apply e.injective
    simp only [A, LinearMap.coe_toAffineMap, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.inl_apply]
    rw [← h0]
    simp
  have hnorm : ∀ y, ‖e y‖ = ‖y‖ := MW.R2.norm_split
  have hnorm' : ∀ w, ‖e.symm w‖ = ‖w‖ := fun w => by
    rw [← hnorm, ContinuousLinearEquiv.apply_symm_apply]
  have hZ : ∀ w : (Fin p → ℝ) × (Fin c → ℝ), e.symm w ∈ Zs W ↔ ‖w‖ ≤ 1 ∧ w.2 ≠ 0 := fun w => by
    simp only [Zs, mem_ofPred_eq, hmemW, hnorm', ContinuousLinearEquiv.apply_symm_apply]
  -- transport `F` to `ℝ^{p+c}`
  have hd3 : 3 * q + 3 ≤ 2 * (p + c) := h3
  obtain ⟨F₁, hF₁pl, hF₁i, hF₁F, hF₁p, hF₁Z, hF₁h⟩ := pwz_core W hW hd3 hp
    (F := fun s => e.symm (F s)) (e.symm.continuous.comp_continuousOn hFc)
    (fun s hs => (hZ _).2 (hFZ hs)) (fun s hs => by rw [hnorm']; exact hFp s hs)
    (((TauCeti.isPiecewiseAffineOn_continuousAffineMap
      e.symm.toContinuousLinearMap.toContinuousAffineMap univ).comp hFpl
        (mapsTo_univ _ _)).congr fun _ _ => rfl)
    (fun s hs s' hs' h => hFi hs hs' (e.symm.injective h))
  refine ⟨fun s => e (F₁ s), ?_, fun s hs s' hs' h => hF₁i hs hs' (e.injective h), fun s hs => ?_,
    fun s hs => by rw [hnorm]; exact hF₁p s hs, fun s hs => ?_, ?_⟩
  · exact ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
      e.toContinuousLinearMap.toContinuousAffineMap univ).comp hF₁pl
        (mapsTo_univ _ _)).congr fun _ _ => rfl
  · simp only [hF₁F hs, ContinuousLinearEquiv.apply_symm_apply]
  · have := (hZ _).1 (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hF₁Z hs)
    exact this
  · have hmapsZ : MapsTo e (Zs W) {y : (Fin p → ℝ) × (Fin c → ℝ) | ‖y‖ ≤ 1 ∧ y.2 ≠ 0} :=
      fun y hy => (hZ (e y)).1 (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hy)
    have hmap := hF₁h.map e.continuous.continuousOn hmapsZ
    refine hmap.congr (fun s _ => ?_) (fun s _ => rfl) fun t _ s _ => ?_ <;>
      simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]

end TopComb.HW
