module

public import TopComb.Unknot.SignedCut
public import TopComb.RegNbhd.Sublevel
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.BallLocal
public import TopComb.Unknot.CornerC2

@[expose] public section

/-!
# Signed cuts without zero vertices (Lemma 1, base case)

* `isPiecewiseAffineOn_of_faces`: a function affine on the simplices of a finite triangulation is
  piecewise affine on its space.
* `IsSublevelBall.of_level` (the level comparison): for `ψ` affine on the simplices, a ball
  sublevel set at one level below the positive vertex values gives one at any other such level,
  through the derived map between the level points (`RegNbhd/Sublevel.lean`).
* `isPLInteriorPoint_of_isPLSphere`: the points of a PL `m`-sphere, `m ≥ 1`, are interior points.
* `isSublevelBall_signedFn_of_noZero`: if no vertex lies in `A`, then `{h ≥ 0}` is a PL `m`-ball
  with boundary `{h = 0}`, for `C` collapsible in the interior of a PL manifold. The small
  sublevel sets of `(1 - h) / 2` are balls (`collapsibleSublevelBall`), and the level comparison
  passes to the level `1/2`.
* `signedCutSphere_of_noZero`: the conclusion of `SignedCutSphereStmt m` when no vertex of the
  triangulation lies in `A`.
-/

noncomputable section

open Set Finset Geometry Metric

namespace TopComb

variable {s m : ℕ}

/-- A function affine on the simplices of a finite triangulation is piecewise affine on its
space. -/
theorem isPiecewiseAffineOn_of_faces {T : SimplicialComplex ℝ (Fin s → ℝ)} (hT : T.faces.Finite)
    {ψ : (Fin s → ℝ) → ℝ}
    (hψ : ∀ t ∈ T.faces, ∃ g : (Fin s → ℝ) →ᵃ[ℝ] ℝ,
      EqOn ψ g (convexHull ℝ (t : Set (Fin s → ℝ)))) :
    TauCeti.IsPiecewiseAffineOn ψ T.space := by
  have : Finite T.faces := hT.to_subtype
  choose g hg using fun t : T.faces => hψ t t.2
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := T.faces)
    (C := fun t => convexHull ℝ ((t : Finset (Fin s → ℝ)) : Set (Fin s → ℝ)))
    (A := fun t => ⟨g t, (g t).continuous_of_finiteDimensional⟩)
    (fun t => (T.indep t.2).isConvexPolyhedron_convexHull) (fun x hx => ?_)
    fun t x hx => hg t hx.2
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩

/-- **Comparison of levels.** Let `ψ` be affine on the simplices of a finite triangulation of `M`
and `ε, ε' > 0` below every nonzero vertex value. If `{ψ ≤ ε}` is a ball with boundary `{ψ = ε}`,
then so is `{ψ ≤ ε'}` with boundary `{ψ = ε'}`. -/
theorem IsSublevelBall.of_level {M : Set (Fin s → ℝ)} {T : SimplicialComplex ℝ (Fin s → ℝ)}
    (hT : Triangulates T M) {ψ : (Fin s → ℝ) → ℝ}
    (hψ : ∀ t ∈ T.faces, ∃ g : (Fin s → ℝ) →ᵃ[ℝ] ℝ,
      EqOn ψ g (convexHull ℝ (t : Set (Fin s → ℝ))))
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hthr : ∀ v ∈ T.vertices, ψ v ≠ 0 → ε < ψ v ∧ ε' < ψ v)
    (hb : IsSublevelBall m M ψ ε) : IsSublevelBall m M ψ ε' := by
  classical
  obtain ⟨hTf, rfl⟩ := hT
  obtain ⟨a, ha, hinj, him, hlv⟩ := hb
  set Fs := hTf.toFinset
  have hFs : ∀ t ∈ Fs, t ∈ T.faces := fun t ht => hTf.mem_toFinset.1 ht
  have hFs' : ∀ t ∈ T.faces, t ∈ Fs := fun t ht => hTf.mem_toFinset.2 ht
  have hA : ∀ t ∈ T.faces, ∃ A : (Fin s → ℝ) →ᴬ[ℝ] ℝ,
      EqOn ψ A (convexHull ℝ (t : Set (Fin s → ℝ))) := by
    intro t ht
    obtain ⟨g, hg⟩ := hψ t ht
    exact ⟨⟨g, g.continuous_of_finiteDimensional⟩, hg⟩
  have ht₁ : ∀ t ∈ T.faces, ∀ v ∈ t, ψ v ≠ 0 → ε < ψ v := fun t ht v hv h0 =>
    (hthr v (mem_vertices_of_mem_face ht hv) h0).1
  have ht₂ : ∀ t ∈ T.faces, ∀ v ∈ t, ψ v ≠ 0 → ε' < ψ v := fun t ht v hv h0 =>
    (hthr v (mem_vertices_of_mem_face ht hv) h0).2
  have hb₁ := RegNbhd.levelPt_mem_intrinsicInterior hA hε ht₁
  have hb₂ := RegNbhd.levelPt_mem_intrinsicInterior hA hε' ht₂
  set D := RegNbhd.derivedMap Fs (RegNbhd.levelPt ψ ε) (RegNbhd.levelPt ψ ε')
  have hDpa : TauCeti.IsPiecewiseAffineOn D T.space :=
    RegNbhd.isPiecewiseAffineOn_derivedMap hFs hFs' hb₁
  have hDM : ∀ x ∈ T.space, D x ∈ T.space := fun x hx =>
    RegNbhd.derivedMap_mem_space hFs hFs' hb₁ hb₂ hx
  have hD'M : ∀ x ∈ T.space,
      RegNbhd.derivedMap Fs (RegNbhd.levelPt ψ ε') (RegNbhd.levelPt ψ ε) x ∈ T.space :=
    fun x hx => RegNbhd.derivedMap_mem_space hFs hFs' hb₂ hb₁ hx
  have hD'D : ∀ x ∈ T.space,
      RegNbhd.derivedMap Fs (RegNbhd.levelPt ψ ε') (RegNbhd.levelPt ψ ε) (D x) = x :=
    fun x hx => RegNbhd.derivedMap_derivedMap hFs hFs' hb₁ hb₂ hx
  have hDD' : ∀ x ∈ T.space,
      D (RegNbhd.derivedMap Fs (RegNbhd.levelPt ψ ε') (RegNbhd.levelPt ψ ε) x) = x :=
    fun x hx => RegNbhd.derivedMap_derivedMap hFs hFs' hb₂ hb₁ hx
  have hlev : ∀ x ∈ T.space, (ψ x ≤ ε ↔ ψ (D x) ≤ ε') ∧ (ψ x < ε ↔ ψ (D x) < ε') := by
    intro x hx
    have hr₁ := RegNbhd.isRep_repOf hFs' hb₁ hx
    have hr₂ := RegNbhd.isRep_derivedMap (b' := RegNbhd.levelPt ψ ε') hFs' hb₁ hx
    rw [RegNbhd.le_iff_of_isRep hFs hA hε ht₁ hr₁, RegNbhd.le_iff_of_isRep hFs hA hε' ht₂ hr₂,
      RegNbhd.lt_iff_of_isRep hFs hA hε ht₁ hr₁, RegNbhd.lt_iff_of_isRep hFs hA hε' ht₂ hr₂]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have heq : ∀ x ∈ T.space, ψ x = ε ↔ ψ (D x) = ε' := fun x hx => by
    have h1 := hlev x hx
    constructor
    · intro he
      exact le_antisymm (h1.1.1 he.le) (not_lt.1 fun hl => (not_lt.2 he.ge) (h1.2.2 hl))
    · intro he
      exact le_antisymm (h1.1.2 he.le) (not_lt.1 fun hl => (not_lt.2 he.ge) (h1.2.1 hl))
  have haM : ∀ u ∈ Cube m, a u ∈ T.space := fun u hu =>
    (him ▸ mem_image_of_mem a hu : a u ∈ {x ∈ T.space | ψ x ≤ ε}).1
  refine ⟨D ∘ a, (hDpa.isPLOn.comp ha.isPLOn fun u hu => haM u hu)
    |>.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_closedBall _ _),
    fun u hu v hv huv => hinj hu hv ?_, ?_, fun u hu => ?_⟩
  · have := congrArg (RegNbhd.derivedMap Fs (RegNbhd.levelPt ψ ε') (RegNbhd.levelPt ψ ε)) huv
    simp only [Function.comp_apply] at this
    rwa [hD'D _ (haM u hu), hD'D _ (haM v hv)] at this
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hau : a u ∈ {x ∈ T.space | ψ x ≤ ε} := him ▸ mem_image_of_mem a hu
      exact ⟨hDM _ hau.1, ((hlev _ hau.1).1).1 hau.2⟩
    · rintro ⟨hyM, hy⟩
      set x := RegNbhd.derivedMap Fs (RegNbhd.levelPt ψ ε') (RegNbhd.levelPt ψ ε) y
      have hxM : x ∈ T.space := hD'M y hyM
      have hx : x ∈ {x ∈ T.space | ψ x ≤ ε} :=
        ⟨hxM, ((hlev x hxM).1).2 (by rw [hDD' y hyM]; exact hy)⟩
      rw [← him] at hx
      obtain ⟨u, hu, hux⟩ := hx
      exact ⟨u, hu, by rw [Function.comp_apply, hux]; exact hDD' y hyM⟩
  · rw [Function.comp_apply, ← heq _ (haM u hu), hlv u hu]

/-- **The points of a PL `m`-sphere (`m ≥ 1`) are PL interior points.** -/
theorem isPLInteriorPoint_of_isPLSphere (hm : 0 < m) {S : Set (Fin s → ℝ)} (hS : IsPLSphere m S)
    {x : Fin s → ℝ} (hx : x ∈ S) : IsPLInteriorPoint m S x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨N, e, ns, e0, -⟩ := UKCollar.exists_hemisphere_chart hS hx
  have hb := (isPLBall_crossBall (j + 1)).of_plEquiv e
  have nb : x ∉ plBoundary (j + 1) N := by
    rw [← e0, e.image_plBoundary (isPLBall_crossBall (j + 1)), plBoundary_crossBall]
    simp [crossSphere]
  exact ⟨N, ns, hb, UKCollar.mem_nhdsWithin_of_not_mem_plBoundary hS.isPLManifold hb ns
    (e0 ▸ (e.toHomeomorph _).2) nb, nb⟩

variable {M C A : Set (Fin s → ℝ)} {T : SimplicialComplex ℝ (Fin s → ℝ)} {h : (Fin s → ℝ) → ℝ}

/-- An embedded cone of dimension `≤ m - 1` forces `m ≥ 1`. -/
theorem pos_of_isPLCone_of_dimLE {B : Set (Fin s → ℝ)} (hcone : IsPLCone C B)
    (hdim : DimLE C ((m : ℤ) - 1)) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨x, hx⟩ := hcone.nonempty
    obtain ⟨n, P, hcov, hP⟩ := hdim
    obtain ⟨i, -⟩ := mem_iUnion.1 (hcov hx)
    have := hP i
    push_cast at this
    omega
  · exact hm

/-- **Lemma 1 without zero vertices.** If no vertex of `T` lies in `A` and `C` is collapsible in
the interior of the PL manifold `M`, then `{h ≥ 0}` is a PL `m`-ball with boundary `{h = 0}`. -/
theorem isSublevelBall_signedFn_of_noZero (hM : IsPLManifold m M) (hT : Triangulates T M)
    (hcol : ∃ x₀ ∈ C, Collapses C {x₀}) (hint : ∀ x ∈ C, IsPLInteriorPoint m M x)
    (hC : IsFullSub C T) (hh : IsSignedFn T C A h) (hnz : ∀ v ∈ T.vertices, v ∉ A) :
    IsSublevelBall m M (fun x => -h x) 0 := by
  set ψ : (Fin s → ℝ) → ℝ := fun x => (1 - h x) / 2 with hψdef
  have hψaff : ∀ t ∈ T.faces, ∃ g : (Fin s → ℝ) →ᵃ[ℝ] ℝ,
      EqOn ψ g (convexHull ℝ (t : Set (Fin s → ℝ))) := by
    intro t ht
    obtain ⟨g, hg⟩ := hh.1 t ht
    refine ⟨(1 / 2 : ℝ) • (AffineMap.const ℝ (Fin s → ℝ) (1 : ℝ) - g), fun x hx => ?_⟩
    show (1 - h x) / 2 = (1 / 2 : ℝ) * (1 - g x)
    rw [hg hx]
    ring
  have hψpa : TauCeti.IsPiecewiseAffineOn ψ M := hT.2 ▸ isPiecewiseAffineOn_of_faces hT.1 hψaff
  have hψ0 : ∀ x ∈ M, 0 ≤ ψ x := fun x hx => by
    have := (hh.mem_Icc (hT.2 ▸ hx)).2
    simp only [hψdef]
    linarith
  have hψC : ∀ x ∈ M, ψ x = 0 ↔ x ∈ C := fun x hx => by
    rw [← hh.eq_one_iff hC hnz (hT.2 ▸ hx), hψdef]
    constructor <;> intro h' <;> linarith
  have hCM : C ⊆ M := hT.2 ▸ hC.subset_space
  have hev := collapsibleSublevelBall supportedC2Stmt hM hcol hCM hint hψpa hψ0 hψC
  obtain ⟨ε, hε, hεlt⟩ :=
    (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  have hthr : ∀ v ∈ T.vertices, ψ v ≠ 0 → ε < ψ v ∧ (1 / 2 : ℝ) < ψ v := by
    intro v hv h0
    have : ψ v = 1 := by
      rcases hh.apply_vertex_cases hv with ⟨hvA, -⟩ | ⟨-, -, h1⟩ | ⟨-, -, h1⟩
      · exact absurd hvA (hnz v hv)
      · simp only [hψdef, h1] at h0 ⊢
        norm_num at h0
      · simp only [hψdef, h1]
        norm_num
    rw [this]
    exact ⟨hεlt.2, by norm_num⟩
  have hhalf := hε.of_level hT hψaff hεlt.1 (by norm_num) hthr
  obtain ⟨a, ha, hinj, him, hlv⟩ := hhalf
  refine ⟨a, ha, hinj, ?_, fun u hu => ?_⟩
  · rw [him]
    ext x
    simp only [hψdef]
    constructor <;> rintro ⟨hx, h'⟩ <;> exact ⟨hx, by linarith⟩
  · rw [← hlv u hu, hψdef]
    constructor <;> intro h' <;> linarith

/-- **The conclusion of `SignedCutSphereStmt m` without zero vertices.** -/
theorem signedCutSphere_of_noZero {B : Set (Fin s → ℝ)} (hM : IsPLSphere m M)
    (hT : Triangulates T M) (hcone : IsPLCone C B) (hCM : C ⊆ M) (hdim : DimLE C ((m : ℤ) - 1))
    (hC : IsFullSub C T) (hA : IsFullSub A T) (hh : IsSignedFn T C A h)
    (hnz : ∀ v ∈ T.vertices, v ∉ A) :
    IsSublevelBall m M (fun x => -h x) 0 ∧ C \ A ⊆ {x | 0 < h x} := by
  refine ⟨?_, fun x hx => hh.pos_of_mem hC hA hx.1 hx.2⟩
  exact isSublevelBall_signedFn_of_noZero hM.isPLManifold hT hcone.exists_collapses
    (fun x hx => isPLInteriorPoint_of_isPLSphere (pos_of_isPLCone_of_dimLE hcone hdim) hM (hCM hx))
    hC hh hnz

end TopComb
