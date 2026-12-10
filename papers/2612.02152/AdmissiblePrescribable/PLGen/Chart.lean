module

public import AdmissiblePrescribable.PLGen.C5
public import AdmissiblePrescribable.RegNbhd.ArcBall
public import TauCeti.Topology.PL.Inverse

@[expose] public section

/-!
# The inverse of a PL ball chart (for C4′)

`exists_chart_inverse`: for a PL `d`-ball `U = φ(cube)`, the inverse `ψ` of the chart is
piecewise affine on `U`, with `ψ(U) ⊆ cube`, `φ ∘ ψ = id` on `U` and `ψ ∘ φ = id` on the cube.
(Triangulate the cube along the pieces of `φ`; `φ` is affine and injective on each simplex, so
TauCeti's `isPiecewiseAffineOn_inverse_of_finite_simplex_cover` applies.)
-/

noncomputable section

open Set Finset Module Geometry

namespace AdmissiblePrescribable.PLGen

open PLApprox (liftw)

/-- An affine map injective on the hull of affinely independent points keeps them affinely
independent. -/
theorem affineIndependent_comp_of_injOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {ι : Type*} [Fintype ι] {p : ι → E} (hp : AffineIndependent ℝ p)
    {A : E →ᵃ[ℝ] (Fin d → ℝ)} (hA : Set.InjOn A (convexHull ℝ (Set.range p))) :
    AffineIndependent ℝ (A ∘ p) := by
  classical
  have hli := linearIndependent_lift hp hA
  rw [affineIndependent_iff]
  intro s w hw0 hw i hi
  have h1 : ∑ e ∈ s, w e • liftw (A (p e)) 1 = 0 := by
    rw [liftw_sum, hw0]
    have : ∑ e ∈ s, w e • A (p e) = 0 := hw
    rw [this]
    funext k; simp only [liftw, Pi.zero_apply]; split_ifs <;> rfl
  exact linearIndependent_iff'.1 hli s w h1 i hi

variable {d : ℕ}

/-- **The chart inverse.** -/
theorem exists_chart_inverse {U : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → Fin d → ℝ}
    (hφ : TauCeti.IsPiecewiseAffineOn φ (unitCube d)) (hinj : InjOn φ (unitCube d))
    (hU : φ '' unitCube d = U) :
    ∃ ψ : (Fin d → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn ψ U ∧ MapsTo ψ U (unitCube d) ∧
      (∀ y ∈ U, φ (ψ y) = y) ∧ ∀ x ∈ unitCube d, ψ (φ x) = x := by
  classical
  set ψ := Function.invFunOn φ (unitCube d)
  have hψφ : ∀ x ∈ unitCube d, ψ (φ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hφψ : ∀ y ∈ U, φ (ψ y) = y ∧ ψ y ∈ unitCube d := fun y hy => by
    rw [← hU] at hy
    exact ⟨Function.invFunOn_eq hy, Function.invFunOn_mem hy⟩
  refine ⟨ψ, ?_, fun y hy => (hφψ y hy).2, fun y hy => (hφψ y hy).1, hψφ⟩
  -- triangulate the cube along the pieces of `φ`
  obtain ⟨nφ, Pφ, Aφ, hPφ, hcovφ, heqφ⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hφ
  obtain ⟨K, hKf, hKsp, -, hKD⟩ := exists_triangulation_cells (ι := Unit) (fun _ => unitCube d)
    (fun _ => isCompact_unitCube d) (fun _ => RegNbhd.isConvexPolyhedron_unitCube d) Pφ hPφ
  have hKsp' : K.space = unitCube d := by rw [hKsp]; exact iUnion_const _
  have hKsub : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Fin d → ℝ)) ⊆ unitCube d := fun s hs =>
    hKsp' ▸ K.convexHull_subset_space hs
  have hpiece : ∀ s : K.faces, ∃ k, convexHull ℝ ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ Pφ k := by
    intro s
    obtain ⟨y, hy⟩ := openS_nonempty (K.nonempty_of_mem_faces s.2)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcovφ (hKsub s s.2 (intrinsicInterior_subset hy)))
    exact ⟨k, hKD k s s.2 ⟨y, hy, hk⟩⟩
  choose kOf hkOf using hpiece
  have : Finite K.faces := hKf.to_subtype
  have hcov : (⋃ s : K.faces, convexHull ℝ ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) = unitCube d := by
    rw [← hKsp']
    ext x
    simp only [mem_iUnion, SimplicialComplex.mem_space_iff, Subtype.exists, exists_prop]
  have := TauCeti.isPiecewiseAffineOn_inverse_of_finite_simplex_cover (g := ψ) (f := φ)
    (fun s : K.faces => ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) (fun s => Aφ (kOf s))
    (fun s x hx => heqφ (kOf s) ⟨hKsub s s.2 hx, hkOf s hx⟩)
    (fun s => by
      have hind := K.indep s.2
      have hA := affineIndependent_comp_of_injOn hind (A := (Aφ (kOf s)).toAffineMap) (by
        rw [Subtype.range_coe]
        intro x hx x' hx' hxx'
        have e1 := heqφ (kOf s) ⟨hKsub s s.2 hx, hkOf s hx⟩
        have e2 := heqφ (kOf s) ⟨hKsub s s.2 hx', hkOf s hx'⟩
        exact hinj (hKsub s s.2 hx) (hKsub s s.2 hx') (by rw [e1, e2]; exact hxx'))
      have hset : Set.range ((Aφ (kOf s)).toAffineMap ∘
          ((↑) : ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) → Fin d → ℝ)) =
          (Aφ (kOf s)) '' ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
        rw [Set.range_comp, Subtype.range_coe]; rfl
      exact hset ▸ hA.range)
    (fun x hx => hψφ x (hcov ▸ hx))
  rwa [hcov, hU] at this

/-- **Chart pieces.** The chart inverse is affine on finitely many convex polyhedra inside `U`
covering `U` (the images of the simplices of a triangulation of the cube along the pieces of
`φ`, intersected with the pieces of `ψ`). -/
theorem exists_chart_pieces {U : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → Fin d → ℝ}
    (hφ : TauCeti.IsPiecewiseAffineOn φ (unitCube d)) (hinj : InjOn φ (unitCube d))
    (hU : φ '' unitCube d = U) :
    ∃ ψ : (Fin d → ℝ) → Fin d → ℝ, MapsTo ψ U (unitCube d) ∧
      (∀ y ∈ U, φ (ψ y) = y) ∧ (∀ x ∈ unitCube d, ψ (φ x) = x) ∧
      ∃ (κ : Type) (_ : Finite κ) (Qp : κ → Set (Fin d → ℝ))
        (Bq : κ → (Fin d → ℝ) →ᴬ[ℝ] (Fin d → ℝ)),
        (∀ r, TauCeti.IsConvexPolyhedron (Qp r)) ∧ (∀ r, Qp r ⊆ U) ∧ U ⊆ ⋃ r, Qp r ∧
          ∀ r, EqOn ψ (Bq r) (Qp r) := by
  classical
  set ψ := Function.invFunOn φ (unitCube d)
  have hψφ : ∀ x ∈ unitCube d, ψ (φ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hφψ : ∀ y ∈ U, φ (ψ y) = y ∧ ψ y ∈ unitCube d := fun y hy => by
    rw [← hU] at hy
    exact ⟨Function.invFunOn_eq hy, Function.invFunOn_mem hy⟩
  refine ⟨ψ, fun y hy => (hφψ y hy).2, fun y hy => (hφψ y hy).1, hψφ, ?_⟩
  obtain ⟨nφ, Pφ, Aφ, hPφ, hcovφ, heqφ⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hφ
  obtain ⟨K, hKf, hKsp, -, hKD⟩ := exists_triangulation_cells (ι := Unit) (fun _ => unitCube d)
    (fun _ => isCompact_unitCube d) (fun _ => RegNbhd.isConvexPolyhedron_unitCube d) Pφ hPφ
  have hKsp' : K.space = unitCube d := by rw [hKsp]; exact iUnion_const _
  have hKsub : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Fin d → ℝ)) ⊆ unitCube d := fun s hs =>
    hKsp' ▸ K.convexHull_subset_space hs
  have hpiece : ∀ s : K.faces, ∃ k,
      convexHull ℝ ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ Pφ k := by
    intro s
    obtain ⟨y, hy⟩ := openS_nonempty (K.nonempty_of_mem_faces s.2)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcovφ (hKsub s s.2 (intrinsicInterior_subset hy)))
    exact ⟨k, hKD k s s.2 ⟨y, hy, hk⟩⟩
  choose kOf hkOf using hpiece
  have : Finite K.faces := hKf.to_subtype
  have hcov : (⋃ s : K.faces, convexHull ℝ ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) =
      unitCube d := by
    rw [← hKsp']
    ext x
    simp only [mem_iUnion, SimplicialComplex.mem_space_iff, Subtype.exists, exists_prop]
  have heqs : ∀ s : K.faces, EqOn φ (Aφ (kOf s))
      (convexHull ℝ ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) := fun s x hx =>
    heqφ (kOf s) ⟨hKsub s s.2 hx, hkOf s hx⟩
  have hinds : ∀ s : K.faces, AffineIndependent ℝ
      ((↑) : ((Aφ (kOf s)) '' ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) → Fin d → ℝ) := by
    intro s
    have hind := K.indep s.2
    have hA := affineIndependent_comp_of_injOn hind (A := (Aφ (kOf s)).toAffineMap) (by
      rw [Subtype.range_coe]
      intro x hx x' hx' hxx'
      exact hinj (hKsub s s.2 hx) (hKsub s s.2 hx') (by rw [heqs s hx, heqs s hx']; exact hxx'))
    have hset : Set.range ((Aφ (kOf s)).toAffineMap ∘
        ((↑) : ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) → Fin d → ℝ)) =
        (Aφ (kOf s)) '' ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      rw [Set.range_comp, Subtype.range_coe]; rfl
    exact hset ▸ hA.range
  have hψpl := TauCeti.isPiecewiseAffineOn_inverse_of_finite_simplex_cover (g := ψ) (f := φ)
    (fun s : K.faces => ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) (fun s => Aφ (kOf s))
    heqs hinds (fun x hx => hψφ x (hcov ▸ hx))
  rw [hcov, hU] at hψpl
  obtain ⟨nψ, Pψ, Aψ, hPψ, hcovψ, heqψ⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hψpl
  -- the images of the simplices
  let R : K.faces → Set (Fin d → ℝ) := fun s =>
    convexHull ℝ ((Aφ (kOf s)) '' ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
  have hRimg : ∀ s : K.faces,
      R s = φ '' convexHull ℝ ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := fun s => by
    simp only [R]
    have := (Aφ (kOf s)).toAffineMap.image_convexHull
      ((s.1 : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
    rw [show ⇑(Aφ (kOf s)).toAffineMap = ⇑(Aφ (kOf s)) from rfl] at this
    rw [← this]
    exact (Set.image_congr fun x hx => (heqs s hx).symm)
  have hRU : ∀ s, R s ⊆ U := fun s => by
    rw [hRimg, ← hU]; exact Set.image_mono (hKsub s s.2)
  refine ⟨Fin nψ × K.faces, inferInstance, fun rs => Pψ rs.1 ∩ R rs.2, fun rs => Aψ rs.1,
    fun rs => (hPψ rs.1).inter (hinds rs.2).isConvexPolyhedron_convexHull,
    fun rs => inter_subset_right.trans (hRU rs.2), fun y hy => ?_,
    fun rs x hx => heqψ rs.1 ⟨hRU rs.2 hx.2, hx.1⟩⟩
  obtain ⟨r, hr⟩ := mem_iUnion.1 (hcovψ hy)
  rw [← hU, ← hcov, Set.image_iUnion] at hy
  obtain ⟨s, hs⟩ := mem_iUnion.1 hy
  exact mem_iUnion.2 ⟨(r, s), hr, (hRimg s).symm ▸ hs⟩

end AdmissiblePrescribable.PLGen
