module

public import TopComb.PolyhedralProducts.MomentAngle
public import TopComb.QuasitoricManifolds.Characters
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Quotients of moment-angle complexes by characteristic functions

Let `K` be a simplicial complex on a finite set `ι`. A **characteristic function** assigns to every
vertex `i` a vector `λ i ∈ S^d`, where `S = ℤ` or `S = ℤ/2`, such that the vectors of the vertices
of every face are a part of a basis of `S^d`. It is written as a matrix `Λ` with columns `λ i`. It
gives a homomorphism `G^ι → G^d`, where `G = S¹` for `S = ℤ` and `G = {1, -1}` for `S = ℤ/2`. The
kernel acts freely on the moment-angle complex `(D², S¹)^K` for `S = ℤ`, and on the real
moment-angle complex `(D¹, S⁰)^K` for `S = ℤ/2`. The space of orbits is `M(K, Λ)`. If `K` is the
boundary of the dual of a simple polytope of dimension `d`, it is a quasitoric manifold of dimension
`2d`, or a small cover, of dimension `d`.

* `SphereAction G E`: the action of `G` on a normed space `E` is isometric, free outside of `0`, and
  transitive on the unit sphere. The two cases are `(S¹, ℂ)` and `({1, -1}, ℝ)`.
* `IsCharacteristic K Λ`: characteristic functions.
* `momentSub G E K`: the space `(D(E), S(E))^K` with the action of `G^ι`.
* `eq_one_of_smul_eq`: **the kernel of `G^ι → G^d` acts freely.**
* `toricSpace G E K Λ`: the space `M(K, Λ)`, with the cases `quasitoricSpace K Λ` and
  `smallCover K Λ`. It is compact and Hausdorff.
* `residualAction`, `continuousSMul_residualAction`: the action of `G^d` on `M(K, Λ)`.
* `orbitCube K`: the points `r` of the cube `[0, 1]^ι` such that `{i | r i < 1}` is a face or empty;
  `orbitCubeHomeomorph`: **the orbit space of the action of `G^d` is `orbitCube K`.**

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Sections 4.8 and 7.3.
-/

@[expose] public section

open Set Topology MulAction TopComb.FaceRing TopComb.PolyhedralProducts
  PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-! ### Actions on the unit ball -/

/-- An isometric linear action of `G` on a normed space that is free outside of the origin and
transitive on the spheres, with a chosen unit vector. -/
class SphereAction (G E : Type*) [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MulAction G E] where
  norm_smul (g : G) (x : E) : ‖g • x‖ = ‖x‖
  smul_real (g : G) (r : ℝ) (x : E) : g • r • x = r • g • x
  eq_one_of_smul_eq {g : G} {x : E} (hx : x ≠ 0) (h : g • x = x) : g = 1
  exists_smul_eq {x y : E} (h : ‖x‖ = ‖y‖) : ∃ g : G, g • x = y
  /-- The chosen unit vector. -/
  base : E
  norm_base : ‖base‖ = 1

noncomputable instance : SphereAction Circle ℂ where
  norm_smul := Circle.norm_smul
  smul_real g r x := smul_comm g r x
  eq_one_of_smul_eq {g x} hx h := by
    refine Circle.ext ?_
    rw [Circle.smul_def, smul_eq_mul] at h
    rw [Circle.coe_one]
    exact mul_right_cancel₀ hx (h.trans (one_mul x).symm)
  exists_smul_eq {x y} h := by
    by_cases hx : x = 0
    · subst hx
      rw [norm_zero] at h
      exact ⟨1, by rw [one_smul, norm_eq_zero.mp h.symm]⟩
    · let g : Circle := ⟨y / x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, h, div_self (by rw [← h]; exact norm_ne_zero_iff.mpr hx)])⟩
      exact ⟨g, div_mul_cancel₀ y hx⟩
  base := 1
  norm_base := norm_one

instance : SphereAction ℤˣ ℝ where
  norm_smul := norm_units_smul
  smul_real g r x := smul_comm g r x
  eq_one_of_smul_eq {g x} hx h := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rfl
    · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
      exact absurd (by linarith) hx
  exists_smul_eq {x y} h := by
    rcases abs_eq_abs.mp h with h | h
    · exact ⟨1, by rw [one_smul, h]⟩
    · exact ⟨-1, by rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, h,
        neg_neg]⟩
  base := 1
  norm_base := norm_one

instance : ContinuousSMul ℤˣ ℝ where
  continuous_smul := continuous_prod_of_discrete_left.mpr fun g =>
    continuous_const_smul ((g : ℤˣ) : ℤ)

/-! ### Characteristic functions -/

section Characteristic

variable {S ι : Type*} [CommRing S] {d : ℕ}

/-- **Characteristic functions.** The matrix `Λ` is characteristic for `K` if for every face `σ` of
`K` the columns of `Λ` in `σ` are a part of a basis of `S^d`; that is, the matrix of these columns
has a left inverse. For a face with `d` vertices this means that the determinant is a unit. -/
def IsCharacteristic (K : PreAbstractSimplicialComplex ι) (Λ : Matrix (Fin d) ι S) : Prop :=
  ∀ σ ∈ K, SpansFace Λ σ

theorem spansFace_empty (Λ : Matrix (Fin d) ι S) : SpansFace Λ (∅ : Finset ι) := by
  classical
  exact spansFace_iff.mpr ⟨0, Matrix.ext fun i => absurd i.2 (Finset.notMem_empty _)⟩

variable {K : PreAbstractSimplicialComplex ι} {Λ : Matrix (Fin d) ι S}

theorem IsCharacteristic.spansFace (h : IsCharacteristic K Λ) {σ : Finset ι}
    (hσ : σ ∈ augFaces K) : SpansFace Λ σ := by
  rcases hσ with rfl | hσ
  exacts [spansFace_empty Λ, h σ hσ]

theorem IsCharacteristic.mono {L : PreAbstractSimplicialComplex ι} (h : IsCharacteristic K Λ)
    (hL : L ≤ K) : IsCharacteristic L Λ := fun σ hσ => h σ (hL hσ)

/-- A set whose columns are a part of a basis has at most `d` elements. -/
theorem _root_.TopComb.FaceRing.SpansFace.card_le [Nontrivial S] {σ : Finset ι}
    (h : SpansFace Λ σ) : σ.card ≤ d := by
  classical
  obtain ⟨N, hN⟩ := spansFace_iff.mp h
  have h₁ : Function.Injective (Λ.submatrix id ((↑) : σ → ι)).mulVecLin := by
    refine Function.LeftInverse.injective (g := N.mulVec) fun v => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec]
  simpa using card_le_of_injective S _ h₁

/-- For a set with `d` elements the condition says that the determinant is a unit. -/
theorem spansFace_iff_isUnit_det {σ : Finset ι} (e : Fin d ≃ σ) :
    SpansFace Λ σ ↔ IsUnit (Λ.submatrix id fun j => (e j : ι)).det := by
  classical
  rw [spansFace_iff, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨N, hN⟩
    refine IsUnit.of_mul_eq_one_right (N.submatrix e id) ?_
    have := congrArg (fun A : Matrix σ σ S => A.submatrix e e) hN
    simp only [Matrix.submatrix_one_equiv] at this
    rw [← this]
    rfl
  · rintro ⟨⟨A, B, h₁, h₂⟩, h⟩
    refine ⟨B.submatrix e.symm id, ?_⟩
    have := congrArg (fun A : Matrix (Fin d) (Fin d) S => A.submatrix e.symm e.symm) h₂
    simp only [Matrix.submatrix_one_equiv] at this
    rw [← this]
    simp only at h
    rw [h]
    ext i j
    simp [Matrix.mul_apply]

/-- It suffices to check the condition on a family of faces that contain all faces. -/
theorem isCharacteristic_of_facets {α : Type*} (F : α → Finset ι)
    (hF : ∀ σ ∈ K, ∃ a, σ ⊆ F a) (h : ∀ a, SpansFace Λ (F a)) : IsCharacteristic K Λ :=
  fun σ hσ => let ⟨a, ha⟩ := hF σ hσ; (h a).mono ha

end Characteristic

/-! ### The space -/

section Space

variable {S G E ι : Type*} [CommRing S] [CommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E] [SphereAction G E]

variable (G E) in
/-- The space `(D(E), S(E))^K` with the action of `G^ι`. For `ℂ` and the circle it is the
moment-angle complex, for `ℝ` and `{1, -1}` the real moment-angle complex. -/
def momentSub (K : PreAbstractSimplicialComplex ι) : SubMulAction (ι → G) (ι → E) :=
  diskSphereSub (G := fun _ => G) (E := fun _ => E) K fun _ => SphereAction.norm_smul

variable {K : PreAbstractSimplicialComplex ι}

omit [TopologicalSpace G] in
theorem mem_momentSub {z : ι → E} : z ∈ momentSub G E K ↔
    (∀ i, ‖z i‖ ≤ 1) ∧ ∃ σ ∈ augFaces K, ∀ i ∉ σ, ‖z i‖ = 1 := mem_diskSphereProduct

omit [TopologicalSpace G] in
@[simp]
theorem smul_momentSub_apply (g : ι → G) (z : momentSub G E K) (i : ι) :
    (g • z).1 i = g i • z.1 i := rfl

omit [TopologicalSpace G] in
theorem norm_smul_momentSub (g : ι → G) (z : momentSub G E K) (i : ι) :
    ‖(g • z).1 i‖ = ‖z.1 i‖ := SphereAction.norm_smul _ _

instance [ContinuousSMul G E] : ContinuousSMul (ι → G) (momentSub G E K) :=
  continuousSMul_diskSphereSub (G := fun _ => G) (E := fun _ => E) K fun _ => SphereAction.norm_smul

instance [Finite ι] [ProperSpace E] : CompactSpace (momentSub G E K) :=
  inferInstanceAs (CompactSpace (diskSphereProduct K fun _ : ι => E))

variable [PowerGroup S G] [IsTopologicalGroup G] [Fintype ι] {d : ℕ} {Λ : Matrix (Fin d) ι S}

/-- **The kernel of a characteristic function acts freely** on `(D(E), S(E))^K`. -/
theorem eq_one_of_smul_eq (hΛ : IsCharacteristic K Λ) {g : ι → G} (hg : g ∈ characterKernel G Λ)
    {z : momentSub G E K} (h : g • z = z) : g = 1 := by
  obtain ⟨-, σ, hσ, hz⟩ := mem_momentSub.mp z.2
  refine eq_one_of_mem_characterKernel (hΛ.spansFace hσ) hg fun i hi => ?_
  refine SphereAction.eq_one_of_smul_eq (norm_ne_zero_iff.mp ?_)
    (congrFun (congrArg Subtype.val h) i)
  rw [hz i hi]
  exact one_ne_zero

variable (G E) in
/-- **The space `M(K, Λ)`**: the orbit space of the kernel of `G^ι → G^d` on `(D(E), S(E))^K`. -/
abbrev toricSpace (K : PreAbstractSimplicialComplex ι) (Λ : Matrix (Fin d) ι S) : Type _ :=
  orbitRel.Quotient (characterKernel G Λ) (momentSub G E K)

/-- The projection of `(D(E), S(E))^K` to `M(K, Λ)`. -/
abbrev toToric (Λ : Matrix (Fin d) ι S) (z : momentSub G E K) : toricSpace G E K Λ :=
  Quotient.mk _ z

theorem toToric_eq_iff {z w : momentSub G E K} :
    toToric Λ z = toToric Λ w ↔ ∃ g ∈ characterKernel G Λ, g • w = z := by
  rw [Quotient.eq, orbitRel_apply, mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ => ⟨g.1, g.2, hg⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩

theorem isOpenQuotientMap_toToric [ContinuousSMul G E] :
    IsOpenQuotientMap (toToric Λ : momentSub G E K → toricSpace G E K Λ) :=
  MulAction.isOpenQuotientMap_quotientMk

instance [ProperSpace E] : CompactSpace (toricSpace G E K Λ) := Quotient.compactSpace

theorem compactSpace_characterKernel [CompactSpace G] [T1Space G] (Λ : Matrix (Fin d) ι S) :
    CompactSpace (characterKernel G Λ) :=
  isCompact_iff_compactSpace.mp (isClosed_characterKernel Λ).isCompact

instance [CompactSpace G] [T1Space G] [ContinuousSMul G E] : T2Space (toricSpace G E K Λ) :=
  have := compactSpace_characterKernel (G := G) Λ
  t2Space_orbitRel_quotient

/-! ### The residual action and its orbit space -/

/-- The action of `G^ι` on `M(K, Λ)`. The kernel acts trivially. -/
instance toricAction : MulAction (ι → G) (toricSpace G E K Λ) where
  smul g := Quotient.map (g • ·) fun z w ⟨h, hh⟩ => ⟨h, by
    change (h : ι → G) • g • w = g • z
    rw [smul_comm]
    exact congrArg (g • ·) hh⟩
  one_smul x := Quotient.inductionOn x fun z => congrArg _ (one_smul _ z)
  mul_smul g h x := Quotient.inductionOn x fun z => congrArg _ (mul_smul g h z)

@[simp]
theorem smul_toToric (g : ι → G) (z : momentSub G E K) :
    g • toToric Λ z = toToric Λ (g • z) := rfl

theorem smul_eq_self_of_mem {g : ι → G} (hg : g ∈ characterKernel G Λ) (x : toricSpace G E K Λ) :
    g • x = x := Quotient.inductionOn x fun _ => toToric_eq_iff.mpr ⟨g, hg, rfl⟩

/-- **The action of `G^d` on `M(K, Λ)`**, if `G^ι → G^d` is surjective: the image of `t ∈ G^ι` acts
as `t`. This holds if a face of `K` has `d` vertices, by `surjective_matrixHom`. -/
@[instance_reducible]
noncomputable def residualAction (h : Function.Surjective (matrixHom G Λ)) :
    MulAction (Fin d → G) (toricSpace G E K Λ) where
  smul w x := Function.surjInv h w • x
  one_smul x := smul_eq_self_of_mem (mem_characterKernel.mpr (Function.surjInv_eq h 1)) x
  mul_smul v w x := by
    change Function.surjInv h (v * w) • x = Function.surjInv h v • Function.surjInv h w • x
    rw [← mul_smul, ← inv_smul_eq_iff, ← mul_smul]
    refine smul_eq_self_of_mem ?_ x
    rw [mem_characterKernel, map_mul, map_inv, map_mul]
    simp only [Function.surjInv_eq h, inv_mul_cancel]

theorem residualAction_smul (h : Function.Surjective (matrixHom G Λ)) (t : ι → G)
    (x : toricSpace G E K Λ) :
    (residualAction h).toSMul.smul (matrixHom G Λ t) x = t • x := by
  change Function.surjInv h (matrixHom G Λ t) • x = t • x
  rw [← inv_smul_eq_iff, ← mul_smul]
  refine smul_eq_self_of_mem ?_ x
  rw [mem_characterKernel, map_mul, map_inv, Function.surjInv_eq h, inv_mul_cancel]

instance [ContinuousSMul G E] : ContinuousSMul (ι → G) (toricSpace G E K Λ) where
  continuous_smul := by
    refine (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_toToric (Λ := Λ))).isQuotientMap.continuous_iff.mpr ?_
    exact continuous_quotient_mk'.comp continuous_smul

/-- The action of `G^d` on `M(K, Λ)` is continuous. -/
theorem continuousSMul_residualAction [CompactSpace G] [T2Space G] [ContinuousSMul G E]
    (h : Function.Surjective (matrixHom G Λ)) :
    letI := residualAction (E := E) (K := K) h
    ContinuousSMul (Fin d → G) (toricSpace G E K Λ) := by
  let := residualAction (E := E) (K := K) h
  have hq : IsQuotientMap (matrixHom G Λ) :=
    IsQuotientMap.of_surjective_continuous h (matrixHom G Λ).continuous_toFun
  have ho : IsOpenQuotientMap (matrixHom G Λ) := MonoidHom.isOpenQuotientMap_of_isQuotientMap hq
  refine ⟨(ho.prodMap .id).isQuotientMap.continuous_iff.mpr ?_⟩
  exact (continuous_smul (M := ι → G) (X := toricSpace G E K Λ)).congr fun p =>
    (residualAction_smul h p.1 p.2).symm

/-- The points `r` of the cube `[0, 1]^ι` such that the set of all `i` with `r i < 1` is a face of
`K` or empty. This is the cubical cone over the barycentric subdivision of `K`; for the boundary
complex of the dual of a simple polytope it is a model of the polytope. -/
def orbitCube (K : PreAbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  {r | (∀ i, r i ∈ Icc 0 1) ∧ ∃ σ ∈ augFaces K, ∀ i ∉ σ, r i = 1}

/-- The map `M(K, Λ) → [0, 1]^ι`, `[z] ↦ (‖z i‖) i`. -/
def radius (Λ : Matrix (Fin d) ι S) : toricSpace G E K Λ → orbitCube K :=
  Quotient.lift (fun z => ⟨fun i => ‖z.1 i‖, fun i => ⟨norm_nonneg _, (mem_momentSub.mp z.2).1 i⟩,
    (mem_momentSub.mp z.2).2⟩) (by
      rintro z w ⟨g, rfl⟩
      exact Subtype.ext (funext fun i => norm_smul_momentSub g.1 w i))

@[simp]
theorem radius_toToric (z : momentSub G E K) (i : ι) : (radius Λ (toToric Λ z)).1 i = ‖z.1 i‖ := rfl

theorem continuous_radius : Continuous (radius Λ : toricSpace G E K Λ → orbitCube K) := by
  refine Continuous.quotient_lift (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
  exact ((continuous_apply i).comp continuous_subtype_val).norm

variable (G E) in
/-- The section `r ↦ [(r i • e) i]` of the map to the cube, for a unit vector `e`. -/
def cubeSection (Λ : Matrix (Fin d) ι S) (r : orbitCube K) : toricSpace G E K Λ :=
  toToric Λ ⟨fun i => r.1 i • SphereAction.base G, mem_momentSub.mpr ⟨fun i => by
      rw [norm_smul, SphereAction.norm_base, mul_one, Real.norm_of_nonneg (r.2.1 i).1]
      exact (r.2.1 i).2, let ⟨σ, hσ, h⟩ := r.2.2; ⟨σ, hσ, fun i hi => by
        rw [h i hi, one_smul, SphereAction.norm_base]⟩⟩⟩

theorem continuous_cubeSection : Continuous (cubeSection G E Λ (K := K)) :=
  continuous_quotient_mk'.comp (Continuous.subtype_mk (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _)

@[simp]
theorem radius_cubeSection (r : orbitCube K) : radius Λ (cubeSection G E Λ r) = r := by
  refine Subtype.ext (funext fun i => ?_)
  change ‖r.1 i • (SphereAction.base G : E)‖ = r.1 i
  rw [norm_smul, SphereAction.norm_base, mul_one, Real.norm_of_nonneg (r.2.1 i).1]

/-- Two points of `M(K, Λ)` have the same image in the cube if and only if they lie in one orbit. -/
theorem radius_eq_iff {x y : toricSpace G E K Λ} :
    radius Λ x = radius Λ y ↔ ∃ g : ι → G, g • x = y := by
  induction x using Quotient.inductionOn with | _ z
  induction y using Quotient.inductionOn with | _ w
  constructor
  · intro h
    choose g hg using fun i => SphereAction.exists_smul_eq (G := G)
      (congrFun (congrArg Subtype.val h) i : ‖z.1 i‖ = ‖w.1 i‖)
    exact ⟨g, congrArg (toToric Λ) (Subtype.ext (funext hg))⟩
  · rintro ⟨g, h⟩
    rw [← h]
    exact Subtype.ext (funext fun i => (norm_smul_momentSub g z i).symm)

/-- **The orbit space of the action of `G^d` on `M(K, Λ)`** is the subspace `orbitCube K` of the
cube, by the map `[z] ↦ (‖z i‖) i`. -/
noncomputable def orbitCubeHomeomorph (h : Function.Surjective (matrixHom G Λ)) :
    letI := residualAction (E := E) (K := K) h
    orbitRel.Quotient (Fin d → G) (toricSpace G E K Λ) ≃ₜ orbitCube K :=
  letI := residualAction (E := E) (K := K) h
  have hr {x y : toricSpace G E K Λ} :
      (orbitRel (Fin d → G) (toricSpace G E K Λ)) x y ↔ radius Λ x = radius Λ y := by
    rw [radius_eq_iff]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨t, rfl⟩ := h w
      refine ⟨t⁻¹, ?_⟩
      rw [inv_smul_eq_iff, ← hw]
      exact residualAction_smul h t y
    · rintro ⟨g, rfl⟩
      refine ⟨matrixHom G Λ g⁻¹, ?_⟩
      exact (residualAction_smul h g⁻¹ (g • x)).trans (inv_smul_smul g x)
  { toFun := Quotient.lift (radius Λ) fun _ _ h => hr.mp h
    invFun := fun r => Quotient.mk _ (cubeSection G E Λ r)
    left_inv := fun x => Quotient.inductionOn x fun x =>
      Quotient.sound (hr.mpr (radius_cubeSection _))
    right_inv := fun r => radius_cubeSection r
    continuous_toFun := continuous_radius.quotient_lift _
    continuous_invFun := continuous_quotient_mk'.comp continuous_cubeSection }

end Space

/-! ### Quasitoric manifolds and small covers -/

section Cases

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- **The quasitoric space** of a complex `K` and an integral matrix `Λ`: the quotient of the
moment-angle complex by the kernel of the homomorphism `(S¹)^ι → (S¹)^d`. If `K` is the boundary
complex of the dual of a simple polytope and `Λ` is characteristic, it is a quasitoric manifold of
Davis and Januszkiewicz. -/
abbrev quasitoricSpace (K : PreAbstractSimplicialComplex ι) (Λ : Matrix (Fin d) ι ℤ) : Type _ :=
  toricSpace Circle ℂ K Λ

/-- **The small cover** of a complex `K` and a matrix `Λ` over `ℤ/2`: the quotient of the real
moment-angle complex by the kernel of the homomorphism `{1, -1}^ι → {1, -1}^d`. If `K` is the
boundary complex of the dual of a simple polytope and `Λ` is characteristic, it is a small cover in
the sense of Davis and Januszkiewicz; the name is used here for every `K`. -/
abbrev smallCover (K : PreAbstractSimplicialComplex ι) (Λ : Matrix (Fin d) ι (ZMod 2)) : Type _ :=
  toricSpace ℤˣ ℝ K Λ

example (K : PreAbstractSimplicialComplex ι) :
    (momentSub Circle ℂ K : Set (ι → ℂ)) = momentAngleComplex K := rfl

example (K : PreAbstractSimplicialComplex ι) :
    (momentSub ℤˣ ℝ K : Set (ι → ℝ)) = realMomentAngleComplex K := rfl

end Cases

end TopComb.QuasitoricManifolds
