module

public import TopComb.PLMfd.Sphere
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# The boundary of a PL ball

A PL `n`-ball `B` is PL homeomorphic to the cube `I^n`. Its **boundary** `∂B` is the image of
`frontier I^n` under such a homeomorphism. It does not depend on the homeomorphism: by invariance
of domain (TauCeti's `IsOpen.image_of_continuousOn_of_injOn`), every self-homeomorphism of `I^n`
preserves its interior, hence its frontier.

## Main definitions

* `TopComb.plBoundary n B`: the boundary of a PL `n`-ball.

## Main results

* `TopComb.mem_interior_of_homeomorph`: a homeomorphism between subsets of `ℝ^n` carries interior
  points to interior points (invariance of domain).
* `TopComb.PLEquiv.plBoundary_eq`: `∂B` is the image of `frontier I^n` under *any* PL homeomorphism
  `I^n ≅ B`.
* `TopComb.IsPLBallE.isPLSphere_plBoundary`: **the boundary of a PL `(n+1)`-ball is a PL
  `n`-sphere.**
* `TopComb.PLEquiv.image_plBoundary`: PL homeomorphisms of balls preserve boundaries.
-/

noncomputable section

open Set TauCeti TopComb

namespace TopComb

/-- **Invariance of domain for homeomorphisms of subsets.** A homeomorphism `X ≃ₜ Y` between
subsets of `ℝ^n` carries interior points of `X` to interior points of `Y`. -/
theorem mem_interior_of_homeomorph {n : ℕ} {X Y : Set (Fin n → ℝ)} (e : X ≃ₜ Y) {x : X}
    (hx : (x : Fin n → ℝ) ∈ interior X) : (e x : Fin n → ℝ) ∈ interior Y := by
  classical
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun z => if h : z ∈ X then (e ⟨z, h⟩ : Fin n → ℝ) else z
  have hfX : ∀ z : X, f z = e z := fun z => by simp [f, z.2]
  have hcont : ContinuousOn f X := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : X.domRestrict f = fun z : X => (e z : Fin n → ℝ) := funext hfX
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  have hinj : InjOn f X := fun z hz w hw h => by
    rw [hfX ⟨z, hz⟩, hfX ⟨w, hw⟩] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  have hopen : IsOpen (f '' interior X) :=
    IsOpen.image_of_continuousOn_of_injOn (E := Fin n → ℝ) (F := Fin n → ℝ) isOpen_interior
      (hcont.mono interior_subset)
      (hinj.mono interior_subset) rfl
  have hsub : f '' interior X ⊆ Y := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hfX ⟨z, interior_subset hz⟩]
    exact Subtype.coe_prop _
  exact interior_maximal hsub hopen ⟨x, hx, hfX x⟩

/-- A self-homeomorphism of a closed set of `ℝ^n` preserves its frontier. -/
theorem mem_frontier_iff_of_homeomorph {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsClosed X)
    (h : X ≃ₜ X) (x : X) :
    (h x : Fin n → ℝ) ∈ frontier X ↔ (x : Fin n → ℝ) ∈ frontier X := by
  rw [hX.frontier_eq]
  simp only [mem_sdiff, Subtype.coe_prop, true_and]
  constructor
  · intro hhx hx
    exact hhx (mem_interior_of_homeomorph h hx)
  · intro hx hhx
    have := mem_interior_of_homeomorph h.symm hhx
    rw [Homeomorph.symm_apply_apply] at this
    exact hx this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **boundary** of a PL `n`-ball: the image of the frontier of the cube under a PL
homeomorphism `I^n ≅ B` (any one: `PLEquiv.plBoundary_eq`). -/
def plBoundary (n : ℕ) (B : Set E) : Set E :=
  {x | ∃ e : PLEquiv (unitCube n) B, ∃ z : unitCube n, (z : Fin n → ℝ) ∈ frontier (unitCube n) ∧
    x = (e.toHomeomorph z : E)}

/-- The boundary is the image of the frontier of the cube under **any** PL homeomorphism. -/
theorem PLEquiv.plBoundary_eq {n : ℕ} {B : Set E} (e : PLEquiv (unitCube n) B) :
    plBoundary n B = {x | ∃ z : unitCube n, (z : Fin n → ℝ) ∈ frontier (unitCube n) ∧
      x = (e.toHomeomorph z : E)} := by
  ext x
  constructor
  · rintro ⟨e', z, hz, rfl⟩
    let h := e'.toHomeomorph.trans e.toHomeomorph.symm
    refine ⟨h z, (mem_frontier_iff_of_homeomorph (isCompact_unitCube n).isClosed h z).2 hz, ?_⟩
    simp only [h, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e, z, hz, rfl⟩

theorem plBoundary_subset (n : ℕ) (B : Set E) : plBoundary n B ⊆ B := by
  rintro _ ⟨e, z, -, rfl⟩
  exact Subtype.coe_prop _

variable [FiniteDimensional ℝ E]

/-- **The boundary of a PL `(n+1)`-ball is a PL `n`-sphere.** -/
theorem IsPLBallE.isPLSphere_plBoundary {n : ℕ} {B : Set E} (hB : IsPLBallE (n + 1) B) :
    IsPLSphere n (plBoundary (n + 1) B) := by
  obtain ⟨e⟩ := hB
  obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
  have hsub : frontier (unitCube (n + 1)) ⊆ unitCube (n + 1) :=
    (isCompact_unitCube (n + 1)).isClosed.frontier_subset
  have hinj : InjOn f (unitCube (n + 1)) := fun z hz w hw h => by
    rw [hfe ⟨z, hz⟩, hfe ⟨w, hw⟩] at h
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext h))
  have him : f '' frontier (unitCube (n + 1)) = plBoundary (n + 1) B := by
    rw [e.plBoundary_eq]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz⟩, hz, hfe ⟨z, hsub hz⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, hfe z⟩
  exact ⟨PLEquiv.ofInjOn' (isCompactPolyhedron_frontier_unitCube (n + 1))
    (hf.mono hsub)
    (hinj.mono hsub) him⟩

omit [FiniteDimensional ℝ E] in
/-- **PL homeomorphisms of balls preserve boundaries.** -/
theorem PLEquiv.image_plBoundary {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {B : Set E} {B' : Set F} (hB : IsPLBallE n B) (φ : PLEquiv B B') (x : B) :
    (φ.toHomeomorph x : F) ∈ plBoundary n B' ↔ (x : E) ∈ plBoundary n B := by
  obtain ⟨e⟩ := hB
  rw [(e.trans φ).plBoundary_eq, e.plBoundary_eq]
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨z, hz, ?_⟩
    have : φ.toHomeomorph x = φ.toHomeomorph (e.toHomeomorph z) := Subtype.ext h
    rw [φ.toHomeomorph.injective this]
  · rintro ⟨z, hz, h⟩
    refine ⟨z, hz, ?_⟩
    have hx : x = e.toHomeomorph z := Subtype.ext h
    rw [hx]
    rfl

end TopComb
