module

public import TopComb.TransformationGroups.SigmaSpaceDisk
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# The orbits of `Σ_k^{2n-1}` over the boundary and the interior of the disk

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Chapter I,
Exercise 3 (p. 68): in the examples of Section I.7, the orbits corresponding to boundary points of
`D² ≈ Σ_k^{2n-1}/O(n)` have the orbit type of `S^{n-1} = O(n)/O(n - 1)` and those corresponding to
interior points have the orbit type of `V_{n,2} = O(n)/O(n - 2)`.

* `TopComb.nonempty_equivariantHomeomorph_orbit`: an orbit of a compact group `G` is equivalent to
  a transitive `G`-space with the same orbit type.
* `TopComb.orthogonalUnitSphere n`, `TopComb.orthogonalFramePairs n`: `S^{n-1}` and the Stiefel
  manifold `V_{n,2}` of orthonormal pairs in `ℝⁿ`, as `O(n)`-spaces, of types `O(n)/O(n - 1)` and
  `O(n)/O(n - 2)` for `n ≥ 2`.
* `TopComb.norm_homeomorph_closedBall_eq_one_iff`: a homeomorphism of the closed unit ball of a
  finite-dimensional normed space preserves the boundary sphere (invariance of domain). So
  "corresponding to boundary points of `D²`" does not depend on the homeomorphism
  `Σ_k^{2n-1}/O(n) ≈ D²`.
* `TopComb.SigmaSpace.nonempty_equivariantHomeomorph_orbit_of_boundary`, `…_of_interior`: the
  statement of the exercise.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### Orbits of a given type -/

section Orbits

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X W : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]

/-- **An orbit is determined by its type**: an orbit `G(x)` of a compact group `G` is equivalent to
an invariant subspace `Y` on which `G` acts transitively, when the types of `x` and of a point `y`
of `Y` agree. -/
theorem nonempty_equivariantHomeomorph_orbit {x : X} {Y : SubMulAction G W} {y : W} (hy : y ∈ Y)
    (htr : ∀ w ∈ Y, ∃ g : G, g • y = w) (h : orbitTypeOf G x = orbitTypeOf G y) :
    Nonempty (EquivariantHomeomorph G (orbit G x) Y) := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
  have ha1 : ∀ g ∈ stabilizer G x, a * g * a⁻¹ ∈ stabilizer G y := fun g hg => by
    rw [← ha]
    exact ⟨g, hg, rfl⟩
  have ha2 : ∀ g ∈ stabilizer G y, a⁻¹ * g * a⁻¹⁻¹ ∈ stabilizer G x := fun g hg => by
    rw [← ha] at hg
    obtain ⟨b, hb, rfl⟩ := hg
    have : a⁻¹ * (MulAut.conj a) b * a⁻¹⁻¹ = b := by
      rw [MulAut.conj_apply]
      group
    exact this.symm ▸ hb
  have hY : (Y : Set W) = orbit G y := by
    ext w
    constructor
    · exact fun hw => htr w hw
    · rintro ⟨g, rfl⟩
      exact Y.smul_mem g hy
  let e₁ := quotientStabilizerHomeomorphOrbit (G := G) x
  let e₂ := homogeneousEquivariantHomeomorph (G := G) a ha1 ha2
  let e₃ := (quotientStabilizerHomeomorphOrbit (G := G) y).trans (Homeomorph.setCongr hY.symm)
  have he₁ : ∀ (g : G) q, e₁ (g • q) = g • e₁ q := fun g q => by
    induction q using QuotientGroup.induction_on with
    | H b =>
      refine Subtype.ext ?_
      rw [orbit.coe_smul]
      change ((quotientStabilizerHomeomorphOrbit x ((g * b : G) : G ⧸ stabilizer G x) :
        orbit G x) : X) = g • ((quotientStabilizerHomeomorphOrbit x (b : G ⧸ stabilizer G x) :
        orbit G x) : X)
      rw [quotientStabilizerHomeomorphOrbit_mk, quotientStabilizerHomeomorphOrbit_mk, mul_smul]
  have he₃ : ∀ (g : G) q, (e₃ (g • q) : W) = g • (e₃ q : W) := fun g q => by
    induction q using QuotientGroup.induction_on with
    | H b =>
      change ((quotientStabilizerHomeomorphOrbit y ((g * b : G) : G ⧸ stabilizer G y) :
        orbit G y) : W) = g • ((quotientStabilizerHomeomorphOrbit y (b : G ⧸ stabilizer G y) :
        orbit G y) : W)
      rw [quotientStabilizerHomeomorphOrbit_mk, quotientStabilizerHomeomorphOrbit_mk, mul_smul]
  refine ⟨⟨(e₁.symm.trans e₂.toHomeomorph).trans e₃, fun g z => Subtype.ext ?_⟩⟩
  have h₁ : e₁.symm (g • z) = g • e₁.symm z := by
    rw [Homeomorph.symm_apply_eq, he₁, Homeomorph.apply_symm_apply]
  change (e₃ (e₂ (e₁.symm (g • z))) : W) = g • (e₃ (e₂ (e₁.symm z)) : W)
  rw [h₁, ← he₃]
  exact congrArg (fun q => (e₃ q : W)) (e₂.map_smul' g _)

end Orbits

/-! ### `S^{n-1}` and `V_{n,2}` -/

section Models

variable (n : ℕ)

/-- **The sphere `S^{n-1}` as an `O(n)`-space**: the unit vectors of `ℝⁿ`. -/
def orthogonalUnitSphere :
    SubMulAction (orthogonalGroup (Fin n) ℝ) (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ‖x‖ = 1}
  smul_mem' A x hx := (norm_orthogonalGroup_smul A x).trans hx

/-- **The Stiefel manifold `V_{n,2}` as an `O(n)`-space**: the orthonormal pairs `(x, y)` in `ℝⁿ`,
with the diagonal action. -/
def orthogonalFramePairs : SubMulAction (orthogonalGroup (Fin n) ℝ)
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  carrier := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0}
  smul_mem' A p hp := ⟨(norm_orthogonalGroup_smul A p.1).trans hp.1,
    (norm_orthogonalGroup_smul A p.2).trans hp.2.1,
    (inner_orthogonalGroup_smul A p.1 p.2).trans hp.2.2⟩

variable {n}

/-- The first basis vector has isotropy group `O(n - 1)`. -/
theorem stabilizer_sigmaE0 (hn : 2 ≤ n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (sigmaE0 hn) = orthogonalStabilizer n 1 :=
  Subgroup.ext fun _ => (mem_orthogonalStabilizer_one_iff hn).symm

/-- The pair of the first two basis vectors has isotropy group `O(n - 2)`. -/
theorem stabilizer_sigmaE0_sigmaE1 (hn : 2 ≤ n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (sigmaE0 hn, sigmaE1 hn) = orthogonalStabilizer n 2 :=
  Subgroup.ext fun _ => Prod.ext_iff.trans (mem_orthogonalStabilizer_two_iff hn).symm

/-- `O(n)` acts transitively on `S^{n-1}`. -/
theorem exists_smul_sigmaE0_eq (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ orthogonalUnitSphere n) :
    ∃ A : orthogonalGroup (Fin n) ℝ, A • sigmaE0 hn = x := by
  have hx1 : ‖x‖ = 1 := hx
  obtain ⟨L, hL, -⟩ := exists_linearIsometryEquiv_of_norm_inner_eq (x := sigmaE0 hn)
    (y := (0 : EuclideanSpace ℝ (Fin n))) (x' := x) (y' := 0) (hx1.trans (norm_sigmaE0 hn).symm)
    rfl (by simp)
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq L
  exact ⟨A, (hA _).trans hL⟩

/-- `O(n)` acts transitively on `V_{n,2}`. -/
theorem exists_smul_sigmaE0_sigmaE1_eq (hn : 2 ≤ n)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hp : p ∈ orthogonalFramePairs n) :
    ∃ A : orthogonalGroup (Fin n) ℝ, A • (sigmaE0 hn, sigmaE1 hn) = p := by
  obtain ⟨h1, h2, h3⟩ : ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0 := hp
  obtain ⟨L, hL₁, hL₂⟩ := exists_linearIsometryEquiv_of_norm_inner_eq
    (h1.trans (norm_sigmaE0 hn).symm) (h2.trans (norm_sigmaE1 hn).symm)
    (h3.trans (inner_sigmaE0_sigmaE1 hn).symm)
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq L
  exact ⟨A, Prod.ext ((hA _).trans hL₁) ((hA _).trans hL₂)⟩

end Models

/-! ### Homeomorphisms of a closed ball preserve the boundary sphere -/

section Ball

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem norm_homeomorph_closedBall_lt_one (h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    {z : closedBall (0 : E) 1} (hz : ‖(z : E)‖ < 1) : ‖(h z : E)‖ < 1 := by
  classical
  let f : E → E := fun w => if hw : w ∈ closedBall (0 : E) 1 then h ⟨w, hw⟩ else 0
  have hf : ∀ w : closedBall (0 : E) 1, f w = h w := fun w => dite_eq_left w.2
  have hsub : ball (0 : E) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hcont : ContinuousOn f (ball 0 1) := by
    refine ContinuousOn.mono ?_ hsub
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.continuous).congr fun w => (hf w).symm
  have hinj : InjOn f (ball 0 1) := fun v hv w hw hvw => by
    have := (hf ⟨v, hsub hv⟩).symm.trans (hvw.trans (hf ⟨w, hsub hw⟩))
    exact congrArg Subtype.val (h.injective (Subtype.ext this))
  have ho : IsOpen (f '' ball 0 1) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E) hcont hinj rfl
  have hin : f '' ball 0 1 ⊆ ball 0 1 := by
    refine Subset.trans (ho.subset_interior_iff.2 ?_) (interior_closedBall (0 : E) one_ne_zero).le
    rintro _ ⟨w, hw, rfl⟩
    rw [hf ⟨w, hsub hw⟩]
    exact (h _).2
  have := hin ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
  rwa [hf z, mem_ball_zero_iff] at this

/-- **Homeomorphisms of a closed ball preserve the boundary sphere** (invariance of domain): for a
self-homeomorphism `h` of the closed unit ball of a finite-dimensional real normed space,
`|h(z)| = 1` exactly when `|z| = 1`. -/
theorem norm_homeomorph_closedBall_eq_one_iff
    (h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1) (z : closedBall (0 : E) 1) :
    ‖(h z : E)‖ = 1 ↔ ‖(z : E)‖ = 1 := by
  have hle : ∀ w : closedBall (0 : E) 1, ‖(w : E)‖ ≤ 1 := fun w => mem_closedBall_zero_iff.1 w.2
  constructor
  · intro hz
    refine (hle z).eq_of_not_lt fun hlt => ?_
    exact (norm_homeomorph_closedBall_lt_one h hlt).ne hz
  · intro hz
    refine (hle _).eq_of_not_lt fun hlt => ?_
    have := norm_homeomorph_closedBall_lt_one h.symm hlt
    rw [Homeomorph.symm_apply_apply] at this
    exact this.ne hz

end Ball

/-! ### The orbits of `Σ_k^{2n-1}` -/

namespace SigmaSpace

variable {n : ℕ} {k : ℤ}

/-- **Boundary points of `D² ≈ Σ_k^{2n-1}/O(n)`**: for every homeomorphism `h` of the orbit space
with `D²`, the point of an orbit lies on `S¹` exactly when its coordinate in the homeomorphism of
Section I.7 does. -/
theorem norm_orbitSpace_homeomorph_eq_one_iff (hn : 2 ≤ n)
    (h : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) ≃ₜ closedBall (0 : ℂ) 1)
    (z : SigmaSpace n k) :
    ‖(h (Quotient.mk _ z) : ℂ)‖ = 1 ↔ ‖(diskMap n k z : ℂ)‖ = 1 := by
  have := norm_homeomorph_closedBall_eq_one_iff ((sigmaSpaceOver hn k).homeo.symm.trans h)
    ((sigmaSpaceOver hn k).homeo (Quotient.mk _ z))
  rwa [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at this

/-- **Exercise I.3, boundary points** (Bredon, *Introduction to Compact Transformation Groups*,
p. 68), `n ≥ 2`: an orbit of `Σ_k^{2n-1}` over a point of `∂D²` has the type of
`S^{n-1} = O(n)/O(n - 1)` and is equivalent to `S^{n-1}`. -/
theorem nonempty_equivariantHomeomorph_orbit_of_boundary (hn : 2 ≤ n)
    (h : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) ≃ₜ closedBall (0 : ℂ) 1)
    {z : SigmaSpace n k} (hz : ‖(h (Quotient.mk _ z) : ℂ)‖ = 1) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) z = OrbitType.mk (orthogonalStabilizer n 1) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ)
        (orbit (orthogonalGroup (Fin n) ℝ) z) (orthogonalUnitSphere n)) := by
  have ht : orbitTypeOf (orthogonalGroup (Fin n) ℝ) z =
      OrbitType.mk (orthogonalStabilizer n 1) := by
    rw [orbitTypeOf_eq hn, diskOrbitStructure]
    exact ite_eq_left ((norm_orbitSpace_homeomorph_eq_one_iff hn h z).1 hz)
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  refine ⟨ht, nonempty_equivariantHomeomorph_orbit (y := sigmaE0 hn) (norm_sigmaE0 hn)
    (fun w hw => exists_smul_sigmaE0_eq hn hw) ?_⟩
  rw [ht, orbitTypeOf, stabilizer_sigmaE0]

/-- **Exercise I.3, interior points** (Bredon, *Introduction to Compact Transformation Groups*,
p. 68), `n ≥ 2`: an orbit of `Σ_k^{2n-1}` over an interior point of `D²` has the type of
`V_{n,2} = O(n)/O(n - 2)` and is equivalent to `V_{n,2}`. -/
theorem nonempty_equivariantHomeomorph_orbit_of_interior (hn : 2 ≤ n)
    (h : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (SigmaSpace n k) ≃ₜ closedBall (0 : ℂ) 1)
    {z : SigmaSpace n k} (hz : ‖(h (Quotient.mk _ z) : ℂ)‖ < 1) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) z = OrbitType.mk (orthogonalStabilizer n 2) ∧
      Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ)
        (orbit (orthogonalGroup (Fin n) ℝ) z) (orthogonalFramePairs n)) := by
  have ht : orbitTypeOf (orthogonalGroup (Fin n) ℝ) z =
      OrbitType.mk (orthogonalStabilizer n 2) := by
    rw [orbitTypeOf_eq hn, diskOrbitStructure]
    exact ite_eq_right fun h' => hz.ne ((norm_orbitSpace_homeomorph_eq_one_iff hn h z).2 h')
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  refine ⟨ht, nonempty_equivariantHomeomorph_orbit (y := (sigmaE0 hn, sigmaE1 hn))
    ⟨norm_sigmaE0 hn, norm_sigmaE1 hn, inner_sigmaE0_sigmaE1 hn⟩
    (fun w hw => exists_smul_sigmaE0_sigmaE1_eq hn hw) ?_⟩
  rw [ht, orbitTypeOf, stabilizer_sigmaE0_sigmaE1]

end SigmaSpace

end TopComb
