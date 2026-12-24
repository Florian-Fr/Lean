module

public import TopComb.BorelCech.GysinModule
public import TopComb.Cech.QuaternionGysinUnit
public import TopComb.CircleSerreCollapse.JoinStages

/-!
# Equivariant Čech cohomology for circle actions

The cone over the circle `S¹` is the disk, which has a Thom class of degree `2`
(`Cech.EvenThom.exists_isThomFibre_disk`). So the results of `BorelCech/GysinModule.lean` apply to
actions of `S¹` on paracompact Hausdorff spaces, with `d = 2`.

* `BorelCech.isThomGroup_circle`: the Thom class of the circle.
* `BorelCech.circleClass R`: **the generator** `t ∈ H²(BS¹; R)`; `BorelCech.circleRingEquiv`:
  `H^*(BS¹; R) = R[t]` for every commutative ring `R` (Bredon, *Introduction to Compact
  Transformation Groups*, p. 373, for `R = ℤ`).
* `BorelCech.isGysinSequence_circle`: the Gysin sequence
  `⋯ → Ȟⁿ⁻²_G(X, A; M) --t--> Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M) → Ȟⁿ⁻¹_G(X, A; M) → ⋯`.
* `BorelCech.rankENat_circle_le`, `BorelCech.rankENat_circle_eq_iff`: for every field `K` and every
  closed invariant pair, `dim Ȟⁿ_G(X, A; K) ≤ ∑ dim Ȟⁱ(X, A; K)`, the sum over `i ≤ n`, `i ≡ n`
  mod 2; if the spaces `Ȟⁱ(X, A; K)` are finite dimensional, equality holds for all `n` if and only
  if `(X, A)` is totally nonhomologous to zero.

**The approximations of `X_G`.** Bredon defines `Ȟⁿ(X_G, A_G; M)` through the spaces
`X_G^N = S^{2N+1} ×_G X` for large `N` (p. 370). The stage `E_N` of Milnor's join is equivariantly
homeomorphic to the unit sphere of `ℂᴺ⁺¹` (`BorelCech.sphereStageHomeomorph`), and for `n < N` the
map `S^{2N+1} ×_G X → EG ×_G X` induces an isomorphism
`Ȟⁿ_G(X, A; M) ≅ Ȟⁿ(S^{2N+1} ×_G X, S^{2N+1} ×_G A; M)` (`BorelCech.sphereStageEquiv`),
multiplicative (`BorelCech.toSphereStage_cup`) and compatible with the connecting maps
(`BorelCech.toSphereStage_connecting`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.Cech.EvenThom TopComb.GysinModules
open scoped Manifold

universe u v

namespace TopComb.BorelCech

/-! ### The Thom class of the circle -/

instance pathConnectedSpace_circle : PathConnectedSpace Circle :=
  Function.Surjective.pathConnectedSpace (f := Circle.exp)
    (fun z => ⟨_, Circle.exp_arg z⟩) Circle.exp.continuous

/-- The circle is a Lie group. -/
theorem isFiniteDimRealLieGroup_circle : TopologicalGroup.IsFiniteDimRealLieGroup Circle :=
  isFiniteDimRealLieGroup_of_lieGroup (𝓡 1) Circle

/-- The circle as the unit sphere of `ℂ`. -/
def circleHomeomorphSphere : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 := Homeomorph.refl _

variable (R : Type v) [CommRing R]

theorem exists_isThomFibre_circle : ∃ V : Cech.cohomology PUnit.{1}
    (PUnit.{1} × OrbitCyl Circle Circle) (Prod.snd ⁻¹' orbitCylBottom Circle Circle)
      (Smith.fieldCoeff.{v, 0} R) 2, IsThomFibre V := by
  obtain ⟨V, hV⟩ := exists_isThomFibre_disk.{0, v} R
  exact ⟨_, hV.of_homeomorph (coneHomeomorph circleHomeomorphSphere)
    (coneHomeomorph_preimage circleHomeomorphSphere)⟩

/-- **The Thom class of degree** `2` of the pair of the cone over the circle and its base. -/
def circleFibreClass : Cech.cohomology PUnit.{1} (PUnit.{1} × OrbitCyl Circle Circle)
    (Prod.snd ⁻¹' orbitCylBottom Circle Circle) (Smith.fieldCoeff.{v, 0} R) 2 :=
  (exists_isThomFibre_circle R).choose

/-- **The circle is a group with a Thom class of degree** `2`. -/
theorem isThomGroup_circle : IsThomGroup Circle (circleFibreClass R) where
  isLie := isFiniteDimRealLieGroup_circle
  isThomFibre := (exists_isThomFibre_circle R).choose_spec
  even := even_two
  pos := two_pos

/-! ### The cohomology of `BS¹` -/

/-- **The generator** `t ∈ H²(BS¹; R)`: the Euler class. -/
def circleClass : classifyingCohomology Circle R 2 := eulerClass (isThomGroup_circle R)

/-- **The powers** `tᵏ ∈ H²ᵏ(BS¹; R)`. -/
abbrev circlePow (k : ℕ) : classifyingCohomology Circle R (2 * k) :=
  eulerPow (isThomGroup_circle R) k

/-- **The groups** `H²ᵏ(BS¹; R)` are free on `tᵏ`. -/
theorem bijective_smul_circlePow (k : ℕ) : Function.Bijective fun r : R => r • circlePow R k :=
  bijective_smul_eulerPow _ k

/-- **The groups** `Hⁿ(BS¹; R)`, `n` odd, are zero. -/
theorem subsingleton_classifyingCohomology_circle {n : ℕ} (h : Odd n) :
    Subsingleton (classifyingCohomology Circle R n) :=
  subsingleton_classifyingCohomology (isThomGroup_circle R) fun h' =>
    Nat.not_even_iff_odd.2 h (even_iff_two_dvd.2 h')

/-- **The cohomology ring of the classifying space of the circle**: `H^*(BS¹; R) = R[t]`, `t` of
degree `2`, for every commutative ring `R` (Bredon, *Introduction to Compact Transformation Groups*,
p. 373). -/
def circleRingEquiv : Polynomial R ≃ₐ[R]
    Cech.CohomologyRing R (AssocSpace Circle (MilnorJoin Circle) PUnit.{1}) :=
  classifyingRingEquiv (isThomGroup_circle R)

/-- The isomorphism `R[t] = H^*(BS¹; R)` maps `t` to the generator of `H²(BS¹; R)`. -/
theorem circleRingEquiv_X : circleRingEquiv R Polynomial.X =
    DirectSum.of (Cech.CohomologyGroup R _) 2 (baseEquiv Circle R 2 (circleClass R)) :=
  classifyingRingEquiv_X _

/-! ### The Gysin sequence -/

section Gysin

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [ParacompactSpace X] {A : SubMulAction Circle X} (hA : IsClosed (A : Set X))

variable {R} in
/-- **The boundary map of the Gysin sequence of a circle action**
`∂ : Ȟⁿ(X, A; M) → Ȟⁿ⁻¹_G(X, A; M)`. -/
abbrev circleBoundary (M : ModuleCat.{v} R) {i n : ℕ} (h : 2 + i = n + 1) :
    Cech.cohomology PUnit.{1} X (A : Set X) M n →ₗ[R] cohomology Circle X (A : Set X) M i :=
  boundary (isThomGroup_circle R) hA h

variable {R} in
/-- **The Gysin sequence of a circle action** on a paracompact Hausdorff space with a closed
invariant subset `A`:
`⋯ → Ȟⁿ⁻²_G(X, A; M) --t--> Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M) --∂--> Ȟⁿ⁻¹_G(X, A; M) → ⋯`. -/
theorem isGysinSequence_circle (M : ModuleCat.{v} R) :
    IsGysinSequence (H := fun n => cohomology Circle X (A : Set X) M n)
      (F := fun n => Cech.cohomology PUnit.{1} X (A : Set X) M n) 2
      (fun _ _ h => act h (circleClass R))
      (fun n => (fibreMap (G := Circle) (A : Set X) M n).hom)
      (fun _ _ h => circleBoundary hA M h) :=
  isGysinSequence (isThomGroup_circle R) hA M

variable {K : Type v} [Field K] (M : ModuleCat.{v} K)

include hA

/-- **The rank inequality for circle actions**, for every field `K`: `dim Ȟⁿ_G(X, A; M)` is at most
the sum of the dimensions of the spaces `Ȟⁱ(X, A; M)`, `i ≤ n`, `i ≡ n` mod 2. -/
theorem rankENat_circle_le (n : ℕ) : rankENat K (cohomology Circle X (A : Set X) M n) ≤
    residueSum 2 (fun i => rankENat K (Cech.cohomology PUnit.{1} X (A : Set X) M i)) n :=
  rankENat_cohomology_le (isThomGroup_circle K) hA M n

/-- **Equality in the rank inequality for circle actions**: let the spaces `Ȟⁱ(X, A; M)` be finite
dimensional over the field `K`. Then `dim Ȟⁿ_G(X, A; M)` is the sum of the dimensions of the spaces
`Ȟⁱ(X, A; M)`, `i ≤ n`, `i ≡ n` mod 2, for all `n` if and only if `(X, A)` is totally nonhomologous
to zero. -/
theorem rankENat_circle_eq_iff
    (hF : ∀ i, FiniteDimensional K (Cech.cohomology PUnit.{1} X (A : Set X) M i)) :
    (∀ n, rankENat K (cohomology Circle X (A : Set X) M n) =
      residueSum 2 (fun i => rankENat K (Cech.cohomology PUnit.{1} X (A : Set X) M i)) n) ↔
        TotallyNonhomologous Circle (A : Set X) M :=
  rankENat_cohomology_eq_iff (isThomGroup_circle K) hA M hF

end Gysin

/-! ### The spheres as stages of the join -/

section Spheres

open JoinStages CircleStages

/-- An equivariant homeomorphism `E ≃ E'` induces isomorphisms for the spaces associated to `E` and
`E'`. -/
theorem bijective_mapOver_homeomorph {G : Type*} [Group G] {E E' X : Type u} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace X] [MulAction G E] [MulAction G E'] [MulAction G X]
    {R : Type v} [CommRing R] (e : E ≃ₜ E') (he : ∀ (g : G) x, e (g • x) = g • e x) (A : Set X)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Function.Bijective (mapOver (MonoidHom.id G) (e : C(E, E')) (.id X) he (fun _ _ => rfl)
      (subset_refl A) M n).hom := by
  have he' (g : G) (x) : (e.symm : C(E', E)) (g • x) = MonoidHom.id G g • (e.symm : C(E', E)) x :=
    e.injective (by
      change e (e.symm _) = e (g • e.symm x)
      rw [he, e.apply_symm_apply, e.apply_symm_apply])
  refine Function.bijective_iff_has_inverse.2 ⟨(mapOver (MonoidHom.id G) (e.symm : C(E', E)) (.id X)
    he' (fun _ _ => rfl) (subset_refl A) M n).hom, fun x => ?_, fun x => ?_⟩
  · refine (mapOver_mapOver (φ := MonoidHom.id G) (ψ := MonoidHom.id G) (χ := MonoidHom.id G)
      (i := (e.symm : C(E', E))) (j := (e : C(E, E'))) (k := .id E') (l := .id X) _ _ _ _ _ _ rfl
      (ContinuousMap.ext e.apply_symm_apply) rfl (fun _ _ => rfl) (fun _ _ => rfl) (subset_refl A)
        x).trans ?_
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mapOver_id _ _)) x
  · refine (mapOver_mapOver (φ := MonoidHom.id G) (ψ := MonoidHom.id G) (χ := MonoidHom.id G)
      (i := (e : C(E, E'))) (j := (e.symm : C(E', E))) (k := .id E) (l := .id X) _ _ _ _ _ _ rfl
      (ContinuousMap.ext e.symm_apply_apply) rfl (fun _ _ => rfl) (fun _ _ => rfl) (subset_refl A)
        x).trans ?_
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mapOver_id _ _)) x

/-- **The unit sphere of** `ℂᴺ⁺¹` **and the stage** `E_N` of Milnor's join `S¹ * S¹ * ⋯`: the
homeomorphism `z ↦ (|z_n|², z_n / |z_n|)`. -/
def sphereStageHomeomorph (N : ℕ) : Sphere (N + 1) ≃ₜ JoinStages.stage Circle N :=
  (isClosedEmbedding_stageMap (N + 1)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_stageMap (N + 1)))

theorem coe_sphereStageHomeomorph (N : ℕ) (z : Sphere (N + 1)) :
    (sphereStageHomeomorph N z : MilnorJoin Circle) = CircleStages.stageMap (N + 1) z :=
  rfl

/-- The homeomorphism is equivariant. -/
theorem sphereStageHomeomorph_smul (N : ℕ) (g : Circle) (z : Sphere (N + 1)) :
    sphereStageHomeomorph N (g • z) = g • sphereStageHomeomorph N z :=
  Subtype.ext (stageMap_smul (N + 1) g z)

variable {R} {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {A : SubMulAction Circle X} (hA : IsClosed (A : Set X)) (M : ModuleCat.{v} R)

/-- **The restriction to the approximation** `S^{2N+1} ×_G X → EG ×_G X`:
`Ȟⁿ_G(X, A; M) → Ȟⁿ(S^{2N+1} ×_G X, S^{2N+1} ×_G A; M)`. -/
def toSphereStage (N : ℕ) (A : Set X) (M : ModuleCat.{v} R) (n : ℕ) :
    cohomology Circle X A M n ⟶ cohomologyOver Circle (Sphere (N + 1)) X A M n :=
  mapOver (MonoidHom.id Circle) (CircleStages.stageMap (N + 1)) (.id X)
    (stageMap_smul (N + 1)) (fun _ _ => rfl) (subset_refl A) M n

include hA in
/-- **The approximations of** `X_G` **by the spheres**: for `n < N` and a closed invariant subset
`A` the restriction `Ȟⁿ_G(X, A; M) → Ȟⁿ(S^{2N+1} ×_G X, S^{2N+1} ×_G A; M)` is an isomorphism. The
right side is Bredon's definition of `Ȟⁿ(X_G, A_G; M)` (*Introduction to Compact Transformation
Groups*, p. 370). -/
theorem bijective_toSphereStage {n N : ℕ} (h : n < N) :
    Function.Bijective (toSphereStage N (A : Set X) M n).hom := by
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    ((bijective_mapOver_homeomorph (sphereStageHomeomorph N) (sphereStageHomeomorph_smul N)
      (A : Set X) M n).comp (bijective_toStage A hA h))
  exact mapOver_mapOver _ _ _ _ _ _ rfl rfl rfl _ _ _ x

/-- **The isomorphism** `Ȟⁿ_G(X, A; M) ≅ Ȟⁿ(S^{2N+1} ×_G X, S^{2N+1} ×_G A; M)`, `n < N`. -/
def sphereStageEquiv {n N : ℕ} (h : n < N) : cohomology Circle X (A : Set X) M n ≃ₗ[R]
    cohomologyOver Circle (Sphere (N + 1)) X (A : Set X) M n :=
  LinearEquiv.ofBijective _ (bijective_toSphereStage hA M h)

theorem sphereStageEquiv_apply {n N : ℕ} (h : n < N) (x : cohomology Circle X (A : Set X) M n) :
    sphereStageEquiv hA M h x = (toSphereStage N (A : Set X) M n).hom x :=
  rfl

omit [ContinuousSMul Circle X] in
/-- The restriction to `S^{2N+1} ×_G X` is multiplicative. -/
theorem toSphereStage_cup (N : ℕ) {A B C : Set X} {M₁ M₂ M₃ : ModuleCat.{v} R}
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (hC : C ⊆ A ∪ B) {p q n : ℕ} (h : p + q = n)
    (x : cohomology Circle X A M₁ p) (y : cohomology Circle X B M₂ q) :
    (toSphereStage N C M₃ n).hom (cup μ hC h x y) =
      cup μ hC h ((toSphereStage N A M₁ p).hom x) ((toSphereStage N B M₂ q).hom y) :=
  mapOver_cup _ _ μ hC hC _ _ _ h x y

/-- The restriction to `S^{2N+1} ×_G X` is compatible with the connecting maps of pairs. -/
theorem toSphereStage_connecting (N : ℕ) {n : ℕ} (y : cohomology Circle A ∅ M n) :
    (toSphereStage N (A : Set X) M (n + 1)).hom ((connecting hA M n).hom y) =
      (connectingOver (Sphere (N + 1)) hA M n).hom ((toSphereStage N ∅ M n).hom y) :=
  (connectingOver_naturality hA hA (φ := MonoidHom.id Circle) (i := CircleStages.stageMap (N + 1))
    (f := .id X) (stageMap_smul (N + 1)) (fun _ _ => rfl) (subset_refl _) y).symm

end Spheres

end TopComb.BorelCech
