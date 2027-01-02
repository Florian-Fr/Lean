import SphericalRips.RipsTorusGrp
import SphericalRips.RipsTorusCov

/-!
# Tori in the space of regular simplices

Let `T = ℝ²/ℤ²` be the standard torus, covered by `ℝ²` with deck group `ℤ²`
(`torusCovering`), and let `torusClass ∈ H₂(T; ℤ)` be the class corresponding to
`[e₁|e₂] - [e₂|e₁] ∈ H₂(ℤ²; ℤ)` under the comparison `coverHomologyIso`.

Let `d = n + 1 ∈ {5, 6}` and `Q_d = SO(d)/A_{d+1}`. A map `τ : T → Q_d` is described by a lift
`G₀ : ℝ² → SO(d)` of `τ` to the ordered regular simplices whose *frame monodromies* along the two
coordinate directions are `σ` and `σ'`: `G₀(w + e₁) = G₀(w) a(σ)` and `G₀(w + e₂) = G₀(w) a(σ')`,
where `a : A_{d+1} → SO(d)` relabels the vertices of the reference simplex.

**Theorem** (`hmap_torusClass_ne_zero_of_frame`). If `σ` and `σ'` are disjoint three-cycles, then
`τ_* torusClass` is nonzero, and it generates `H₂(Q_d; ℤ) ≅ ℤ/3` (generation for the apex torus:
`ApexTorus.exists_zsmul_torusMap`, module `RipsTorusAtt`).

This is the step "the torus class generates `H₂(Q_d)`" of the proof of Proposition `prop:Yhom` of
the manuscript for `d = 5, 6`. The manuscript argues with the Hopf isomorphism `H₂(Q_d) ≅ H₂(Γ)`,
the Künneth formula for `C₃ × C₃` and a transfer of index `40` or `280`. Here the lift of `G₀` to
`Spin(d)` is equivariant along a homomorphism `ℤ² → Γ` onto a pair of commuting lifts of `σ`, `σ'`,
the comparison is natural (`coverHomologyIso_naturality`), and the image of the torus class in
`H₂(Γ; ℤ)` is the class of this commuting pair, which is nonzero by the triple covers of `A₆` and
`A₇` (`commClass_spinSimplex_ne_zero`). Since `H₂(Q_d; ℤ)` has prime order three, any nonzero
class generates it.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra TauCeti TopologicalSpace
  TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame
open scoped ContinuousMap

namespace SphericalRips.Torus

/-! ### The standard torus -/

/-- The inclusion `ℤ² → ℝ²`. -/
def intLattice : ℤ × ℤ →+ ℝ × ℝ := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

theorem intLattice_apply (p : ℤ × ℤ) : intLattice p = ((p.1 : ℝ), (p.2 : ℝ)) := rfl

theorem intLattice_injective : Function.Injective intLattice := by
  intro p p' h
  simp only [intLattice_apply, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- The lattice `ℤ² ⊂ ℝ²`. -/
def lattice : AddSubgroup (ℝ × ℝ) := intLattice.range

/-- The lattice is isomorphic to `ℤ²`. -/
def latticeEquiv : ℤ × ℤ ≃+ lattice := AddMonoidHom.ofInjective intLattice_injective

theorem coe_latticeEquiv (p : ℤ × ℤ) : (latticeEquiv p : ℝ × ℝ) = intLattice p := rfl

instance : DiscreteTopology lattice := by
  apply discreteTopology_of_isOpen_singleton_zero
  have : ({0} : Set lattice) = Subtype.val ⁻¹' Metric.ball (0 : ℝ × ℝ) 1 := by
    ext ⟨x, p, rfl⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      have h' := congrArg Subtype.val h
      simp only [ZeroMemClass.coe_zero] at h'
      rw [h', norm_zero]
      exact one_pos
    · intro h
      apply Subtype.ext
      simp only [ZeroMemClass.coe_zero]
      rw [intLattice_apply, Prod.norm_def, max_lt_iff] at h
      have h1 : |(p.1 : ℝ)| < 1 := by simpa [Real.norm_eq_abs] using h.1
      have h2 : |(p.2 : ℝ)| < 1 := by simpa [Real.norm_eq_abs] using h.2
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1 h2
      rw [intLattice_apply, h1, h2]
      simp
  rw [this]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

/-- The torus `T = ℝ²/ℤ²`. -/
abbrev StdTorus : Type := AddAction.orbitRel.Quotient lattice (ℝ × ℝ)

/-- The projection `ℝ² → T`. -/
abbrev torusMk : ℝ × ℝ → StdTorus := Quotient.mk _

/-- `ℝ² → T` is the quotient covering map of the translation action of `ℤ²`. -/
theorem torusCovering : IsQuotientCoveringMap torusMk (Multiplicative lattice) :=
  lattice.isAddQuotientCoveringMap_quotientMk.toMultiplicative _ _

theorem lattice_smul (l : Multiplicative lattice) (w : ℝ × ℝ) :
    l • w = ((Multiplicative.toAdd l : lattice) : ℝ × ℝ) + w := rfl

/-- The first generator `e₁` of the deck group `ℤ²`. -/
def latticeGen₁ : Multiplicative lattice := Multiplicative.ofAdd (latticeEquiv (1, 0))

/-- The second generator `e₂` of the deck group `ℤ²`. -/
def latticeGen₂ : Multiplicative lattice := Multiplicative.ofAdd (latticeEquiv (0, 1))

theorem latticeGen_comm : latticeGen₁ * latticeGen₂ = latticeGen₂ * latticeGen₁ := mul_comm _ _

theorem isNConnected_plane : IsNConnected 2 (ℝ × ℝ) :=
  isNConnected_of_topologicalVectorSpace 2 (ℝ × ℝ)

/-- **The torus class** `[T] ∈ H₂(T; ℤ)`: it corresponds to `[e₁|e₂] - [e₂|e₁] ∈ H₂(ℤ²; ℤ)`. -/
def torusClass : ((singularChains ℤ).obj (TopCat.of StdTorus)).homology 2 :=
  (coverHomologyIso torusCovering ℤ isNConnected_plane le_rfl).inv (commClass latticeGen_comm)

/-! ### Homomorphisms from the lattice -/

section LatticeHom

variable {K : Type} [Group K] {x y : K}

/-- The homomorphism `ℤ² → K`, `(m, k) ↦ x^m y^k`, for commuting `x` and `y`. -/
def latticeHom (hxy : Commute x y) : Multiplicative lattice →* K where
  toFun l := x ^ (latticeEquiv.symm (Multiplicative.toAdd l)).1 *
    y ^ (latticeEquiv.symm (Multiplicative.toAdd l)).2
  map_one' := by simp
  map_mul' l l' := by
    simp only [toAdd_mul, map_add, Prod.fst_add, Prod.snd_add, zpow_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (y ^ _), ((hxy.zpow_zpow _ _).symm).eq, mul_assoc]

theorem latticeHom_apply (hxy : Commute x y) (p : ℤ × ℤ) :
    latticeHom hxy (Multiplicative.ofAdd (latticeEquiv p)) = x ^ p.1 * y ^ p.2 := by
  simp [latticeHom]

theorem latticeHom_gen₁ (hxy : Commute x y) : latticeHom hxy latticeGen₁ = x := by
  rw [latticeGen₁, latticeHom_apply]; simp

theorem latticeHom_gen₂ (hxy : Commute x y) : latticeHom hxy latticeGen₂ = y := by
  rw [latticeGen₂, latticeHom_apply]; simp

end LatticeHom

/-- Iterating a twisted periodicity along integer multiples. -/
theorem apply_add_zsmul {K : Type} [Group K] (F : ℝ × ℝ → K) (a : ℝ × ℝ) (g : K)
    (h : ∀ w, F (w + a) = F w * g) (m : ℤ) (w : ℝ × ℝ) : F (w + m • a) = F w * g ^ m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_smul, one_smul, ← add_assoc, h, ih, zpow_add_one, mul_assoc]
  | pred m ih =>
    have h1 := h (w + (-(m : ℤ) - 1) • a)
    have e : w + (-(m : ℤ) - 1) • a + a = w + (-(m : ℤ)) • a := by rw [sub_zsmul, one_zsmul]; abel
    rw [e, ih] at h1
    rw [eq_mul_inv_iff_mul_eq.mpr h1.symm, zpow_sub_one, mul_assoc]

theorem intLattice_eq (p : ℤ × ℤ) :
    intLattice p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp [intLattice_apply]

/-! ### Maps of tori into the space of regular simplices -/

variable {n : ℕ} [NeZero (n + 1)]

/-- The Spin cover `Spin(d) → Q_d`. -/
abbrev spinQuot (n : ℕ) [NeZero (n + 1)] : realCliffordSpinGroupZero (n + 1) →
    SimplexRotationQuotient n :=
  (QuotientGroup.mk : Rotation n → SimplexRotationQuotient n) ∘ spinProjection n

/-- The element `op g` of the opposite binary simplex group. -/
def opElt (g : SpinSimplexGroup n) : (SpinSimplexGroup n).op :=
  ⟨MulOpposite.op (g : realCliffordSpinGroupZero (n + 1)), Subgroup.mem_op.2 g.2⟩

theorem opElt_mul (g h : SpinSimplexGroup n) : opElt g * opElt h = opElt (h * g) := rfl

theorem coe_opElt (g : SpinSimplexGroup n) :
    ((opElt g : (SpinSimplexGroup n).op) : (realCliffordSpinGroupZero (n + 1))ᵐᵒᵖ) =
      MulOpposite.op (g : realCliffordSpinGroupZero (n + 1)) := rfl

/-- The deck group acts by right multiplication. -/
theorem op_smul_eq (g : (SpinSimplexGroup n).op) (z : realCliffordSpinGroupZero (n + 1)) :
    g • z = z * (g : (realCliffordSpinGroupZero (n + 1))ᵐᵒᵖ).unop := rfl

/-- **The torus class maps to a nonzero class**, at the level of a Spin lift: if `F : ℝ² → Spin(d)`
has deck transformations `u` and `v` along `e₁` and `e₂`, lifting disjoint three-cycles, then the
induced map `τ : T → Q_d` sends `torusClass` to a nonzero class of `H₂(Q_d; ℤ)`, `d ∈ {5, 6}`. -/
theorem hmap_torusClass_ne_zero (hn : n = 4 ∨ n = 5)
    (F : C(ℝ × ℝ, realCliffordSpinGroupZero (n + 1)))
    (u v : SpinSimplexGroup n) (hu : (spinSimplexPerm n u).IsThreeCycle)
    (hv : (spinSimplexPerm n v).IsThreeCycle)
    (huv : (spinSimplexPerm n u).Disjoint (spinSimplexPerm n v))
    (h₁ : ∀ w, F (w + (1, 0)) = F w * u) (h₂ : ∀ w, F (w + (0, 1)) = F w * v)
    (τ : C(StdTorus, SimplexRotationQuotient n)) (hτ : ∀ w, τ (torusMk w) = spinQuot n (F w)) :
    hmap ℤ 2 (TopCat.ofHom τ) torusClass ≠ 0 := by
  -- `u` and `v` commute
  have hcomm : u * v = v * u := by
    have a1 : F (((1 : ℝ), (0 : ℝ)) + (0, 1)) = F 0 * u * v := by
      have := h₁ 0
      rw [zero_add] at this
      rw [h₂, this]
    have a2 : F (((0 : ℝ), (1 : ℝ)) + (1, 0)) = F 0 * v * u := by
      have := h₂ 0
      rw [zero_add] at this
      rw [h₁, this]
    have e : ((1 : ℝ), (0 : ℝ)) + (0, 1) = ((0 : ℝ), (1 : ℝ)) + (1, 0) := add_comm _ _
    rw [e, a2, mul_assoc, mul_assoc] at a1
    exact Subtype.ext (mul_left_cancel a1).symm
  have hc : Commute (opElt u) (opElt v) := by
    change opElt u * opElt v = opElt v * opElt u
    rw [opElt_mul, opElt_mul, hcomm]
  let φ := latticeHom hc
  have hF : ∀ (l : Multiplicative lattice) (w : ℝ × ℝ), F (l • w) = φ l • F w := by
    intro l w
    obtain ⟨p, hp⟩ := latticeEquiv.surjective (Multiplicative.toAdd l)
    obtain rfl : l = Multiplicative.ofAdd (latticeEquiv p) := by rw [hp]; rfl
    have hL : F (intLattice p + w) = F w * ((u : realCliffordSpinGroupZero (n + 1)) ^ p.1 *
        (v : realCliffordSpinGroupZero (n + 1)) ^ p.2) := by
      rw [add_comm (intLattice p) w, intLattice_eq, show w + (p.1 • ((1 : ℝ), (0 : ℝ)) +
          p.2 • ((0 : ℝ), (1 : ℝ))) = (w + p.1 • ((1 : ℝ), (0 : ℝ))) + p.2 • ((0 : ℝ), (1 : ℝ))
          from (add_assoc _ _ _).symm, apply_add_zsmul F _ _ h₂ p.2 (w + p.1 • ((1 : ℝ), (0 : ℝ))),
        apply_add_zsmul F _ _ h₁ p.1 w, mul_assoc]
    have hR : (opElt u ^ p.1 * opElt v ^ p.2) • F w =
        F w * ((u : realCliffordSpinGroupZero (n + 1)) ^ p.1 *
          (v : realCliffordSpinGroupZero (n + 1)) ^ p.2) := by
      rw [op_smul_eq]
      simp only [Subgroup.coe_mul, SubgroupClass.coe_zpow, coe_opElt, MulOpposite.unop_mul,
        MulOpposite.unop_zpow, MulOpposite.unop_op]
      congr 1
      exact ((Commute.zpow_zpow (congrArg Subtype.val hcomm) p.1 p.2)).eq.symm
    rw [lattice_smul, toAdd_ofAdd, coe_latticeEquiv, latticeHom_apply]
    exact hL.trans hR.symm
  have hnat := coverHomologyIso_naturality torusCovering (spinSimplexQuotientCovering n) φ F hF τ
    hτ ℤ isNConnected_plane le_rfl (isTwoConnected_rotationSpin n (by omega)) le_rfl
  intro h0
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) torusClass
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  change (coverHomologyIso _ ℤ _ _).hom (hmap ℤ 2 (TopCat.ofHom τ) torusClass) = _ at h1
  rw [h0, map_zero, torusClass, Iso.inv_hom_id_apply] at h1
  have h2 := map_commClass φ latticeGen_comm
  rw [h2] at h1
  have hφ1 : φ latticeGen₁ = opElt u := latticeHom_gen₁ hc
  have hφ2 : φ latticeGen₂ = opElt v := latticeHom_gen₂ hc
  have hne := commClass_spinSimplex_ne_zero hn hu hv huv hc
  have key : ∀ {a b a' b' : (SpinSimplexGroup n).op} (h : a * b = b * a) (h' : a' * b' = b' * a'),
      a = a' → b = b' → commClass h = commClass h' := by
    rintro a b a' b' h h' rfl rfl
    rfl
  exact hne ((key _ _ hφ1 hφ2).symm.trans h1.symm)

/-! ### From frame lifts to Spin lifts -/

/-- The Spin projection `Spin(d) → SO(d)` is a covering map. -/
theorem isCoveringMap_spinProjection (n : ℕ) [NeZero (n + 1)] :
    IsCoveringMap (spinProjection n) :=
  (isCoveringMap_realCliffordSpinProjectionZero (n + 1)).homeomorph_comp
    (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm
      (n + 1)).symm.toHomeomorph

/-- A Spin lift of a frame map with frame monodromy `σ` along `a` has a deck transformation
along `a`, which lifts `σ`. -/
theorem exists_deck_of_lift (F : C(ℝ × ℝ, realCliffordSpinGroupZero (n + 1)))
    (G₀ : C(ℝ × ℝ, Rotation n)) (hF : ∀ w, spinProjection n (F w) = G₀ w) (a : ℝ × ℝ)
    (σ : alternatingGroup (Vertices n)) (h : ∀ w, G₀ (w + a) = G₀ w * alternatingRotation n σ) :
    ∃ u : SpinSimplexGroup n, spinSimplexPerm n u = σ ∧ ∀ w, F (w + a) = F w * u := by
  obtain ⟨u₀, hu₀⟩ := spinProjection_surjective n (alternatingRotation n σ)
  let k : ℝ × ℝ → realCliffordSpinGroupZero (n + 1) := fun w => (F w * u₀)⁻¹ * F (w + a)
  have hk : Continuous k := by
    have h1 : Continuous fun w : ℝ × ℝ => F (w + a) := F.continuous.comp (by fun_prop)
    exact ((F.continuous.mul continuous_const).inv).mul h1
  have hone : ∀ w, spinProjection n (k w) = 1 := by
    intro w
    simp only [k, map_mul, map_inv, hF, h, hu₀]
    group
  have hmem : ∀ w, k w ∈ (SpinSimplexGroup n : Set (realCliffordSpinGroupZero (n + 1))) := by
    intro w
    change spinProjection n (k w) ∈ simplexRotationGroup n
    rw [hone]
    exact one_mem _
  have hconst : ∀ w, k w = k 0 := fun w =>
    isPreconnected_univ.constant_of_mapsTo (finite_spinSimplexGroup n).isDiscrete hk.continuousOn
      (fun w _ => hmem w) (Set.mem_univ w) (Set.mem_univ 0)
  have hproj : spinProjection n (u₀ * k 0) = alternatingRotation n σ := by
    rw [map_mul, hu₀, hone, mul_one]
  refine ⟨⟨u₀ * k 0, ?_⟩, ?_, fun w => ?_⟩
  · change spinProjection n (u₀ * k 0) ∈ simplexRotationGroup n
    rw [hproj]
    exact ⟨σ, rfl⟩
  · rw [spinSimplexPerm_eq_iff]
    exact hproj
  · change F (w + a) = F w * (u₀ * k 0)
    rw [← hconst w]
    simp only [k]
    group

/-- **The torus class maps to a nonzero class, in terms of frame monodromies.** Let
`G₀ : ℝ² → SO(d)` lift `τ : T → Q_d` (`d ∈ {5, 6}`) with frame monodromies `σ` along `e₁` and
`σ'` along `e₂`. If `σ` and `σ'` are disjoint three-cycles, then `τ_* [T] ≠ 0` in `H₂(Q_d; ℤ)`. -/
theorem hmap_torusClass_ne_zero_of_frame (hn : n = 4 ∨ n = 5) (G₀ : C(ℝ × ℝ, Rotation n))
    {σ σ' : alternatingGroup (Vertices n)} (hσ : (σ : Equiv.Perm (Vertices n)).IsThreeCycle)
    (hσ' : (σ' : Equiv.Perm (Vertices n)).IsThreeCycle)
    (hd : (σ : Equiv.Perm (Vertices n)).Disjoint σ')
    (h₁ : ∀ w, G₀ (w + (1, 0)) = G₀ w * alternatingRotation n σ)
    (h₂ : ∀ w, G₀ (w + (0, 1)) = G₀ w * alternatingRotation n σ')
    (τ : C(StdTorus, SimplexRotationQuotient n))
    (hτ : ∀ w, τ (torusMk w) = (QuotientGroup.mk (G₀ w) : SimplexRotationQuotient n)) :
    hmap ℤ 2 (TopCat.ofHom τ) torusClass ≠ 0 := by
  obtain ⟨e₀, he₀⟩ := spinProjection_surjective n (G₀ 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (isCoveringMap_spinProjection n).existsUnique_continuousMap_lifts G₀ 0 e₀ he₀
  have hF' : ∀ w, spinProjection n (F w) = G₀ w := fun w => congrFun hF w
  obtain ⟨u, hu, hu'⟩ := exists_deck_of_lift F G₀ hF' (1, 0) σ h₁
  obtain ⟨v, hv, hv'⟩ := exists_deck_of_lift F G₀ hF' (0, 1) σ' h₂
  refine hmap_torusClass_ne_zero hn F u v (by rw [hu]; exact hσ) (by rw [hv]; exact hσ')
    (by rw [hu, hv]; exact hd) hu' hv' τ fun w => ?_
  rw [hτ, ← hF' w]
  rfl

end SphericalRips.Torus
