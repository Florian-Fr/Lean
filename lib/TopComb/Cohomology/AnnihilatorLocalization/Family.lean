module

public import TopComb.Cohomology.AnnihilatorLocalization.Cover
public import TopComb.Cohomology.AnnihilatorLocalization.Square
public import TopComb.LocalizationFamilies.GeneratorModules
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

/-!
# The subgroups with annihilated module cohomology

Let `S` be a set of homogeneous classes of `H*(BG; k)` and `M` a `k`-module. We describe the family
`TopComb.annihilatorFamily M S` of the subgroups `H` such that some `s ∈ S` annihilates
`H*_G(G/H; M)`.

* `TopComb.mem_annihilatorFamily_iff_quotient`: if an ideal `I` annihilates `M` and the values of
  the linear maps `M → k/I` generate `k/I`, the condition on `H` is that the image of some `s ∈ S`
  in `H*_G(G/H; k/I)` vanishes. This applies to `M = k/I`.
* `TopComb.annihilatorFamily_scalarPowers`, `TopComb.borelFamily_scalarPowers`: for `S = {aⁿ}` with
  a scalar `a ∈ k` that annihilates `M` and is not nilpotent all subgroups satisfy the condition,
  but no element of `S` vanishes in `H*_G(G/H; k)`.

This belongs to T. tom Dieck, *Transformation Groups*, III.(3.15), Exercise 4, p. 197.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti AlgebraicTopology Set MulAction

namespace TopComb

open SimplexCochains

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] {k : Type} [CommRing k]
  {M : ModuleCat.{0} k} {I : Ideal k}

local notation "𝕜" => (ModuleCat.of k k)

/-- Let the ideal `I` annihilate `M`, and let the values of the linear maps `M → k/I` generate
`k/I`. Then `s` annihilates `H*_G(X; M)` if and only if the image of `s` in `H*_G(X; k/I)`
vanishes. -/
theorem borelCupAction_eq_zero_iff_quotient (hI : I ≤ Module.annihilator k M)
    (hM : Ideal.span {a : k ⧸ I | ∃ (f : M →ₗ[k] k ⧸ I) (x : M), f x = a} = ⊤)
    (s : BorelClass G k) :
    (∀ q (y : borelCohomology G X 𝕜 k M q), borelCupAction k M s.1 q (s.1 + q) rfl s.2 y = 0) ↔
      coefficientMap (TopCat.of (borelSpace G X)) (N := ModuleCat.of k (k ⧸ I))
        (ModuleCat.ofHom (Submodule.mkQ I)) s.1
        (TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) s.1 s.2) = 0 := by
  obtain ⟨γ, hγ⟩ := exists_represents (M := 𝕜)
    (TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) s.1 s.2)
  rw [(hγ.coefficient (N := ModuleCat.of k (k ⧸ I))
      (ModuleCat.ofHom (Submodule.mkQ I))).eq_zero_iff]
  constructor
  · intro h
    let J : Ideal (k ⧸ I) :=
      { carrier := {b | IsCoboundary fun σ : Sing (TopCat.of (borelSpace G X)) s.1 ↦
          Ideal.Quotient.mk I (γ σ) * b}
        add_mem' := fun {a b} ha hb ↦ by
          have := IsCoboundary.add ha hb
          refine (congrArg IsCoboundary (funext fun σ ↦ ?_)).mp this
          exact (mul_add _ _ _).symm
        zero_mem' := by
          refine (congrArg IsCoboundary (funext fun σ ↦ ?_)).mp
            (isCoboundary_zero (A := k ⧸ I) (X := TopCat.of (borelSpace G X)) (n := s.1))
          exact (mul_zero _).symm
        smul_mem' := fun r b hb ↦ by
          refine (congrArg IsCoboundary (funext fun σ ↦ ?_)).mp
            (IsCoboundary.map (AddMonoidHom.mulLeft r) hb)
          exact mul_left_comm _ _ _ }
    have h1 : (1 : k ⧸ I) ∈ J := by
      refine (Ideal.span_le.2 ?_ : _ ≤ J) (hM ▸ Submodule.mem_top)
      rintro _ ⟨f, x, rfl⟩
      obtain ⟨y, hy⟩ := (isCocycle_const (X := TopCat.of (borelSpace G X)) x).exists_represents
      have h2 := (hγ.cup hy (add_zero s.1)).eq_zero_iff.1 (h 0 y)
      refine (congrArg IsCoboundary (funext fun σ ↦ ?_)).mp (IsCoboundary.map f.toAddMonoidHom h2)
      change f (γ (SimplexCochains.face 0 s.1 _ σ) • x) = Ideal.Quotient.mk I (γ σ) * f x
      rw [face_self, map_smul]
      exact Algebra.smul_def _ _
    refine (congrArg IsCoboundary (funext fun σ ↦ ?_)).mp h1
    exact mul_one _
  · intro h q y
    obtain ⟨ψ, hψ⟩ := exists_represents y
    refine (hγ.cup hψ rfl).eq_zero_iff.2 ?_
    let μ' : (k ⧸ I) →ₗ[k] M →ₗ[k] M := Submodule.liftQ I (LinearMap.lsmul k M) fun a ha ↦
      LinearMap.ext fun m ↦ Module.mem_annihilator.1 (hI ha) m
    let μ : (k ⧸ I) →+ M →+ M := AddMonoidHom.mk' (fun a ↦ (μ' a).toAddMonoidHom)
      fun a b ↦ by ext; simp
    have h1 : prod (smulAddHom k M) (rfl : s.1 + q = s.1 + q) γ ψ =
        prod μ rfl (fun σ ↦ Submodule.mkQ I (γ σ)) ψ := rfl
    rw [h1]
    obtain ⟨p, c⟩ := s
    cases p with
    | zero =>
      have h2 : (fun σ ↦ Submodule.mkQ I (γ σ)) = 0 := h
      rw [h2, zero_prod]
      exact isCoboundary_zero
    | succ p =>
      obtain ⟨θ, hθ⟩ := h
      obtain ⟨m, hm⟩ : ∃ m, p + 1 + q = m + 1 := ⟨p + q, by omega⟩
      have h2 (n : ℕ) (hn : p + 1 + q = n) (hn' : n = m + 1) :
          IsCoboundary (prod μ hn (fun σ ↦ Submodule.mkQ I (γ σ)) ψ) := by
        subst hn'
        refine ⟨prod μ (by omega) θ ψ, ?_⟩
        rw [coboundary_prod, show coboundary ψ = 0 from funext hψ.isCocycle, prod_zero, smul_zero,
          add_zero, hθ]
        rfl
      exact h2 _ rfl hm

/-- **The family of a module theory for generators over a quotient ring.** Let the ideal `I`
annihilate `M`, and let the values of the linear maps `M → k/I` generate `k/I`. Then some `s ∈ S`
annihilates `H*_G(G/H; M)` if and only if the image of some `s ∈ S` in `H*_G(G/H; k/I)` vanishes. -/
theorem mem_annihilatorFamily_iff_quotient (hI : I ≤ Module.annihilator k M)
    (hM : Ideal.span {a : k ⧸ I | ∃ (f : M →ₗ[k] k ⧸ I) (x : M), f x = a} = ⊤)
    (S : Set (BorelClass G k)) (H : Subgroup G) :
    H ∈ annihilatorFamily M S ↔ ∃ s ∈ S,
      coefficientMap (TopCat.of (borelSpace G (DiscreteOrbit H))) (N := ModuleCat.of k (k ⧸ I))
        (ModuleCat.ofHom (Submodule.mkQ I)) s.1 (TopCat.singularCohomologyMap
          (TopCat.ofHom (borelBaseProj G (DiscreteOrbit H))) s.1 s.2) = 0 :=
  exists_congr fun s ↦ and_congr_right fun _ ↦ borelCupAction_eq_zero_iff_quotient hI hM s

/-! ### An example -/

variable (G) in
/-- The set of the classes `aⁿ ∈ H⁰(BG; k)`. -/
def scalarPowers (a : k) : Set (BorelClass G k) :=
  {s | ∃ n : ℕ, s = ⟨0, a ^ n • (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne⟩}

theorem isMultiplicative_scalarPowers (a : k) : IsMultiplicative (scalarPowers G a) := by
  refine ⟨⟨0, by rw [pow_zero, one_smul]⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ n h
  obtain rfl : 0 = n := h
  refine ⟨i + j, congrArg (Sigma.mk 0) ?_⟩
  dsimp only
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  refine congrArg₂ (· • ·) (by ring) ?_
  exact TopCat.singularCup_singularCohomologyZeroOne_right _ (add_zero 0) _

/-- If `a ∈ k` annihilates `M`, the family of `H*_G(-; M)` for `S = {aⁿ}` consists of all
subgroups. -/
theorem annihilatorFamily_scalarPowers {a : k} (ha : a ∈ Module.annihilator k M) :
    annihilatorFamily M (scalarPowers G a) = univ := by
  refine eq_univ_of_forall fun H ↦ ⟨_, ⟨1, rfl⟩, fun q y ↦ ?_⟩
  have h1 (n : ℕ) (z : borelCohomology G (DiscreteOrbit H) 𝕜 k M n) : a • z = 0 := by
    obtain ⟨ψ, hψ⟩ := exists_represents z
    refine (coefficientMap_smul_id _ a n z).symm.trans ?_
    refine (hψ.coefficient (a • 𝟙 M)).eq_zero_iff.2 ?_
    have h2 : (fun σ ↦ (a • 𝟙 M) (ψ σ)) = 0 := funext fun σ ↦ Module.mem_annihilator.1 ha (ψ σ)
    rw [h2]
    exact isCoboundary_zero
  dsimp only
  rw [pow_one, map_smul, LinearMap.smul_apply]
  exact h1 _ _

/-- If `a ∈ k` is not nilpotent, no class of `S = {aⁿ}` vanishes in `H*_G(G/H; k)`. -/
theorem borelFamily_scalarPowers {a : k} (ha : ¬ IsNilpotent a) :
    borelFamily k (scalarPowers G a) = ∅ := by
  refine eq_empty_of_forall_notMem fun H hH ↦ ?_
  obtain ⟨_, ⟨n, rfl⟩, h⟩ := hH
  let x : TopCat.of (borelSpace G (DiscreteOrbit H)) :=
    borelMk G (Classical.arbitrary _) (QuotientGroup.mk 1)
  have h1 := congrArg (singularCohomologyZeroEval (k := k) x) h
  change singularCohomologyZeroEval x (TopCat.singularCohomologyMap _ 0 (a ^ n •
    (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne)) = _ at h1
  rw [map_smul, singularCohomologyMap_singularCohomologyZeroOne, map_smul, map_zero,
    singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one] at h1
  exact ha ⟨n, h1⟩

end TopComb
