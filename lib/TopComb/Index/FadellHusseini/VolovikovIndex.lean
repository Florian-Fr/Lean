module

public import TopComb.Index.FadellHusseini.Spheres

@[expose] public section

/-!
# Volovikov's index

Let `G` act on `X`, let `X_G` be the Borel construction and `π : X_G → BG` its projection. For a
prime `p`, **Volovikov's index** `i_G(X) ∈ ℕ∞` is the least degree `n` in which
`π^* : Hⁿ(BG; 𝔽_p) → Hⁿ(X_G; 𝔽_p)` is not injective, and `∞` if `π^*` is injective in every
degree (A. Yu. Volovikov, *On the index of G-spaces*, Sb. Math. 191 (2000), 1259–1277, for
`G = (ℤ/p)^k`). The definition makes sense for every group. Volovikov's earlier normalization
(Math. Notes 59 (1996), §3) is the last degree through which `π^*` is injective, one less than
`i_G(X)` when finite; this file keeps the first degree in which injectivity fails.

* `volovikovIndex_anti`: an equivariant map `X → Y` gives `i_G(X) ≤ i_G(Y)`.
* `one_le_volovikovIndex`: `1 ≤ i_G(X)` for nonempty `X`.
* `le_volovikovIndex_of_isNConnected`: `d + 2 ≤ i_G(X)` for `d`-connected `X`: the projection
  `π` is then `(d + 1)`-connected, so `π^*` is injective in degrees `≤ d + 1`.
* `volovikovIndex_le_of_characters`: for an elementary abelian `p`-group `G`, if continuous
  `φ_j : X → ℂ` (`j ∈ ι`) transform by nontrivial characters `χ_j` (real-valued for `p = 2`) and
  have no common zero, then `i_G(X) ≤ |ι| n`, where `n = 1` for `p = 2` and `n = 2` otherwise.
  This is the statement that `X` maps to the unit sphere of `⊕_j ℂ_{χ_j}` (`⊕_j ℝ_{χ_j}` for
  `p = 2`), whose index is `|ι| n`: the product of the classes `(Bχ_j)^* e` is nonzero in
  `H^{|ι| n}(BG; 𝔽_p)` and vanishes on `X_G`.
* `volovikovIndex_eq_of_characters`: the two bounds together give `i_G(X) = d + 2` when
  `d + 2 = |ι| n`.
* `volovikovIndex_sphere`: `i_{ℤ/2}(Sⁿ) = n + 1` for the antipodal action.
-/

noncomputable section

namespace TopComb.Volovikov

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

/-- The map `π^* : Hⁿ(BG; 𝔽_p) → Hⁿ(X_G; 𝔽_p)` of the Borel projection. -/
abbrev borelPull (p : ℕ) (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] (n : ℕ) :=
  TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod p))) (k := ZMod p)
    (M := 𝟙_ (ModuleCat.{0} (ZMod p))) (TopCat.ofHom (borelBaseProj G X)) n

/-- **Volovikov's index** `i_G(X)`: the least degree `n` in which
`π^* : Hⁿ(BG; 𝔽_p) → Hⁿ(X_G; 𝔽_p)` is not injective (`⊤` if there is none). -/
def volovikovIndex (p : ℕ) (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ¬ Function.Injective (borelPull p G X n)), (n : ℕ∞)

section Basic

variable {p : ℕ} {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

theorem volovikovIndex_le {n : ℕ} (h : ¬ Function.Injective (borelPull p G X n)) :
    volovikovIndex p G X ≤ n :=
  iInf₂_le n h

theorem le_volovikovIndex_iff {m : ℕ} :
    (m : ℕ∞) ≤ volovikovIndex p G X ↔ ∀ n < m, Function.Injective (borelPull p G X n) := by
  refine ⟨fun h n hn => ?_, fun h => le_iInf₂ fun n hn => ?_⟩
  · by_contra hinj
    have := h.trans (volovikovIndex_le hinj)
    exact absurd (Nat.cast_le.mp this) (Nat.not_le.mpr hn)
  · by_contra hlt
    exact hn (h n (by exact_mod_cast not_le.mp hlt))

/-- **Monotonicity.** An equivariant map `X → Y` gives `i_G(X) ≤ i_G(Y)`. -/
theorem volovikovIndex_anti {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (f : EquivariantMap G X Y) : volovikovIndex p G X ≤ volovikovIndex p G Y := by
  refine le_iInf₂ fun n hn => volovikovIndex_le fun hX => hn fun a b hab => hX ?_
  change TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) n a =
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) n b
  rw [← borelBaseProj_comp_borelMap f, singularCohomologyMap_ofHom_comp_apply,
    singularCohomologyMap_ofHom_comp_apply]
  exact congrArg _ hab

end Basic

/-! ### Lower bounds from connectivity -/

section Lower

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The Borel projection of a `G`-space whose homotopy groups vanish below `n` is `n`-connected. -/
theorem borelBaseProj_isNConnected_of_isConnBelow {n : ℕ}
    (hconn : TopologicalSpace.IsConnBelow n X) : (borelBaseProj G X).IsNConnected n := by
  have hcov := isQuotientCoveringMap_classifyingSpaceProj G
  have hp : TauCeti.TopCat.serreFibrations (TopCat.ofHom (borelBaseProj G X)) :=
    hcov.mem_serreFibrations_balancedProductProj X
  have hiff := TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations hp n
  rw [TopCat.hom_ofHom] at hiff
  rw [hiff]
  intro b
  obtain ⟨e₀, rfl⟩ := classifyingSpaceProj_surjective G b
  let φ : X ≃ₜ (TopCat.ofHom (borelBaseProj G X)).fiber (classifyingSpaceProj G e₀) :=
    hcov.balancedProductFiberHomeomorph X e₀
  refine ⟨⟨φ (Classical.choice hconn.1)⟩, fun e k hk ↦ ?_⟩
  have hsub := hconn.2 (φ.symm e) k hk
  exact (HomotopyGroup.homeomorphEquivOfEq φ.symm rfl).subsingleton

/-- If the homotopy groups of `X` vanish below `n`, then `π^* : Hᵐ(BG; F) → Hᵐ(X_G; F)` is
injective for `m ≤ n` and a field `F`. -/
theorem injective_borelBaseProj_of_isConnBelow {n m : ℕ}
    (hconn : TopologicalSpace.IsConnBelow n X) (hm : m ≤ n) (F : Type) [Field F] :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} F)) (k := F)
      (M := 𝟙_ (ModuleCat.{0} F)) (TopCat.ofHom (borelBaseProj G X)) m) := by
  have hepi : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) m).obj
      (ModuleCat.of F F)).map (TopCat.ofHom (borelBaseProj G X))) :=
    (borelBaseProj_isNConnected_of_isConnBelow hconn).epi_singularHomologyMap F hm
  have hsurj := (ModuleCat.epi_iff_surjective _).mp hepi
  intro α β hab
  apply ((TopCat.of (classifyingSpace G)).singularCohomologyDualEquiv (k := F) m).injective
  have hdual := congrArg ((TopCat.of (borelSpace G X)).singularCohomologyDualEquiv
    (k := F) m) hab
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    TopCat.singularCohomologyDualEquiv_singularCohomologyMap] at hdual
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  exact congrArg (fun f : Module.Dual F _ ↦ f w) hdual

variable (p : ℕ) [Fact p.Prime]

/-- If the homotopy groups of `X` vanish below `n`, then `n + 1 ≤ i_G(X)`. -/
theorem le_volovikovIndex_of_isConnBelow {n : ℕ} (hconn : TopologicalSpace.IsConnBelow n X) :
    ((n + 1 : ℕ) : ℕ∞) ≤ volovikovIndex p G X :=
  le_volovikovIndex_iff.mpr fun _ hm =>
    injective_borelBaseProj_of_isConnBelow hconn (Nat.lt_succ_iff.mp hm) (ZMod p)

/-- `1 ≤ i_G(X)` for nonempty `X`: `π^*` is injective in degree `0`. -/
theorem one_le_volovikovIndex [Nonempty X] : 1 ≤ volovikovIndex p G X := by
  simpa using le_volovikovIndex_of_isConnBelow (G := G) (X := X) p (n := 0)
    ⟨inferInstance, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- `d + 2 ≤ i_G(X)` for a `d`-connected `X`. -/
theorem le_volovikovIndex_of_isNConnected {d : ℕ} (hconn : TopologicalSpace.IsNConnected d X) :
    ((d + 2 : ℕ) : ℕ∞) ≤ volovikovIndex p G X := by
  rw [TopologicalSpace.isNConnected_iff] at hconn
  exact le_volovikovIndex_of_isConnBelow p
    ⟨hconn.1, fun x k hk ↦ hconn.2 k (Nat.lt_succ_iff.mp hk) x⟩

end Lower

/-! ### The upper bound from characters -/

section Upper

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Upper bound.** Let `G` be an elementary abelian `p`-group and `φ_j : X → ℂ` (`j ∈ ι`)
continuous functions without a common zero, `φ_j` transforming by a nontrivial character `χ_j`
(real-valued if `p = 2`). Then `i_G(X) ≤ |ι| n`, with `n = 1` for `p = 2` and `n = 2` otherwise. -/
theorem volovikovIndex_le_of_characters
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {ι : Type} [Fintype ι] (χ : ι → (G →* Multiplicative (ZMod p))) (hχ : ∀ j, χ j ≠ 1)
    (φ : ι → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : G) x, φ j (g • x) = ζ p ^ (Multiplicative.toAdd (χ j g)).val * φ j x)
    (hreal : p = 2 → ∀ j x, (φ j x).im = 0) (hno : ∀ x, ∃ j, φ j x ≠ 0) :
    volovikovIndex p G X ≤ ((Fintype.card ι * periodicityDegree p : ℕ) : ℕ∞) := by
  classical
  let n := periodicityDegree p
  obtain ⟨e, he⟩ := exists_injective_singularCup p
  let m := Fintype.card ι
  let σ := (Fintype.equivFin ι).symm
  let U : Fin m → SubMulAction G X := fun j ↦ nzSet (χ (σ j)) (φ (σ j)) (heq (σ j))
  have hUo : ∀ j, IsOpen (U j : Set X) := fun j ↦ isOpen_nzSet _ _ _ (hφ (σ j))
  have hcover : ∀ x : X, ∃ j, x ∈ U j := by
    intro x
    obtain ⟨i, hi⟩ := hno x
    refine ⟨(Fintype.equivFin ι) i, ?_⟩
    change φ (σ ((Fintype.equivFin ι) i)) x ≠ 0
    simpa [σ] using hi
  let u : Fin m → (TopCat.of (classifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod p))) (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) n :=
    fun j ↦ TopCat.singularCohomologyMap (TopCat.ofHom (χ (σ j)).classifyingSpaceMap) n e
  have hu : ∀ j, TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G (U j))) n
      (u j) = 0 := fun j ↦
    borel_nzSet_eq_zero (χ (σ j)) (φ (σ j)) (heq (σ j)) (hφ (σ j))
      (fun h2 x ↦ hreal h2 _ _) e
  have hzero := singularCohomologyMap_borelBaseProj_cupProd_eq_zero u U hUo hcover hu
  have hne : cupProd (TopCat.of (classifyingSpace G)) n m u ≠ 0 :=
    cupProd_classifyingSpace_ne_zero' u fun j ↦
      injective_singularCup_classifyingSpaceMap hcomm hexp (χ (σ j)) (hχ _) e he
  rw [show Fintype.card ι * periodicityDegree p = n * m from mul_comm _ _]
  exact volovikovIndex_le fun hinj => hne (hinj (hzero.trans (map_zero _).symm))

/-- **The exact value.** A `d`-connected `X` with functions as in
`volovikovIndex_le_of_characters` and `d + 2 = |ι| n` has `i_G(X) = d + 2`. -/
theorem volovikovIndex_eq_of_characters {d : ℕ} (hconn : TopologicalSpace.IsNConnected d X)
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {ι : Type} [Fintype ι] (χ : ι → (G →* Multiplicative (ZMod p))) (hχ : ∀ j, χ j ≠ 1)
    (φ : ι → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : G) x, φ j (g • x) = ζ p ^ (Multiplicative.toAdd (χ j g)).val * φ j x)
    (hreal : p = 2 → ∀ j x, (φ j x).im = 0) (hno : ∀ x, ∃ j, φ j x ≠ 0)
    (hd : d + 2 = Fintype.card ι * periodicityDegree p) :
    volovikovIndex p G X = ((d + 2 : ℕ) : ℕ∞) :=
  le_antisymm (hd ▸ volovikovIndex_le_of_characters hcomm hexp χ hχ φ hφ heq hreal hno)
    (le_volovikovIndex_of_isNConnected p hconn)

end Upper

/-! ### Spheres -/

section Sphere

open Examples FadellHusseini

/-- **`i_{ℤ/2}(Sⁿ) = n + 1`** for the antipodal action. -/
theorem volovikovIndex_sphere (n : ℕ) :
    volovikovIndex 2 (Multiplicative (ZMod 2)) (Sphere n) = ((n + 1 : ℕ) : ℕ∞) := by
  have hexp : ∀ g : Multiplicative (ZMod 2), g ^ 2 = 1 := by decide
  have hgen : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm ?_ ?_
  · have h := volovikovIndex_le_of_characters (p := 2) (X := Sphere n) (ι := Fin (n + 1))
      mul_comm hexp (fun _ => MonoidHom.id _) (fun _ h => hgen (DFunLike.congr_fun h _))
      (fun j x => (((x : EuclideanSpace ℝ (Fin (n + 1))).ofLp j : ℝ) : ℂ))
      (fun j => Complex.continuous_ofReal.comp ((continuous_apply j).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))
      (fun j g x => by
        rw [ζ_two, FadellHusseini.smul_sphere, TauCeti.Sphere.coe_intUnits_smul]
        change ((((toUnits g : ℤ) : ℝ) * _ : ℝ) : ℂ) = _
        rw [coe_toUnits]
        push_cast
        rfl)
      (fun _ _ x => Complex.ofReal_im _)
      (fun x => by
        by_contra! h
        have h0 : (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 :=
          WithLp.ofLp_injective 2 (funext fun j => by exact_mod_cast h j)
        have h1 := x.2
        rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at h1
        exact zero_ne_one h1)
    simpa [Volovikov.periodicityDegree] using h
  · cases n with
    | zero => simpa using one_le_volovikovIndex (G := Multiplicative (ZMod 2)) (X := Sphere 0) 2
    | succ d => exact le_volovikovIndex_of_isNConnected 2 (TopologicalSpace.isNConnected_sphere d)

end Sphere

end TopComb.Volovikov
