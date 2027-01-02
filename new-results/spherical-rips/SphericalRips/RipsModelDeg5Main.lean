import SphericalRips.RipsModelDeg5Disk
import SphericalRips.RipsModelHomW

/-!
# The degree of the triangle map `A → M₅` on `H₃`

Let `T` be a space with an action of the rotations `K ≅ SO(2)` about the pole and with the integral
homology of `S³`, let `t₀ ∈ T` be fixed by `C₃`, and let `M = SO(3) ×_K T`. Suppose that `M` is
obtained from a closed subset `Q` by attaching the disk bundle `SO(3) ×_H (P, ∂P)` of a
two-dimensional disk `P` and a finite subgroup `H ⊆ SO(3)` of odd order `d`, that the triangle map
`A → M` of `t₀` has values in `Q` and induces `H₃(A) ≅ H₃(Q)`, and that `H₂(Q) = 0`. Then the
triangle map is multiplication by an integer `n` with `n ∣ 2d` and `n ≡ 2 (mod 4)` on
`H₃(A) ≅ ℤ`, with respect to a generator of `H₃(M) ≅ ℤ`
(`SphericalRips.ModelDeg5.hdeg_of_attach`). Consequently `H₃(W) ≅ ℤ ⊕ ℤ/2` for the model
`W = M ∪^h_A Q₃` (`SphericalRips.ModelDeg5.Wpmodels_five_of_attach`).

This is the pentagonal scale of the manuscript (proof of Proposition `prop:Wpmodels`):
`T = T₅`, `Q = M⁰₅ ≃ A`, `H = C₅` and `P = P°₅`, where the Thom isomorphism gives `n = ±10`.

The proof reads the exact sequence `H₃(Q) → H₃(M) → H₃(M, Q) → H₂(Q) = 0`: the relative group is
`ℤ/n`, and by excision it is `H₃(SO(3) ×_H (P, ∂P))`, which is killed by `2d` and not by `d`
(`SphericalRips.ModelDeg5.attach_three`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti Topology

namespace SphericalRips.ModelDeg5

open SphericalRips.AttHom
open SphericalRips.ModelHom hiding Rz

/-- An integer dividing `2d` but not `d`, for odd `d`, is `2` modulo `4`. -/
theorem emod_four_of_dvd {n d : ℤ} (hd : Odd d) (h2 : n ∣ 2 * d) (h1 : ¬ n ∣ d) :
    n % 4 = 2 := by
  obtain ⟨c, hc⟩ := h2
  have hn : n % 2 = 0 := by
    by_contra hn
    have hn1 : n % 2 = 1 := by omega
    have hc2 : c % 2 = 0 := by
      have h2 : (n * c) % 2 = 0 := by rw [← hc]; omega
      have h3 : (n % 2) * (c % 2) % 2 = 0 := by rw [← Int.mul_emod]; exact h2
      rw [hn1, one_mul] at h3
      omega
    obtain ⟨e, rfl⟩ : 2 ∣ c := Int.dvd_of_emod_eq_zero hc2
    exact h1 ⟨e, by linarith⟩
  obtain ⟨m, rfl⟩ : 2 ∣ n := Int.dvd_of_emod_eq_zero hn
  have hdm : d = m * c := by linarith
  have hm : Odd m := (Int.odd_mul.1 (hdm ▸ hd)).1
  obtain ⟨k, rfl⟩ := hm
  omega

variable {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T]
  (t₀ : T) (h₀ : ∀ c ∈ C3, c • t₀ = t₀)

/-- The triangle map `A → M`, with values in a subset `Q ⊆ M` containing its image. -/
def triangleMapTo (Q : Set (Bun T)) (hQ : ∀ a, triangleMap t₀ h₀ a ∈ Q) : C(Amark, Q) :=
  ⟨fun a ↦ ⟨triangleMap t₀ h₀ a, hQ a⟩, (triangleMap t₀ h₀).continuous.subtype_mk _⟩

/-- A generator of `H₃(M) ≅ ℤ`, for `T` with the homology of `S³`. -/
theorem exists_gen_three (hT3 : HasSphereHomology T 3) :
    ∃ gM : HS (TopCat.of (Bun T)) 3, (∀ y, ∃ c : ℤ, c • gM = y) ∧ ∀ c : ℤ, c • gM = 0 → c = 0 := by
  have : IsIso (hs (TopCat.ofHom (Bun.fibMap (T := T) 1)) 3) := Bun.isIso_fibMap hT3 le_rfl 1
  let eM : HS (TopCat.of (Bun T)) 3 ≃+ ℤ :=
    (asIso (hs (TopCat.ofHom (Bun.fibMap (T := T) 1)) 3)).toLinearEquiv.symm.toAddEquiv.trans
      (Classical.choice hT3.top).toLinearEquiv.toAddEquiv
  refine ⟨eM.symm 1, fun y ↦ ⟨eM y, eM.injective ?_⟩, fun c hc ↦ ?_⟩
  · rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  · have := congrArg eM hc
    rwa [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one, map_zero] at this

variable {t₀ h₀}

/-- **The degree of the triangle map `A → M` on `H₃`.** Let `T` have the homology of `S³`, and let
`M = SO(3) ×_K T` be obtained from a closed subset `Q` by attaching the disk bundle
`SO(3) ×_H (P, ∂P)` of a two-dimensional disk `P` and a finite subgroup `H ⊆ SO(3)` of odd order
`d`. If the triangle map `A → M` has values in `Q`, induces an isomorphism `H₃(A) ≅ H₃(Q)`, and
`H₂(Q) = 0`, then it is multiplication by an integer `n` dividing `2d` with `n ≡ 2 (mod 4)` on
`H₃(A) ≅ ℤ`, with respect to a generator of `H₃(M) ≅ ℤ`.

In the manuscript (proof of Proposition `prop:Wpmodels`) `Q = M⁰₅ ≃ A`, `H = C₅` and `P = P°₅`,
and `n = ±10`. -/
theorem hdeg_of_attach (hT3 : HasSphereHomology T 3) {Q : Set (Bun T)}
    (hQ : ∀ a, triangleMap t₀ h₀ a ∈ Q)
    (hQ3 : IsIso (hs (TopCat.ofHom (triangleMapTo t₀ h₀ Q hQ)) 3))
    (hQ2 : IsZero (HS (TopCat.of Q) 2))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = 2) {μ : F → ℝ} (hμ : IsDiskGauge μ) (H : Subgroup SO3) [Finite H]
    (hodd : Odd (Nat.card H)) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
    {Φ : _root_.TopCat.of (AttDisk H ρ hρ) ⟶ TopCat.of (Bun T)}
    (hA : IsAttachment (attSphere H ρ hρ) Q Φ) :
    ∃ gM : HS (TopCat.of (Bun T)) 3, (∀ y, ∃ c : ℤ, c • gM = y) ∧
      ∃ n : ℤ, n ∣ 2 * Nat.card H ∧ n % 4 = 2 ∧
        (hs (TopCat.ofHom (triangleMap t₀ h₀)) 3).hom genA = n • gM := by
  obtain ⟨gM, hgM, hgM0⟩ := exists_gen_three hT3
  obtain ⟨n, hn⟩ := hgM ((hs (TopCat.ofHom (triangleMap t₀ h₀)) 3).hom genA)
  refine ⟨gM, hgM, n, ?_⟩
  let P : TopPair.{0} := TopPair.ofSubset (X := TopCat.of (Bun T)) Q
  -- the maps of the long exact sequence of `(M, Q)`
  let i : HS (TopCat.of Q) 3 ⟶ HS (TopCat.of (Bun T)) 3 :=
    SSet.homologyMap (TopCat.toSSet.map P.map) Rz 3
  let j : HS (TopCat.of (Bun T)) 3 ⟶ Hr P 3 := P.singularHomologyπ Rz 3
  have hfac : hs (TopCat.ofHom (triangleMapTo t₀ h₀ Q hQ)) 3 ≫ i =
      hs (TopCat.ofHom (triangleMap t₀ h₀)) 3 := by
    change hs _ 3 ≫ hs (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) 3 = _
    rw [hs_comp]
    rfl
  -- `j` is onto, since `H₂(Q) = 0`
  have hj : Function.Surjective j := by
    have he := (P.singularHomology_exact_relative Rz 3 2).epi_f (hQ2.eq_of_tgt _ _)
    exact (ModuleCat.epi_iff_surjective _).1 he
  -- the kernel of `j` is the image of `i`
  have hker : ∀ y, j y = 0 → ∃ c : ℤ, c • (n • gM) = y := by
    intro y hy
    have hex := P.singularHomology_exact_space Rz 3
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
    obtain ⟨z, rfl⟩ := hex hy
    have : Epi (hs (TopCat.ofHom (triangleMapTo t₀ h₀ Q hQ)) 3) := inferInstance
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 this z
    obtain ⟨c, rfl⟩ := eq_zsmul_genA a
    refine ⟨c, ?_⟩
    rw [hn, ← map_zsmul, ← hfac]
    rfl
  -- `n • gM` dies in the relative group
  have hjn : ∀ c : ℤ, j (c • (n • gM)) = 0 := by
    intro c
    rw [hn, ← map_zsmul, ← hfac]
    have h0 := P.homologyMap_comp_singularHomologyπ Rz 3
    change (hs (TopCat.ofHom (triangleMapTo t₀ h₀ Q hQ)) 3 ≫ i ≫ j) _ = 0
    rw [show i ≫ j = 0 from h0]
    simp
  obtain ⟨h2d, y, hy⟩ :=
    attach_three hμ H ρ hρ hF hodd (Y := TopCat.of (Bun T)) (Q := Q) (Φ := Φ) hA
  set d := Nat.card H
  -- `2d • gM` lies in the kernel of `j`, so `n` divides `2d`
  have hdvd : n ∣ 2 * (d : ℤ) := by
    have : j (((2 * d : ℕ) : ℤ) • gM) = 0 := by
      rw [map_zsmul, natCast_zsmul, h2d]
    obtain ⟨c, hc⟩ := hker _ this
    refine ⟨c, ?_⟩
    have := hgM0 (((2 * d : ℕ) : ℤ) - c * n) (by rw [sub_zsmul, mul_zsmul, hc, add_neg_cancel])
    push_cast at this
    linarith
  refine ⟨hdvd, emod_four_of_dvd ((Int.odd_natCast d).2 hodd) hdvd ?_, hn.symm⟩
  -- if `n` divided `d`, then `d` would kill the relative group
  rintro ⟨k, hk⟩
  apply hy
  obtain ⟨x, rfl⟩ := hj y
  obtain ⟨c, rfl⟩ := hgM x
  rw [← natCast_zsmul, ← map_zsmul, smul_smul, hk, show n * k * c = (k * c) * n by ring,
    mul_zsmul]
  exact hjn _

/-- **`prop:Wpmodels` for `p = 5` from the attachment of the pentagonal disk bundle**: the model
`W = M ∪^h_A Q₃` has `H₃(W) ≅ ℤ ⊕ ℤ/2`, `H₄(W) = 0`, `H₅(W) ≅ ℤ` and `H_k(W) = 0` for `k ≥ 6`,
under the hypotheses of `SphericalRips.ModelDeg5.hdeg_of_attach`. -/
theorem Wpmodels_five_of_attach (hT3 : HasSphereHomology T 3) {Q : Set (Bun T)}
    (hQ : ∀ a, triangleMap t₀ h₀ a ∈ Q)
    (hQ3 : IsIso (hs (TopCat.ofHom (triangleMapTo t₀ h₀ Q hQ)) 3))
    (hQ2 : IsZero (HS (TopCat.of Q) 2))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = 2) {μ : F → ℝ} (hμ : IsDiskGauge μ) (H : Subgroup SO3) [Finite H]
    (hodd : Odd (Nat.card H)) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
    {Φ : _root_.TopCat.of (AttDisk H ρ hρ) ⟶ TopCat.of (Bun T)}
    (hA : IsAttachment (attSphere H ρ hρ) Q Φ) :
    Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 3 ≃+ ℤ × ZMod 2) ∧
      IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) 4) ∧
      Nonempty (HS (TopCat.of (Wmodel T t₀ h₀)) 5 ≅ ModelHom.Rz) ∧
      ∀ k, 6 ≤ k → IsZero (HS (TopCat.of (Wmodel T t₀ h₀)) k) := by
  obtain ⟨gM, hgM, n, -, hn, hdeg⟩ :=
    hdeg_of_attach hT3 hQ hQ3 hQ2 hF hμ H hodd ρ hρ hA
  exact Wpmodels_five t₀ h₀ hT3 hgM hn hdeg

end SphericalRips.ModelDeg5
