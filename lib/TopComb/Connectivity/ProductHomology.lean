module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.Monoidal.Tor
public import TopComb.Connectivity.Bridge

/-!
# The homology of a product of highly connected spaces

Let `X` be `IsConnBelow a` and `Y` be `IsConnBelow b` (`conn X ≥ a - 1`, `conn Y ≥ b - 1`), with
points `x₀ ∈ X` and `y₀ ∈ Y`. In degrees `1 ≤ m ≤ a + b - 1` the integral homology of `X × Y` is
the sum of those of the two factors, embedded through `x ↦ (x, y₀)` and `y ↦ (x₀, y)`:
`TopComb.singularHomology_map_prod_add` says that the maps `(x, y) ↦ (x, y₀)` and
`(x, y) ↦ (x₀, y)` induce endomorphisms of `Hₘ(X × Y)` with sum the identity.

The proof is the Künneth theorem (`TopCat.singularHomologyKunnethUnitShortComplex_shortExact`):
in this range every `Tor₁` term vanishes, so the Künneth map is onto, and its summands
`Hₚ(X) ⊗ H_q(Y)` with `p, q ≥ 1` vanish. On `Hₘ(X) ⊗ H₀(Y)` the first map acts as the identity
when `Y` is path-connected (if not, `Hₘ(X) = 0`), and the second as zero, since a constant map
factors through a point; symmetrically on `H₀(X) ⊗ Hₘ(Y)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology TopologicalSpace

namespace TopComb

/-- The integral singular homology functor in degree `n`, with coefficients `𝟙_ (ModuleCat ℤ)`. -/
abbrev singH (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ (ModuleCat.{0} ℤ))

theorem isZero_singH_of_isConnBelow {X : Type} [TopologicalSpace X] {a p : ℕ}
    (hX : IsConnBelow a X) (hp₁ : 1 ≤ p) (hp : p < a) : IsZero ((singH p).obj (TopCat.of X)) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  exact IsConnBelow.isZero_homology hX hp₁ (by omega)

/-- A constant map induces zero on homology in positive degrees. -/
theorem singH_map_const_eq_zero (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    (y : Y) {p : ℕ} (hp : p ≠ 0) :
    (singH p).map (TopCat.ofHom (ContinuousMap.const X y) : TopCat.of X ⟶ TopCat.of Y) = 0 := by
  let pt : TopCat.{0} := TopCat.of PUnit
  have hpt : IsZero ((singH p).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ p _ pt hp
  have : (TopCat.ofHom (ContinuousMap.const X y) : TopCat.of X ⟶ TopCat.of Y) =
      TopCat.ofHom (ContinuousMap.const X PUnit.unit) ≫
        TopCat.ofHom (ContinuousMap.const pt y) := rfl
  rw [this, Functor.map_comp, hpt.eq_of_src ((singH p).map _) 0, comp_zero]

theorem isZero_tensor_of_left {A : ModuleCat.{0} ℤ} (hA : IsZero A) (B : ModuleCat.{0} ℤ) :
    IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hA.eq_of_src (𝟙 _) 0,
    MonoidalPreadditive.zero_whiskerRight]

theorem isZero_tensor_of_right (A : ModuleCat.{0} ℤ) {B : ModuleCat.{0} ℤ} (hB : IsZero B) :
    IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hB.eq_of_src (𝟙 _) 0,
    MonoidalPreadditive.whiskerLeft_zero]

instance projective_singH_zero (X : TopCat.{0}) : Projective ((singH 0).obj X) :=
  Projective.of_iso (X.singularHomology₀Iso _).symm inferInstance

/-- `Tor₁(H₀(X), N) = 0`: zeroth homology is free, hence flat. -/
theorem isZero_tor_singH_zero (X : TopCat.{0}) (N : ModuleCat.{0} ℤ) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj ((singH 0).obj X)).obj N) := by
  let H₀ := (singH 0).obj X
  have : Module.Projective ℤ H₀ := (IsProjective.iff_projective H₀).2 inferInstance
  have : ((tensoringLeft (ModuleCat.{0} ℤ)).obj H₀).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦
      Module.Flat.lTensor_shortComplex_exact H₀ S hS
  exact Functor.isZero_leftDerived_succ _ _ 0

theorem isZero_tor_of_left {M : ModuleCat.{0} ℤ} (hM : IsZero M) (N : ModuleCat.{0} ℤ) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj N) := by
  rw [IsZero.iff_id_eq_zero, ← one_smul ℕ (𝟙 _)]
  exact nsmul_id_Tor_eq_zero (by rw [one_smul]; exact hM.eq_of_src _ _) N 1

theorem isZero_tor_of_right (M : ModuleCat.{0} ℤ) {N : ModuleCat.{0} ℤ} (hN : IsZero N) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj N) :=
  have : Projective N := Projective.of_iso hN.isoZero.symm inferInstance
  isZero_Tor_succ_of_projective _ M N 0

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The homology of a product in low degrees.** If `X` is `IsConnBelow a` and `Y` is
`IsConnBelow b`, then in degrees `1 ≤ k + 1 ≤ a + b - 1` the self-maps `(x, y) ↦ (x, y₀)` and
`(x, y) ↦ (x₀, y)` of `X × Y` induce maps on `H_{k+1}(X × Y)` whose sum is the identity. -/
theorem singularHomology_map_prod_add {a b k : ℕ} (hX : IsConnBelow a X) (hY : IsConnBelow b Y)
    (x₀ : X) (y₀ : Y) (hk : k + 2 ≤ a + b) :
    (singH (k + 1)).map (𝟙 (TopCat.of X) ⊗ₘ TopCat.ofHom (ContinuousMap.const Y y₀)) +
      (singH (k + 1)).map (TopCat.ofHom (ContinuousMap.const X x₀) ⊗ₘ 𝟙 (TopCat.of Y)) =
      𝟙 _ := by
  set S := TopCat.singularHomologyKunnethUnitShortComplex ℤ (TopCat.of X) (TopCat.of Y) k
  have hS := TopCat.singularHomologyKunnethUnitShortComplex_shortExact ℤ (TopCat.of X)
    (TopCat.of Y) k
  -- Every `Tor₁` term of the Künneth sequence vanishes.
  have hX₃ : IsZero S.X₃ := by
    rw [IsZero.iff_id_eq_zero, ← one_smul ℕ (𝟙 S.X₃)]
    refine GradedObject.nsmul_id_mapObj_eq_zero fun j (hpq : j.1 + j.2 = k) => ?_
    obtain ⟨p, q⟩ := j
    rw [one_smul, ← IsZero.iff_id_eq_zero]
    rcases p with _ | p
    · exact isZero_tor_singH_zero _ _
    rcases q with _ | q
    · exact isZero_Tor_succ_of_projective _ _ _ 0
    by_cases hp : p + 1 < a
    · exact isZero_tor_of_left (isZero_singH_of_isConnBelow hX (by omega) hp) _
    · exact isZero_tor_of_right _ (isZero_singH_of_isConnBelow hY (by omega) (by omega))
  have hepi : Epi S.f := hS.exact.epi_f (hX₃.eq_of_tgt _ _)
  -- The sum of the two maps on the source of the Künneth map is the identity.
  have hT : GradedObject.Monoidal.tensorHom
        (fun p ↦ (singH p).map (𝟙 (TopCat.of X)))
        (fun q ↦ (singH q).map (TopCat.ofHom (ContinuousMap.const Y y₀))) (k + 1) +
      GradedObject.Monoidal.tensorHom
        (fun p ↦ (singH p).map (TopCat.ofHom (ContinuousMap.const X x₀)))
        (fun q ↦ (singH q).map (𝟙 (TopCat.of Y))) (k + 1) = 𝟙 _ := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h => ?_
    rw [Preadditive.comp_add, GradedObject.Monoidal.ι_tensorHom,
      GradedObject.Monoidal.ι_tensorHom, Category.comp_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rcases p with _ | p
    · -- the summand `H₀(X) ⊗ H_{k+1}(Y)`
      obtain rfl : q = k + 1 := by omega
      rw [singH_map_const_eq_zero Y y₀ (p := k + 1) (by omega),
        MonoidalCategory.id_tensorHom, MonoidalPreadditive.whiskerLeft_zero, zero_comp, zero_add]
      by_cases ha : 1 ≤ a
      · have : PathConnectedSpace X := ((isConnBelow_one_iff X).1 (hX.mono ha)).2
        rw [TauCeti.singularHomology₀_map_eq_id_of_pathConnectedSpace,
          MonoidalCategory.id_tensorHom_id, Category.id_comp]
      · exact (isZero_tensor_of_right _
          (isZero_singH_of_isConnBelow hY (by omega) (by omega))).eq_of_src _ _
    rcases q with _ | q
    · -- the summand `H_{k+1}(X) ⊗ H₀(Y)`
      obtain rfl : p = k := by omega
      rw [singH_map_const_eq_zero X x₀ (p := p + 1) (by omega),
        MonoidalCategory.tensorHom_id, MonoidalPreadditive.zero_whiskerRight, zero_comp, add_zero]
      by_cases hb : 1 ≤ b
      · have : PathConnectedSpace Y := ((isConnBelow_one_iff Y).1 (hY.mono hb)).2
        rw [TauCeti.singularHomology₀_map_eq_id_of_pathConnectedSpace,
          MonoidalCategory.id_tensorHom_id, Category.id_comp]
      · exact (isZero_tensor_of_left
          (isZero_singH_of_isConnBelow hX (by omega) (by omega)) _).eq_of_src _ _
    · -- the summands `Hₚ(X) ⊗ H_q(Y)` with `p, q ≥ 1` vanish
      by_cases hp : p + 1 < a
      · exact (isZero_tensor_of_left (isZero_singH_of_isConnBelow hX (by omega) hp)
          _).eq_of_src _ _
      · exact (isZero_tensor_of_right _
          (isZero_singH_of_isConnBelow hY (by omega) (by omega))).eq_of_src _ _
  rw [← cancel_epi S.f, Category.comp_id, Preadditive.comp_add]
  simp only [S, Category.assoc]
  erw [← NatTrans.naturality, ← NatTrans.naturality]
  rw [← TopCat.singularHomologyKunneth_naturality_assoc,
    ← TopCat.singularHomologyKunneth_naturality_assoc, ← Preadditive.add_comp]
  erw [hT]
  rw [Category.id_comp]

end TopComb
