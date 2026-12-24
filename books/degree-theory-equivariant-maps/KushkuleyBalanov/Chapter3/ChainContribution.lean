module

public import KushkuleyBalanov.Chapter3.NormalContribution
public import KushkuleyBalanov.Chapter3.QuotientSphere
public import TopComb.Index.EquivHopf.IndexModel

/-!
# Chapter 3. Successive normal factors for a chain of stabilizers

Read the intermediate cylinder orientation first in the normal chart at the
full fixed set and then in the sphere model at the middle subgroup. Changing
model spaces preserves the local classes. The index at each full fixed zero
is its fixed sign times the two cone indices, common to all those zeros.
-/

@[expose] public section

noncomputable section

open Metric Set Module Submodule Filter Topology TauCeti TopComb.EquivHopf
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

attribute [local instance] prodModel

variable {G : Type*} [Group G] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

section Lift

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1

variable {m p q : ℕ} [Fact (finrank ℝ (sphereFixedSpace ρ) = m + 1)]

local notation "L" => EuclideanSpace ℝ (Fin m) × ℝ

/-- Read the fixed-cylinder index in any model of the given dimension,
including a product model arising from a preceding normal splitting. The
fixed zero need not be regular. -/
theorem HasNormalGerms.liftIndex
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [ChartedSpace X (B × ℝ)] [ChartedSpace Y Q]
    [ChartedSpace (L × ↥Pᗮ) (S × ℝ)] [ChartedSpace (Q × ↥Qᗮ) V]
    {f : C(B × I, Q)} {hb : ∀ x, ‖f x‖ ≤ 1} {F : C(S × I, V)}
    (hg : HasNormalGerms ρ μ f hb F) (hne : ∃ x, f x = 0)
    (hx : finrank ℝ X = p) (hy : finrank ℝ Y = p) (hs : m + 1 = p) (ha : finrank ℝ Q = p)
    (ht : finrank ℝ ↥Pᗮ = q) (hv : finrank ℝ ↥Qᗮ = q)
    (s : HomologicalOrientation (B × ℝ) X p) (a : HomologicalOrientation Q Y p)
    (t : HomologicalOrientation ↥Pᗮ ↥Pᗮ q) (b : HomologicalOrientation ↥Qᗮ ↥Qᗮ q)
    (O : HomologicalOrientation (S × ℝ) (L × ↥Pᗮ) (p + q))
    (Z : HomologicalOrientation V (Q × ↥Qᗮ) (p + q))
    (hw : ∀ y, CupOriented rfl (s y) (t 0)
      ((O.comap (isOpenEmbedding_openCylinderChart ρ)) (y, 0)))
    (hz : CupOriented rfl (a 0) (b 0)
      ((Z.comap (splitNormalTarget μ).symm.toHomeomorph.isOpenEmbedding) (0, 0))) :
    ∃ u : C(sphere (0 : ↥Pᗮ) 1, sphere (0 : ↥Qᗮ) 1),
      (∀ g x y, ρ g x.val.val = y.val.val → μ g (u x).val.val = (u y).val.val) ∧
      ∀ x : B × I, f x = 0 →
        O.localIndex Z (F.comp (cylinderClamp S)) (cylinderIncl S (fixedSphereIncl ρ x.1, x.2)) =
          s.localIndex a (f.comp (cylinderClamp B)) (cylinderIncl B x) *
            t.localIndex b (normalCone u) 0 := by
  obtain ⟨u, hu, hgerm⟩ := hg hne
  refine ⟨u, hu, fun x hfx => ?_⟩
  have he : finrank ℝ X = finrank ℝ L := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self, hs, hx]
  have hf := hy.trans ha.symm
  let s' := changeOrientationModel L s he
  let a' := changeOrientationModel Q a hf
  rw [← splitCylinder_localIndex_comap ρ μ O Z ha hv F x,
    splitCylinder_localIndex ρ μ s' t a' b _ _ hs ht ha hv u x hfx (hgerm x hfx) (hw _) hz]
  exact congrArg (· * _) (localIndex_changeOrientationModel s a he hf hy _ _)

end Lift

variable (H : Subgroup G) [H.Normal]

local notation "R" => ρ.comp H.subtype
local notation "W" => μ.comp H.subtype
local notation "U" => fixedQuotient ρ H
local notation "Y" => fixedQuotient μ H
local notation "P" => sphereFixedSpace R
local notation "Q" => sphereFixedSpace W
local notation "A" => sphereFixedSpace U
local notation "Z" => sphereFixedSpace Y
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1
local notation "C₀" => sphere (0 : A) 1

variable {m l : ℕ} [hp : Fact (finrank ℝ (sphereFixedSpace (ρ.comp H.subtype)) = m + 1)]
  [hd : Fact (finrank ℝ (sphereFixedSpace (fixedQuotient ρ H)) = l + 1)]

local notation "L" => EuclideanSpace ℝ (Fin l) × ℝ
local notation "M" => EuclideanSpace ℝ (Fin m) × ℝ
local notation "p" => finrank ℝ Z
local notation "r" => finrank ℝ ↥Zᗮ
local notation "q" => finrank ℝ ↥Qᗮ

/-- For a chain of three stabilizers with matching source and target ranks,
the common factor in the ambient contribution of the full fixed zeros is
the product of the two successive normal indices. The intermediate cylinder
need not be regular at these zeros. -/
theorem HasNormalGerms.chainContribution
    [ChartedSpace (L × ↥Aᗮ) (B × ℝ)] [ChartedSpace (Z × ↥Zᗮ) Q]
    [ChartedSpace (M × ↥Pᗮ) (S × ℝ)] [ChartedSpace (Q × ↥Qᗮ) V]
    {d : C(C₀ × I, Z)} {f : C(B × I, Q)} {F : C(S × I, V)}
    {hb : ∀ x, ‖d x‖ ≤ 1} {hf : ∀ x, ‖f x‖ ≤ 1}
    (h₁ : HasNormalGerms U Y d hb f) (h₂ : HasNormalGerms R W f hf F)
    (hr : RegularCylinderOff (EuclideanSpace ℝ (Fin l)) ∅ d)
    (hends : ∀ x, d (x, 0) ≠ 0 ∧ d (x, 1) ≠ 0) (hne : ∃ x, d x = 0)
    (htop : finrank ℝ A = p) (hmid : finrank ℝ P = finrank ℝ Q)
    (hamb : finrank ℝ E = finrank ℝ V)
    (s : HomologicalOrientation (C₀ × ℝ) L p) (a : HomologicalOrientation Z Z p)
    (t : HomologicalOrientation ↥Aᗮ ↥Aᗮ r) (b : HomologicalOrientation ↥Zᗮ ↥Zᗮ r)
    (s' : HomologicalOrientation (B × ℝ) (L × ↥Aᗮ) (p + r))
    (a' : HomologicalOrientation Q (Z × ↥Zᗮ) (p + r))
    (t' : HomologicalOrientation ↥Pᗮ ↥Pᗮ q) (b' : HomologicalOrientation ↥Qᗮ ↥Qᗮ q)
    (O : HomologicalOrientation (S × ℝ) (M × ↥Pᗮ) (p + r + q))
    (T : HomologicalOrientation V (Q × ↥Qᗮ) (p + r + q))
    (hi : ∀ y, CupOriented rfl (s y) (t 0)
      ((s'.comap (isOpenEmbedding_openCylinderChart U)) (y, 0)))
    (hj : CupOriented rfl (a 0) (b 0)
      ((a'.comap (splitNormalTarget Y).symm.toHomeomorph.isOpenEmbedding) (0, 0)))
    (hw : ∀ y, CupOriented rfl (s' y) (t' 0)
      ((O.comap (isOpenEmbedding_openCylinderChart R)) (y, 0)))
    (hz : CupOriented rfl (a' 0) (b' 0)
      ((T.comap (splitNormalTarget W).symm.toHomeomorph.isOpenEmbedding) (0, 0))) :
    let i := fun x : C₀ × I => O.localIndex T (F.comp (cylinderClamp S))
      (cylinderIncl S (fixedSphereIncl R (fixedSphereIncl U x.1), x.2))
    let j := fun x : C₀ × I => s.localIndex a (d.comp (cylinderClamp C₀)) (cylinderIncl C₀ x)
    ∃ (u : C(sphere (0 : ↥Aᗮ) 1, sphere (0 : ↥Zᗮ) 1))
      (v : C(sphere (0 : ↥Pᗮ) 1, sphere (0 : ↥Qᗮ) 1)),
      (∀ g x y, U g x.val.val = y.val.val → Y g (u x).val.val = (u y).val.val) ∧
      (∀ g x y, R g x.val.val = y.val.val → W g (v x).val.val = (v y).val.val) ∧
      let α := t.localIndex b (normalCone u) 0 * t'.localIndex b' (normalCone v) 0
      (∀ x, d x = 0 → (j x = 1 ∨ j x = -1) ∧ i x = j x * α) ∧
      ∀ D : Finset (C₀ × I), (∀ x ∈ D, d x = 0) → ∑ x ∈ D, i x = (∑ x ∈ D, j x) * α := by
  intro i j
  have hs : l + 1 = p := hd.out.symm.trans htop
  have ha : finrank ℝ Q = p + r := (Z).finrank_add_finrank_orthogonal.symm
  have hm : m + 1 = p + r := hp.out.symm.trans (hmid.trans ha)
  have ht : finrank ℝ ↥Aᗮ = r := by
    have h := (A).finrank_add_finrank_orthogonal
    rw [htop, hmid, ha] at h
    exact Nat.add_left_cancel h
  have hv : finrank ℝ ↥Pᗮ = q := by
    have h := (P).finrank_add_finrank_orthogonal
    rw [hmid, hamb, ← (Q).finrank_add_finrank_orthogonal] at h
    exact Nat.add_left_cancel h
  have hx : finrank ℝ (L × ↥Aᗮ) = p + r := by
    rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_self, hs, ht]
  have hy : finrank ℝ (Z × ↥Zᗮ) = p + r := finrank_prod
  have hz₁ (x : C₀ × I) (h : d x = 0) : f (fixedSphereIncl U x.1, x.2) = 0 := by
    obtain ⟨u, -, hu⟩ := h₁ hne
    rw [(hu x h).eq_of_nhds, normalModel_fixed, show d (x.1, x.2) = 0 from h]
    rfl
  obtain ⟨u, hu, hfix, -⟩ := HasNormalGerms.coneContribution U Y h₁ hr hends hne hs ht rfl
    s t a b s' a' hi hj
  obtain ⟨v, hv', houter⟩ := HasNormalGerms.liftIndex R W h₂
    ⟨_, hz₁ _ hne.choose_spec⟩ hx hy hm ha hv rfl s' a' t' b' O T hw hz
  refine ⟨u, v, hu, hv', ?_⟩
  intro α
  have hi' (x : C₀ × I) (h : d x = 0) : i x = j x * α := by
    have ho := houter _ (hz₁ x h)
    exact ho.trans ((congrArg (· * t'.localIndex b' (normalCone v) 0) (hfix x h).2).trans
      (mul_assoc _ _ _))
  refine ⟨fun x h => ⟨(hfix x h).1, hi' x h⟩, fun D hD => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x h => hi' x (hD x h)

end KushkuleyBalanov
