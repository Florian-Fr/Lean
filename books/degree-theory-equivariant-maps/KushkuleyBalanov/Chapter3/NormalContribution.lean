module

public import KushkuleyBalanov.Chapter3.NormalIndex
public import KushkuleyBalanov.Chapter3.RegularIndex
public import TopComb.Index.EquivHopf.ConeIndex

/-!
# Chapter 3. The contribution of the fixed cylinder

The normal sphere map is independent of the fixed zero. Its degree therefore
factors out of the sum of the ambient indices at any finite family of fixed
zeros. Orientations on the chart are pulled back from the ambient spaces.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule Module TauCeti TopComb.EquivHopf
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

local notation "P" => sphereFixedSpace ρ
local notation "Q" => sphereFixedSpace μ
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1
local notation "D" => sphere (0 : ↥Pᗮ) 1
local notation "T" => sphere (0 : ↥Qᗮ) 1

attribute [local instance] prodModel

variable {m k : ℕ} [Fact (finrank ℝ (sphereFixedSpace ρ) = m + 1)]
  [ht : Fact (finrank ℝ ↥(sphereFixedSpace ρ)ᗮ = k + 1 + 1)]
  [hb' : Fact (finrank ℝ ↥(sphereFixedSpace μ)ᗮ = k + 1 + 1)]
  [ChartedSpace ((EuclideanSpace ℝ (Fin m) × ℝ) × ↥(sphereFixedSpace ρ)ᗮ)
    (sphere (0 : E) 1 × ℝ)]
  [ChartedSpace (sphereFixedSpace μ × ↥(sphereFixedSpace μ)ᗮ) V]

local notation "L" => EuclideanSpace ℝ (Fin m) × ℝ
local notation "d" => finrank ℝ Q

omit ht hb' in
/-- The ambient and fixed indices differ by a common cone index. This form
also applies in normal ranks zero and one. -/
theorem HasNormalGerms.coneContribution {r : ℕ}
    {f : C(B × I, Q)} {hb : ∀ p, ‖f p‖ ≤ 1} {F : C(S × I, V)}
    (hg : HasNormalGerms ρ μ f hb F)
    (hr : RegularCylinderOff (EuclideanSpace ℝ (Fin m)) ∅ f)
    (hends : ∀ x, f (x, 0) ≠ 0 ∧ f (x, 1) ≠ 0) (hne : ∃ x, f x = 0)
    (hs : m + 1 = d) (ht : finrank ℝ ↥Pᗮ = r) (hb' : finrank ℝ ↥Qᗮ = r)
    (s : HomologicalOrientation (B × ℝ) L d) (t : HomologicalOrientation ↥Pᗮ ↥Pᗮ r)
    (a : HomologicalOrientation Q Q d) (b : HomologicalOrientation ↥Qᗮ ↥Qᗮ r)
    (O : HomologicalOrientation (S × ℝ) (L × ↥Pᗮ) (d + r))
    (Z : HomologicalOrientation V (Q × ↥Qᗮ) (d + r))
    (hw : ∀ y, CupOriented rfl (s y) (t 0)
      ((O.comap (isOpenEmbedding_openCylinderChart ρ)) (y, 0)))
    (hz : CupOriented rfl (a 0) (b 0)
      ((Z.comap (splitNormalTarget μ).symm.toHomeomorph.isOpenEmbedding) (0, 0))) :
    let i := fun x : B × I => O.localIndex Z (F.comp (cylinderClamp S))
      (cylinderIncl S (fixedSphereIncl ρ x.1, x.2))
    let j := fun x : B × I => s.localIndex a (f.comp (cylinderClamp B)) (cylinderIncl B x)
    ∃ u : C(D, T),
      (∀ (g : G) (x y : D), ρ g x.val.val = y.val.val → μ g (u x).val.val = (u y).val.val) ∧
      let α := t.localIndex b (normalCone u) 0
      (∀ x, f x = 0 → (j x = 1 ∨ j x = -1) ∧ i x = j x * α) ∧
      ∀ A : Finset (B × I), (∀ x ∈ A, f x = 0) → ∑ x ∈ A, i x = (∑ x ∈ A, j x) * α := by
  intro i j
  obtain ⟨u, hu, hug⟩ := hg hne
  refine ⟨u, hu, ?_⟩
  intro α
  have hi (x : B × I) (hx : f x = 0) : i x = j x * α := by
    dsimp only [i, j, α]
    rw [← splitCylinder_localIndex_comap ρ μ O Z rfl hb' F x,
      splitCylinder_localIndex ρ μ s t a b _ _ hs ht rfl hb' u x hx (hug x hx) (hw _) hz]
  constructor
  · rintro ⟨x, τ⟩ hx
    refine ⟨hr.localIndex (by rwa [finrank_euclideanSpace_fin]) s a
      (Set.notMem_empty _) hx ?_ ?_, hi _ hx⟩
    · intro he
      rw [show τ = 0 from he] at hx
      exact (hends x).1 hx
    · intro he
      rw [show τ = 1 from he] at hx
      exact (hends x).2 hx
  · intro A hA
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => hi x (hA x hx)

local notation "r" => k + 1 + 1

/-- With compatible orientations each fixed zero contributes its sign on
the fixed cylinder times the common degree on the normal sphere. -/
theorem HasNormalGerms.fixedContribution
    {f : C(B × I, Q)} {hb : ∀ p, ‖f p‖ ≤ 1} {F : C(S × I, V)}
    (hg : HasNormalGerms ρ μ f hb F)
    (hr : RegularCylinderOff (EuclideanSpace ℝ (Fin m)) ∅ f)
    (hends : ∀ x, f (x, 0) ≠ 0 ∧ f (x, 1) ≠ 0) (hne : ∃ x, f x = 0)
    (hs : m + 1 = d)
    (s : HomologicalOrientation (B × ℝ) L d) (t : HomologicalOrientation ↥Pᗮ ↥Pᗮ r)
    (a : HomologicalOrientation Q Q d) (b : HomologicalOrientation ↥Qᗮ ↥Qᗮ r)
    (O : HomologicalOrientation (S × ℝ) (L × ↥Pᗮ) (d + r))
    (Z : HomologicalOrientation V (Q × ↥Qᗮ) (d + r))
    (hw : ∀ y, CupOriented rfl (s y) (t 0)
      ((O.comap (isOpenEmbedding_openCylinderChart ρ)) (y, 0)))
    (hz : CupOriented rfl (a 0) (b 0)
      ((Z.comap (splitNormalTarget μ).symm.toHomeomorph.isOpenEmbedding) (0, 0))) :
    let i := fun x : B × I => O.localIndex Z (F.comp (cylinderClamp S))
      (cylinderIncl S (fixedSphereIncl ρ x.1, x.2))
    let j := fun x : B × I => s.localIndex a (f.comp (cylinderClamp B)) (cylinderIncl B x)
    ∃ u : C(D, T),
      (∀ (g : G) (x y : D), ρ g x.val.val = y.val.val → μ g (u x).val.val = (u y).val.val) ∧
      let α := (sphereBoundaryOrientation t).degree (sphereBoundaryOrientation b)
        finrank_euclideanSpace_fin u
      (∀ x, f x = 0 → (j x = 1 ∨ j x = -1) ∧ i x = j x * α) ∧
      ∀ A : Finset (B × I), (∀ x ∈ A, f x = 0) → ∑ x ∈ A, i x = (∑ x ∈ A, j x) * α := by
  obtain ⟨u, hu, h⟩ := HasNormalGerms.coneContribution ρ μ hg hr hends hne hs
    ht.out hb'.out s t a b O Z hw hz
  refine ⟨u, hu, ?_⟩
  simpa only [localIndex_normalCone] using h

end KushkuleyBalanov
