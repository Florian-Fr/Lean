module

public import KushkuleyBalanov.Chapter3.CylinderClamp
public import KushkuleyBalanov.Chapter3.NormalCoordinates
public import KushkuleyBalanov.Chapter3.SemifreeExtension
public import TopComb.Index.EquivHopf.NormalCone
public import TopComb.Index.EquivHopf.ProductIndex
public import TopComb.Index.EquivHopf.ScaleIndex

/-!
# Chapter 3. Local indices in fixed and normal coordinates

The product chart places the fixed cylinder first and the moving
directions second, in both source and target. Clamping time gives a
map on a manifold without boundary. At fixed zeros the coordinate
map is a positive multiple of a product in a neighbourhood.
-/

@[expose] public section

noncomputable section

open Metric Set Submodule Module Filter Topology TauCeti
open TopComb.SphereTube TopComb.EquivHopf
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

/-- Split a target vector into its fixed and moving components. -/
def splitNormalTarget : V ≃L[ℝ] Q × ↥Qᗮ :=
  ((Q).prodEquivOfIsCompl _ (Q).isCompl_orthogonal).toContinuousLinearEquiv.symm

theorem splitNormalTarget_add (x : Q) (y : ↥Qᗮ) :
    splitNormalTarget μ ((x : V) + (y : V)) = (x, y) :=
  (splitNormalTarget μ).apply_symm_apply (x, y)

/-- Product chart with the entire real line as time variable. -/
def openCylinderChart : C((B × ℝ) × ↥Pᗮ, S × ℝ) :=
  ⟨fun p => (normalChart P (p.1.1, p.2), p.1.2),
    ((normalChart P).continuous.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd⟩

theorem isOpenEmbedding_openCylinderChart : IsOpenEmbedding (openCylinderChart ρ) := by
  let e := ((Homeomorph.prodAssoc B ℝ ↥Pᗮ).trans
    ((Homeomorph.refl B).prodCongr (Homeomorph.prodComm ℝ ↥Pᗮ))).trans
      (Homeomorph.prodAssoc B ↥Pᗮ ℝ).symm
  exact ((isOpenEmbedding_normalChart P).prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding

/-- Record the ambient map in coordinates on both sides. -/
def splitCylinder (F : C(S × I, V)) : C((B × ℝ) × ↥Pᗮ, Q × ↥Qᗮ) :=
  ⟨fun p => splitNormalTarget μ (F (cylinderClamp S (openCylinderChart ρ p))),
    (splitNormalTarget μ).continuous.comp (F.continuous.comp
      ((cylinderClamp S).continuous.comp (openCylinderChart ρ).continuous))⟩

theorem splitCylinder_apply (F : C(S × I, V)) (p : (B × ℝ) × ↥Pᗮ) :
    splitCylinder ρ μ F p =
      splitNormalTarget μ (F (normalCylinderChart ρ (cylinderClamp B p.1, p.2))) := rfl

variable {f : C(sphere (0 : sphereFixedSpace ρ) 1 × I, sphereFixedSpace μ)}
  {hb : ∀ p, ‖f p‖ ≤ 1} {F : C(sphere (0 : E) 1 × I, V)}

/-- A single positive factor suffices for both components of the model. -/
theorem splitCylinder_germ (u : C(D, T)) (x : B × I)
    (hg : F =ᶠ[𝓝 (fixedSphereIncl ρ x.1, x.2)] normalModel ρ μ f hb u) :
    ∀ᶠ p in 𝓝 (cylinderIncl B x, (0 : ↥Pᗮ)),
      ∃ r : ℝ, 0 < r ∧ splitCylinder ρ μ F p =
        r • (f (cylinderClamp B p.1), sphereCone (fun z => (u z).val) p.2) := by
  let k : (B × ℝ) × ↥Pᗮ → (B × I) × ↥Pᗮ := Prod.map (cylinderClamp B) id
  have hk : Continuous k := (cylinderClamp B).continuous.prodMap continuous_id
  have he : k (cylinderIncl B x, 0) = (x, 0) := Prod.ext (cylinderClamp_incl B x) rfl
  have h := (normalModel_germ ρ μ f hb u x.1 x.2 hg).comp_tendsto (hk.tendsto' _ _ he)
  filter_upwards [h] with p hp
  refine ⟨_, inv_pos.mpr (normalCylinderScale_pos ρ (k p)), ?_⟩
  rw [splitCylinder_apply]
  exact (congrArg (splitNormalTarget μ) hp).trans (by
    dsimp only [Function.comp_apply]
    rw [map_smul, splitNormalTarget_add]
    rfl)

attribute [local instance] prodModel

variable {m p q : ℕ} [Fact (finrank ℝ (sphereFixedSpace ρ) = m + 1)]

local notation "L" => EuclideanSpace ℝ (Fin m) × ℝ

/-- In the fixed-cylinder chart the local index factors into the
tangential index and the index of the homogeneous normal map. The chart
orientations use the same order in source and target. -/
theorem splitCylinder_localIndex
    (s : HomologicalOrientation (B × ℝ) L p)
    (t : HomologicalOrientation ↥Pᗮ ↥Pᗮ q)
    (a : HomologicalOrientation Q Q p)
    (b : HomologicalOrientation ↥Qᗮ ↥Qᗮ q)
    (w : HomologicalOrientation ((B × ℝ) × ↥Pᗮ) (L × ↥Pᗮ) (p + q))
    (z : HomologicalOrientation (Q × ↥Qᗮ) (Q × ↥Qᗮ) (p + q))
    (hs : m + 1 = p) (ht : finrank ℝ ↥Pᗮ = q) (ha : finrank ℝ Q = p)
    (hb' : finrank ℝ ↥Qᗮ = q)
    (u : C(D, T)) (x : B × I) (hx : f x = 0)
    (hg : F =ᶠ[𝓝 (fixedSphereIncl ρ x.1, x.2)] normalModel ρ μ f hb u)
    (hw : CupOriented rfl (s (cylinderIncl B x)) (t 0) (w (cylinderIncl B x, 0)))
    (hz : CupOriented rfl (a 0) (b 0) (z (0, 0))) :
    w.localIndex z (splitCylinder ρ μ F) (cylinderIncl B x, 0) =
      s.localIndex a (f.comp (cylinderClamp B)) (cylinderIncl B x) *
        t.localIndex b (normalCone u) 0 := by
  have hs' : finrank ℝ L = p := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self, hs]
  have hw' : finrank ℝ (L × ↥Pᗮ) = p + q := by rw [finrank_prod, hs', ht]
  have hz' : finrank ℝ (Q × ↥Qᗮ) = p + q := by rw [finrank_prod, ha, hb']
  have hf : f.comp (cylinderClamp B) (cylinderIncl B x) = 0 := by
    rw [ContinuousMap.comp_apply, cylinderClamp_incl, hx]
  have hzero : ((f.comp (cylinderClamp B)).prodMap (normalCone u)) (cylinderIncl B x, 0) = 0 :=
    Prod.ext hf (normalCone_zero u)
  refine (localIndex_eq_of_eventually_pos_smul w z hw' hz' _ _ _ hzero
    (splitCylinder_germ ρ μ u x hg)).trans ?_
  apply localIndex_prodMap s t a b w z hs' ht ha hb' rfl _ _ _ _ hw
  rw [hf, normalCone_zero]
  exact hz

section Ambient

variable [ChartedSpace ((EuclideanSpace ℝ (Fin m) × ℝ) × ↥(sphereFixedSpace ρ)ᗮ)
    (sphere (0 : E) 1 × ℝ)]
  [ChartedSpace (sphereFixedSpace μ × ↥(sphereFixedSpace μ)ᗮ) V]

/-- With orientations pulled back from the ambient spaces the chart computes
the index of the original cylinder map, extended in time by clamping. -/
theorem splitCylinder_localIndex_comap
    (O : HomologicalOrientation (S × ℝ) (L × ↥Pᗮ) (p + q))
    (Z : HomologicalOrientation V (Q × ↥Qᗮ) (p + q))
    (ha : finrank ℝ Q = p) (hb' : finrank ℝ ↥Qᗮ = q)
    (F : C(S × I, V)) (x : B × I) :
    (O.comap (isOpenEmbedding_openCylinderChart ρ)).localIndex
      (Z.comap (splitNormalTarget μ).symm.toHomeomorph.isOpenEmbedding)
      (splitCylinder ρ μ F) (cylinderIncl B x, 0) =
      O.localIndex Z (F.comp (cylinderClamp S))
        (cylinderIncl S (fixedSphereIncl ρ x.1, x.2)) := by
  have hz' : finrank ℝ (Q × ↥Qᗮ) = p + q := by rw [finrank_prod, ha, hb']
  have hj : openCylinderChart ρ (cylinderIncl B x, 0) =
      cylinderIncl S (fixedSphereIncl ρ x.1, x.2) :=
    Prod.ext (Subtype.ext (normalChart_zero P x.1)) rfl
  rw [← hj]
  exact HomologicalOrientation.localIndex_comap hz' O Z (isOpenEmbedding_openCylinderChart ρ)
    (splitNormalTarget μ).symm.toHomeomorph.isOpenEmbedding
    (Eventually.of_forall fun y => ((splitNormalTarget μ).symm_apply_apply _).symm)

end Ambient

end KushkuleyBalanov
