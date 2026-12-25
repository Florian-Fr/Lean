module

public import MetricReconstruction.RealPersistence
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.LinearAlgebra.Dimension.LinearMap

@[expose] public section

/-!
# Stability of the persistence diagrams of functions

A function `f : X → ℝ` on a topological space gives the filtration of `X` by the sublevel sets
`{x | f x ≤ a}`, `a ∈ ℝ`, and the persistence modules `sublevelPersistence f` of their homology
groups.

* `sublevelInterleaving`: if `|f - g| ≤ ε`, then the modules of `f` and `g` are `ε`-interleaved.
* `sublevel_bottleneckDistance_le_norm`: for continuous functions on a compact space with q-tame
  modules, the bottleneck distance of the persistence diagrams is at most `‖f - g‖`.
* `infDist_bottleneckDistance_le`: the case of the distance functions of two sets.
* `rank_eq_of_interleaving`, `homology_inference`: the dimension of the homology of a small
  thickening of a set `X` is the rank of the map between the homology groups of the `ε`- and
  `3ε`-thickenings of a set `Y` of Hausdorff distance less than `ε` from `X`, if the homology of the
  thickenings of `X` does not change up to the scale `4ε`.

These are the main theorem and the homology inference theorem of D. Cohen-Steiner, H. Edelsbrunner,
J. Harer, *Stability of persistence diagrams*, Discrete Comput. Geom. 37 (2007), 103–120. That paper
considers tame functions on triangulable spaces: functions with finitely many homological critical
values whose sublevel sets have finite-dimensional homology groups. Here only q-tameness is needed.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory AlgebraicTopology Metric Set
open scoped ENNReal NNReal

namespace MetricReconstruction

universe u v w

section Interleaving

variable {X : Type u} [TopologicalSpace X]

/-- The filtration of `X` by the sublevel sets of `f`. -/
def sublevelFunctor (f : X → ℝ) : ℝ ⥤ TopCat.{u} where
  obj a := TopCat.of {x // f x ≤ a}
  map h := TopCat.ofHom ⟨fun x ↦ ⟨x.1, x.2.trans (leOfHom h)⟩, by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Below a lower bound of `f`, the sublevel sets are empty. -/
theorem isEmpty_sublevel {f : X → ℝ} {c a : ℝ} (hc : ∀ x, c ≤ f x) (ha : a < c) :
    IsEmpty ((sublevelFunctor f).obj a) :=
  ⟨fun x : {x // f x ≤ a} ↦ (((hc x.1).trans x.2).trans_lt ha).false⟩

/-- The inclusion of the sublevel sets of `f` in those of `g`, for `g ≤ f + ε`. -/
def sublevelShift {f g : X → ℝ} {ε : ℝ} (h : ∀ x, g x ≤ f x + ε) :
    sublevelFunctor f ⟶ PaperLib.CategoryTheory.Preorder.shiftFunctor ε ⋙ sublevelFunctor g where
  app a := TopCat.ofHom ⟨fun x : {x // f x ≤ a} ↦
    (⟨x.1, (h x.1).trans (add_le_add_left x.2 ε)⟩ : {x // g x ≤ a + ε}), by fun_prop⟩
  naturality _ _ _ := rfl

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- The persistent homology of the sublevel sets of a function. -/
abbrev sublevelPersistence (f : X → ℝ) : ℝ ⥤ C :=
  sublevelFunctor f ⋙ (singularHomologyFunctor C i).obj R

/-- If `|f - g| ≤ ε`, then the persistent homology modules of the sublevel sets of `f` and `g` are
`ε`-interleaved. The functions need not be continuous. -/
def sublevelInterleaving {f g : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |f x - g x| ≤ ε) :
    Interleaving (sublevelPersistence C R i f) (sublevelPersistence C R i g) hε :=
  Interleaving.ofNatTransPair hε
    (Functor.whiskerRight (sublevelShift fun x ↦ by linarith [(abs_le.1 (h x)).1]) _)
    (Functor.whiskerRight (sublevelShift fun x ↦ by linarith [(abs_le.1 (h x)).2]) _)
    (fun _ ↦ (((singularHomologyFunctor C i).obj R).map_comp _ _).symm)
    (fun _ ↦ (((singularHomologyFunctor C i).obj R).map_comp _ _).symm)

end Interleaving

section Stability

variable {X : Type u} [TopologicalSpace X] (k : Type u) [Field k] (i : ℕ)

/-- Persistent homology of the sublevel sets of a function with coefficients in a field. -/
abbrev fieldSublevelPersistence (f : X → ℝ) : ℝ ⥤ ModuleCat.{u} k :=
  sublevelPersistence (ModuleCat.{u} k) (ModuleCat.of k k) i f

/-- **Stability of persistence diagrams**: if `|f - g| ≤ ε` and the sublevel set persistence modules
of `f` and `g` are q-tame, then their diagrams above any scale `c` have bottleneck distance at most
`ε`. -/
theorem sublevel_bottleneckDistance_le {f g : X → ℝ}
    (hf : IsQTameReal (fieldSublevelPersistence k i f))
    (hg : IsQTameReal (fieldSublevelPersistence k i g)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, |f x - g x| ≤ ε) (c : ℝ) :
    persistenceBottleneckDistance
      (persistenceDiagramBar (restrictScale (fieldSublevelPersistence k i f) c))
      (persistenceDiagramBar (restrictScale (fieldSublevelPersistence k i g) c)) ≤
      ENNReal.ofReal ε :=
  persistenceBottleneckDistance_restrictScale_le hf hg hε ⟨sublevelInterleaving _ _ i hε h⟩ c

/-- **Bottleneck stability** (Cohen-Steiner, Edelsbrunner, Harer, Main Theorem): for continuous
functions `f`, `g` on a compact space whose sublevel sets have q-tame persistent homology, the
bottleneck distance of the persistence diagrams is at most the supremum norm of `f - g`. For a
common lower bound `c` of `f` and `g` the diagrams contain the full information of the filtrations.
-/
theorem sublevel_bottleneckDistance_le_norm [CompactSpace X] {f g : C(X, ℝ)}
    (hf : IsQTameReal (fieldSublevelPersistence k i f))
    (hg : IsQTameReal (fieldSublevelPersistence k i g)) (c : ℝ) :
    persistenceBottleneckDistance
      (persistenceDiagramBar (restrictScale (fieldSublevelPersistence k i f) c))
      (persistenceDiagramBar (restrictScale (fieldSublevelPersistence k i g) c)) ≤
      ENNReal.ofReal ‖f - g‖ :=
  sublevel_bottleneckDistance_le k i hf hg (norm_nonneg _) (fun x ↦ (f - g).norm_coe_le_norm x) c

theorem abs_infDist_sub_le_hausdorffDist {E : Type*} [PseudoMetricSpace E] {X Y : Set E}
    (h : hausdorffEDist X Y ≠ ⊤) (x : E) : |infDist x X - infDist x Y| ≤ hausdorffDist X Y := by
  rw [abs_sub_le_iff]
  constructor
  · have h := infDist_le_infDist_add_hausdorffDist (x := x) (s := Y) (t := X)
      (by rwa [hausdorffEDist_comm])
    rw [hausdorffDist_comm] at h
    linarith
  · linarith [infDist_le_infDist_add_hausdorffDist (x := x) h]

/-- The case of distance functions: the bottleneck distance of the persistence diagrams of the
filtrations by the closed thickenings of two sets is at most the Hausdorff distance of the sets. -/
theorem infDist_bottleneckDistance_le {E : Type u} [PseudoMetricSpace E] {X Y : Set E}
    (h : hausdorffEDist X Y ≠ ⊤) (hX : IsQTameReal (fieldSublevelPersistence k i (infDist · X)))
    (hY : IsQTameReal (fieldSublevelPersistence k i (infDist · Y))) (c : ℝ) :
    persistenceBottleneckDistance
      (persistenceDiagramBar (restrictScale (fieldSublevelPersistence k i (infDist · X)) c))
      (persistenceDiagramBar (restrictScale (fieldSublevelPersistence k i (infDist · Y)) c)) ≤
      ENNReal.ofReal (hausdorffDist X Y) :=
  sublevel_bottleneckDistance_le k i hX hY hausdorffDist_nonneg
    (abs_infDist_sub_le_hausdorffDist h) c

end Stability

section Inference

variable {k : Type u} [Field k]

/-- Let `V` and `W` be `η`-interleaved with `η < ε`, and let the structure maps of `V` between the
scales in `(0, R)` be isomorphisms, where `4ε ≤ R`. Then the dimension of `V δ`, `0 < δ < R`, is the
rank of the structure map `W ε → W (3ε)`. -/
theorem rank_eq_of_interleaving {V W : ℝ ⥤ ModuleCat.{u} k} {η ε R : ℝ} (hη : 0 ≤ η) (hηε : η < ε)
    (hR : 4 * ε ≤ R) (I : Interleaving V W hη)
    (hV : ∀ a b : ℝ, ∀ h : a ≤ b, 0 < a → b < R → IsIso (V.map (homOfLE h))) {δ : ℝ} (hδ : 0 < δ)
    (hδR : δ < R) :
    Module.rank k (V.obj δ) =
      LinearMap.rank (W.map (homOfLE (by linarith : ε ≤ 3 * ε))).hom := by
  have hrank {a b : ℝ} (h : a ≤ b) (ha : 0 < a) (hb : b < R) :
      Module.rank k (V.obj a) = Module.rank k (V.obj b) := by
    have := hV a b h ha hb
    exact (asIso (V.map (homOfLE h))).toLinearEquiv.rank_eq
  have hall {a : ℝ} (ha : 0 < a) (hb : a < R) :
      Module.rank k (V.obj δ) = Module.rank k (V.obj a) := by
    rcases le_total δ a with h | h
    · exact hrank h hδ hb
    · exact (hrank h ha hδR).symm
  apply le_antisymm
  · -- `V (ε - η) → W ε → W (3ε) → V (3ε + η)` is an isomorphism.
    have h1 : ε - η + η ≤ ε := by linarith
    have h2 : ε - η ≤ 3 * ε + η := by linarith
    have he : V.map (homOfLE h2) = (I.φ (ε - η) ≫ W.map (homOfLE h1)) ≫
        W.map (homOfLE (by linarith : ε ≤ 3 * ε)) ≫ I.ψ (3 * ε) := by
      have h3 : ε - η + η ≤ 3 * ε := by linarith
      rw [Category.assoc, ← Category.assoc (W.map _), ← W.map_comp, homOfLE_comp, I.naturality_ψ h3,
        ← Category.assoc, I.φ_ψ, ← V.map_comp, homOfLE_comp]
    have hiso := hV _ _ h2 (by linarith) (by linarith)
    rw [hall (a := ε - η) (by linarith) (by linarith)]
    have hinj : Function.Injective (V.map (homOfLE h2)).hom :=
      (asIso (V.map (homOfLE h2))).toLinearEquiv.injective
    rw [(LinearEquiv.ofInjective _ hinj).rank_eq]
    change LinearMap.rank (V.map (homOfLE h2)).hom ≤ _
    rw [he, ModuleCat.hom_comp, ModuleCat.hom_comp]
    exact (LinearMap.rank_comp_le_left _ _).trans (LinearMap.rank_comp_le_right _ _)
  · -- `W ε → W (3ε)` factors through `V (ε + η)`.
    have h1 : ε + η + η ≤ 3 * ε := by linarith
    have he : W.map (homOfLE (by linarith : ε ≤ 3 * ε)) =
        I.ψ ε ≫ I.φ (ε + η) ≫ W.map (homOfLE h1) := by
      rw [← Category.assoc, I.ψ_φ, ← W.map_comp, homOfLE_comp]
    rw [hall (a := ε + η) (by linarith) (by linarith), he, ModuleCat.hom_comp]
    exact (LinearMap.rank_comp_le_left _ _).trans (LinearMap.rank_le_domain _)

/-- **Homology inference** (Cohen-Steiner, Edelsbrunner, Harer): let `X` and `Y` be subsets of a
metric space of Hausdorff distance less than `ε`, and let the inclusions of the closed
`a`-thickenings of `X` in the closed `b`-thickenings, `0 < a ≤ b < R`, induce isomorphisms in
homology, where `4ε ≤ R`. Then the dimension of the homology group of the closed `δ`-thickening of
`X`, `0 < δ < R`, is the rank of the map from the homology group of the closed `ε`-thickening of `Y`
to that of the `3ε`-thickening. In the paper `R` is the homological feature size of `X`. -/
theorem homology_inference {E : Type u} [PseudoMetricSpace E] {X Y : Set E} (i : ℕ) {ε R : ℝ}
    (hXY : hausdorffEDist X Y < ENNReal.ofReal ε)
    (hR : 4 * ε ≤ R)
    (hiso : ∀ a b : ℝ, ∀ h : a ≤ b, 0 < a → b < R →
      IsIso ((fieldSublevelPersistence k i (infDist · X)).map (homOfLE h)))
    {δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    Module.rank k ((fieldSublevelPersistence k i (infDist · X)).obj δ) =
      LinearMap.rank ((fieldSublevelPersistence k i (infDist · Y)).map
        (homOfLE (by linarith [ENNReal.ofReal_pos.1 (zero_le.trans_lt hXY)] : ε ≤ 3 * ε))).hom := by
  have hfin : hausdorffEDist X Y ≠ ⊤ := hXY.ne_top
  have hlt : hausdorffDist X Y < ε := by
    have h := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hXY
    rwa [ENNReal.toReal_ofReal (ENNReal.ofReal_pos.1 (zero_le.trans_lt hXY)).le] at h
  refine rank_eq_of_interleaving hausdorffDist_nonneg hlt hR
    (sublevelInterleaving _ _ i hausdorffDist_nonneg (abs_infDist_sub_le_hausdorffDist hfin))
    hiso hδ hδR

end Inference

end MetricReconstruction
