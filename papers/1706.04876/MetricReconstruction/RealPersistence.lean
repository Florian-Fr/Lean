module

public import MetricReconstruction.PersistenceTameDiagramStability

@[expose] public section

/-!
# Persistence modules over the real numbers

The persistence diagrams of `PersistenceTameDiagramStability.lean` belong to persistence modules
indexed by the nonnegative real numbers. A persistence module `V` indexed by `ℝ` and a real number
`c` give the persistence module `r ↦ V (c + r)`, `restrictScale V c`. If `V` vanishes below `c`,
then no information is lost, and the diagram of `restrictScale V c` is the diagram of `V` translated
by `c`.

* `restrictScaleInterleaving`: an interleaving of modules over `ℝ` restricts.
* `isQTameReal_of_forall_interleaving`: a module that is `ε`-interleaved with a pointwise
  finite-dimensional module for every `ε > 0` is q-tame.
* `persistenceBottleneckDistance_restrictScale_le`: the stability theorem for q-tame modules over
  `ℝ`. -/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open scoped NNReal ENNReal

universe u

namespace MetricReconstruction

/-- The functor `r ↦ c + r` from the nonnegative real numbers to the real numbers. -/
def scaleFrom (c : ℝ) : ℝ≥0 ⥤ ℝ where
  obj r := c + r
  map h := homOfLE (add_le_add_right (NNReal.coe_le_coe.2 (leOfHom h)) c)

@[simp] theorem scaleFrom_obj (c : ℝ) (r : ℝ≥0) : (scaleFrom c).obj r = c + r := rfl

section Restrict

variable {C : Type*} [Category* C] {V W : ℝ ⥤ C}

/-- The part of a persistence module over `ℝ` above the scale `c`, indexed by `ℝ≥0`. -/
abbrev restrictScale (V : ℝ ⥤ C) (c : ℝ) : ℝ≥0 ⥤ C := scaleFrom c ⋙ V

theorem coe_shift_le (c : ℝ) (r ε : ℝ≥0) : c + r + ε ≤ c + (r + ε : ℝ≥0) := by
  push_cast
  linarith

theorem shift_naturality {ε : ℝ} (φ : ∀ p : ℝ, V.obj p ⟶ W.obj (p + ε))
    (h : ∀ {p q : ℝ} (h : p ≤ q),
      V.map (homOfLE h) ≫ φ q = φ p ≫ W.map (homOfLE (add_le_add_left h ε)))
    {a b a' b' : ℝ} (hab : a ≤ b) (hb : b + ε ≤ b') (ha : a + ε ≤ a') (hab' : a' ≤ b') :
    V.map (homOfLE hab) ≫ φ b ≫ W.map (homOfLE hb) =
      (φ a ≫ W.map (homOfLE ha)) ≫ W.map (homOfLE hab') := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← W.map_comp, ← W.map_comp]
  rfl

theorem shift_comp {ε : ℝ} (hε : 0 ≤ ε) (φ : ∀ p : ℝ, V.obj p ⟶ W.obj (p + ε))
    (ψ : ∀ p : ℝ, W.obj p ⟶ V.obj (p + ε))
    (h : ∀ {p q : ℝ} (h : p ≤ q),
      W.map (homOfLE h) ≫ ψ q = ψ p ≫ V.map (homOfLE (add_le_add_left h ε)))
    (hc : ∀ p : ℝ, φ p ≫ ψ (p + ε) = V.map (homOfLE ((le_add_of_nonneg_right hε).trans
      (le_add_of_nonneg_right hε)))) {a a' b : ℝ} (ha : a + ε ≤ a')
    (hb : a' + ε ≤ b) (hab : a ≤ b) :
    (φ a ≫ W.map (homOfLE ha)) ≫ ψ a' ≫ V.map (homOfLE hb) = V.map (homOfLE hab) := by
  rw [Category.assoc, ← Category.assoc (W.map _), h, Category.assoc, ← Category.assoc, hc,
    ← V.map_comp, ← V.map_comp]
  rfl

/-- An `ε`-interleaving of persistence modules over `ℝ` restricts to the scales above `c`. -/
def restrictScaleInterleaving {ε : ℝ≥0} (I : Interleaving V W (NNReal.coe_nonneg ε)) (c : ℝ) :
    Interleaving (restrictScale V c) (restrictScale W c) (show 0 ≤ ε from zero_le) where
  φ p := I.φ (c + p) ≫ W.map (homOfLE (coe_shift_le c p ε))
  ψ p := I.ψ (c + p) ≫ V.map (homOfLE (coe_shift_le c p ε))
  naturality_φ _ := shift_naturality I.φ I.naturality_φ _ _ _ _
  naturality_ψ _ := shift_naturality I.ψ I.naturality_ψ _ _ _ _
  φ_ψ _ := shift_comp ε.coe_nonneg I.φ I.ψ I.naturality_ψ I.φ_ψ _ _ _
  ψ_φ _ := shift_comp ε.coe_nonneg I.ψ I.φ I.naturality_φ I.ψ_φ _ _ _

end Restrict

section Tame

variable {k : Type u} [Field k] {V W : ℝ ⥤ ModuleCat.{u} k}

/-- A persistence module over `ℝ` is q-tame if its structure maps `V s → V t` for `s < t` have
finite rank. -/
def IsQTameReal (V : ℝ ⥤ ModuleCat.{u} k) : Prop :=
  ∀ ⦃s t : ℝ⦄ (h : s < t), Module.Finite k (V.map (homOfLE h.le)).hom.range

theorem IsQTameReal.restrictScale (h : IsQTameReal V) (c : ℝ) :
    IsQTamePersistenceModule (restrictScale V c) := fun s t hst ↦
  h (show c + (s : ℝ) < c + t by gcongr)

theorem isQTameReal_of_finite (h : ∀ a, Module.Finite k (V.obj a)) : IsQTameReal V := fun _ t _ ↦
  have := h t
  have : IsNoetherian k (V.obj t) := isNoetherian_of_isNoetherianRing_of_finite k _
  inferInstance

/-- A persistence module over `ℝ` that is, for every `ε > 0`, `ε`-interleaved with a module of
finite-dimensional vector spaces is q-tame. -/
theorem isQTameReal_of_forall_interleaving (h : ∀ ε : ℝ, ∀ hε : 0 < ε, ∃ W : ℝ ⥤ ModuleCat.{u} k,
    (∀ a, Module.Finite k (W.obj a)) ∧ Nonempty (Interleaving V W hε.le)) : IsQTameReal V := by
  intro s t hst
  obtain ⟨W, hW, ⟨I⟩⟩ := h ((t - s) / 2) (by linarith)
  have hle : s + (t - s) / 2 + (t - s) / 2 ≤ t := by linarith
  have he : V.map (homOfLE hst.le) = I.φ s ≫ I.ψ (s + (t - s) / 2) ≫ V.map (homOfLE hle) := by
    rw [← Category.assoc, I.φ_ψ, ← V.map_comp]
    rfl
  have := hW (s + (t - s) / 2)
  rw [he, ModuleCat.hom_comp]
  have hr := LinearMap.range_comp_le_range (I.φ s).hom
    (I.ψ (s + (t - s) / 2) ≫ V.map (homOfLE hle)).hom
  have : Module.Finite k (I.ψ (s + (t - s) / 2) ≫ V.map (homOfLE hle)).hom.range :=
    Module.Finite.range _
  exact Module.Finite.of_injective (Submodule.inclusion hr) (Submodule.inclusion_injective hr)

/-- The stability theorem for q-tame persistence modules over `ℝ`: if `V` and `W` are
`ε`-interleaved, then the diagrams of their restrictions to the scales above `c` have bottleneck
distance at most `ε`, for every `c`. -/
theorem persistenceBottleneckDistance_restrictScale_le (hV : IsQTameReal V) (hW : IsQTameReal W)
    {ε : ℝ} (hε : 0 ≤ ε) (I : Nonempty (Interleaving V W hε)) (c : ℝ) :
    persistenceBottleneckDistance (persistenceDiagramBar (restrictScale V c))
      (persistenceDiagramBar (restrictScale W c)) ≤ ENNReal.ofReal ε := by
  obtain ⟨I⟩ := I
  have J := restrictScaleInterleaving (ε := ⟨ε, hε⟩) I c
  obtain ⟨m⟩ := nonempty_persistenceDiagramMatching_of_qTame_interleaving (hV.restrictScale c)
    (hW.restrictScale c) J
  refine (persistenceBottleneckDistance_le_of_matching m).trans_eq ?_
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hε]
  rfl

end Tame

end MetricReconstruction
