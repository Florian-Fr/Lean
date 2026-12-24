module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.CategoryTheory.Semisimple.Rigid
public import TopComb.KTheory.EquivariantPairs.InvariantBundles

/-!
# Equivariant K-theory of spaces with trivial action

Let `G` be a finite group and let `Y` be a space with trivial action of `G`. The homomorphism
`R(G) ⊗ K(Y) → K_G(Y)`, `[V] ⊗ [E] ↦ [V ⊗ E]`, is an isomorphism of rings
(`TopComb.BurnsideRing.trivialActionK`), natural in `Y` and in the group
(`TopComb.BurnsideRing.resK_trivialActionK`).

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), Proposition (2.2).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped MonoidalCategory TensorProduct Classical

namespace TopComb.BurnsideRing

universe u v w u' v'

variable (G : Type u) [Group G] (Y : Type v) [TopologicalSpace Y]

/-- The homomorphism `R(G) ⊗ K(Y) → K_G(Y)`, `[V] ⊗ [E] ↦ [V ⊗ E]`, for a space `Y` with trivial
action. -/
def trivialActionHom : repRing ℂ G ⊗[ℤ] ComplexK Y →+* ContinuousK G (TrivialGSpace G Y) :=
  (Algebra.TensorProduct.productMap (productBundleK G (TrivialGSpace G Y)).toIntAlgHom
    (inflateK G Y).toIntAlgHom).toRingHom

theorem trivialActionHom_tmul (r : repRing ℂ G) (a : ComplexK Y) :
    trivialActionHom G Y (r ⊗ₜ a) = r • inflateK G Y a :=
  (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans (Algebra.smul_def _ _).symm

section Finite

variable [Finite G]

/-- The multiplicity of the trivial representation. -/
def unitMultiplicity : repRing ℂ G →+ ℤ :=
  (Finsupp.applyAddHom (SimpleClasses.classOf (𝟙_ (FDRep ℂ G)))).comp
    (SplitK0.simpleBasis (FDRep ℂ G)).repr.toAddMonoidHom

theorem unitMultiplicity_basis (S : SimpleClasses (FDRep ℂ G)) :
    unitMultiplicity G (SplitK0.simpleBasis (FDRep ℂ G) S) =
      if S = SimpleClasses.classOf (𝟙_ (FDRep ℂ G)) then 1 else 0 := by
  change (SplitK0.simpleBasis (FDRep ℂ G)).repr (SplitK0.simpleBasis (FDRep ℂ G) S) _ = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]

theorem unitMultiplicity_dual_mul (S T : SimpleClasses (FDRep ℂ G)) :
    unitMultiplicity G (SplitK0.simpleBasis (FDRep ℂ G) S.dual *
      SplitK0.simpleBasis (FDRep ℂ G) T) = if S = T then 1 else 0 := by
  change (SplitK0.simpleBasis (FDRep ℂ G)).repr _ _ = _
  rw [SplitK0.simpleBasis_repr_simpleBasis_mul_simpleBasis_eq_fusionCoeff (k := ℂ),
    fusionCoeff_classOf_unit]
  simp only [SimpleClasses.dual_involutive.injective.eq_iff]
  split_ifs <;> rfl

variable {G Y} in
theorem invariantK_smul (r : repRing ℂ G) (a : ComplexK Y) :
    invariantK G Y (r • inflateK G Y a) = unitMultiplicity G r • inflateK G Y a := by
  let f : repRing ℂ G →+ ContinuousK G (TrivialGSpace G Y) :=
    (invariantK G Y).comp ((AddMonoidHom.mulRight (inflateK G Y a)).comp
      (productBundleK G (TrivialGSpace G Y)).toAddMonoidHom)
  let g : repRing ℂ G →+ ContinuousK G (TrivialGSpace G Y) :=
    ((AddMonoidHom.flip (smulAddHom ℤ (ContinuousK G (TrivialGSpace G Y)))) (inflateK G Y a)).comp
      (unitMultiplicity G)
  have h : f.toIntLinearMap = g.toIntLinearMap := by
    refine (SplitK0.simpleBasis (FDRep ℂ G)).ext fun S ↦ ?_
    change invariantK G Y (algebraMap _ _ (SplitK0.simpleBasis (FDRep ℂ G) S) * inflateK G Y a) =
      unitMultiplicity G (SplitK0.simpleBasis (FDRep ℂ G) S) • inflateK G Y a
    rw [unitMultiplicity_basis, ← Algebra.smul_def, SplitK0.simpleBasis_apply,
      invariantK_smul_inflateK]
    have h1 : Nonempty (S.repr ≅ 𝟙_ (FDRep ℂ G)) ↔ S = SimpleClasses.classOf (𝟙_ (FDRep ℂ G)) := by
      rw [← SimpleClasses.classOf_eq_iff_nonempty_iso, SimpleClasses.classOf_repr]
    simp only [h1]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  exact (congrArg (invariantK G Y) (Algebra.smul_def r (inflateK G Y a))).trans
    (LinearMap.congr_fun h r)

theorem trivialActionHom_injective : Function.Injective (trivialActionHom G Y) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (SplitK0.simpleBasis (FDRep ℂ G)) t
  suffices h : c = 0 by rw [h, Finsupp.sum_zero_index]
  ext T
  have h1 : (invariantK G Y) ((SplitK0.simpleBasis (FDRep ℂ G) T.dual : repRing ℂ G) •
      trivialActionHom G Y (c.sum fun S a ↦ SplitK0.simpleBasis (FDRep ℂ G) S ⊗ₜ a)) =
        inflateK G Y (c T) := by
    rw [Finsupp.sum, map_sum, Finset.smul_sum, map_sum]
    have h2 (S : SimpleClasses (FDRep ℂ G)) :
        invariantK G Y ((SplitK0.simpleBasis (FDRep ℂ G) T.dual : repRing ℂ G) •
          trivialActionHom G Y (SplitK0.simpleBasis (FDRep ℂ G) S ⊗ₜ c S)) =
        (if T = S then 1 else 0 : ℤ) • inflateK G Y (c S) := by
      rw [trivialActionHom_tmul, smul_smul, invariantK_smul, unitMultiplicity_dual_mul]
    rw [Finset.sum_congr rfl fun S _ ↦ h2 S]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finsupp.mem_support_iff]
    split_ifs with h3
    · rfl
    · rw [not_not.1 h3, map_zero]
  rw [ht, smul_zero, map_zero] at h1
  rw [← underlyingK_inflateK G Y (c T), ← h1, map_zero]
  rfl

theorem trivialActionHom_surjective : Function.Surjective (trivialActionHom G Y) := by
  have := Fintype.ofFinite (SimpleClasses (FDRep ℂ G))
  have key (E : ContinuousBundle G (TrivialGSpace G Y)) : (SplitK0.of E : ContinuousK G _) ∈
      (trivialActionHom G Y).range := by
    obtain ⟨a, ha⟩ := exists_sum_smul_inflateK E
    refine ⟨∑ S, (SplitK0.of S.repr : repRing ℂ G) ⊗ₜ a S, ?_⟩
    rw [map_sum, ha]
    exact Finset.sum_congr rfl fun S _ ↦ trivialActionHom_tmul G Y _ _
  intro x
  obtain ⟨E, F, rfl⟩ := SplitK0.exists_eq_sub x
  exact sub_mem (key E) (key F)

/-- **Equivariant K-theory for trivial actions.** For a finite group `G` and a space `Y` with
trivial action `R(G) ⊗ K(Y) ≅ K_G(Y)`. -/
def trivialActionK : repRing ℂ G ⊗[ℤ] ComplexK Y ≃+* ContinuousK G (TrivialGSpace G Y) :=
  RingEquiv.ofBijective (trivialActionHom G Y)
    ⟨trivialActionHom_injective G Y, trivialActionHom_surjective G Y⟩

@[simp]
theorem trivialActionK_tmul (r : repRing ℂ G) (a : ComplexK Y) :
    trivialActionK G Y (r ⊗ₜ a) = r • inflateK G Y a := trivialActionHom_tmul G Y r a

theorem trivialActionK_smul (r : repRing ℂ G) (t : repRing ℂ G ⊗[ℤ] ComplexK Y) :
    trivialActionK G Y ((r ⊗ₜ 1) * t) = r • trivialActionK G Y t := by
  rw [map_mul, trivialActionK_tmul, map_one, Algebra.smul_def, Algebra.smul_def, mul_one]

end Finite

/-! ### Naturality -/

section Naturality

variable {G Y} {H : Type u'} [Group H] {Z : Type v'} [TopologicalSpace Z]

/-- A map as an equivariant map for the trivial actions. -/
def trivialMap (φ : H →* G) (f : Z → Y) : TrivialGSpace H Z →ₑ[φ] TrivialGSpace G Y where
  toFun := f
  map_smul' _ _ := rfl

theorem continuous_trivialMap (φ : H →* G) {f : Z → Y} (hf : Continuous f) :
    Continuous (trivialMap φ f) := hf

/-- The pullback `K(Y) → K(Z)` of complex vector bundles along a continuous map `Z → Y`. -/
def complexKMap (f : Z → Y) (hf : Continuous f) : ComplexK Y →+* ComplexK Z :=
  resK (trivialMap (MonoidHom.id Unit) f) (continuous_trivialMap _ hf)

theorem complexKMap_id (a : ComplexK Y) : complexKMap (fun y : Y ↦ y) continuous_id a = a :=
  resK_eq_self _ _ (fun _ ↦ rfl) a

theorem complexKMap_comp {Z' : Type w} [TopologicalSpace Z'] (f : Z → Y) (hf : Continuous f)
    (g : Z' → Z) (hg : Continuous g) (a : ComplexK Y) :
    complexKMap g hg (complexKMap f hf a) = complexKMap (f ∘ g) (hf.comp hg) a :=
  resK_resK (trivialMap (MonoidHom.id Unit) f) hf (trivialMap (MonoidHom.id Unit) g) hg
    (trivialMap (MonoidHom.id Unit) (f ∘ g)) (hf.comp hg) (fun _ ↦ rfl) (fun _ ↦ rfl) a

theorem resK_inflateK (φ : H →* G) (f : Z → Y) (hf : Continuous f) (a : ComplexK Y) :
    resK (trivialMap φ f) (continuous_trivialMap φ hf) (inflateK G Y a) =
      inflateK H Z (complexKMap f hf a) := by
  refine (resK_resK (inflateMap G Y) continuous_id (trivialMap φ f) hf
    (trivialMap (1 : H →* Unit) f) hf (fun _ ↦ rfl) (fun _ ↦ rfl) a).trans ?_
  exact (resK_resK (trivialMap (MonoidHom.id Unit) f) hf (inflateMap H Z) continuous_id
    (trivialMap (1 : H →* Unit) f) hf (fun _ ↦ rfl) (fun _ ↦ rfl) a).symm

/-- **Naturality** of `R(G) ⊗ K(Y) ≅ K_G(Y)` for homomorphisms `φ : H → G` of groups and continuous
maps `f : Z → Y`. -/
theorem resK_trivialActionK [Finite G] [Finite H] (φ : H →* G) (f : Z → Y) (hf : Continuous f)
    (t : repRing ℂ G ⊗[ℤ] ComplexK Y) :
    resK (trivialMap φ f) (continuous_trivialMap φ hf) (trivialActionK G Y t) = trivialActionK H Z
      (TensorProduct.map (repRingRes ℂ φ).toAddMonoidHom.toIntLinearMap
        (complexKMap f hf).toAddMonoidHom.toIntLinearMap t) := by
  let A := (resK (trivialMap φ f) (continuous_trivialMap φ hf)).toAddMonoidHom.comp
    (trivialActionK G Y).toAddMonoidHom
  let B := (trivialActionK H Z).toAddMonoidHom.comp
    (TensorProduct.map (repRingRes ℂ φ).toAddMonoidHom.toIntLinearMap
      (complexKMap f hf).toAddMonoidHom.toIntLinearMap).toAddMonoidHom
  change A t = B t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | tmul r a =>
    have h1 : A (r ⊗ₜ a) = repRingRes ℂ φ r • inflateK H Z (complexKMap f hf a) :=
      (congrArg _ (trivialActionK_tmul G Y r a)).trans ((resK_smul _ _ r _).trans
        (congrArg (repRingRes ℂ φ r • ·) (resK_inflateK φ f hf a)))
    exact h1.trans (trivialActionK_tmul H Z _ _).symm

end Naturality

end TopComb.BurnsideRing
