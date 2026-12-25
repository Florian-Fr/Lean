module

public import TopComb.GenusLocalization.PathFrames
public import TopComb.GenusLocalization.StageThom

/-!
# Relative classes of a vector bundle along paths of the base

* `TopComb.GenusLocalization.supportPull_eq_of_homotopy`: homotopic maps, for which the preimages
  of the support stay in a fixed set, have the same pullback of classes with support;
* `TopComb.GenusLocalization.eq_zero_of_supportPull_fiber`: over a path connected space a relative
  class of the degree of the rank of a real vector bundle is determined by its restriction to one
  fibre.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Module Set TauCeti Topology unitInterval

namespace TopComb.GenusLocalization

open StageLocalization

variable (K : Type) [CommRing K]

/-- **Homotopic maps** `H_s : X → Y` with `H_s⁻¹(B) ⊆ A` have the same pullback of the classes with
support in `B`. -/
theorem supportPull_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (H : I → C(X, Y)) (hH : Continuous fun p : I × X ↦ H p.1 p.2)
    (h : ∀ s x, H s x ∈ B → x ∈ A) (n : ℕ) (a : SupportGroup K B n) :
    supportPull (H 0) (h 0) n a = supportPull (H 1) (h 1) n a :=
  rel_eq_of_homotopy_pairs K (mapsTo_compl_of_preimage _ (h 0)) (mapsTo_compl_of_preimage _ (h 1))
    { toFun := fun p ↦ H p.1 p.2
      continuous_toFun := hH
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl } (fun s x hx hs ↦ hx (h s x hs)) n a

variable {N : Type} [TopologicalSpace N] {F : Type} [NormedAddCommGroup F] {E : N → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {T : Type} [TopologicalSpace T]
  (e : T ≃ₜ TotalSpace F E)

/-- The inclusion of a fibre in a space that is homeomorphic to the total space of a bundle. -/
def fiberMap (b : N) : C(E b, T) :=
  ⟨fun v ↦ e.symm ⟨b, v⟩, e.symm.continuous.comp (FiberBundle.continuous_totalSpaceMk F E b)⟩

variable {A : Set T} (hA : ∀ x, x ∈ A ↔ (e x).2 = 0)

include hA in
theorem fiberMap_mem {b : N} {v : E b} : fiberMap e b v ∈ A ↔ v = 0 := by
  rw [hA]
  change (e (e.symm ⟨b, v⟩)).2 = 0 ↔ _
  rw [e.apply_symm_apply]

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E]

include hA in
/-- A relative class of the degree of the rank is zero if its restrictions to all fibres are. -/
theorem eq_zero_of_forall_supportPull_fiber (a : SupportGroup K A (finrank ℝ F))
    (h : ∀ b, supportPull (A := {0}) (fiberMap e b) (fun _ ↦ (fiberMap_mem e hA).1) _ a = 0) :
    a = 0 := by
  have h₁ : MapsTo (⟨e, e.continuous⟩ : C(T, TotalSpace F E)) Aᶜ (zeroSectionCompl F E) :=
    fun x hx ↦ mem_zeroSectionCompl.2 fun h ↦ hx ((hA x).2 h)
  have h₂ : MapsTo (⟨e.symm, e.symm.continuous⟩ : C(TotalSpace F E, T)) (zeroSectionCompl F E)
      Aᶜ := fun v hv h ↦ mem_zeroSectionCompl.1 hv (by
    have := (hA _).1 h
    change (e (e.symm v)).2 = 0 at this
    rwa [e.apply_symm_apply] at this)
  let y : TopComb.PairLocalization.R (ModuleCat.of K K)
      (TopComb.RelativeDouble.pair (zeroSectionCompl F E)) (finrank ℝ F) :=
    TopComb.PairLocalization.rel (ModuleCat.of K K)
      (TopComb.RelativeDouble.pairMap ⟨e.symm, e.symm.continuous⟩ h₂) (finrank ℝ F) a
  have hy : y = 0 := singularCohomology_thomPair_ext (F := F) (E := E) fun b ↦ by
    refine Eq.trans ?_ (map_zero _).symm
    let i : C(E b, TotalSpace F E) := ⟨TotalSpace.mk b, FiberBundle.continuous_totalSpaceMk F E b⟩
    have hi : MapsTo i ({0}ᶜ : Set (E b)) (zeroSectionCompl F E) :=
      fun _ hv ↦ mem_zeroSectionCompl.2 hv
    have he : fiberThomPairMap F E b = TopComb.RelativeDouble.pairMap i hi :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦
        (fiberThomPairMap_fst_apply F E b v).trans
          (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom i) _ v).symm)
    rw [he]
    exact (rel_comp_eq K hi h₂ (h := fiberMap e b)
      (mapsTo_compl_of_preimage _ fun _ ↦ (fiberMap_mem e hA).1) (fun _ ↦ rfl) _ a).trans (h b)
  exact (bijective_rel_of_inverse K h₂ h₁ e.apply_symm_apply e.symm_apply_apply _).1
    (hy.trans (map_zero _).symm)

include hA in
/-- **Classes over a path connected space.** A relative class of the degree of the rank of a real
vector bundle over a path connected space is zero if its restriction to one fibre is. -/
theorem eq_zero_of_supportPull_fiber [PathConnectedSpace N] (b₀ : N)
    (a : SupportGroup K A (finrank ℝ F))
    (h : supportPull (A := {0}) (fiberMap e b₀) (fun _ ↦ (fiberMap_mem e hA).1) _ a = 0) :
    a = 0 := by
  refine eq_zero_of_forall_supportPull_fiber K e hA a fun b ↦ ?_
  let γ := PathConnectedSpace.somePath b₀ b
  obtain ⟨θ, hθ⟩ := exists_path_coordinates (F := F) (E := E) γ.continuous
  let H (s : I) : C(F, T) := ⟨fun w ↦ e.symm ⟨γ s, (θ s).symm w⟩, e.symm.continuous.comp
    ((hθ (ρ := fun _ : F ↦ s) continuous_const _).2 (by simpa using continuous_id'))⟩
  have hH : Continuous fun p : I × F ↦ H p.1 p.2 := e.symm.continuous.comp
    ((hθ (ρ := fun p : I × F ↦ p.1) continuous_fst _).2 (by simpa using continuous_snd))
  have hz (s : I) (w : F) (hw : H s w ∈ A) : w ∈ ({0} : Set F) :=
    (θ s).symm.map_eq_zero_iff.1 ((fiberMap_mem e hA (b := γ s)).1 hw)
  have key := supportPull_eq_of_homotopy K H hH hz _ a
  have hθc (s : I) : Continuous (θ s) :=
    (hθ (ρ := fun _ : E (γ s) ↦ s) continuous_const fun v ↦ v).1
      (FiberBundle.continuous_totalSpaceMk F E (γ s))
  have hs (s : I) : supportPull (A := {0}) (fiberMap e (γ s)) (fun _ ↦ (fiberMap_mem e hA).1) _ a =
      0 ↔ supportPull (H s) (hz s) _ a = 0 := by
    constructor
    · intro h₀
      have hc : Continuous (θ s).symm :=
        (FiberBundle.totalSpaceMk_isInducing F E (γ s)).continuous_iff.2
          ((hθ (ρ := fun _ : F ↦ s) continuous_const _).2 (by simpa using continuous_id'))
      rw [← supportPull_comp (fiberMap e (γ s)) (fun _ ↦ (fiberMap_mem e hA).1)
        ⟨(θ s).symm, hc⟩ (B := {0}) (A := {0}) (fun _ ↦ (θ s).symm.map_eq_zero_iff.1) (H s) (hz s)
          (fun _ ↦ rfl), h₀, map_zero]
    · intro h₀
      rw [← supportPull_comp (H s) (hz s) ⟨θ s, hθc s⟩ (A := {0}) (fun _ ↦ (θ s).map_eq_zero_iff.1)
        (fiberMap e (γ s)) (fun _ ↦ (fiberMap_mem e hA).1) (fun v ↦ congrArg
          (fun v ↦ e.symm ⟨γ s, v⟩) ((θ s).symm_apply_apply v)), h₀, map_zero]
  have h₁ : ∀ b', b' = γ 1 → supportPull (A := {0}) (fiberMap e b')
      (fun _ ↦ (fiberMap_mem e hA).1) _ a = 0 := by
    rintro _ rfl
    refine (hs 1).2 (key.symm.trans ((hs 0).1 ?_))
    have : ∀ b', b' = b₀ → supportPull (A := {0}) (fiberMap e b')
        (fun _ ↦ (fiberMap_mem e hA).1) _ a = 0 := by
      rintro _ rfl
      exact h
    exact this _ γ.source
  exact h₁ b γ.target.symm

end TopComb.GenusLocalization
