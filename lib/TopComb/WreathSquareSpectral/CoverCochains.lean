module

public import TopComb.WreathSquareSpectral.Collapse
public import TopComb.Cohomology.ModTwo.ProductDegrees

/-!
# Cochains of spaces with the cohomology of a sphere

The conditions on cochains that are used for the second page of the spectral sequence of a bundle
associated with a double cover `p : E → B`, in terms of the cohomology of `E` and `B`: the vanishing
of the cohomology of `E` with coefficients in a vector space
(`TopComb.WreathSquareSpectral.acyclicAt_sing`), the constant cocycles of degree zero, and the
vanishing of a power of the characteristic class
(`TopComb.WreathSquareSpectral.IsAssociatedBundle.exists_stepPower_eq_cobd`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial SSet TauCeti Module

namespace TopComb.WreathSquareSpectral

open Steenrod (LabelledInvolution firstVertex)
open Height (H Sing valC)

local notation "𝔽" => ZMod 2

variable {X : Type} [TopologicalSpace X]

/-- The class of a cocycle with values in `𝔽₂`. -/
theorem cobd_single_eq_zero {n : ℕ} {c : (Sing X) _⦋n⦌ → 𝔽} (hc : valueCobd (Sing X) 𝔽 n c = 0) :
    Steenrod.cobd (Pi.single n c : Steenrod.Cochains (Sing X)) = 0 := by
  have h₁ : Height.single n ((valC _ n).symm c) = Pi.single n c :=
    congrArg _ ((valC _ n).apply_symm_apply c)
  funext m
  rcases m with _ | m
  · rfl
  · by_cases hm : m = n
    · subst hm
      refine Eq.trans (congrArg (valueCobd (Sing X) 𝔽 m) ?_) hc
      exact Pi.single_eq_same _ _
    · refine Eq.trans (congrArg (valueCobd (Sing X) 𝔽 m) ?_) (map_zero _)
      exact Pi.single_eq_of_ne hm _

/-- The class of a cocycle with values in `𝔽₂`. -/
def cocycleClass {n : ℕ} (c : (Sing X) _⦋n⦌ → 𝔽) (hc : valueCobd (Sing X) 𝔽 n c = 0) : H X n :=
  Height.famClass n (Pi.single n c) (cobd_single_eq_zero hc)

theorem exists_cocycleClass_eq {n : ℕ} (x : H X n) : ∃ c hc, cocycleClass (n := n) c hc = x := by
  obtain ⟨c, hc, h, rfl⟩ := Height.exists_famClass_eq x
  have h₁ : valueCobd (Sing X) 𝔽 n (c n) = 0 := congrFun h (n + 1)
  exact ⟨c n, h₁, Height.famClass_congr n (Pi.single_eq_same _ _) _ _⟩

theorem exists_cobd_of_cocycleClass_eq {n : ℕ} {c d : (Sing X) _⦋n + 1⦌ → 𝔽}
    {hc : valueCobd (Sing X) 𝔽 (n + 1) c = 0} {hd : valueCobd (Sing X) 𝔽 (n + 1) d = 0}
    (h : cocycleClass c hc = cocycleClass d hd) : ∃ w, valueCobd (Sing X) 𝔽 n w = c + d := by
  obtain ⟨v, hv⟩ := Height.exists_cobd_of_famClass_eq (fun m hm ↦ Pi.single_eq_of_ne hm _)
    (fun m hm ↦ Pi.single_eq_of_ne hm _) h
  have h₁ := congrFun hv (n + 1)
  rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same] at h₁
  refine ⟨v n, ?_⟩
  change Steenrod.cobd v (n + 1) = _
  rw [h₁, add_right_comm, cochain_add_self, zero_add]

theorem cocycleClass_eq_zero {n : ℕ} {c : (Sing X) _⦋n + 1⦌ → 𝔽}
    (hc : valueCobd (Sing X) 𝔽 (n + 1) c = 0) (h : ∃ w, valueCobd (Sing X) 𝔽 n w = c) :
    cocycleClass c hc = 0 := by
  obtain ⟨w, rfl⟩ := h
  refine Height.famClass_cobd (n + 1) (v := Pi.single n w) ?_ _
  rw [Pi.single_eq_same]
  exact (congrArg (valueCobd (Sing X) 𝔽 n) 
    (Pi.single_eq_same (M := fun m ↦ (Sing X) _⦋m⦌ → 𝔽) n w)).symm

theorem exists_cobd_of_cocycleClass_eq_zero {n : ℕ} {c : (Sing X) _⦋n + 1⦌ → 𝔽}
    {hc : valueCobd (Sing X) 𝔽 (n + 1) c = 0} (h : cocycleClass c hc = 0) :
    ∃ w, valueCobd (Sing X) 𝔽 n w = c := by
  obtain ⟨w, hw⟩ := exists_cobd_of_cocycleClass_eq (hd := map_zero _)
    (h.trans (cocycleClass_eq_zero (map_zero _) ⟨0, map_zero _⟩).symm)
  exact ⟨w, hw.trans (add_zero c)⟩

/-- If `H^{n+1}(X; 𝔽₂) = 0`, the cohomology with coefficients in every vector space vanishes in
degree `n + 1`. -/
theorem acyclicAt_sing {n : ℕ} (h : Subsingleton (H X (n + 1))) (M : Type) [AddCommGroup M]
    [Module 𝔽 M] : AcyclicAt (Sing X) M n :=
  acyclicAt_of_field fun _ hc ↦
    exists_cobd_of_cocycleClass_eq_zero (hc := hc) (Subsingleton.elim _ _)

/-- The cocycles of degree zero of a path connected space are constant. -/
theorem constantCocycles_sing [PathConnectedSpace X] (M : Type) [AddCommGroup M] [Module 𝔽 M] :
    ConstantCocycles (Sing X) M := by
  intro c hc
  obtain ⟨x₀⟩ : Nonempty ((Sing X) _⦋0⦌) :=
    ⟨IsAssociatedBundle.pointSimplex X (Classical.choice PathConnectedSpace.nonempty)⟩
  refine ⟨c x₀, funext fun x ↦ ?_⟩
  obtain ⟨e, h₀, h₁⟩ := IsAssociatedBundle.exists_edge x x₀
  have h := congrFun hc e
  rw [valueCobd_apply, Fin.sum_univ_two] at h
  rw [← h₀, ← h₁]
  exact (eq_of_add_eq_zero' h).symm

/-- If `H^{n+1}(X; 𝔽₂)` has dimension one, the evaluation at the fundamental cycle exists for every
vector space. -/
theorem nonempty_topEvaluation_sing (I : LabelledInvolution (Sing X)) {M : Type} [AddCommGroup M]
    [Module 𝔽 M] (t : M →ₗ[𝔽] M) {n : ℕ} (h : finrank 𝔽 (H X (n + 1)) = 1) :
    Nonempty (TopEvaluation I t n) := by
  obtain ⟨x, hx, hx'⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨a, ha, rfl⟩ := exists_cocycleClass_eq x
  refine nonempty_topEvaluation I t ha (fun h ↦ hx (cocycleClass_eq_zero ha h)) fun c hc ↦ ?_
  obtain ⟨r, hr⟩ := hx' (cocycleClass c hc)
  rcases eq_zero_or_one r with rfl | rfl
  · rw [zero_smul] at hr
    exact Or.inl (exists_cobd_of_cocycleClass_eq_zero hr.symm)
  · rw [one_smul] at hr
    exact Or.inr (exists_cobd_of_cocycleClass_eq hr.symm)

namespace IsAssociatedBundle

variable {E B F W : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace W] [MulAction ℤˣ E] [MulAction ℤˣ F]
  {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle ℤˣ p q π)

/-- If `H^{n+1}(B; 𝔽₂) = 0`, the power `f^{n+1}` is the coboundary of an invariant cochain. -/
theorem exists_stepPower_eq_cobd {n : ℕ} (hB : Subsingleton (H B (n + 1))) :
    ∃ g : (Sing E) _⦋n⦌ → 𝔽, (∀ e, g (h.sheetInvolution.map.app _ e) = g e) ∧
      valueCobd (Sing E) 𝔽 n g = stepPower h.sheetInvolution (n + 1) := by
  obtain ⟨a, ha⟩ := h.exists_descend (stepPower_map h.sheetInvolution (n + 1))
  have ha₀ : valueCobd (Sing B) 𝔽 (n + 1) a = 0 := by
    funext σ
    obtain ⟨e, rfl⟩ := h.surjective_down (n + 2) σ
    refine (congrFun (valueCobd_comp_map (TopCat.toSSet.map (TopCat.ofHom p)) a) e).symm.trans ?_
    refine (congrFun (congrArg _ ha) e).trans ?_
    rw [valueCobd_stepPower]
    rfl
  obtain ⟨b, rfl⟩ := acyclicAt_sing hB 𝔽 a ha₀
  refine ⟨b ∘ down (p := p) n, fun e ↦ congrArg b (h.proj_sheetInvolution e), ?_⟩
  exact (valueCobd_comp_map (TopCat.toSSet.map (TopCat.ofHom p)) b).trans ha

end IsAssociatedBundle

end TopComb.WreathSquareSpectral
