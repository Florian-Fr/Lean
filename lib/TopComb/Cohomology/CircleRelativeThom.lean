module

public import TopComb.Cohomology.CircleRelativeLadder

/-!
# Relative Thom estimate for an oriented plane

Apply the dimension estimate for a ladder of long exact sequences to a
Thom pair and its pullback. The two relative terms in the ladder are
identified by the Thom isomorphisms. Naturality makes the map between
them the ordinary pullback shifted by two degrees. Neither compactness
nor a cofibration condition is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Bundle Module

namespace TopComb.CircleRelative

open PairLocalization

variable {k : Type} [Field k]
local notation "𝕜" => (ModuleCat.of k k)

section Square

variable {X Y X' Y' : TopCat.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'} {n r : ℕ}

/-- A commuting square whose horizontal maps are homotopy equivalences
transports the relative dimension bound along the vertical maps. -/
theorem Width.square (hf : Width (pull 𝕜 f) n r)
    (e : ContinuousMap.HomotopyEquiv X' X) (e' : ContinuousMap.HomotopyEquiv Y' Y)
    (h : ∀ x : X', e' (g x) = f (e x)) : Width (pull 𝕜 g) n r := by
  refine hf.transport (fun i => (e'.singularCohomologyIso 𝕜 k 𝕜 i).toLinearEquiv)
    (fun i => (e.singularCohomologyIso 𝕜 k 𝕜 i).toLinearEquiv) ?_
  intro i x
  have H : g ≫ TopCat.ofHom e'.toFun = TopCat.ofHom e.toFun ≫ f := TopCat.ext h
  have K := congrArg (fun l => TopCat.singularCohomologyMap (R := 𝕜) (k := k) (M := 𝕜) l i) H
  rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp] at K
  change pull 𝕜 g i ((e'.singularCohomologyIso 𝕜 k 𝕜 i).hom x) =
    (e.singularCohomologyIso 𝕜 k 𝕜 i).hom (pull 𝕜 f i x)
  rw [ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom,
    ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom]
  exact ConcreteCategory.congr_hom K x

end Square

/-- Partial sums in the parity of the last degree. -/
def parity (d : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1) with i % 2 = n % 2, d i

theorem parity_step (d : ℕ → ℕ) (i : ℕ) : parity d (i+2) = parity d i + d (i+2) := by
  unfold parity
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ (n := i+2),
    Finset.sum_range_succ (n := i+1), ite_eq_left rfl, ite_eq_right (show (i+1)%2 ≠ (i+2)%2 by omega),
    add_zero, show (i+2)%2 = i%2 by omega]

section Plane

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] (f : C(A,B))

private def zeroSectionEquiv (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    ContinuousMap.HomotopyEquiv B (TotalSpace F E) where
  toFun := ⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩
  invFun := ⟨π F E, FiberBundle.continuous_proj F E⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun z => TotalSpace.mk' F z.2.proj ((z.1 : ℝ) • z.2.2)
    continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul_totalSpace continuous_snd
    map_zero_left := fun z => congrArg (TotalSpace.mk' F z.proj) (zero_smul ℝ z.2)
    map_one_left := fun z => congrArg (TotalSpace.mk' F z.proj) (one_smul ℝ z.2) }⟩

private theorem low (hF : finrank ℝ F = 2) (i : ℕ) (hi : i < 2) :
    Subsingleton (R 𝕜 (thomPair F E) i) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_thomPair (F := F) (E := E) 𝕜 𝕜 (hi.trans_eq hF.symm))

/-- The comparison of the Thom pairs for a pullback has the same
kernel and cokernel dimensions as the comparison of the bases two
degrees lower. -/
theorem width_thom_shift (hF : finrank ℝ F = 2)
    {u : R 𝕜 (thomPair F E) (finrank ℝ F)} (hu : IsThomClass F E u)
    {n r : ℕ} (h : Width (pull 𝕜 (TopCat.ofHom f)) n r) :
    Width (rel 𝕜 (pullbackThomPairMap F E f)) (n+2) r := by
  have hd (i : ℕ) : i + finrank ℝ F = i + 2 := congrArg (i + ·) hF
  have hv := hu.pullback f
  exact h.shift (low (E := (⇑f) *ᵖ E) hF 1 (by decide))
    (fun i => LinearEquiv.ofBijective _
      (TopComb.IsThomClass.bijective_thomMap_of_field 𝕜 hF.ge hu (hd i)))
    (fun i => LinearEquiv.ofBijective _
      (TopComb.IsThomClass.bijective_thomMap_of_field 𝕜 hF.ge hv (hd i)))
    (fun i x => (thomMap_pullback F E (M := 𝕜) f (hd i) u x).symm)

omit [FiniteDimensional ℝ F] in
/-- The zero sections identify the comparison on the total spaces with
the comparison on the bases. -/
theorem width_base {n r : ℕ}
    (h : Width (pull 𝕜 (TopPair.Hom.fst (pullbackThomPairMap F E f))) n r) :
    Width (pull 𝕜 (TopCat.ofHom f)) n r := by
  refine h.square (zeroSectionEquiv F ((⇑f) *ᵖ E)) (zeroSectionEquiv F E) fun x => ?_
  exact (pullbackThomPairMap_fst_apply F E f (zeroSection F ((⇑f) *ᵖ E) x)).symm

/-- The relative dimension estimate for the pullback of an oriented plane.
The input d is any sequence of bounds for the punctured bundles. -/
theorem width_plane (hF : finrank ℝ F = 2)
    {u : R 𝕜 (thomPair F E) (finrank ℝ F)} (hu : IsThomClass F E u)
    (d : ℕ → ℕ)
    (hs : ∀ i, Width (pull 𝕜 (TopPair.Hom.snd (pullbackThomPairMap F E f))) i (d i)) (n : ℕ) :
    Width (pull 𝕜 (TopCat.ofHom f)) n (parity d n) := by
  have small (i : ℕ) (hi : i < 2) : Width (rel 𝕜 (pullbackThomPairMap F E f)) i 0 := by
    have ha : ∀ j, j < 2 → Subsingleton (R 𝕜 (thomPair F E) j) := low hF
    have hb : Subsingleton (R 𝕜 (thomPair F ((⇑f) *ᵖ E)) 0) := low hF 0 (by decide)
    have hc := ha i hi
    have hq : Subsingleton (Coker (rel 𝕜 (pullbackThomPairMap F E f) 0)) := by
      let q := (rel 𝕜 (pullbackThomPairMap F E f) 0).range
      exact @Function.Surjective.subsingleton _ _ _ hb q.mkQ_surjective
    interval_cases i <;> exact AtMost.zero
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show parity d 0 = 0 + d 0 by simp [parity, Finset.sum_filter]]
    exact width_base f (width_ambient _ (small 0 (by decide)) (hs _))
  | one =>
    rw [show parity d 1 = 0 + d 1 by simp [parity, Finset.sum_filter, Finset.sum_range_succ]]
    exact width_base f (width_ambient _ (small 1 (by decide)) (hs _))
  | more i ih _ =>
    rw [parity_step]
    exact width_base f (width_ambient _ (width_thom_shift f hF hu ih) (hs _))

end Plane

end TopComb.CircleRelative
