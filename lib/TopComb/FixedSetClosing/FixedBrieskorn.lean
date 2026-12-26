module

public import TopComb.FixedSetClosing.FixedManifolds
public import TopComb.TransformationGroups.InvolutionOrder.OddTheorem

@[expose] public section

/-!
# The fixed sets of the changes of signs on Brieskorn manifolds

Let `T` change the signs of the coordinates in `s` on the Brieskorn manifold `W_a`, where `a_i = 2`
for `i ∈ s`. The extension by zero is a diffeomorphism of the Brieskorn manifold of the other
exponents with the fixed set of `T` (`TopComb.FixedSetClosing.exists_fixedBrieskorn`).
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module

open TopComb.Brieskorn

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} {s : Finset ι}

/-- **Extension by zero** of vectors with coordinates outside of `s`. -/
def extendL (s : Finset ι) : EuclideanSpace ℂ {i // i ∉ s} →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ if h : i ∉ s then z ⟨i, h⟩ else 0
      map_add' := fun z w ↦ PiLp.ext fun i ↦ by
        by_cases h : i ∈ s <;> simp [h]
      map_smul' := fun c z ↦ PiLp.ext fun i ↦ by
        by_cases h : i ∈ s <;> simp [h] }

theorem extendL_apply (z : EuclideanSpace ℂ {i // i ∉ s}) (i : ι) :
    extendL s z i = if h : i ∉ s then z ⟨i, h⟩ else 0 := rfl

theorem extendL_apply_of_notMem (z : EuclideanSpace ℂ {i // i ∉ s}) (i : {i // i ∉ s}) :
    extendL s z i = z i := dite_eq_left i.2

theorem extendL_apply_of_mem (z : EuclideanSpace ℂ {i // i ∉ s}) {i : ι} (hi : i ∈ s) :
    extendL s z i = 0 := dite_eq_right (not_not.2 hi)

theorem injective_extendL : Injective (extendL s) := fun z w h ↦ PiLp.ext fun i ↦ by
  rw [← extendL_apply_of_notMem z i, h, extendL_apply_of_notMem]

/-- A sum over all coordinates of a vector that vanishes in `s`. -/
theorem sum_extend {M : Type*} [AddCommMonoid M] {f : ι → M} (hf : ∀ i ∈ s, f i = 0) :
    ∑ i, f i = ∑ i : {i // i ∉ s}, f i := by
  rw [← Finset.sum_subtype sᶜ (fun i ↦ Finset.mem_compl) f]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hf i (by simpa using hi)).symm

variable [ha : ∀ i, NeZero (a i)]

/-- **Extension by zero** of the points of a Brieskorn manifold. -/
def extendPoint (z : Brieskorn fun i : {i // i ∉ s} ↦ a i) : Brieskorn a :=
  ⟨extendL s z.1, by
    refine ⟨?_, ?_⟩
    · rw [← norm_eq_one z, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        sum_extend (s := s) fun i hi ↦ by rw [extendL_apply_of_mem _ hi]; simp]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [extendL_apply_of_notMem]
    · rw [sum_extend (s := s) fun i hi ↦ by
        rw [extendL_apply_of_mem _ hi, zero_pow (ha i).ne]]
      rw [← sum_pow_eq_zero z]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [extendL_apply_of_notMem]⟩

variable {n d : ℕ} [hn : Fact (2 * Fintype.card ι = n + 3)]
  [hd : Fact (2 * Fintype.card {i // i ∉ s} = d + 3)] (hs : ∀ i ∈ s, a i = 2)

theorem contMDiff_extendPoint : ContMDiff (𝓡 d) (𝓡 n) ∞
    (extendPoint : (Brieskorn fun i : {i // i ∉ s} ↦ a i) → Brieskorn a) :=
  contMDiff_iff.2 ((extendL s).contMDiff.comp contMDiff_coe)

theorem injective_mfderiv_extendPoint (z : Brieskorn fun i : {i // i ∉ s} ↦ a i) :
    Injective (mfderiv (𝓡 d) (𝓡 n) (extendPoint : _ → Brieskorn a) z) := by
  have h1 := mfderiv_comp z
    ((contMDiff_coe (n := n) (extendPoint z)).mdifferentiableAt (by simp))
    ((contMDiff_extendPoint (n := n) (d := d) (a := a) (s := s) z).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp z
    ((extendL s).differentiableAt.mdifferentiableAt (x := z.1))
    ((contMDiff_coe (n := d) z).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, (extendL s).fderiv] at h2
  have h3 : ∀ v : Euc d, tangentIncl (n := n) (extendPoint z)
      (mfderiv (𝓡 d) (𝓡 n) (extendPoint : _ → Brieskorn a) z v : Euc n) =
        extendL s (tangentIncl (n := d) z v) := fun v ↦
    congrArg (fun L : Euc d →L[ℝ] EuclideanSpace ℂ ι ↦ L v) (h1.symm.trans h2)
  intro v w h
  refine injective_tangentIncl (n := d) z (injective_extendL ?_)
  exact (h3 v).symm.trans
    ((congrArg (fun u : Euc n ↦ tangentIncl (n := n) (extendPoint z) u) h).trans (h3 w))

/-- **The fixed set of the change of the signs** of the coordinates in `s` is diffeomorphic to the
Brieskorn manifold of the other exponents, by extension by zero. -/
theorem exists_fixedBrieskorn [ChartedSpace (Euc d) {x : Brieskorn a | signsChange hs x = x}]
    [IsManifold (𝓡 d) ∞ {x : Brieskorn a | signsChange hs x = x}]
    (h : IsSmoothlyEmbedded (Euc d) (𝓡 n)
      (Subtype.val : {x : Brieskorn a | signsChange hs x = x} → Brieskorn a)) :
    ∃ D : (Brieskorn fun i : {i // i ∉ s} ↦ a i) ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯
      {x : Brieskorn a | signsChange hs x = x}, ∀ z, (D z : Brieskorn a) = extendPoint z := by
  let g : (Brieskorn fun i : {i // i ∉ s} ↦ a i) → {x : Brieskorn a | signsChange hs x = x} :=
    fun z ↦ ⟨extendPoint z, (signsChange_eq_iff hs).2 fun i hi ↦ extendL_apply_of_mem z.1 hi⟩
  have hg : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ g := fun z ↦
    isLocalDiffeomorphAt_restrict (I := 𝓡 n) (K := Euc n) (by simp) contMDiff_extendPoint
      (injective_mfderiv_extendPoint z) h
      ((Diffeomorph.refl (𝓡 n) (Brieskorn a) ∞).isLocalDiffeomorph _) (.of_forall fun _ ↦ rfl)
  have hb : Bijective g := by
    refine ⟨fun z w hzw ↦ Subtype.ext (injective_extendL ?_), fun x ↦ ?_⟩
    · exact congrArg (fun x ↦ x.1.1) hzw
    · have hx := (signsChange_eq_iff hs).1 x.2
      have h1 : ∀ i ∈ s, x.1.1 i ^ a i = 0 := fun i hi ↦ by rw [hx i hi, zero_pow (ha i).ne]
      refine ⟨⟨WithLp.toLp 2 fun i ↦ x.1.1 i, ?_, ?_⟩,
        Subtype.ext (Subtype.ext (PiLp.ext fun i ↦ ?_))⟩
      · rw [← norm_eq_one x.1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          sum_extend (s := s) (f := fun i ↦ ‖x.1.1 i‖ ^ 2) fun i hi ↦ by
            rw [hx i hi, norm_zero, zero_pow two_ne_zero]]
      · exact (sum_extend h1).symm.trans (sum_pow_eq_zero x.1)
      · by_cases hi : i ∈ s
        · exact (extendL_apply_of_mem _ hi).trans (hx i hi).symm
        · exact extendL_apply_of_notMem _ ⟨i, hi⟩
  exact ⟨hg.diffeomorphOfBijective hb, fun z ↦
    congrArg Subtype.val (congrFun (hg.coe_diffeomorphOfBijective hb) z)⟩

end TopComb.FixedSetClosing
