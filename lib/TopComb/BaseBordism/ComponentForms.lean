module

public import TopComb.FramedManifolds.Parallelizable
public import TopComb.FramedManifolds.TopClass

@[expose] public section

/-!
# Forms of functionals that are nonzero on every component

Let `Y` be a closed orientable manifold of dimension `d = 2m`, `m` even, not necessarily connected,
and let `φ` be a functional on `Hᵈ(Y; ℝ)` that is not zero on each component. The radical of the
form `(a, b) ↦ φ(a ⌣ b)` on `Hᵐ(Y; ℝ)` is contained in the radical of the form of each functional
`Λ` on `Hᵈ(Y; ℝ)`, `TopComb.BaseBordism.cohomologyCup_eq_zero_of_mem_radical`.
-/

noncomputable section

open Set Topology TopologicalSpace Function TauCeti Module
open TopComb.FramedManifolds

namespace TopComb.BaseBordism

variable {Y G : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G Y] {m d : ℕ}

omit [T2Space Y] [FiniteDimensional ℝ G] in
variable (G) in
include G in
/-- **The decomposition into components**: finitely many connected compact open subsets. -/
theorem exists_components : ∃ (ι : Type) (_ : Fintype ι) (U : ι → Opens Y),
    (∀ i, CompactSpace (U i)) ∧ (∀ i, ConnectedSpace (U i)) ∧
    (∀ i, ∃ y : Y, (U i : Set Y) = connectedComponent y) ∧
    Bijective fun z : Σ i, U i => (z.2 : Y) := by
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace G Y
  have : Finite (ConnectedComponents Y) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents Y)
  have h (c : ConnectedComponents Y) :
      ∃ y : Y, (componentOpens c : Set Y) = connectedComponent y := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨x, connectedComponents_preimage_singleton⟩
  refine ⟨ConnectedComponents Y, this, componentOpens, fun c => ?_, fun c => ?_, h, ?_, fun x =>
    ⟨⟨ConnectedComponents.mk x, x, rfl⟩, rfl⟩⟩
  · exact isCompact_iff_compactSpace.1
      ((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe).isCompact
  · obtain ⟨y, hy⟩ := h c
    exact isConnected_iff_connectedSpace.1 (hy ▸ isConnected_connectedComponent)
  · rintro ⟨c, x, hx⟩ ⟨c', x', hx'⟩ hzw
    obtain rfl : x = x' := hzw
    obtain rfl : c = c' := hx.symm.trans hx'
    rfl

/-- **The radical of the form of `φ`** is contained in the radical of each form, if `φ` is not zero
on each component of `Y`. -/
theorem cohomologyCup_eq_zero_of_mem_radical (o : HomologicalOrientation Y G d)
    (hG : finrank ℝ G = d) (hm : Even m) (h : m + m = d) {φ : AbsH ℝ Y d →ₗ[ℝ] ℝ}
    (hφ : ∀ a : Y, ∃ x, φ x ≠ 0 ∧ ∀ (T : Type) [TopologicalSpace T] (f : C(T, Y)),
      (∀ t, f t ∉ connectedComponent a) → absPull f d x = 0)
    (Λ : AbsH ℝ Y d →ₗ[ℝ] ℝ) (b : AbsH ℝ Y m) (hb : b ∈ (cupForm h φ).radical)
    (a : AbsH ℝ Y m) : Λ (cohomologyCup h a b) = 0 ∧ Λ (cohomologyCup h b a) = 0 := by
  classical
  have hcomm (x y : AbsH ℝ Y m) : cohomologyCup h x y = cohomologyCup h y x := by
    rw [cohomologyCup_comm h h x y, (hm.mul_right m).neg_one_pow, one_smul]
  suffices H : Λ (cohomologyCup h a b) = 0 from ⟨H, (congrArg Λ (hcomm b a)).trans H⟩
  -- the radical in terms of the product
  have hb' (x : AbsH ℝ Y m) : φ (cohomologyCup h x b) = 0 := by
    obtain ⟨h₀, h₁⟩ := QuadraticMap.mem_radical_iff'.1 hb
    have h₁ := h₁ x
    have h₂ : QuadraticMap.polar (cupForm h φ) b x =
        φ (cohomologyCup h b x) + φ (cohomologyCup h x b) :=
      LinearMap.BilinMap.polar_toQuadraticMap _ _
    have h₃ := congrArg φ (hcomm b x)
    rw [QuadraticMap.polar, h₁, h₀] at h₂
    linarith
  obtain ⟨ι, _, U, hU₁, hU₂, hU₃, hU⟩ := exists_components (Y := Y) G
  let s (i) : C(U i, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hs (i) : IsOpenEmbedding (s i) := (U i).isOpenEmbedding'
  let e (n : ℕ) := LinearEquiv.ofBijective _ (bijective_familyPull (k := ℝ) s hs hU n)
  have he (n : ℕ) (x : AbsH ℝ Y n) (i : ι) : e n x i = absPull (s i) n x := rfl
  let σ (n : ℕ) (i : ι) : AbsH ℝ (U i) n →ₗ[ℝ] AbsH ℝ Y n :=
    (e n).symm.toLinearMap ∘ₗ LinearMap.single ℝ (fun i => AbsH ℝ (U i) n) i
  have hσ (n : ℕ) (i : ι) (x) : e n (σ n i x) = Pi.single i x := (e n).apply_symm_apply _
  -- the functional on a component is a multiple of the restriction of `φ`
  have key (i : ι) : ∃ c : ℝ, Λ ∘ₗ σ d i = c • (φ ∘ₗ σ d i) := by
    refine exists_eq_smul (o.comap (hs i)) hG (fun h₀ => ?_) _
    obtain ⟨y, hy⟩ := hU₃ i
    obtain ⟨x, hx, hx'⟩ := hφ y
    refine hx ?_
    have h₁ : x = σ d i (absPull (s i) d x) := (e d).injective (funext fun j => by
      rw [hσ, he]
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj]
        refine hx' _ (s j) fun t ht => hj ?_
        have h₂ : (t : Y) ∈ U i := hy.symm.subset ht
        exact congrArg Sigma.fst (hU.1 (a₁ := ⟨j, t⟩) (a₂ := ⟨i, ⟨t, h₂⟩⟩) rfl))
    rw [h₁]
    exact LinearMap.congr_fun h₀ _
  -- the product with a class concentrated in a component
  have h₂ (i : ι) : cohomologyCup h (σ m i (absPull (s i) m a)) b =
      σ d i (absPull (s i) d (cohomologyCup h a b)) := (e d).injective (funext fun j => by
    rw [hσ, he, absPull_cohomologyCup, ← he, hσ]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, Pi.single_eq_same, absPull_cohomologyCup]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero, LinearMap.zero_apply])
  have h₃ : cohomologyCup h a b = ∑ i, σ d i (absPull (s i) d (cohomologyCup h a b)) :=
    (e d).injective (by
      rw [map_sum]
      simp only [hσ]
      exact (Finset.univ_sum_single (e d (cohomologyCup h a b))).symm)
  rw [h₃, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, hc⟩ := key i
  refine (LinearMap.congr_fun hc _).trans ?_
  change c * φ (σ d i (absPull (s i) d (cohomologyCup h a b))) = 0
  rw [← h₂, hb', mul_zero]

end TopComb.BaseBordism
