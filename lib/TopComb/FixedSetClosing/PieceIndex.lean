module

public import TopComb.InvolutionSignature.PieceForm
public import TopComb.FramedManifolds.TopClass

/-!
# The index of a closed manifold that is detected by open pieces

Let a closed oriented manifold `C` contain finitely many disjoint copies of an oriented manifold `V`
which detect the cohomology of the middle dimension. The index of `C` is, up to the sign, the number
of the copies times the index of `V` (`TopComb.FixedSetClosing.cupIndex_eq_of_pieces`).
-/

@[expose] public section

noncomputable section

open Set Topology Function Module TauCeti
open TopComb.FramedManifolds TopComb.InvolutionSignature

namespace TopComb.FixedSetClosing

variable {C V E : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C] [TopologicalSpace V]
  [T2Space V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E C]
  [ChartedSpace E V] {n l : ℕ}

omit [T2Space C] in
/-- The complement of the empty set of a compact space. -/
theorem isCompact_compl_empty : IsCompact (∅ : Set C)ᶜ := by
  rw [compl_empty]
  exact isCompact_univ

/-- **The evaluation on a closed oriented manifold**, as a functional on `Hⁿ(C; ℝ)` in terms of the
functionals of the pairs `(C, F)`. -/
def absFunctional (o : HomologicalOrientation C E (n + 1)) (hn : finrank ℝ E = n + 1) :
    AbsH ℝ C (n + 1) →ₗ[ℝ] ℝ :=
  endFunctional o hn (F := ∅) isCompact_compl_empty ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_toAbs_empty (k := ℝ) (X := C) (n + 1))).symm.toLinearMap

theorem absFunctional_toAbs (o : HomologicalOrientation C E (n + 1)) (hn : finrank ℝ E = n + 1)
    {F : Set C} (hF : IsCompact Fᶜ) (b : PairH ℝ C F (n + 1)) :
    absFunctional o hn (toAbs F (n + 1) b) = endFunctional o hn hF b := by
  have h₁ : (LinearEquiv.ofBijective _ (bijective_toAbs_empty (k := ℝ) (X := C) (n + 1))).symm
      (toAbs F (n + 1) b) = res (empty_subset F) (n + 1) b :=
    (LinearEquiv.symm_apply_eq _).2 (toAbs_res (empty_subset F) (n + 1) b).symm
  exact (congrArg _ h₁).trans
    (endFunctional_res_of_subset o hn isCompact_compl_empty hF (empty_subset F) b)

omit [CompactSpace C] in
/-- **Locality** of the functional of an orientation, for a set and its preimage. -/
theorem endFunctional_pairPull_of_eq (o : HomologicalOrientation C E (n + 1))
    (hn : finrank ℝ E = n + 1) {o' : HomologicalOrientation V E (n + 1)} {u : C(V, C)}
    (hu : IsOpenEmbedding u) (ho : o.comap hu = o') {F : Set C} (hF : IsCompact Fᶜ)
    (hFu : Fᶜ ⊆ range u) {A : Set V} (hA : IsCompact Aᶜ) (hAF : A = u ⁻¹' F) (h : MapsTo u A F)
    (b : PairH ℝ C F (n + 1)) :
    endFunctional o' hn hA (pairPull u h (n + 1) b) = endFunctional o hn hF b := by
  subst hAF ho
  exact endFunctional_comap o hn hu hF hFu hA b

/-- **The index of a closed manifold that is detected by pieces.** Let `uᵢ : V → C` be finitely many
open embeddings with disjoint images into a closed oriented manifold `C` which induce the same
orientation of `V`, and let `A ⊆ V` be a set with compact complement such that
`Hˡ(V, A; ℝ) → Hˡ(V; ℝ)` is bijective, `2l = dim C`. If the classes of `Hˡ(C; ℝ)` are detected by
the restrictions to the pieces, then the index of `C` is, up to the sign, the number of the pieces
times the index of `(V, A)`. -/
theorem cupIndex_eq_of_pieces [ConnectedSpace C] (o : HomologicalOrientation C E (n + 1))
    (hn : finrank ℝ E = n + 1) {o' : HomologicalOrientation V E (n + 1)} {κ : Type} [Fintype κ]
    [Nonempty κ] {u : κ → C(V, C)} (hu : ∀ i, IsOpenEmbedding (u i))
    (hd : ∀ i j x y, u i x = u j y → i = j) (ho : ∀ i, o.comap (hu i) = o') {A : Set V}
    (hA : IsCompact Aᶜ) (h : l + l = n + 1)
    (hb : Bijective (toAbs (k := ℝ) A l))
    (h₀ : ∀ x : AbsH ℝ C l, (∀ i, absPull (u i) l x = 0) → x = 0)
    [FiniteDimensional ℝ (PairH ℝ V A l)] (hne : pairIndex A h (endFunctional o' hn hA) ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      cupIndex h (topEval o hn) =
        ε * (Fintype.card κ * pairIndex A h (endFunctional o' hn hA)) := by
  classical
  let F (i : κ) : Set C := (u i '' Aᶜ)ᶜ
  have hFc (i) : IsCompact (F i)ᶜ := by
    rw [compl_compl]
    exact hA.image (u i).continuous
  have hFo (i) : IsOpen (F i) := isOpen_compl_iff.2 (hA.image (u i).continuous).isClosed
  have hAF (i) : A = u i ⁻¹' F i := by
    ext x
    simp only [F, mem_preimage, mem_compl_iff, (hu i).injective.mem_set_image, not_not]
  have hm (i) : MapsTo (u i) A (F i) := fun x hx ↦ by
    rw [hAF i] at hx
    exact hx
  have hFu (i) : (F i)ᶜ ⊆ range (u i) := by
    rw [compl_compl]
    exact image_subset_range _ _
  have hbe (i) (q : ℕ) : Bijective (pairPull (k := ℝ) (u i) (hm i) q) :=
    bijective_pairPull_of_isOpenEmbedding (hu i) (hA.image (u i).continuous).isClosed
      (image_subset_range _ _) (hm i) (fun x hx ↦ by rw [hAF i]; exact hx) q
  let X (i : κ) : PairH ℝ V A l ≃ₗ[ℝ] PairH ℝ C (F i) l :=
    (LinearEquiv.ofBijective _ (hbe i l)).symm
  have hX (i) (v) : pairPull (u i) (hm i) l (X i v) = v :=
    (LinearEquiv.ofBijective _ (hbe i l)).apply_symm_apply v
  let t (i : κ) : PairH ℝ V A l →ₗ[ℝ] AbsH ℝ C l := toAbs (F i) l ∘ₗ (X i).toLinearMap
  have ht (i) (v) : absPull (u i) l (t i v) = toAbs A l v :=
    (toAbs_pairPull (u i) (hm i) l (X i v)).symm.trans (congrArg _ (hX i v))
  have ht₀ {i j} (hij : i ≠ j) (v) : absPull (u j) l (t i v) = 0 := by
    have hu' : MapsTo (u j) univ (F i) := fun x _ ⟨y, _, hy⟩ ↦ hij (hd i j y x hy)
    have := subsingleton_pairH_univ (k := ℝ) (X := V) l
    refine (toAbs_pairPull (u j) hu' l (X i v)).symm.trans ?_
    rw [Subsingleton.elim (pairPull (u j) hu' l (X i v)) 0, map_zero]
  let Φ : (κ → PairH ℝ V A l) →ₗ[ℝ] AbsH ℝ C l := ∑ i, t i ∘ₗ LinearMap.proj i
  have hΦ (v) : Φ v = ∑ i, t i (v i) := by simp [Φ]
  have hΦu (j) (v) : absPull (u j) l (Φ v) = toAbs A l (v j) := by
    rw [hΦ, map_sum, Finset.sum_eq_single j (fun i _ hi ↦ ht₀ hi _) (by simp), ht]
  have hbΦ : Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ funext fun j ↦ hb.1 ?_, fun x ↦ ?_⟩
    · rw [← hΦu, hv, map_zero]
      exact (map_zero _).symm
    · choose v hv using fun j ↦ hb.2 (absPull (u j) l x)
      refine ⟨v, sub_eq_zero.1 (h₀ _ fun j ↦ ?_)⟩
      rw [map_sub, hΦu, hv, sub_self]
  let μ := absFunctional o hn
  have hcross {i j} (hij : i ≠ j) (v w) : cohomologyCup h (t i v) (t j w) = 0 := by
    refine cohomologyCup_toAbs_eq_zero (hFo i) (hFo j) (eq_univ_of_forall fun x ↦ ?_) h _ _
    by_contra hx
    simp only [F, mem_union, mem_compl_iff, not_or, not_not] at hx
    obtain ⟨⟨y, _, hy⟩, z, _, hz⟩ := hx
    exact hij (hd i j y z (hy.trans hz.symm))
  have hdiag (i) (v) : μ (cohomologyCup h (t i v) (t i v)) =
      pairForm A h (endFunctional o' hn hA) v := by
    have h₁ := toAbs_pairCup h (X i v) (X i v)
    refine (congrArg μ h₁.symm).trans ((absFunctional_toAbs o hn (hFc i) _).trans ?_)
    rw [← endFunctional_pairPull_of_eq o hn (hu i) (ho i) (hFc i) (hFu i) hA (hAF i) (hm i),
      pairPull_pairCup, hX]
    rfl
  have hμ : cupIndex h μ = Fintype.card κ * pairIndex A h (endFunctional o' hn hA) := by
    have h₁ := quadIndex_eq_of_linearEquiv (Q := QuadraticMap.pi fun _ : κ ↦
      pairForm A h (endFunctional o' hn hA)) (Q' := cupForm h μ)
        (LinearEquiv.ofBijective Φ hbΦ) fun v ↦ by
          rw [LinearEquiv.ofBijective_apply, cupForm_apply, hΦ, map_sum, map_sum,
            QuadraticMap.pi_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum, LinearMap.sum_apply, map_sum,
            Finset.sum_eq_single i (fun j _ hj ↦ by rw [hcross hj, map_zero]) (by simp), hdiag]
    rw [cupIndex, ← h₁, quadIndex_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hμ₀ : μ ≠ 0 := fun h₁ ↦ by
    have h₂ : cupIndex h μ = 0 := by
      rw [h₁]
      exact (congrArg quadIndex (QuadraticMap.ext fun x ↦ rfl)).trans quadIndex_zero
    rw [h₂] at hμ
    exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hne hμ.symm
  obtain ⟨c, hc⟩ := exists_eq_smul o hn hμ₀ (topEval o hn)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := (bijective_topEval (k := ℝ) o hn).2 1
    rw [hc, zero_smul] at ha
    exact zero_ne_one ha
  rcases hc₀.lt_or_gt with h₁ | h₁
  · refine ⟨-1, .inr rfl, ?_⟩
    have h₂ : topEval (k := ℝ) o hn = -((-c) • μ) := hc.trans (LinearMap.ext fun x ↦ by simp)
    rw [h₂, cupIndex_neg, cupIndex_smul_of_pos h μ (neg_pos.2 h₁), hμ, neg_one_mul]
  · exact ⟨1, .inl rfl, by rw [hc, cupIndex_smul_of_pos h μ h₁, hμ, one_mul]⟩

end TopComb.FixedSetClosing
