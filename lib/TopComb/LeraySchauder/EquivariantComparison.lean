module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Topology.UrysohnsLemma
import TopComb.LeraySchauder.CompactMap
import TopComb.LeraySchauder.FreeZeros
import TopComb.LeraySchauder.SubspaceReduction
import TopComb.Obstruction.DegreeCalculus

/-!
# Comparison of the degrees of equivariant vector fields on a bounded open set

Let a finite group `Γ` act on a Euclidean space `F` in two ways by linear isometries, `τ` on the
source and `ρ` on the target. Let `W` be a bounded open set invariant under `τ`, and let `N` be a
closed invariant set such that `Γ` acts freely on `frontier W \ N`. Two equivariant maps of the
closure of `W`, without zeros on the frontier and equivariantly homotopic without zeros on
`N ∩ frontier W`, have Brouwer degrees that agree modulo the order of `Γ`
(`TopComb.LeraySchauder.card_dvd_brouwerDegree_sub`).

This is the comparison principle of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps* (1996), Theorem 2.1, for maps on a domain of a linear representation.
The frontier of `W` can be an arbitrary compact set. No manifold structure, connectedness or
orientability is assumed.

Extend the two maps and the homotopy to an equivariant map `K` on `ℝ × F`. Choose an invariant
function `μ` that vanishes on the frontier of `W` and equals one near the zeros of the second map
and near the nonfree points `x ∈ W` with `K (t, x) = 0` for some `0 ≤ t ≤ 1`. The map
`Θ x = K (μ x, x)` agrees with the first map on the frontier. The zeros of `Θ` with `μ x = 1` are
those of the second map. All other zeros have trivial stabilizer and contribute a multiple of
`|Γ|`.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti
open scoped Topology

namespace TopComb.LeraySchauder

variable {Γ : Type*} [Group Γ]

private theorem isometry_mul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : F ≃ₗᵢ[ℝ] F) (x : F) : (a * b) x = a (b x) := rfl

/-- A continuous equivariant map from a closed invariant subset of a normal space to a
finite-dimensional orthogonal representation of a finite group extends to an equivariant map. -/
theorem exists_equivariant_extension [Fintype Γ] {X F : Type*} [TopologicalSpace X] [NormalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (τ : Γ →* Equiv.Perm X)
    (hτ : ∀ g, Continuous (τ g)) (ρ : Γ →* (F ≃ₗᵢ[ℝ] F)) {D : Set X} (hD : IsClosed D)
    (hDi : ∀ g, ∀ x ∈ D, τ g x ∈ D) {f : X → F} (hf : ContinuousOn f D)
    (he : ∀ g, ∀ x ∈ D, f (τ g x) = ρ g (f x)) :
    ∃ f' : C(X, F), (∀ g x, f' (τ g x) = ρ g (f' x)) ∧ EqOn f' f D := by
  obtain ⟨G, hG⟩ := exists_continuous_eqOn hD hf
  have hcard : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨⟨fun x => (Fintype.card Γ : ℝ)⁻¹ • ∑ g : Γ, ρ g⁻¹ (G (τ g x)), ?_⟩,
    fun h x => ?_, fun x hx => ?_⟩
  · exact continuous_const.smul (continuous_finsetSum _ fun g _ =>
      (ρ g⁻¹).continuous.comp (G.continuous.comp (hτ g)))
  · simp only [ContinuousMap.coe_mk, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulRight h) fun g => ρ h (ρ g⁻¹ (G (τ g x)))]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulRight, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
    rw [← isometry_mul_apply (ρ h), ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
      one_mul]
  · have h1 (g : Γ) : ρ g⁻¹ (G (τ g x)) = f x := by
      rw [hG (hDi g x hx), he g x hx, ← isometry_mul_apply, ← map_mul, inv_mul_cancel,
        map_one, LinearIsometryEquiv.coe_one, id_eq]
    simp only [ContinuousMap.coe_mk, h1, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

private def permHom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : Γ →* (F ≃ₗᵢ[ℝ] F)) :
    Γ →* Equiv.Perm F where
  toFun g := (τ g).toEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

private def prodPermHom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : Γ →* (F ≃ₗᵢ[ℝ] F)) : Γ →* Equiv.Perm (ℝ × F) where
  toFun g := (Equiv.refl ℝ).prodCongr (τ g).toEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

private theorem card_dvd_brouwerDegree_sub_aux [Fintype Γ] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (τ ρ : Γ →* (F ≃ₗᵢ[ℝ] F)) {W N : Set F}
    (hW : IsOpen W) (hb : Bornology.IsBounded W) (hWi : ∀ g, ∀ x ∈ W, τ g x ∈ W)
    (hN : IsClosed N) (hNi : ∀ g, ∀ x ∈ N, τ g x ∈ N)
    (hfree : ∀ x ∈ frontier W, x ∉ N → ∀ g, τ g x = x → g = 1) {Φ Ψ : F → F}
    (hΦ : ContinuousOn Φ (closure W)) (hΨ : ContinuousOn Ψ (closure W))
    (hΦe : ∀ g, ∀ x ∈ closure W, Φ (τ g x) = ρ g (Φ x))
    (hΨe : ∀ g, ∀ x ∈ closure W, Ψ (τ g x) = ρ g (Ψ x))
    (hΦ0 : ∀ x ∈ frontier W, Φ x ≠ 0) (hΨ0 : ∀ x ∈ frontier W, Ψ x ≠ 0) {K : ℝ × F → F}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ (N ∩ frontier W)))
    (hKe : ∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier W, K (t, τ g x) = ρ g (K (t, x)))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier W, K (t, x) ≠ 0)
    (hKΦ : ∀ x ∈ N ∩ frontier W, K (0, x) = Φ x) (hKΨ : ∀ x ∈ N ∩ frontier W, K (1, x) = Ψ x) :
    (Fintype.card Γ : ℤ) ∣ brouwerDegree Φ W 0 - brouwerDegree Ψ W 0 := by
  classical
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  -- Invariance of the closure and the frontier.
  have hpre (g : Γ) : (τ g).toHomeomorph ⁻¹' W = W := by
    ext x
    refine ⟨fun h => ?_, hWi g x⟩
    have h1 := hWi g⁻¹ _ h
    change τ g⁻¹ (τ g x) ∈ W at h1
    rwa [← isometry_mul_apply, ← map_mul, inv_mul_cancel, map_one,
      LinearIsometryEquiv.coe_one, id_eq] at h1
  have hci (g : Γ) (x : F) (hx : x ∈ closure W) : τ g x ∈ closure W := by
    rw [← hpre g, ← (τ g).toHomeomorph.preimage_closure] at hx
    exact hx
  have hfi (g : Γ) (x : F) (hx : x ∈ frontier W) : τ g x ∈ frontier W := by
    rw [← hpre g, ← (τ g).toHomeomorph.preimage_frontier] at hx
    exact hx
  -- The data on the ends and on the lateral set, and an equivariant extension.
  let f : ℝ × F → F := fun p => if p.1 = 0 then Φ p.2 else if p.1 = 1 then Ψ p.2 else K p
  let D₀ : Set (ℝ × F) := {0} ×ˢ closure W
  let D₁ : Set (ℝ × F) := {1} ×ˢ closure W
  let D₂ : Set (ℝ × F) := Icc 0 1 ×ˢ (N ∩ frontier W)
  have f₀ : EqOn f (fun p => Φ p.2) D₀ := fun p hp => ite_eq_left hp.1
  have f₁ : EqOn f (fun p => Ψ p.2) D₁ := fun p hp => by
    have h : p.1 = 1 := hp.1
    simp only [f, h, one_ne_zero, ite_false, ite_true]
  have f₂ : EqOn f K D₂ := fun p hp => by
    obtain ⟨t, x⟩ := p
    by_cases h : t = 0
    · subst h; simpa only [f, ite_true] using (hKΦ x hp.2).symm
    · by_cases h' : t = 1
      · subst h'; simpa only [f, one_ne_zero, ite_false, ite_true] using (hKΨ x hp.2).symm
      · simp only [f, h, h', ite_false]
  have hD₀ : IsClosed D₀ := isClosed_singleton.prod isClosed_closure
  have hD₁ : IsClosed D₁ := isClosed_singleton.prod isClosed_closure
  have hD₂ : IsClosed D₂ := isClosed_Icc.prod (hN.inter isClosed_frontier)
  have hf : ContinuousOn f (D₀ ∪ D₁ ∪ D₂) := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hD₀ hD₁)
      (hK.congr f₂) (hD₀.union hD₁) hD₂
    · have h : MapsTo Prod.snd D₀ (closure W) := fun p hp => hp.2
      exact (hΦ.comp continuousOn_snd h).congr f₀
    · have h : MapsTo Prod.snd D₁ (closure W) := fun p hp => hp.2
      exact (hΨ.comp continuousOn_snd h).congr f₁
  obtain ⟨L, hLe, hL⟩ := exists_equivariant_extension (prodPermHom τ)
    (fun g => continuous_fst.prodMk ((τ g).continuous.comp continuous_snd)) ρ
    ((hD₀.union hD₁).union hD₂) (by
      rintro g ⟨t, x⟩ ((h | h) | h)
      · exact Or.inl (Or.inl ⟨h.1, hci g x h.2⟩)
      · exact Or.inl (Or.inr ⟨h.1, hci g x h.2⟩)
      · exact Or.inr ⟨h.1, hNi g x h.2.1, hfi g x h.2.2⟩) hf (by
      rintro g ⟨t, x⟩ ((h | h) | h)
      · rw [f₀ h]
        exact (f₀ (x := (t, τ g x)) ⟨h.1, hci g x h.2⟩).trans (hΦe g x h.2)
      · rw [f₁ h]
        exact (f₁ (x := (t, τ g x)) ⟨h.1, hci g x h.2⟩).trans (hΨe g x h.2)
      · rw [f₂ h]
        exact (f₂ (x := (t, τ g x)) ⟨h.1, hNi g x h.2.1, hfi g x h.2.2⟩).trans
          (hKe g t h.1 x h.2))
  have hLe' (g : Γ) (t : ℝ) (x : F) : L (t, τ g x) = ρ g (L (t, x)) := hLe g (t, x)
  have hz : (0 : ℝ) ∈ ({0} : Set ℝ) := mem_singleton 0
  have ho : (1 : ℝ) ∈ ({1} : Set ℝ) := mem_singleton 1
  have hLΦ (x : F) (hx : x ∈ closure W) : L (0, x) = Φ x :=
    (hL (Or.inl (Or.inl ⟨hz, hx⟩))).trans (f₀ (x := (0, x)) ⟨hz, hx⟩)
  have hLΨ (x : F) (hx : x ∈ closure W) : L (1, x) = Ψ x :=
    (hL (Or.inl (Or.inr ⟨ho, hx⟩))).trans (f₁ (x := (1, x)) ⟨ho, hx⟩)
  have hLK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : F) (hx : x ∈ N ∩ frontier W) : L (t, x) ≠ 0 := by
    rw [hL (Or.inr ⟨ht, hx⟩), f₂ (x := (t, x)) ⟨ht, hx⟩]
    exact hK0 t ht x hx
  -- The zeros of `Ψ` and the nonfree points with a zero in their fibre.
  let B : Set F := ⋃ g : {g : Γ // g ≠ 1}, {x | τ g x = x}
  have hB : IsClosed B :=
    isClosed_iUnion_of_finite fun g => isClosed_eq (τ g).continuous continuous_id
  have hBi (g : Γ) (x : F) (hx : x ∈ B) : τ g x ∈ B := by
    obtain ⟨⟨h, hh⟩, hhx⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨⟨g * h * g⁻¹, fun h1 => hh (conj_eq_one_iff.1 h1)⟩, ?_⟩
    change τ (g * h * g⁻¹) (τ g x) = τ g x
    rw [← isometry_mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      isometry_mul_apply]
    exact congrArg (τ g) hhx
  let T : Set (ℝ × F) := (Icc 0 1 ×ˢ (closure W ∩ B)) ∩ L ⁻¹' {0}
  have hT : IsCompact T := (isCompact_Icc.prod (hb.isCompact_closure.inter_right hB)).inter_right
    (isClosed_singleton.preimage L.continuous)
  let Z : Set F := {x ∈ closure W | L (1, x) = 0}
  have hZ : IsClosed Z := isClosed_closure.inter
    (isClosed_eq (L.continuous.comp (by fun_prop)) continuous_const)
  let C : Set F := Prod.snd '' T ∪ Z
  have hC : IsClosed C := (hT.image continuous_snd).isClosed.union hZ
  have hCi (g : Γ) (x : F) (hx : x ∈ C) : τ g x ∈ C := by
    rcases hx with ⟨⟨t, y⟩, hy, rfl⟩ | hx
    · refine Or.inl ⟨(t, τ g y), ⟨⟨hy.1.1, hci g y hy.1.2.1, hBi g y hy.1.2.2⟩, ?_⟩, rfl⟩
      change L (t, τ g y) = 0
      rw [hLe', show L (t, y) = 0 from hy.2, map_zero]
    · exact Or.inr ⟨hci g x hx.1, by rw [hLe', hx.2, map_zero]⟩
  have hCf : Disjoint (frontier W) C := by
    rw [disjoint_left]
    rintro x hx (⟨⟨t, y⟩, hy, rfl⟩ | hx')
    · obtain ⟨⟨g, hg⟩, hgy⟩ := mem_iUnion.1 hy.1.2.2
      have hyN : y ∈ N := by
        by_contra h
        exact hg (hfree y hx h g hgy)
      exact hLK t hy.1.1 y ⟨hyN, hx⟩ hy.2
    · exact hΨ0 x hx ((hLΨ x hx'.1).symm.trans hx'.2)
  -- An invariant function, zero on the frontier and one on `C`.
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_frontier hC hCf
  obtain ⟨h, hhi, hhu⟩ := exists_equivariant_extension (permHom τ) (fun g => (τ g).continuous)
    (1 : Γ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) (isClosed_frontier.union hC) (f := u)
    (fun g x hx => hx.imp (hfi g x) (hCi g x)) u.continuous.continuousOn (by
      rintro g x (hx | hx)
      · exact (hu0 (hfi g x hx)).trans (hu0 hx).symm
      · exact (hu1 (hCi g x hx)).trans (hu1 hx).symm)
  have hh0 (x : F) (hx : x ∈ frontier W) : h x = 0 := (hhu (Or.inl hx)).trans (hu0 hx)
  have hh1 (x : F) (hx : x ∈ C) : h x = 1 := (hhu (Or.inr hx)).trans (hu1 hx)
  have hhi' (g : Γ) (x : F) : h (τ g x) = h x := hhi g x
  let μ : F → ℝ := fun x => max 0 (min 1 (2 * h x))
  have hμ : Continuous μ := by fun_prop
  have hμI (x : F) : μ x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hμ1 (x : F) (hx : 1 / 2 ≤ h x) : μ x = 1 := by
    simp only [μ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hμ0 (x : F) (hx : x ∈ frontier W) : μ x = 0 := by simp [μ, hh0 x hx]
  let Θ : C(F, F) := ⟨fun x => L (μ x, x), by fun_prop⟩
  have hΘe (g : Γ) (x : F) : Θ (τ g x) = ρ g (Θ x) := by
    change L (μ (τ g x), τ g x) = _
    simp only [μ, hhi', hLe']
    rfl
  have hΘΦ (x : F) (hx : x ∈ frontier W) : Θ x = Φ x := by
    change L (μ x, x) = _
    rw [hμ0 x hx, hLΦ x (frontier_subset_closure hx)]
  have hΘΨ (x : F) (hx : x ∈ closure W) (h1 : 1 / 2 ≤ h x) : Θ x = Ψ x := by
    change L (μ x, x) = _
    rw [hμ1 x h1, hLΨ x hx]
  have hΨC (x : F) (hx : x ∈ closure W) (h1 : Ψ x = 0) : x ∈ C :=
    Or.inr ⟨hx, (hLΨ x hx).trans h1⟩
  -- The parts where the invariant function is large and small.
  let W₁ : Set F := W ∩ {x | 1 / 2 < h x}
  let W₂ : Set F := W ∩ {x | h x < 1 / 2}
  have hW₁ : IsOpen W₁ := hW.inter (isOpen_lt continuous_const h.continuous)
  have hW₂ : IsOpen W₂ := hW.inter (isOpen_lt h.continuous continuous_const)
  have hhalf (x : F) (hx : x ∈ closure W) (h1 : 1 / 2 ≤ h x) (h2 : Θ x = 0) : h x = 1 :=
    hh1 x (hΨC x hx ((hΘΨ x hx h1).symm.trans h2))
  have e1 : brouwerDegree Φ W 0 = brouwerDegree Θ W 0 := by
    refine brouwerDegree_eq_of_segment_ne hW hb hΦ Θ.continuous.continuousOn fun t _ x hx => ?_
    rw [hΘΦ x hx, ← add_smul, sub_add_cancel, one_smul]
    exact hΦ0 x hx
  have hΘ0 : (0 : F) ∉ Θ '' frontier W := by
    rintro ⟨x, hx, h1⟩
    exact hΦ0 x hx ((hΘΦ x hx).symm.trans h1)
  have e2 : brouwerDegree Θ W 0 = brouwerDegree Θ W₁ 0 + brouwerDegree Θ W₂ 0 := by
    refine TopComb.brouwerDegree_eq_add hW hW₁ hW₂ inter_subset_left inter_subset_left
      Θ.continuous.continuousOn (isCompact_zeros_of_notMem_image_frontier hW hb
        Θ.continuous.continuousOn hΘ0) (fun x hx h1 => ?_)
      fun x h1 h2 => absurd (show 1 / 2 < h x from h1.2) (show h x < 1 / 2 from h2.2).not_gt
    rcases lt_or_ge (h x) (1 / 2) with h2 | h2
    · exact Or.inr ⟨hx, h2⟩
    · refine Or.inl ⟨hx, ?_⟩
      change 1 / 2 < h x
      rw [hhalf x (subset_closure hx) h2 h1]
      norm_num
  have e3 : brouwerDegree Θ W₁ 0 = brouwerDegree Ψ W 0 := by
    have h1 : EqOn Θ Ψ W₁ := fun x hx => hΘΨ x (subset_closure hx.1) (le_of_lt hx.2)
    rw [brouwerDegree_congr_on h1]
    refine brouwerDegree_subset_of_zeros_subset hW₁ hW inter_subset_left hb hΨ fun x hx h1 => ?_
    refine ⟨by_contra fun h2 => hΨ0 x (hW.frontier_eq ▸ ⟨hx, h2⟩) h1, ?_⟩
    change 1 / 2 < h x
    rw [hh1 x (hΨC x hx h1)]
    norm_num
  have e4 : (Fintype.card Γ : ℤ) ∣ brouwerDegree Θ W₂ 0 := by
    refine card_dvd_brouwerDegree_of_free_zeros τ ρ hW₂ (hb.subset inter_subset_left)
      (fun g x hx => ⟨hWi g x hx.1, by rw [mem_ofPred_eq, hhi']; exact hx.2⟩) Θ hΘe
      (fun x hx h1 => ?_) fun x hx h1 g hg => ?_
    · have hx' : x ∈ closure W := closure_mono inter_subset_left (frontier_subset_closure hx)
      have hxh : h x ≤ 1 / 2 := by
        have h2 (y : F) (hy : y ∈ W₂) : h y < 1 / 2 := hy.2
        have : closure W₂ ⊆ {x | h x ≤ 1 / 2} := closure_minimal (fun y hy => (h2 y hy).le)
          (isClosed_le h.continuous continuous_const)
        exact this (frontier_subset_closure hx)
      by_cases hxW : x ∈ W
      · rcases hxh.eq_or_lt with h2 | h2
        · have := hhalf x hx' h2.ge h1
          rw [h2] at this
          norm_num at this
        · exact (hW₂.frontier_eq ▸ hx).2 ⟨hxW, h2⟩
      · exact hΘ0 ⟨x, hW.frontier_eq ▸ ⟨hx', hxW⟩, h1⟩
    · by_contra hg1
      have : x ∈ C := Or.inl ⟨(μ x, x), ⟨⟨hμI x, subset_closure hx.1,
        mem_iUnion.2 ⟨⟨g, hg1⟩, hg⟩⟩, h1⟩, rfl⟩
      have h2 : h x < 1 / 2 := hx.2
      rw [hh1 x this] at h2
      norm_num at h2
  rw [e1, e2, e3, add_sub_cancel_left]
  exact e4

/-- **Comparison principle.** Let `Γ` be a finite group acting on the Euclidean space `F` by linear
isometries `τ` on the source and `ρ` on the target. Let `W` be a bounded open invariant set and `N`
a closed invariant set such that `Γ` acts freely on `frontier W \ N`. If `Φ` and `Ψ` are equivariant
maps of the closure of `W` without zeros on the frontier, and `K` is an equivariant homotopy
between them without zeros on `N ∩ frontier W`, the degrees of `Φ` and `Ψ` on `W` agree modulo the
order of `Γ`. -/
theorem card_dvd_brouwerDegree_sub [Finite Γ] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (τ ρ : Γ →* (F ≃ₗᵢ[ℝ] F)) {W N : Set F}
    (hW : IsOpen W) (hb : Bornology.IsBounded W) (hWi : ∀ g, ∀ x ∈ W, τ g x ∈ W)
    (hN : IsClosed N) (hNi : ∀ g, ∀ x ∈ N, τ g x ∈ N)
    (hfree : ∀ x ∈ frontier W, x ∉ N → ∀ g, τ g x = x → g = 1) {Φ Ψ : F → F}
    (hΦ : ContinuousOn Φ (closure W)) (hΨ : ContinuousOn Ψ (closure W))
    (hΦe : ∀ g, ∀ x ∈ closure W, Φ (τ g x) = ρ g (Φ x))
    (hΨe : ∀ g, ∀ x ∈ closure W, Ψ (τ g x) = ρ g (Ψ x))
    (hΦ0 : ∀ x ∈ frontier W, Φ x ≠ 0) (hΨ0 : ∀ x ∈ frontier W, Ψ x ≠ 0) {K : ℝ × F → F}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ (N ∩ frontier W)))
    (hKe : ∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier W, K (t, τ g x) = ρ g (K (t, x)))
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N ∩ frontier W, K (t, x) ≠ 0)
    (hKΦ : ∀ x ∈ N ∩ frontier W, K (0, x) = Φ x) (hKΨ : ∀ x ∈ N ∩ frontier W, K (1, x) = Ψ x) :
    (Nat.card Γ : ℤ) ∣ brouwerDegree Φ W 0 - brouwerDegree Ψ W 0 := by
  have := Fintype.ofFinite Γ
  rw [Nat.card_eq_fintype_card]
  -- Transport to a standard Euclidean space.
  let e : EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ F).repr.symm
  let c (σ : Γ →* (F ≃ₗᵢ[ℝ] F)) : Γ →* (EuclideanSpace ℝ (Fin (finrank ℝ F)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ F))) :=
    { toFun := fun g => (e.trans (σ g)).trans e.symm
      map_one' := by ext x; simp
      map_mul' := fun g h => by ext x; simp }
  have hc (σ : Γ →* (F ≃ₗᵢ[ℝ] F)) (g : Γ) (x) : e (c σ g x) = σ g (e x) := by simp [c]
  have hc' (σ : Γ →* (F ≃ₗᵢ[ℝ] F)) (g : Γ) (y : F) : e.symm (σ g y) = c σ g (e.symm y) := by
    simp [c]
  have hdeg (Ξ : F → F) : brouwerDegree Ξ W 0 =
      brouwerDegree (fun x => e.symm (Ξ (e x))) (e ⁻¹' W) 0 := by
    have h := brouwerDegree_conj_continuousLinearEquiv e.symm.toContinuousLinearEquiv Ξ W 0
    rw [map_zero] at h
    rw [← h, show e ⁻¹' W = e.symm.toContinuousLinearEquiv '' W from
      (e.symm.toEquiv.image_eq_preimage_symm W).symm]
    rfl
  have hcl : MapsTo e (closure (e ⁻¹' W)) (closure W) := e.continuous.closure_preimage_subset W
  have hfr : MapsTo e (frontier (e ⁻¹' W)) (frontier W) := e.continuous.frontier_preimage_subset W
  rw [hdeg Φ, hdeg Ψ]
  refine card_dvd_brouwerDegree_sub_aux (c τ) (c ρ) (N := e ⁻¹' N)
    (K := fun p => e.symm (K (p.1, e p.2))) (hW.preimage e.continuous)
    (e.isometry.antilipschitzWith.isBounded_preimage hb)
    (fun g x hx => by rw [mem_preimage, hc]; exact hWi g _ hx) (hN.preimage e.continuous)
    (fun g x hx => by rw [mem_preimage, hc]; exact hNi g _ hx)
    (fun x hx h g hg => hfree (e x) (hfr hx) h g (by rw [← hc, hg]))
    (e.symm.continuous.comp_continuousOn (hΦ.comp e.continuous.continuousOn hcl))
    (e.symm.continuous.comp_continuousOn (hΨ.comp e.continuous.continuousOn hcl))
    (fun g x hx => by rw [hc, hΦe g _ (hcl hx), hc'])
    (fun g x hx => by rw [hc, hΨe g _ (hcl hx), hc'])
    (fun x hx h => hΦ0 _ (hfr hx) (by simpa using h))
    (fun x hx h => hΨ0 _ (hfr hx) (by simpa using h))
    (e.symm.continuous.comp_continuousOn (hK.comp (by fun_prop)
      fun p hp => ⟨hp.1, hp.2.1, hfr hp.2.2⟩))
    (fun g t ht x hx => by
      simp only
      rw [hc, hKe g t ht _ ⟨hx.1, hfr hx.2⟩, hc'])
    (fun t ht x hx h => hK0 t ht _ ⟨hx.1, hfr hx.2⟩ (by simpa using h))
    (fun x hx => by simp only; rw [hKΦ _ ⟨hx.1, hfr hx.2⟩])
    fun x hx => by simp only; rw [hKΨ _ ⟨hx.1, hfr hx.2⟩]

end TopComb.LeraySchauder
