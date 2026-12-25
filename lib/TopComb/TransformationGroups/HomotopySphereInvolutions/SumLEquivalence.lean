module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumCylinder
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumEnd
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumTopology

/-!
# Connected sums and `L`-equivalence

Let `K` be a cylinder between involutions `A` and `A'` of a homotopy sphere, `D` an invariant tube
in `K` with ends `φ₀` and `φ₁`, and `ψ` a positive chart of `B`. The sum of `K` and `B × ℝ` along
the tube has the sums of `A` and `B` and of `A'` and `B` as product ends. It is simply connected and
has no homology relative to the lower end. Therefore the two sums are `L`-equivalent.

* `TopComb.SmoothInvolution.IsSumCylinder.exists_end`: the product ends;
* `TopComb.SmoothInvolution.IsNormalTube.lEquivalent`: the sums are `L`-equivalent.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

open DifferentialGeometry.Topology

namespace TopComb

/-- An injective local diffeomorphism on an open set is an open embedding of this set. -/
theorem isOpenEmbedding_restrict {E H E' H' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y] {U : Set X} (hU : IsOpen U)
    {j : X → Y} (hj : ∀ x ∈ U, IsLocalDiffeomorphAt I I' ∞ j x) (hi : InjOn j U) :
    IsOpenEmbedding (fun x : U => j x) := by
  let U' : TopologicalSpace.Opens X := ⟨U, hU⟩
  have h1 : IsLocalDiffeomorph I I' ∞ (j ∘ (Subtype.val : U' → X)) := fun x =>
    (TauCeti.isLocalDiffeomorph_subtype_val x).comp (hg := hj x x.2)
  exact .of_continuous_injective_isOpenMap h1.contMDiff.continuous
    (fun x y h => Subtype.ext (hi x.2 y.2 h)) h1.isOpenMap

namespace SmoothInvolution

open SphereInvolution (inversion)

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] {A A' A₀ : SmoothInvolution n k M}
  {N : Type} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
  {B : SmoothInvolution n k N} {ψ : Euc n → N} {K : Cylinder A A'} {D : Euc n × ℝ → M × ℝ}
  {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (Euc n) ℝ) W]
  [IsManifold (modelQ n) ∞ W] {j₁ : M × ℝ → W} {j₂ : N × ℝ → W} {J : W → W}
  {o : FixedOrientation (modelQ n) (id : W → W) (n + 1)}
  {o' : FixedOrientation (modelQ n) J (k + 1)}

omit [CompactSpace M] in
/-- **The product ends of the sum of a cylinder and a product.** Let the tube `D` be given over the
end `U` of the line by the chart `φ`, and let `K` be there the product of `A₀` with the line. Then a
sum `C` of `A₀` and `B` along `φ` and `ψ` gives a product end of `W`, which consists of the points
of the two parts with second coordinate in the end. -/
theorem IsSumCylinder.exists_end (h : IsSumCylinder K D B ψ j₁ j₂ o o') {U : Set ℝ} (hU : IsOpen U)
    {φ : Euc n → M} {τ₁ τ₂ : ℝ}
    (hD : ∀ v s, s - τ₂ ∈ U ∨ (D (v, s)).2 - τ₁ ∈ U → D (v, s) = (φ v, s - τ₂ + τ₁))
    (hor : A₀.orientation = A.orientation) (hK : ∀ x, ∀ t ∈ U, K (x, t + τ₁) = (A₀ x, t + τ₁))
    (hκ : ∀ x, ∀ t ∈ U, ∀ b, A₀.fixedOrientation.Positive x b →
      K.fo.Positive (x, t + τ₁) (consFrame (0, 1) b))
    {P : Type} [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
    {C : SmoothInvolution n k P} {l₁ : M → P} {l₂ : N → P} (hC : A₀.IsSumAlong B C φ ψ l₁ l₂) :
    ∃ F : P × ℝ → W, C.IsEnd o o' F U ∧
      ∀ S ⊆ U, (∀ p ∈ (axisLine D)ᶜ, j₁ p ∈ F '' {p | p.2 ∈ S} ↔ p.2 - τ₁ ∈ S) ∧
        ∀ p : N × ℝ, p.1 ≠ ψ 0 → (j₂ p ∈ F '' {p | p.2 ∈ S} ↔ p.2 - τ₂ ∈ S) := by
  have hG := h.isGluing
  have hD' : ∀ v, ∀ t ∈ U, D (v, t + τ₂) = (φ v, t + τ₁) := fun v t ht => by
    have := hD v (t + τ₂) (.inl (by rwa [add_sub_cancel_right]))
    rwa [add_sub_cancel_right] at this
  have hax : ∀ x, ∀ t ∈ U, (x, t + τ₁) ∈ (axisLine D)ᶜ ↔ x ≠ φ 0 := fun x t ht => by
    refine not_congr ⟨?_, fun h0 => ⟨(0, t + τ₂), rfl, (hD' 0 t ht).trans (by rw [h0])⟩⟩
    rintro ⟨⟨v, s⟩, hv, hvx⟩
    obtain rfl : v = 0 := hv
    have h1 := hD 0 s (.inr (by rwa [hvx, add_sub_cancel_right]))
    exact (Prod.mk.inj (hvx.symm.trans h1)).1
  have h₁ : A₀.IsEndOn o o' (fun p => j₁ (p.1, p.2 + τ₁)) {φ 0}ᶜ U :=
    isEndOn_shift hG.diffeo₁ hG.injOn₁ h.apply₁ (by
      intro p hp b hb
      refine h.positive₁ p hp b ?_
      simpa only [hor] using hb) h.fixedPositive₁ (fun x hx t ht => (hax x t ht).2 hx) hK hκ
  have h₂ : B.IsEndOn o o' (fun p => j₂ (p.1, p.2 + τ₂)) {ψ 0}ᶜ U :=
    isEndOn_shift (U₁ := {p : N × ℝ | p.1 ≠ ψ 0}) hG.diffeo₂ hG.injOn₂ h.apply₂ h.positive₂
      h.fixedPositive₂ (fun x hx t _ => hx) (fun _ _ _ => rfl)
      fun x t _ b hb => FixedOrientation.prodLine_positive_consFrame.2 hb
  -- The common points of the two parts of the end.
  have hcom : ∀ x y, x ≠ φ 0 → y ≠ ψ 0 → ∀ t ∈ U, ∀ s, j₁ (x, t + τ₁) = j₂ (y, s) →
      s = t + τ₂ ∧ ∃ v, v ≠ 0 ∧ φ v = x ∧ ψ (inversion n v) = y := fun x y hx hy t ht s hxy => by
    obtain ⟨⟨v, s'⟩, hv, h1, h2⟩ := (hG.eq_iff _ ((hax x t ht).2 hx) (y, s) hy).1 hxy
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    have h4 := hD v s' (.inr (by rwa [h1, add_sub_cancel_right]))
    obtain ⟨h5, h6⟩ := Prod.mk.inj (h1.symm.trans h4)
    refine ⟨?_, v, hv, h5.symm, h2⟩
    change s' = s at h3
    linarith
  obtain ⟨F, hF₁, hF₂, hF⟩ := hC.exists_isEnd hU h₁ h₂ (fun v hv t ht => by
      rw [← hD' v t ht]
      exact (hG.eq_iff _ (by
        rw [hD' v t ht]
        exact (hax _ t ht).2 fun h0 => hv (hC.chart₁.injective h0)) (ψ (inversion n v), t + τ₂)
        fun h0 => inversion_ne_zero hv (hC.chart₂.injective h0)).2 ⟨(v, t + τ₂), hv, rfl, rfl⟩)
    fun x y hx hy t ht s _ hxy => by
      obtain ⟨h1, h2⟩ := hcom x y hx hy t ht _ hxy
      exact ⟨by linarith, h2⟩
  have hcov : ∀ c, (∃ x, x ≠ φ 0 ∧ l₁ x = c) ∨ ∃ y, y ≠ ψ 0 ∧ l₂ y = c := fun c => by
    have h1 : c ∈ l₁ '' {φ 0}ᶜ ∪ l₂ '' {ψ 0}ᶜ := hC.cover ▸ mem_univ c
    exact h1
  refine ⟨F, hF, fun S hS => ⟨fun ⟨x, t⟩ hp => ⟨?_, fun ht => ?_⟩,
    fun ⟨y, t⟩ hp => ⟨?_, fun ht => ?_⟩⟩⟩
  · rintro ⟨⟨c, s⟩, hs, hcs⟩
    rcases hcov c with ⟨x', hx', rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hF₁ x' hx' s (hS hs)] at hcs
      have h1 := hG.injOn₁ ((hax x' s (hS hs)).2 hx') hp hcs
      rw [← h1, add_sub_cancel_right]
      exact hs
    · rw [hF₂ y hy s (hS hs)] at hcs
      obtain ⟨⟨v, s'⟩, hv, h1, h2⟩ := (hG.eq_iff _ hp (y, s + τ₂) hy).1 hcs.symm
      obtain rfl : s' = s + τ₂ := (Prod.mk.inj h2).2
      rw [hD' v s (hS hs)] at h1
      rw [← h1, add_sub_cancel_right]
      exact hs
  · have h1 : ((x, t) : M × ℝ) = (x, t - τ₁ + τ₁) := by rw [sub_add_cancel]
    refine ⟨(l₁ x, t - τ₁), ht, ?_⟩
    rw [hF₁ x ((hax x _ (hS ht)).1 (h1 ▸ hp)) _ (hS ht), h1, add_sub_cancel_right]
  · rintro ⟨⟨c, s⟩, hs, hcs⟩
    rcases hcov c with ⟨x', hx', rfl⟩ | ⟨y', hy, rfl⟩
    · rw [hF₁ x' hx' s (hS hs)] at hcs
      obtain ⟨rfl, -⟩ := hcom x' y hx' hp s (hS hs) t hcs
      rw [add_sub_cancel_right]
      exact hs
    · rw [hF₂ y' hy s (hS hs)] at hcs
      have h1 := (Prod.mk.inj (hG.injOn₂ (x₁ := (y', s + τ₂)) hy hp hcs)).2
      change t - τ₂ ∈ S
      rw [← h1, add_sub_cancel_right]
      exact hs
  · refine ⟨(l₂ y, t - τ₂), ht, ?_⟩
    rw [hF₂ y hp _ (hS ht), sub_add_cancel]

variable {hk : k ≤ n} {φ₀ φ₁ : Euc n → M} {a b c : ℝ} [CompactSpace N]
  {P P' : Type} [TopologicalSpace P] [ChartedSpace (Euc n) P] [IsManifold (𝓡 n) ∞ P]
  [TopologicalSpace P'] [ChartedSpace (Euc n) P'] [IsManifold (𝓡 n) ∞ P']
  {C : SmoothInvolution n k P} {C' : SmoothInvolution n k P'} {l₁ : M → P} {l₂ : N → P}
  {l₁' : M → P'} {l₂' : N → P'}

/-- **Sums of `L`-equivalent involutions** (Bredon, *Introduction to Compact Transformation Groups*,
p. 338): the sums of the two ends `A`, `A'` of a cylinder with `B`, along the ends of an invariant
tube and a positive chart of `B`, are `L`-equivalent, for simply connected `M` and sums and a
homotopy sphere `N` of dimension `n ≥ 5`. -/
theorem IsNormalTube.lEquivalent (h5 : 5 ≤ n) (hk0 : k ≠ 0)
    (hN : Nonempty (ContinuousMap.HomotopyEquiv N (USph n)))
    (h : IsNormalTube K hk D φ₀ φ₁ a b c) (hC : A.IsSumAlong B C φ₀ ψ l₁ l₂)
    (hC' : A'.IsSumAlong B C' φ₁ ψ l₁' l₂') [SimplyConnectedSpace M] [SimplyConnectedSpace P]
    [SimplyConnectedSpace P'] : C.LEquivalent C' := by
  have hcP := hC.compactSpace
  have hcP' := hC'.compactSpace
  have hψ := hC.chart₂
  have hDc := h.isLocalDiffeomorph.contMDiff.continuous
  have hU₁ : IsOpen (axisLine D)ᶜ := h.isClosed_axisLine.isOpen_compl
  have hU₂ : IsOpen {p : N × ℝ | p.1 ≠ ψ 0} := isOpen_ne.preimage continuous_fst
  obtain ⟨W, i1, i2, i3, i4, i5, j₁, j₂, J, o, o', hW⟩ := h.exists_sumCylinder hk0 hψ
  have hG := hW.isGluing
  -- The two ends.
  obtain ⟨F, hF, hFS⟩ := hW.exists_end isOpen_Iio (U := Iio 0) (τ₁ := a) (τ₂ := a) (fun v s hs => by
      have h1 : s ≤ a := by
        rcases hs with hs | hs
        · exact (sub_neg.1 hs).le
        · exact not_lt.1 fun h2 => (h.lt_snd v s h2).not_gt (sub_neg.1 hs)
      rw [sub_add_cancel]
      exact h.eq_lo v s h1) rfl (fun x t ht => K.eq_lo x _ (by
        have := h.le_lo
        have ht' : t < 0 := ht
        linarith)) (fun x t ht => K.pos_lo x _ (by
        have := h.le_lo
        have ht' : t < 0 := ht
        linarith)) hC
  obtain ⟨F', hF', hFS'⟩ := hW.exists_end isOpen_Ioi (U := Ioi 0) (τ₁ := b + c) (τ₂ := b)
    (fun v s hs => by
      have h1 : b ≤ s := by
        rcases hs with hs | hs
        · exact (sub_pos.1 hs).le
        · exact not_lt.1 fun h2 => (h.snd_lt v s h2).not_gt (sub_pos.1 hs)
      rw [h.eq_hi v s h1]
      exact Prod.ext rfl (by ring)) K.orientation_eq.symm (fun x t ht => K.eq_hi x _ (by
        have := h.hi_le
        have ht' : 0 < t := ht
        linarith)) (fun x t ht => K.pos_hi x _ (by
        have := h.hi_le
        have ht' : 0 < t := ht
        linarith)) hC'
  have hab : a ≤ b + c := by
    rcases h.le.lt_or_eq with h1 | h1
    · have h2 := h.snd_lt 0 a h1
      rw [h.eq_lo 0 a le_rfl] at h2
      exact h2.le
    · have h2 := h.eq_lo 0 a le_rfl
      rw [h.eq_hi 0 a h1.symm.le] at h2
      exact h1 ▸ (Prod.mk.inj h2).2.symm.le
  -- Open sets of the union.
  have hopen : ∀ Z : Set W, IsOpen ((axisLine D)ᶜ ∩ j₁ ⁻¹' Z) →
      IsOpen ({p : N × ℝ | p.1 ≠ ψ 0} ∩ j₂ ⁻¹' Z) → IsOpen Z := fun Z h1 h2 => by
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    rcases hG.cover w with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [← map_nhds_of_isLocalDiffeomorphAt (hG.diffeo₁ p hp)]
      exact mem_map.2 (mem_of_superset (h1.mem_nhds ⟨hp, hw⟩) inter_subset_right)
    · rw [← map_nhds_of_isLocalDiffeomorphAt (hG.diffeo₂ p hp)]
      exact mem_map.2 (mem_of_superset (h2.mem_nhds ⟨hp, hw⟩) inter_subset_right)
  have hclosed : ∀ (Q : Set W) (S : Set ℝ) (τ₁ τ₂ : ℝ), IsClosed S →
      (∀ p ∈ (axisLine D)ᶜ, j₁ p ∈ Q ↔ p.2 - τ₁ ∈ S) →
      (∀ p : N × ℝ, p.1 ≠ ψ 0 → (j₂ p ∈ Q ↔ p.2 - τ₂ ∈ S)) → IsClosed Q := by
    intro Q S τ₁ τ₂ hS h1 h2
    refine isOpen_compl_iff.1 (hopen _ ?_ ?_)
    · convert hU₁.inter (hS.isOpen_compl.preimage
        (continuous_snd.sub (continuous_const (y := τ₁)))) using 1
      ext p
      exact and_congr_right fun hp => not_congr (h1 p hp)
    · convert hU₂.inter (hS.isOpen_compl.preimage
        (continuous_snd.sub (continuous_const (y := τ₂)))) using 1
      ext p
      exact and_congr_right fun hp => not_congr (h2 p hp)
  -- The topology of the union.
  have h₁ := isOpenEmbedding_restrict hU₁ hG.diffeo₁ hG.injOn₁
  have h₂' := isOpenEmbedding_restrict hU₂ hG.diffeo₂ hG.injOn₂
  let e₂ : ({ψ 0}ᶜ : Set N) × ℝ ≃ₜ {p : N × ℝ | p.1 ≠ ψ 0} :=
    { toFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      invFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h₂ : IsOpenEmbedding fun p : ({ψ 0}ᶜ : Set N) × ℝ => j₂ (p.1, p.2) :=
    h₂'.comp e₂.isOpenEmbedding
  have hm : ∀ p : Euc n × ℝ, p.1 ≠ 0 → D p ∈ (axisLine D)ᶜ := fun p hp ⟨q, hq, hqp⟩ =>
    hp (h.injective hqp ▸ hq)
  have h₃ : IsOpenEmbedding fun p : ({0}ᶜ : Set (Euc n)) × ℝ => j₁ (D (p.1, p.2)) := by
    let e₃ : ({0}ᶜ : Set (Euc n)) × ℝ → ((axisLine D)ᶜ : Set (M × ℝ)) :=
      fun p => ⟨D (p.1, p.2), hm (p.1, p.2) p.1.2⟩
    have h1 : IsOpenEmbedding e₃ := .of_comp _ hU₁.isOpenEmbedding_subtypeVal
      (isOpenEmbedding_punctured h.isOpenEmbedding)
    exact h₁.comp h1
  have hcov : range (fun p : ((axisLine D)ᶜ : Set (M × ℝ)) => j₁ p) ∪
      range (fun p : ({ψ 0}ᶜ : Set N) × ℝ => j₂ (p.1, p.2)) = univ := by
    refine eq_univ_of_forall fun w => (hG.cover w).imp ?_ ?_
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(⟨p.1, hp⟩, p.2), rfl⟩
  have hran : range (fun p : ({0}ᶜ : Set (Euc n)) × ℝ => j₁ (D (p.1, p.2))) =
      range (fun p : ((axisLine D)ᶜ : Set (M × ℝ)) => j₁ p) ∩
        range (fun p : ({ψ 0}ᶜ : Set N) × ℝ => j₂ (p.1, p.2)) := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨⟨_, hm (p.1, p.2) p.1.2⟩, rfl⟩, ⟨(⟨ψ (inversion n p.1), fun h0 =>
        inversion_ne_zero p.1.2 (hψ.injective h0)⟩, p.2), ?_⟩⟩
      exact ((hG.eq_iff _ (hm (p.1, p.2) p.1.2) (ψ (inversion n p.1), p.2) fun h0 =>
        inversion_ne_zero p.1.2 (hψ.injective h0)).2 ⟨(p.1, p.2), p.1.2, rfl, rfl⟩).symm
    · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      obtain ⟨o, ho, h1, -⟩ := (hG.eq_iff _ p.2 (q.1.1, q.2) q.1.2).1 hq.symm
      exact ⟨(⟨o.1, ho⟩, o.2), congrArg j₁ h1⟩
  have := contractibleSpace_compl_of_homotopySphere h5 hN (ψ 0)
  have := FrProd.simplyConnectedSpace_punct (Euc n) (by rw [finrank_euclideanSpace_fin]; omega)
  have := simplyConnectedSpace_compl_line h.isOpenEmbedding (by omega) h.isClosed_axisLine
  have hscW : SimplyConnectedSpace W := simplyConnectedSpace_of_openEmbeddings h₁ h₂ h₃ hcov hran
  have hS₀ := hFS (Iio 0) subset_rfl
  have hD₀ : ∀ p, (D p).2 < a ↔ p.2 < a := fun ⟨v, s⟩ => by
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h2 : s ≤ a := not_lt.1 fun h2 => (h.lt_snd v s h2).not_gt h1
      rwa [h.eq_lo v s h2] at h1
    · rwa [h.eq_lo v s (le_of_lt h1)]
  have hH : relHomologyVanishes W (F '' {p | p.2 ∈ Iio 0}) := by
    refine relHomologyVanishes_of_openEmbeddings h₁ h₂ h₃ hcov hran
      (hF.isOpen_image subset_rfl isOpen_Iio) ?_ ?_ ?_
    · convert relHomologyVanishes_compl_line h.isOpenEmbedding h.isClosed_axisLine
        (S := {p | p.2 < a}) hD₀ (relHomologyVanishes_prod_line M a) using 1
      ext p
      exact (hS₀.1 p p.2).trans sub_neg
    · convert relHomologyVanishes_prod_line ({ψ 0}ᶜ : Set N) a using 1
      ext p
      exact (hS₀.2 (p.1, p.2) p.1.2).trans sub_neg
    · convert relHomologyVanishes_prod_line ({0}ᶜ : Set (Euc n)) a using 1
      ext p
      exact (hS₀.1 _ (hm (p.1, p.2) p.1.2)).trans (sub_neg.trans (hD₀ (p.1, p.2)))
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (modelQ n)
  refine lEquivalent_of_ends h5 (by simp) hW.contMDiff hW.involutive hF hF'
    (fun p q hp hq hpq => ?_) (fun s hs => ?_) (fun s hs => ?_) ?_ hH
  · have h1 : F p ∈ F '' {p | p.2 ∈ Iio 0} := ⟨p, hp, rfl⟩
    have h2 : F p ∈ F' '' {p | p.2 ∈ Ioi 0} := ⟨q, hq, hpq.symm⟩
    have h3 := hFS' (Ioi 0) subset_rfl
    rcases hG.cover (F p) with ⟨r, hr, h4⟩ | ⟨r, hr, h4⟩ <;> rw [← h4] at h1 h2
    · have h5 := sub_neg.1 ((hS₀.1 r hr).1 h1)
      have h6 := sub_pos.1 ((h3.1 r hr).1 h2)
      linarith
    · have h5 := sub_neg.1 ((hS₀.2 r hr).1 h1)
      have h6 := sub_pos.1 ((h3.2 r hr).1 h2)
      linarith [h.le]
  · have h1 := hFS (Iic s) fun t (ht : t ≤ s) => ht.trans_lt hs
    exact hclosed _ (Iic s) a a isClosed_Iic h1.1 h1.2
  · have h1 := hFS' (Ici s) fun t (ht : s ≤ t) => lt_of_lt_of_le hs ht
    exact hclosed _ (Ici s) (b + c) b isClosed_Ici h1.1 h1.2
  · -- The rest is contained in the images of two compact sets.
    have h1 := hFS (Iio (-2)) fun t (ht : t < -2) => show t < 0 by linarith
    have h2 := hFS' (Ioi 2) fun t (ht : 2 < t) => show 0 < t by linarith
    let V : Set (M × ℝ) := D '' {p | p.1 ∈ ball 0 1}
    have hV : IsOpen V := h.isLocalDiffeomorph.isOpenMap _ (isOpen_ball.preimage continuous_fst)
    let K₁ : Set (M × ℝ) := univ ×ˢ Icc (a - 2) (b + c + 2) ∩ Vᶜ
    let K₂ : Set (N × ℝ) := (ψ '' ball 0 1)ᶜ ×ˢ Icc (a - 2) (b + 2)
    have hK₁ : IsCompact K₁ := (isCompact_univ.prod isCompact_Icc).inter_right hV.isClosed_compl
    have hK₂ : IsCompact K₂ :=
      (hψ.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.prod isCompact_Icc
    have hK₁U : K₁ ⊆ (axisLine D)ᶜ := fun p hp ⟨q, hq, hqp⟩ =>
      hp.2 ⟨q, by rw [mem_ofPred_eq, show q.1 = 0 from hq]; exact mem_ball_self one_pos, hqp⟩
    have hK₂U : ∀ p ∈ K₂, p.1 ≠ ψ 0 := fun p hp h0 =>
      hp.1 ⟨0, mem_ball_self one_pos, h0.symm⟩
    refine ((hK₁.image_of_continuousOn fun p hp =>
      (hG.diffeo₁ p (hK₁U hp)).contMDiffAt.continuousAt.continuousWithinAt).union
      (hK₂.image_of_continuousOn fun p hp =>
        (hG.diffeo₂ p (hK₂U p hp)).contMDiffAt.continuousAt.continuousWithinAt)).of_isClosed_subset
      ((hF.isOpen_image (V := Iio (-2)) (fun t (ht : t < -2) => show t < 0 by linarith)
        isOpen_Iio).union (hF'.isOpen_image (V := Ioi 2) (fun t (ht : 2 < t) =>
          show 0 < t by linarith) isOpen_Ioi)).isClosed_compl fun w hw => ?_
    obtain ⟨hw1, hw2⟩ := not_or.1 hw
    -- The bounds of the second coordinate in the two parts.
    have b₁ : ∀ p ∈ (axisLine D)ᶜ, j₁ p = w → p.2 ∈ Icc (a - 2) (b + c + 2) := by
      rintro p hp rfl
      have h3 := mt (h1.1 p hp).2 hw1
      have h4 := mt (h2.1 p hp).2 hw2
      rw [mem_Iio, not_lt] at h3
      rw [mem_Ioi, not_lt] at h4
      exact ⟨by linarith, by linarith⟩
    have b₂ : ∀ p : N × ℝ, p.1 ≠ ψ 0 → j₂ p = w → p.2 ∈ Icc (a - 2) (b + 2) := by
      rintro p hp rfl
      have h3 := mt (h1.2 p hp).2 hw1
      have h4 := mt (h2.2 p hp).2 hw2
      rw [mem_Iio, not_lt] at h3
      rw [mem_Ioi, not_lt] at h4
      exact ⟨by linarith, by linarith⟩
    have hnorm : ∀ v : Euc n, v ≠ 0 → ‖v‖ < 1 → 1 < ‖inversion n v‖ := fun v hv hv1 => by
      rw [norm_inversion]
      exact (one_lt_inv₀ (norm_pos_iff.2 hv)).2 hv1
    rcases hG.cover w with ⟨p, hp, hpw⟩ | ⟨p, hp, hpw⟩
    · by_cases hpV : p ∈ V
      · obtain ⟨⟨v, s⟩, hv, rfl⟩ := hpV
        have hv0 : v ≠ 0 := fun h0 => hp ⟨_, h0, rfl⟩
        have hq : ψ (inversion n v) ≠ ψ 0 := fun h0 => inversion_ne_zero hv0 (hψ.injective h0)
        have h3 : j₂ (ψ (inversion n v), s) = w :=
          ((hG.eq_iff _ hp (ψ (inversion n v), s) hq).2 ⟨(v, s), hv0, rfl, rfl⟩).symm.trans hpw
        refine .inr ⟨_, ⟨?_, b₂ _ hq h3⟩, h3⟩
        rintro ⟨u, hu, huv⟩
        rw [hψ.injective huv, mem_ball_zero_iff] at hu
        exact hu.not_gt (hnorm v hv0 (mem_ball_zero_iff.1 hv))
      · exact .inl ⟨p, ⟨⟨mem_univ _, b₁ p hp hpw⟩, hpV⟩, hpw⟩
    · by_cases hpV : p.1 ∈ ψ '' ball 0 1
      · obtain ⟨y, s⟩ := p
        obtain ⟨u, hu, rfl⟩ := hpV
        have hu0 : u ≠ 0 := fun h0 => hp (by rw [h0])
        have hv0 := inversion_ne_zero hu0
        have hq := hm (inversion n u, s) hv0
        have h3 : j₁ (D (inversion n u, s)) = w := ((hG.eq_iff _ hq (ψ u, s) hp).2
          ⟨(inversion n u, s), hv0, rfl, Prod.ext (congrArg ψ (inversion_inversion u)) rfl⟩).trans
            hpw
        refine .inl ⟨_, ⟨⟨mem_univ _, b₁ _ hq h3⟩, ?_⟩, h3⟩
        rintro ⟨q, hq, hqu⟩
        have h4 : ‖q.1‖ < 1 := mem_ball_zero_iff.1 hq
        rw [h.injective hqu] at h4
        exact h4.not_gt (hnorm u hu0 (mem_ball_zero_iff.1 hu))
      · exact .inr ⟨p, ⟨hpV, b₂ p hp hpw⟩, hpw⟩

end SmoothInvolution

end TopComb
