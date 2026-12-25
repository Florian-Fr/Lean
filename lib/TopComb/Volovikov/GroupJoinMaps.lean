module

public import TopComb.Index.GIndexExtension
public import TopComb.Kneser.CompleteBox
public import TopComb.Spaces.Basic

/-!
# Equivariant maps from joins of copies of a finite group

Let `E_n(G) = groupDeletedJoin G (Fin (n + 1))` be the join of `n + 1` copies of a finite group `G`.

* `TopComb.exists_map_groupDeletedJoin`: there is a `G`-map from `E_n(G)` to every `(n -
  1)`-connected `G`-space.
* `TopComb.exists_extension_groupDeletedJoin`: a `G`-map `E_n(G) → E` without zeros to a linear
  representation `E`, which is homotopic to a constant map through maps without zeros, gives a
  `G`-map `E_{n+1}(G) → E` without zeros.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb

variable {G : Type} [Group G] [Fintype G]

/-- **Maps to highly connected spaces.** There is a `G`-map from the join `E_n(G)` of `n + 1` copies
of `G` to every `(n - 1)`-connected `G`-space `Y`. -/
theorem exists_map_groupDeletedJoin {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] {n : ℕ} (hY : TopologicalSpace.IsConnBelow n Y) :
    ∃ u : (G → Fin (n + 1) → ℝ) → Y, ContinuousOn u (groupDeletedJoin G (Fin (n + 1))) ∧
      ∀ g, ∀ x ∈ groupDeletedJoin G (Fin (n + 1)), u (partShift g x) = g • u x := by
  classical
  let K : AbstractSimplicialComplex (Σ _ : Fin (n + 1), G) :=
    TauCeti.indexedJoin fun _ : Fin (n + 1) => G
  have hKmem : ∀ s : Finset (Σ _ : Fin (n + 1), G),
      s ∈ K ↔ s.Nonempty ∧ ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w := fun s => by
    rw [TauCeti.mem_indexedJoin_iff]; rfl
  have hsm : ∀ (g : G) (s : Finset (Σ _ : Fin (n + 1), G)), s ∈ K → g • s ∈ K := by
    intro g s hs
    rw [hKmem] at hs ⊢
    refine ⟨hs.1.smul_finset, fun v' hv' w' hw' hvw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_smul_finset.1 hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.1 hw'
    exact congrArg (g • ·) (hs.2 v hv w hw hvw)
  have : K.IsSimplicialAction G := ⟨fun g s hs => by
    have h := hsm g s hs
    rwa [Finset.map_eq_image]⟩
  let _ : MulAction G K.Realization := K.realizationMulAction G
  have := K.continuousConstSMul_realization G
  obtain ⟨h, -⟩ := GIndex.exists_equivariant_carrier (K := K) (G := G)
    (C := fun _ => (Set.univ : Set Y)) (AbstractSimplicialComplex.realizationMulAction_smul_val K)
    hsm (fun g s hs h1 => by
      obtain ⟨⟨v, hv⟩, h2⟩ := (hKmem s).1 hs
      have h3 : g • v ∈ s := h1 ▸ Finset.smul_mem_smul_finset hv
      have h4 := h2 _ h3 v hv rfl
      have h5 : g * v.2 = v.2 := eq_of_heq (Sigma.mk.inj_iff.1 h4).2
      exact mul_eq_right.1 h5)
    (fun _ _ _ => subset_rfl) (fun _ _ _ => ⟨hY.1.some, Set.mem_univ _⟩)
    (fun s hs m hc g => by
      refine GIndex.nullhomotopic_univ_of_isConnBelow hY ?_ g
      have h := Finset.card_le_card_of_injOn (t := univ) Sigma.fst (fun _ _ => mem_univ _)
        fun u hu v hv h => ((hKmem s).1 hs).2 u hu v hv h
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega)
    (fun _ _ _ _ => Set.mem_univ _)
  let c : (G → Fin (n + 1) → ℝ) → (Σ _ : Fin (n + 1), G) →₀ ℝ := fun x =>
    Finsupp.equivFunOnFinite.symm fun v => x v.2 v.1
  have hc : ∀ x ∈ groupDeletedJoin G (Fin (n + 1)),
      c x ∈ (AbstractSimplicialComplex.standardGeometricComplex K).space := by
    rintro x ⟨h0, h1, h2⟩
    have hs : ∑ v, c x v = 1 := by
      rw [Fintype.sum_sigma, Finset.sum_comm]
      exact h1
    rw [TauCeti.mem_standardGeometricComplex_space_iff]
    refine ⟨fun v => h0 _ _, ?_, (hKmem _).2 ⟨?_, fun v hv w hw hvw => ?_⟩⟩
    · rwa [Finsupp.sum_fintype _ _ fun _ => rfl]
    · rw [Finsupp.support_nonempty_iff]
      intro h
      simp [h] at hs
    · by_contra hne
      have h3 : v.2 ≠ w.2 := fun h => hne (Sigma.ext hvw (heq_of_eq h))
      have hv' : v.1 ∈ supp (x v.2) := by simpa [supp, c] using hv
      have hw' : v.1 ∈ supp (x w.2) := by rw [hvw]; simpa [supp, c] using hw
      exact Finset.disjoint_left.1 (h2 _ _ h3) hv' hw'
  let z : groupDeletedJoin G (Fin (n + 1)) → K.Realization := fun x => ⟨c x, hc x x.2⟩
  have hz : Continuous z := by
    refine (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.continuous_iff.2 ?_
    refine continuous_pi fun v => ?_
    exact (continuous_apply_apply v.2 v.1).comp continuous_subtype_val
  refine ⟨fun x => if hx : x ∈ groupDeletedJoin G (Fin (n + 1)) then h (z ⟨x, hx⟩) else hY.1.some,
    ?_, fun g x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((map_continuous h).comp hz).congr fun x => ?_
    simp [Set.domRestrict]
  · have hgx := partShift_mem_groupDeletedJoin g hx
    simp only [hx, hgx, dite_eq_left]
    refine Eq.trans ?_ (h.map_smul g _)
    refine congrArg h (Subtype.ext ?_)
    rw [AbstractSimplicialComplex.realizationMulAction_smul_val]
    ext v
    have hv : v = g • (⟨v.1, g⁻¹ * v.2⟩ : Σ _ : Fin (n + 1), G) := by
      rw [Sigma.smul_mk, smul_eq_mul, mul_inv_cancel_left]
    conv_rhs => rw [hv]
    rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
    rfl

theorem isClosed_groupDeletedJoin (G V : Type*) [Fintype G] [Fintype V] :
    IsClosed (groupDeletedJoin G V) := by
  have : groupDeletedJoin G V = {x | ∀ g v, 0 ≤ x g v} ∩ {x | ∑ g, ∑ v, x g v = 1} ∩
      {x | ∀ g h, g ≠ h → ∀ v, x g v = 0 ∨ x h v = 0} := by
    ext x
    simp only [groupDeletedJoin, disjoint_supp_iff, mul_eq_zero, Set.mem_ofPred_eq,
      Set.mem_inter_iff, and_assoc]
  rw [this]
  refine (IsClosed.inter ?_ ?_).inter ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun v =>
      isClosed_le continuous_const (continuous_apply_apply g v)
  · exact isClosed_eq (continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun v _ =>
      continuous_apply_apply g v) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_iInter fun v =>
        (isClosed_eq (continuous_apply_apply g v) continuous_const).union
          (isClosed_eq (continuous_apply_apply h v) continuous_const)

/-- **Extension over the join with one more copy of `G`.** Let `f₀ : E_n(G) → E` be a `G`-map
without zeros to a representation `E`, and let `h` be a homotopy without zeros from `f₀` to a
constant map. Then there is a `G`-map `E_{n+1}(G) → E` without zeros. -/
theorem exists_extension_groupDeletedJoin {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] (ρ : Representation ℝ G E) {n : ℕ}
    (h : ℝ × (G → Fin (n + 1) → ℝ) → E)
    (hc : ContinuousOn h (Set.Icc 0 1 ×ˢ groupDeletedJoin G (Fin (n + 1))))
    (h0 : ∀ g, ∀ x ∈ groupDeletedJoin G (Fin (n + 1)), h (0, partShift g x) = ρ g (h (0, x)))
    {c : E} (h1 : ∀ x ∈ groupDeletedJoin G (Fin (n + 1)), h (1, x) = c)
    (hne : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ groupDeletedJoin G (Fin (n + 1)), h p ≠ 0) (hc0 : c ≠ 0) :
    ∃ f : (G → Fin (n + 2) → ℝ) → E, ContinuousOn f (groupDeletedJoin G (Fin (n + 2))) ∧
      (∀ x ∈ groupDeletedJoin G (Fin (n + 2)), f x ≠ 0) ∧
      ∀ g, ∀ x ∈ groupDeletedJoin G (Fin (n + 2)), f (partShift g x) = ρ g (f x) := by
  classical
  let s : (G → Fin (n + 2) → ℝ) → G → ℝ := fun x g => x g (Fin.last _)
  let y : (G → Fin (n + 2) → ℝ) → G → Fin (n + 1) → ℝ := fun x g v => x g v.castSucc
  let μ : (G → Fin (n + 2) → ℝ) → ℝ := fun x => ∑ g, ∑ v, y x g v
  let D := groupDeletedJoin G (Fin (n + 2))
  let A : G → Set (G → Fin (n + 2) → ℝ) := fun g => {x | x ∈ D ∧ ∀ k, k ≠ g → s x k = 0}
  let φ : G → (G → Fin (n + 2) → ℝ) → E := fun g x =>
    if s x g ≤ 1 / 2 then ρ g (h (2 * s x g, partShift g⁻¹ ((μ x)⁻¹ • y x))) else ρ g c
  have hs0 : ∀ x ∈ D, ∀ g, 0 ≤ s x g := fun x hx g => hx.1 _ _
  have hμ : ∀ g, ∀ x ∈ A g, μ x = 1 - s x g := by
    rintro g x ⟨hx, hg⟩
    have h2 : μ x + ∑ k, s x k = 1 := by
      rw [← hx.2.1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (Fin.sum_univ_castSucc _).symm
    rw [Finset.sum_eq_single g (fun k _ hk => hg k hk) (by simp)] at h2
    linarith
  have hy : ∀ x ∈ D, μ x ≠ 0 → (μ x)⁻¹ • y x ∈ groupDeletedJoin G (Fin (n + 1)) := by
    intro x hx hμx
    have hμ0 : 0 ≤ μ x := Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun v _ => hx.1 _ _
    refine ⟨fun g v => mul_nonneg (inv_nonneg.2 hμ0) (hx.1 _ _), ?_, fun g k hgk => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hμx
    · rw [Finset.disjoint_left]
      intro v hv hv'
      have h2 : ∀ k, v ∈ supp (((μ x)⁻¹ • y x) k) → v.castSucc ∈ supp (x k) := fun k hk => by
        simp only [supp, mem_filter, mem_univ, true_and] at hk ⊢
        exact right_ne_zero_of_mul hk
      exact Finset.disjoint_left.1 (hx.2.2 g k hgk) (h2 g hv) (h2 k hv')
  have hsc : ∀ g, Continuous fun x => s x g := fun g =>
    (continuous_apply (Fin.last (n + 1))).comp (continuous_apply g)
  have hyc : Continuous y := continuous_pi fun g => continuous_pi fun v =>
    (continuous_apply v.castSucc).comp (continuous_apply g)
  have hμc : Continuous μ := continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun v _ =>
    (continuous_apply v).comp ((continuous_apply g).comp hyc)
  have hρ : ∀ g v, ρ g v = 0 → v = 0 := fun g v hv => by
    rw [← ρ.inv_self_apply g v, hv, map_zero]
  have hAclosed : ∀ g, IsClosed (A g) := fun g => by
    have : A g = D ∩ ⋂ k, ⋂ (_ : k ≠ g), {x | s x k = 0} := by
      ext x
      simp [A]
    rw [this]
    exact (isClosed_groupDeletedJoin G _).inter (isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (hsc k) continuous_const)
  -- the homotopy parameters stay in the domain of `h`
  have hdom : ∀ g, ∀ x ∈ A g, s x g ≤ 1 / 2 →
      ((2 * s x g, partShift g⁻¹ ((μ x)⁻¹ • y x)) : ℝ × (G → Fin (n + 1) → ℝ)) ∈
        Set.Icc (0 : ℝ) 1 ×ˢ groupDeletedJoin G (Fin (n + 1)) := fun g x hx hle => by
    refine ⟨⟨?_, ?_⟩, partShift_mem_groupDeletedJoin (x := (μ x)⁻¹ • y x) g⁻¹ ?_⟩
    · exact mul_nonneg zero_le_two (hs0 x hx.1 g)
    · change 2 * s x g ≤ 1
      linarith
    exact hy x hx.1 (by rw [hμ g x hx]; linarith)
  have hφc : ∀ g, ContinuousOn (φ g) (A g) := fun g => by
    have h2 : A g = (A g ∩ {x | s x g ≤ 1 / 2}) ∪ (A g ∩ {x | 1 / 2 ≤ s x g}) := by
      rw [← Set.inter_union_distrib_left]
      refine (Set.inter_eq_left.2 fun x _ => le_total (s x g) (1 / 2)).symm
    rw [h2]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((hAclosed g).inter (isClosed_le (hsc g) continuous_const))
      ((hAclosed g).inter (isClosed_le continuous_const (hsc g)))
    · have h3 : ContinuousOn (fun x => ρ g (h (2 * s x g, partShift g⁻¹ ((μ x)⁻¹ • y x))))
          (A g ∩ {x | s x g ≤ 1 / 2}) := by
        refine (ρ g).continuous_of_finiteDimensional.comp_continuousOn
          (hc.comp ?_ fun x hx => hdom g x hx.1 hx.2)
        refine (continuous_const.mul (hsc g)).continuousOn.prodMk ?_
        have h4 : Continuous (partShift (α := Fin (n + 1) → ℝ) g⁻¹) :=
          continuous_pi fun k => continuous_apply _
        refine h4.comp_continuousOn (ContinuousOn.smul (hμc.continuousOn.inv₀ fun x hx => ?_)
          hyc.continuousOn)
        have h5 : s x g ≤ 1 / 2 := hx.2
        rw [hμ g x hx.1]
        linarith
      exact h3.congr fun x hx => ite_eq_left hx.2
    · refine (continuousOn_const (c := ρ g c)).congr fun x hx => ?_
      by_cases h5 : s x g ≤ 1 / 2
      · have h6 : s x g = 1 / 2 := le_antisymm h5 hx.2
        have h7 := hdom g x hx.1 h5
        simp only [φ, ite_eq_left h5]
        rw [show 2 * s x g = 1 by rw [h6]; norm_num, h1 _ h7.2]
      · exact ite_eq_right h5
  have hcover : ∀ x ∈ D, ∃ g, x ∈ A g := fun x hx => by
    by_cases h2 : ∃ g, s x g ≠ 0
    · obtain ⟨g, hg⟩ := h2
      refine ⟨g, hx, fun k hk => ?_⟩
      by_contra h3
      have h4 : ∀ l, s x l ≠ 0 → Fin.last (n + 1) ∈ supp (x l) := fun l hl => by
        simpa [supp] using hl
      exact Finset.disjoint_left.1 (hx.2.2 k g hk) (h4 k h3) (h4 g hg)
    · push Not at h2
      exact ⟨1, hx, fun k _ => h2 k⟩
  have hagree : ∀ g k x, x ∈ A g → x ∈ A k → φ g x = φ k x := fun g k x hg hk => by
    by_cases hgk : g = k
    · rw [hgk]
    · have h2 : ∀ l, x ∈ A l → s x l = 0 → φ l x = h (0, (μ x)⁻¹ • y x) := fun l hl h3 => by
        have h4 : (μ x)⁻¹ • y x ∈ groupDeletedJoin G (Fin (n + 1)) :=
          hy x hl.1 (by rw [hμ l x hl, h3]; norm_num)
        have h5 : s x l ≤ 1 / 2 := by rw [h3]; norm_num
        simp only [φ, ite_eq_left h5, h3, mul_zero]
        rw [h0 _ _ h4, ρ.self_inv_apply]
      rw [h2 g hg (hk.2 g hgk), h2 k hk (hg.2 k (Ne.symm hgk))]
  let Φ : (G → Fin (n + 2) → ℝ) → E := fun x => if hx : ∃ g, x ∈ A g then φ hx.choose x else 0
  have hΦ : ∀ g, ∀ x ∈ A g, Φ x = φ g x := fun g x hx => by
    have h2 : ∃ g, x ∈ A g := ⟨g, hx⟩
    simp only [Φ, dite_eq_left h2]
    exact hagree _ _ x h2.choose_spec hx
  refine ⟨Φ, ?_, fun x hx => ?_, fun k x hx => ?_⟩
  · have h2 : ContinuousOn Φ (⋃ g, A g) :=
      (locallyFinite_of_finite A).continuousOn_iUnion hAclosed fun g => (hφc g).congr (hΦ g)
    exact h2.mono fun x hx => Set.mem_iUnion.2 (hcover x hx)
  · obtain ⟨g, hg⟩ := hcover x hx
    rw [hΦ g x hg]
    by_cases h2 : s x g ≤ 1 / 2
    · simp only [φ, ite_eq_left h2]
      exact fun h3 => hne _ (hdom g x hg h2) (hρ g _ h3)
    · simp only [φ, ite_eq_right h2]
      exact fun h3 => hc0 (hρ g _ h3)
  · obtain ⟨g, hg⟩ := hcover x hx
    have hkx := partShift_mem_groupDeletedJoin k hx
    have hs' : ∀ l, s (partShift k x) l = s x (k⁻¹ * l) := fun l => rfl
    have hg' : partShift k x ∈ A (k * g) := ⟨hkx, fun l hl => by
      rw [hs']
      exact hg.2 _ fun h2 => hl (by rw [← h2, mul_inv_cancel_left])⟩
    have h2 : s (partShift k x) (k * g) = s x g := by rw [hs', inv_mul_cancel_left]
    have h3 : μ (partShift k x) = μ x := by rw [hμ _ _ hg', hμ _ _ hg, h2]
    have h4 : partShift (k * g)⁻¹ ((μ x)⁻¹ • y (partShift k x)) =
        partShift g⁻¹ ((μ x)⁻¹ • y x) := by
      funext l v
      simp [y, partShift_apply, mul_assoc]
    rw [hΦ g x hg, hΦ _ _ hg']
    simp only [φ, h2, h3, h4]
    split_ifs
    · rw [map_mul]; rfl
    · rw [map_mul]; rfl

end TopComb
