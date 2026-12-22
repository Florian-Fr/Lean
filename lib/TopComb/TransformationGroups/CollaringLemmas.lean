module

public import TopComb.TransformationGroups.CollaringGlue
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lemmas V.1.1–V.1.3

The lemmas of Section V.1 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), pp. 226–227, for a normal paracompact space `B`, with open `F_σ` sets of
`B` (countable unions of closed sets) as the domains of the collars.

* `TopComb.Collaring.exists_cozero_of_iUnion`: an open `F_σ` set of a normal space is the set
  where some map `B → [0, 1]` is positive;
* `TopComb.Collaring.exists_cozero_separating`: a map that is positive on a set `K` and whose
  support has closure in a prescribed open set, over the cozero set of a second map;
* `TopComb.Collaring.exists_homeomorph_eq_id_near` (Lemma V.1.1): a homeomorphism of closed
  neighbourhoods of `U × 0` fixing `Ū × 0` can be modified near `U × 0` to the identity;
* `TopComb.Collaring.exists_collar_eq_near` (Lemma V.1.2): a collar of `U₂` can be modified to
  agree with a collar of `U₁` near `K × 0`;
* `TopComb.Collaring.exists_collar_union` (Lemma V.1.3): tame collars of `U₁` and `U₂` give a
  tame, hence normal, collar of `U₁ ∪ U₂`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function

namespace TopComb

namespace Collaring

/-! ### Open `F_σ` sets as cozero sets -/

section Cozero

variable {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]

/-- **Open `F_σ` sets are cozero sets.** In a normal space, an open set `U = ⋃ₙ Fₙ` with closed
`Fₙ` is the set where some map `ρ : Y → [0, 1]` is positive. -/
theorem exists_cozero_of_iUnion {U : Set Y} (hU : IsOpen U) {F : ℕ → Set Y}
    (hF : ∀ n, IsClosed (F n)) (hUF : U = ⋃ n, F n) :
    ∃ ρ : Y → ℝ, Continuous ρ ∧ (∀ y, 0 ≤ ρ y) ∧ (∀ y, ρ y ≤ 1) ∧ ∀ y, 0 < ρ y ↔ y ∈ U := by
  have hdisj : ∀ n, Disjoint Uᶜ (F n) := fun n =>
    disjoint_compl_left_iff_subset.2 (hUF ▸ subset_iUnion F n)
  choose f hf0 hf1 hf01 using fun n =>
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl (hF n) (hdisj n)
  have hle : ∀ n y, f n y / 2 / 2 ^ n ≤ 1 / 2 / 2 ^ n := fun n y => by
    gcongr
    exact (hf01 n y).2
  have hnn : ∀ n y, 0 ≤ f n y / 2 / 2 ^ n := fun n y => by
    have := (hf01 n y).1
    positivity
  have hsum : ∀ y, Summable fun n => f n y / 2 / 2 ^ n := fun y =>
    (summable_geometric_two' 1).of_nonneg_of_le (hnn · y) (hle · y)
  refine ⟨fun y => ∑' n, f n y / 2 / 2 ^ n, ?_, fun y => tsum_nonneg (hnn · y), fun y => ?_,
    fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact continuous_tsum (fun n => ((f n).continuous.div_const _).div_const _)
      (summable_geometric_two' 1) fun n y => by
        rw [Real.norm_of_nonneg (hnn n y)]
        exact hle n y
  · calc ∑' n, f n y / 2 / 2 ^ n ≤ ∑' n : ℕ, (1 : ℝ) / 2 / 2 ^ n :=
          (hsum y).tsum_le_tsum (hle · y) (summable_geometric_two' 1)
      _ = 1 := tsum_geometric_two' 1
  · by_contra hy
    refine h.ne' ?_
    simp [hf0 _ hy]
  · rw [hUF, mem_iUnion] at h
    obtain ⟨n, hn⟩ := h
    refine (hsum y).tsum_pos (hnn · y) n ?_
    rw [hf1 n hn, Pi.one_apply]
    positivity

/-- **Separating maps over a cozero set.** Let `K` lie in `{α > 0} ∩ {β > 0}` and be closed in
`{β > 0}`, where `β ≤ 1`. Then there is a map `ρ ≥ 0`, positive on `K`, whose support lies in
`{α > 0}` and whose closure meets `{β > 0}` only in `{α > 0}`. -/
theorem exists_cozero_separating {α β : Y → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (hβ1 : ∀ y, β y ≤ 1) {K : Set Y} (hKα : ∀ y ∈ K, 0 < α y) (hKβ : ∀ y ∈ K, 0 < β y)
    (hKc : ∀ y ∈ closure K, 0 < β y → y ∈ K) :
    ∃ ρ : Y → ℝ, Continuous ρ ∧ (∀ y, 0 ≤ ρ y) ∧ (∀ y ∈ K, 0 < ρ y) ∧
      (∀ y, 0 < ρ y → 0 < α y) ∧ ∀ y ∈ closure {y | 0 < ρ y}, 0 < β y → 0 < α y := by
  set a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a (n + 1) = a n / 2 := fun n => by simp only [a, pow_succ]; ring
  set L : ℕ → Set Y := fun n => K ∩ {y | a (n + 1) ≤ β y ∧ β y ≤ a n}
  have hL : ∀ n, IsClosed (L n) := fun n => by
    have hc : IsClosed {y | a (n + 1) ≤ β y ∧ β y ≤ a n} :=
      (isClosed_le continuous_const hβ).inter (isClosed_le hβ continuous_const)
    refine isClosed_of_closure_subset fun y hy => ?_
    have h1 := closure_inter_subset_inter_closure K _ hy
    rw [hc.closure_eq] at h1
    exact ⟨hKc y h1.1 (lt_of_lt_of_le (ha _) h1.2.1), h1.2⟩
  set Z : ℕ → Set Y := fun n =>
    {y | α y ≤ 0} ∪ {y | β y ≤ a (n + 2)} ∪ {y | 2 * a n ≤ β y}
  have hZ : ∀ n, IsClosed (Z n) := fun n =>
    ((isClosed_le hα continuous_const).union (isClosed_le hβ continuous_const)).union
      (isClosed_le continuous_const hβ)
  have hZL : ∀ n, Disjoint (Z n) (L n) := fun n => by
    rw [Set.disjoint_left]
    rintro y ((h | h) | h) ⟨hyK, h1, h2⟩
    · exact absurd h (not_le.2 (hKα y hyK))
    · have : a (n + 2) < a (n + 1) := by rw [ha1 (n + 1)]; linarith [ha (n + 1)]
      simp only [mem_ofPred_eq] at h
      linarith
    · simp only [mem_ofPred_eq] at h
      linarith [ha n]
  choose f hf0 hf1 hf01 using fun n => exists_continuous_zero_one_of_isClosed (hZ n) (hL n) (hZL n)
  set g : ℕ → Y → ℝ := fun n y => max 0 (f n y - 1 / 2) / 2 ^ n
  have hgnn : ∀ n y, 0 ≤ g n y := fun n y => by positivity
  have hgle : ∀ n y, g n y ≤ 1 / 2 / 2 ^ n := fun n y =>
    div_le_div_of_nonneg_right (max_le (by norm_num) (by linarith [(hf01 n y).2]))
      (by positivity)
  have hsum : ∀ y, Summable fun n => g n y := fun y =>
    (summable_geometric_two' 1).of_nonneg_of_le (hgnn · y) (hgle · y)
  set ρ : Y → ℝ := fun y => ∑' n, g n y
  have hρpos : ∀ y, 0 < ρ y → ∃ n, 1 / 2 < f n y := fun y hy => by
    by_contra h
    push Not at h
    refine hy.ne' ?_
    refine (tsum_congr fun n => ?_).trans tsum_zero
    simp only [g, max_eq_left (by linarith [h n] : f n y - 1 / 2 ≤ 0), zero_div]
  have hfα : ∀ n y, 1 / 2 < f n y → 0 < α y := fun n y h => by
    by_contra hy
    rw [hf0 n (Or.inl (Or.inl (not_lt.1 hy)))] at h
    norm_num at h
  refine ⟨ρ, continuous_tsum (fun n => ((continuous_const.max ((f n).continuous.sub
    continuous_const)).div_const _)) (summable_geometric_two' 1) (fun n y => by
      rw [Real.norm_of_nonneg (hgnn n y)]; exact hgle n y),
    fun y => tsum_nonneg (hgnn · y), fun y hy => ?_, fun y hy => ?_, fun y hy hβy => ?_⟩
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (hKβ y hy) (hβ1 y)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    refine (hsum y).tsum_pos (hgnn · y) n ?_
    have : f n y = 1 := by rw [hf1 n ⟨hy, hn1.le, hn2⟩, Pi.one_apply]
    simp only [g, this]
    positivity
  · obtain ⟨n, hn⟩ := hρpos y hy
    exact hfα n y hn
  · by_contra hαy
    have hβ4 : 0 < β y / 4 := by linarith
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hβ4 (by norm_num : (1 / 2 : ℝ) < 1)
    set O : Set Y := {z | β y / 2 < β z} ∩ ⋂ n ∈ Finset.range n₀, {z | f n z < 1 / 2}
    have hO : IsOpen O := (isOpen_lt continuous_const hβ).inter
      (isOpen_biInter_finset fun n _ => isOpen_lt (f n).continuous continuous_const)
    have hyO : y ∈ O := by
      refine ⟨by simp only [mem_ofPred_eq]; linarith, mem_iInter₂.2 fun n _ => ?_⟩
      rw [mem_ofPred_eq, hf0 n (Or.inl (Or.inl (not_lt.1 hαy)))]
      norm_num
    obtain ⟨z, hzO, hz⟩ := mem_closure_iff.1 hy O hO hyO
    obtain ⟨n, hn⟩ := hρpos z hz
    rcases lt_or_ge n n₀ with h | h
    · exact absurd hn (not_lt.2 (mem_iInter₂.1 hzO.2 n (Finset.mem_range.2 h)).le)
    · have han : a n ≤ a n₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      have hz2 : z ∈ Z n := Or.inr (by
        simp only [mem_ofPred_eq]
        have := hzO.1
        simp only [mem_ofPred_eq] at this
        linarith)
      rw [hf0 n hz2] at hn
      norm_num at hn

end Cozero

/-! ### Lemma V.1.1 -/

section Lemma1

variable {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] [ParacompactSpace Y]

/-- **Lemma V.1.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 226). Let
`U = ⋃ₙ Fₙ` be an open `F_σ` set in `Y` (`Fₙ` closed), let `N₁` and `N₂` be open neighbourhoods
of `U × 0` in `Y × J`, and let `f : N̄₁ → N̄₂` be a homeomorphism of structured spaces (for a
structure `s` on `Y`, and `s ∘ pr₁` on `Y × J`) that is the identity on `Ū × 0`. Then there are a
homeomorphism `f' : N̄₁ → N̄₂` of structured spaces and an open neighbourhood `V ⊆ N₁ ∩ N₂` of
`U × 0` with `f' = f` on `N̄₁ - N₁` and `f' = id` on `V`. -/
theorem exists_homeomorph_eq_id_near {S : Type*} (s : Y → S) {U : Set Y} (hU : IsOpen U)
    {F : ℕ → Set Y} (hF : ∀ n, IsClosed (F n)) (hUF : U = ⋃ n, F n)
    {N₁ N₂ : Set (Y × Ico (0 : ℝ) 1)} (hN₁ : IsOpen N₁) (hN₂ : IsOpen N₂)
    (hUN₁ : ∀ y ∈ U, (y, zeroJ) ∈ N₁) (hUN₂ : ∀ y ∈ U, (y, zeroJ) ∈ N₂)
    (f : closure N₁ ≃ₜ closure N₂)
    (hf0 : ∀ y ∈ closure U, ∀ h : (y, zeroJ) ∈ closure N₁,
      (f ⟨(y, zeroJ), h⟩ : Y × Ico (0 : ℝ) 1) = (y, zeroJ))
    (hfs : ∀ p, s (f p : Y × Ico (0 : ℝ) 1).1 = s (p : Y × Ico (0 : ℝ) 1).1) :
    ∃ (f' : closure N₁ ≃ₜ closure N₂) (V : Set (Y × Ico (0 : ℝ) 1)), IsOpen V ∧
      (∀ y ∈ U, (y, zeroJ) ∈ V) ∧ V ⊆ N₁ ∩ N₂ ∧
      (∀ p : closure N₁, (p : Y × Ico (0 : ℝ) 1) ∉ N₁ → f' p = f p) ∧
      (∀ p : closure N₁, (p : Y × Ico (0 : ℝ) 1) ∈ V → (f' p : Y × Ico (0 : ℝ) 1) = p) ∧
      ∀ p, s (f' p : Y × Ico (0 : ℝ) 1).1 = s (p : Y × Ico (0 : ℝ) 1).1 := by
  classical
  set Fm : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1 := fun p =>
    if h : p ∈ closure N₁ then f ⟨p, h⟩ else p
  set Gm : Y × Ico (0 : ℝ) 1 → Y × Ico (0 : ℝ) 1 := fun p =>
    if h : p ∈ closure N₂ then f.symm ⟨p, h⟩ else p
  have hFm : ∀ p : closure N₁, Fm p = f p := fun p => dite_eq_left p.2
  have hGm : ∀ p : closure N₂, Gm p = f.symm p := fun p => dite_eq_left p.2
  have hFmaps : MapsTo Fm (closure N₁) (closure N₂) := fun p hp => by
    rw [hFm ⟨p, hp⟩]; exact (f _).2
  have hGmaps : MapsTo Gm (closure N₂) (closure N₁) := fun p hp => by
    rw [hGm ⟨p, hp⟩]; exact (f.symm _).2
  have hGF : ∀ p ∈ closure N₁, Gm (Fm p) = p := fun p hp => by
    rw [hFm ⟨p, hp⟩, hGm (f ⟨p, hp⟩), f.symm_apply_apply]
  have hFG : ∀ p ∈ closure N₂, Fm (Gm p) = p := fun p hp => by
    rw [hGm ⟨p, hp⟩, hFm (f.symm ⟨p, hp⟩), f.apply_symm_apply]
  have hFc : ContinuousOn Fm (closure N₁) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (closure N₁).domRestrict Fm = fun p => (f p : Y × Ico (0 : ℝ) 1) := funext fun p => hFm p
    rw [this]
    exact continuous_subtype_val.comp f.continuous
  have hGc : ContinuousOn Gm (closure N₂) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (closure N₂).domRestrict Gm = fun p => (f.symm p : Y × Ico (0 : ℝ) 1) :=
      funext fun p => hGm p
    rw [this]
    exact continuous_subtype_val.comp f.symm.continuous
  -- the closed set `f(N̄₁ - N₁)` avoids `U × 0`
  set E : Set (Y × Ico (0 : ℝ) 1) :=
    Subtype.val '' (f '' {p : closure N₁ | (p : Y × Ico (0 : ℝ) 1) ∉ N₁})
  have hE : IsClosed E := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
    (f.isClosedMap _ (hN₁.isClosed_compl.preimage continuous_subtype_val))
  have hUE : ∀ y ∈ U, (y, zeroJ) ∉ E := by
    rintro y hy ⟨_, ⟨q, hq, rfl⟩, hqy⟩
    have h1 : f q = f ⟨(y, zeroJ), subset_closure (hUN₁ y hy)⟩ :=
      Subtype.ext (hqy.trans (hf0 y (subset_closure hy) _).symm)
    have h2 := f.injective h1
    exact hq (by rw [h2]; exact hUN₁ y hy)
  set D := N₁ ∩ N₂ ∩ Eᶜ
  have hD : IsOpen D := (hN₁.inter hN₂).inter hE.isOpen_compl
  obtain ⟨ρ, hρc, -, -, hρU⟩ := exists_cozero_of_iUnion hU hF hUF
  obtain ⟨μ, hμc, hμ0, hμ1, hμρ, hμD⟩ := exists_spindle_subset hρc hD fun y hy =>
    ⟨⟨hUN₁ y ((hρU y).1 hy), hUN₂ y ((hρU y).1 hy)⟩, hUE y ((hρU y).1 hy)⟩
  have hμU : ∀ y, 0 < μ y ↔ y ∈ U := fun y => (hμρ y).trans (hρU y)
  have hS₁ : spindle μ ⊆ closure N₁ := fun p hp => subset_closure (hμD hp).1.1
  have hS₂ : spindle μ ⊆ closure N₂ := fun p hp => subset_closure (hμD hp).1.2
  have hclU : closure {y | 0 < μ y} = closure U := by
    congr 1
    ext y
    exact hμU y
  have hUA₁ : ∀ y ∈ closure U, (y, zeroJ) ∈ closure N₁ := fun y hy =>
    closure_minimal (show U ⊆ (fun z : Y => (z, zeroJ)) ⁻¹' closure N₁ from
        fun z hz => subset_closure (hUN₁ z hz))
      (isClosed_closure.preimage (continuous_id.prodMk continuous_const)) hy
  have hFfix : ∀ y, (y, zeroJ) ∈ closure N₁ → (y, zeroJ) ∈ closure (halfSpindle μ) →
      Fm (y, zeroJ) = (y, zeroJ) := fun y hy hcl => by
    rw [hFm ⟨_, hy⟩]
    exact hf0 y (hclU ▸ fst_mem_closure_of_mem_closure_halfSpindle hcl) hy
  have hGfix : ∀ y, (y, zeroJ) ∈ closure N₂ → (y, zeroJ) ∈ closure (halfSpindle μ) →
      Gm (y, zeroJ) = (y, zeroJ) := fun y hy hcl => by
    have hyU : y ∈ closure U := hclU ▸ fst_mem_closure_of_mem_closure_halfSpindle hcl
    have h1 : f ⟨(y, zeroJ), hUA₁ y hyU⟩ = ⟨(y, zeroJ), hy⟩ :=
      Subtype.ext (hf0 y hyU (hUA₁ y hyU))
    rw [hGm ⟨_, hy⟩, ← h1, f.symm_apply_apply]
  have hf₁maps := mapsTo_straighten hμ0 hμ1 hS₁ hS₂ hFmaps
  have hg₁maps := mapsTo_straighten hμ0 hμ1 hS₂ hS₁ hGmaps
  have hf₁c := straighten_continuousOn hμ0 hμ1 hμc hS₁ hFc hFfix
  have hg₁c := straighten_continuousOn hμ0 hμ1 hμc hS₂ hGc hGfix
  set f' : (closure N₁) ≃ₜ (closure N₂) :=
    { toFun := hf₁maps.restrict _ _ _
      invFun := hg₁maps.restrict _ _ _
      left_inv := fun p => Subtype.ext (straighten_straighten hμ1 hS₁ hGF p.2)
      right_inv := fun p => Subtype.ext (straighten_straighten hμ1 hS₂ hFG p.2)
      continuous_toFun := hf₁c.mapsToRestrict hf₁maps
      continuous_invFun := hg₁c.mapsToRestrict hg₁maps }
  have hf' : ∀ p : closure N₁, (f' p : Y × Ico (0 : ℝ) 1) = straighten μ Fm p := fun p => rfl
  refine ⟨f', halfSpindle μ, isOpen_halfSpindle hμc, fun y hy => ?_,
    fun p hp => (hμD (halfSpindle_subset_spindle hμ0 hp)).1, fun p hp => ?_,
    fun p hp => by rw [hf']; exact straighten_of_mem hp, fun p => ?_⟩
  · change ((zeroJ : Ico (0 : ℝ) 1) : ℝ) < μ y / 2
    rw [coe_zeroJ]
    linarith [(hμU y).2 hy]
  · apply Subtype.ext
    rw [hf', ← hFm]
    refine straighten_eq_self hμ0 hμ1 (fun h => hp (hμD h).1.1) fun h => (hμD h).2 ?_
    rw [hFm]
    exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  · rw [hf']
    rcases straighten_fst (μ := μ) (f := Fm) (p : Y × Ico (0 : ℝ) 1) with h | h
    · rw [h]
    · rw [h, hFm ⟨_, collapse_mem hS₁ p.2⟩, hfs]
      rfl

end Lemma1

/-! ### Lemmas V.1.2 and V.1.3 -/

section Lemmas23

variable {X : Type*} [TopologicalSpace X] {B : Set X} [NormalSpace B] [ParacompactSpace B]

omit [ParacompactSpace B] in
/-- The cozero maps of two open `F_σ` sets. -/
private theorem exists_cozero_pair {U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {F₁ F₂ : ℕ → Set B} (hF₁ : ∀ n, IsClosed (F₁ n)) (hF₂ : ∀ n, IsClosed (F₂ n))
    (hUF₁ : U₁ = ⋃ n, F₁ n) (hUF₂ : U₂ = ⋃ n, F₂ n) :
    ∃ ψ₁ ψ₂ : B → ℝ, Continuous ψ₁ ∧ Continuous ψ₂ ∧ (∀ y, 0 ≤ ψ₁ y) ∧ (∀ y, 0 ≤ ψ₂ y) ∧
      (∀ y, ψ₁ y ≤ 1) ∧ (∀ y, ψ₂ y ≤ 1) ∧ (∀ y, 0 < ψ₁ y ↔ y ∈ U₁) ∧
      ∀ y, 0 < ψ₂ y ↔ y ∈ U₂ := by
  obtain ⟨ψ₁, h1, h2, h3, h4⟩ := exists_cozero_of_iUnion hU₁ hF₁ hUF₁
  obtain ⟨ψ₂, h1', h2', h3', h4'⟩ := exists_cozero_of_iUnion hU₂ hF₂ hUF₂
  exact ⟨ψ₁, ψ₂, h1, h1', h2, h2', h3, h3', h4, h4'⟩

/-- **Lemma V.1.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 226). Let `U₁`
and `U₂` be open `F_σ` sets in `B` and let `K ⊆ U₁ ∩ U₂` be closed relative to `U₁ ∪ U₂`. Let
`h₁` and `h₂` be collars of `U₁` and `U₂` with images `W₁` and `W₂`. Then there is a collar `h₂'`
of `U₂` with image `W₂` which agrees with `h₁` on an open neighbourhood `V ⊆ (U₁ ∩ U₂) × J` of
`K × 0`, and which preserves every structure preserved by `h₁` and `h₂`. -/
theorem exists_collar_eq_near {U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {F₁ F₂ : ℕ → Set B} (hF₁ : ∀ n, IsClosed (F₁ n)) (hF₂ : ∀ n, IsClosed (F₂ n))
    (hUF₁ : U₁ = ⋃ n, F₁ n) (hUF₂ : U₂ = ⋃ n, F₂ n) {K : Set B} (hK : K ⊆ U₁ ∩ U₂)
    (hKc : ∀ y ∈ closure K, y ∈ U₁ ∪ U₂ → y ∈ K) {h₁ h₂ : B × Ico (0 : ℝ) 1 → X}
    (hh₁ : IsCollarOn U₁ h₁) (hh₂ : IsCollarOn U₂ h₂) :
    ∃ h₂' : B × Ico (0 : ℝ) 1 → X, IsCollarOn U₂ h₂' ∧
      h₂' '' (U₂ ×ˢ univ) = h₂ '' (U₂ ×ˢ univ) ∧
      (∃ V : Set (B × Ico (0 : ℝ) 1), IsOpen V ∧ (∀ y ∈ K, (y, zeroJ) ∈ V) ∧
        V ⊆ (U₁ ∩ U₂) ×ˢ univ ∧ EqOn h₂' h₁ V) ∧
      ∀ {S : Type*} (s : X → S), PreservesStructureOn s U₁ h₁ →
        PreservesStructureOn s U₂ h₂ → PreservesStructureOn s U₂ h₂' := by
  obtain ⟨ψ₁, ψ₂, hc₁, hc₂, h0₁, h0₂, h1₁, h1₂, hp₁, hp₂⟩ :=
    exists_cozero_pair hU₁ hU₂ hF₁ hF₂ hUF₁ hUF₂
  have hα : ∀ y, 0 < ψ₁ y * ψ₂ y ↔ y ∈ U₁ ∩ U₂ := fun y => by
    rw [mem_inter_iff, ← hp₁, ← hp₂]
    constructor
    · intro h
      exact ⟨lt_of_le_of_ne (h0₁ y) fun h' => by rw [← h', zero_mul] at h; exact lt_irrefl _ h,
        lt_of_le_of_ne (h0₂ y) fun h' => by rw [← h', mul_zero] at h; exact lt_irrefl _ h⟩
    · rintro ⟨h, h'⟩
      exact mul_pos h h'
  have hβ : ∀ y, 0 < (ψ₁ y + ψ₂ y) / 2 ↔ y ∈ U₁ ∪ U₂ := fun y => by
    rw [mem_union, ← hp₁, ← hp₂]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      linarith [h'.1, h'.2]
    · rintro (h | h) <;> linarith [h0₁ y, h0₂ y]
  obtain ⟨ρ, hρc, -, hρK, hρα, hρcl⟩ := exists_cozero_separating (hc₁.mul hc₂)
    ((hc₁.add hc₂).div_const 2) (fun y => show (ψ₁ y + ψ₂ y) / 2 ≤ 1 by
      linarith [h1₁ y, h1₂ y])
    (fun y hy => (hα y).2 (hK hy)) (fun y hy => (hβ y).2 (Or.inl (hK hy).1))
    fun y hy hβy => hKc y hy ((hβ y).1 hβy)
  obtain ⟨μ, α', d, hμρ⟩ := exists_modData hh₁ hh₂ hρc (fun y hy => (hα y).1 (hρα y hy))
    fun y hy => by
      by_cases hβy : 0 < (ψ₁ y + ψ₂ y) / 2
      · have := (hα y).1 (hρcl y hy hβy)
        exact ⟨fun _ => this.2, fun _ => this.1⟩
      · have := mt (hβ y).2 hβy
        rw [mem_union, not_or] at this
        exact ⟨fun h => absurd h this.1, fun h => absurd h this.2⟩
  refine ⟨modCollar U₁ U₂ h₁ h₂ μ α', d.isCollarOn_modCollar, d.image_modCollar,
    ⟨halfSpindle μ, isOpen_halfSpindle d.μ_cont, fun y hy => ?_, fun p hp => ?_,
      fun p hp => d.modCollar_eq hp⟩, fun s hs₁ hs₂ => d.preservesStructureOn_modCollar hs₁ hs₂⟩
  · change ((zeroJ : Ico (0 : ℝ) 1) : ℝ) < μ y / 2
    rw [coe_zeroJ]
    linarith [(hμρ y).2 (hρK y hy)]
  · have hμ : 0 < μ p.1 := by
      have := mem_halfSpindle.1 hp
      linarith [p.2.2.1]
    exact ⟨(hα _).1 (hρα _ ((hμρ _).1 hμ)), trivial⟩

/-- **Lemma V.1.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 227), for tame
collars. Let `U₁` and `U₂` be open `F_σ` sets in the closed set `B` with tame collars `h₁` and
`h₂` (images `W₁` and `W₂`). Then `U₁ ∪ U₂` has a tame collar `h`, normal in the sense of the
book, with image in `W₁ ∪ W₂`, agreeing with `h₁` on `(U₁ - U₂) × J`, and preserving every
structure preserved by `h₁` and `h₂`. -/
theorem exists_collar_union (hB : IsClosed B) {U₁ U₂ : Set B} (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) {F₁ F₂ : ℕ → Set B} (hF₁ : ∀ n, IsClosed (F₁ n))
    (hF₂ : ∀ n, IsClosed (F₂ n)) (hUF₁ : U₁ = ⋃ n, F₁ n) (hUF₂ : U₂ = ⋃ n, F₂ n)
    {h₁ h₂ : B × Ico (0 : ℝ) 1 → X} (hh₁ : IsCollarOn U₁ h₁) (hh₂ : IsCollarOn U₂ h₂)
    (t₁ : IsTameOn U₁ h₁) (t₂ : IsTameOn U₂ h₂) :
    ∃ h : B × Ico (0 : ℝ) 1 → X, IsCollarOn (U₁ ∪ U₂) h ∧ IsTameOn (U₁ ∪ U₂) h ∧
      IsNormalOn (U₁ ∪ U₂) h ∧
      h '' ((U₁ ∪ U₂) ×ˢ univ) ⊆ h₁ '' (U₁ ×ˢ univ) ∪ h₂ '' (U₂ ×ˢ univ) ∧
      (∀ p ∈ (U₁ \ U₂) ×ˢ (univ : Set (Ico (0 : ℝ) 1)), h p = h₁ p) ∧
      ∀ {S : Type*} (s : X → S), PreservesStructureOn s U₁ h₁ →
        PreservesStructureOn s U₂ h₂ → PreservesStructureOn s (U₁ ∪ U₂) h := by
  obtain ⟨ψ₁, ψ₂, hc₁, hc₂, h0₁, h0₂, -, -, hp₁, hp₂⟩ :=
    exists_cozero_pair hU₁ hU₂ hF₁ hF₂ hUF₁ hUF₂
  obtain ⟨h, hh, th, heq, him, hs⟩ := exists_glue hh₁ hh₂ t₁ t₂ hc₁ hc₂ h0₁ h0₂
    (fun y => (hp₁ y).symm) fun y => (hp₂ y).symm
  exact ⟨h, hh, th, hh.isNormalOn hB th, him, heq, fun s => hs s⟩

end Lemmas23

end Collaring

end TopComb
