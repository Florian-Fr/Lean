import SphericalRips.RipsRightMultiGlue
import SphericalRips.RipsRightLevel

/-!
# Leaving a critical bound with finitely many rigid configurations

Manuscript, Proposition `prop:right`, at a critical bound `t` where the tuples failing an
admissible condition `C₀` are exactly the copies of finitely many pairwise non-congruent rigid
configurations `X j` (`RigidModelFamily`; at `r₉` on `S²` these are the nonagon pyramid and the
stacked configuration `Σ`). Without any semialgebraic input:

* `RigidModelFamily.exists_sepRad`: a radius `δ₀ > 0` such that no unit tuple is within `δ₀` of
  copies of two different configurations of the family (Gram gap and non-congruence), and
  `δ₀` is below half the distance between distinct points of every configuration;
* `NearCopy`, `nearCopy_image_iff`: being within `δ₀` of a copy of `X j` is a property of the
  set of points of a tuple;
* `exists_level_near_family`: by compactness, at closed bounds slightly above `t` every tuple
  failing `C₀` is near a copy of some `X j`;
* `cAdm_piece`, `pieceCover_of`: the tuples failing `C₀` and near copies of `X j` form open and
  closed pieces, one for each `j`;
* `RigidModelFamily.rigidModel_piece`: on its piece, each `X j` is a rigid model
  (`RigidModel`) for the condition `pieceCond`;
* `exists_pairData_right_family`: pair data for `(E_N(t), A_N(t)) ↪ (E_N(b), A_N(b))`, glued from
  descent for the part with property `C₀` and the collapse onto `X j` on the piece of `j`;
* `bLaw_right_rigidFamily`: **the proposition**: `B'_N(t) ↪ B'_N(b)` is a homotopy equivalence
  for every `N` and `b ∈ (t, t + ε)`.
-/

noncomputable section

open Finset Topology Filter Real
open scoped RealInnerProductSpace

namespace SphericalRips.Law

variable {m q q' N : ℕ}

/-! ## Finite families of rigid configurations -/

/-- **Rigid model data for a finite family** at the closed pair bound `-αt`: every `X j` is an
injective spanning unit configuration with pair bound `-αt`; every copy `L ∘ X j ∘ c` fails `C₀`;
every labeled tuple with full positive span at pair bound `-αt` failing `C₀` is a copy of some
`X j`; and no tuple is a copy of two different configurations of the family. -/
structure RigidModelFamily (m : ℕ) {ι : Type*} (αt : ℝ) (C₀ : Finset (Eu m) → Prop)
    (X : ι → Σ q : ℕ, Fin q → Eu m) : Prop where
  spans : ∀ j, Spans (X j).2
  unit : ∀ j a, ‖(X j).2 a‖ = 1
  bound : ∀ j a b, -αt ≤ ⟪(X j).2 a, (X j).2 b⟫
  inj : ∀ j, Function.Injective (X j).2
  model : ∀ j {N : ℕ} (y : Fin N → Eu m), IsModel (X j).2 y → ¬ C₀ (univ.image y)
  classify : ∀ {N : ℕ} (y : Fin N → Eu m), y ∈ bandTup m (Fin N) αt → FullPosSpan y →
    ¬ C₀ (univ.image y) → ∃ j, IsModel (X j).2 y
  noncongr : ∀ j j', j ≠ j' → ∀ {N : ℕ} (y : Fin N → Eu m), IsModel (X j).2 y →
    ¬ IsModel (X j').2 y

theorem NearModel.mono {Y : Fin q → Eu m} {δ δ' : ℝ} {y : Fin N → Eu m}
    (h : NearModel Y δ y) (hle : δ ≤ δ') : NearModel Y δ' y := by
  obtain ⟨L, c, hc, hL⟩ := h
  exact ⟨L, c, hc, fun i => (hL i).trans_le hle⟩

/-! ## Separation -/

/-- **Copies of non-congruent configurations are separated**: for small `δ` no unit tuple is
within `δ` of a copy of `Y` and of a copy of `Y'` (equal Gram matrices give congruent tuples). -/
theorem eventually_not_near_both {Y : Fin q → Eu m} {Y' : Fin q' → Eu m}
    (hu : ∀ a, ‖Y a‖ = 1) (hu' : ∀ a, ‖Y' a‖ = 1)
    (hnc : ∀ {N : ℕ} (y : Fin N → Eu m), IsModel Y y → ¬ IsModel Y' y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) (y : Fin N → Eu m), (∀ i, ‖y i‖ = 1) →
      NearModel Y δ y → ¬ NearModel Y' δ y := by
  set Z : Fin (q + q') → Eu m := fun u => Sum.elim Y Y' (finSumFinEquiv.symm u)
  obtain ⟨γ, hγ, hgap⟩ := exists_gram_gap Z
  have hZl : ∀ a, Z (finSumFinEquiv (Sum.inl a)) = Y a := fun a => by
    simp only [Z, Equiv.symm_apply_apply, Sum.elim_inl]
  have hZr : ∀ a, Z (finSumFinEquiv (Sum.inr a)) = Y' a := fun a => by
    simp only [Z, Equiv.symm_apply_apply, Sum.elim_inr]
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < γ / 4 by positivity)] with δ hδ N y hyu
    ⟨L, c, h⟩ ⟨L', c', h'⟩
  have hgram : ∀ i k, ⟪Y (c i), Y (c k)⟫ = ⟪Y' (c' i), Y' (c' k)⟫ := by
    intro i k
    by_contra hne
    have hg := hgap (finSumFinEquiv (Sum.inl (c i))) (finSumFinEquiv (Sum.inl (c k)))
      (finSumFinEquiv (Sum.inr (c' i))) (finSumFinEquiv (Sum.inr (c' k)))
      (by rwa [hZl, hZl, hZr, hZr])
    rw [hZl, hZl, hZr, hZr] at hg
    have e1 : |⟪L (Y (c i)), L (Y (c k))⟫ - ⟪y i, y k⟫| < 2 * δ := by
      refine (inner_sub_le (hyu i) (by rw [LinearIsometryEquiv.norm_map, hu])).trans_lt ?_
      have := h.2 i; have := h.2 k
      have := norm_sub_rev (L (Y (c i))) (y i); have := norm_sub_rev (L (Y (c k))) (y k)
      linarith
    have e2 : |⟪L' (Y' (c' i)), L' (Y' (c' k))⟫ - ⟪y i, y k⟫| < 2 * δ := by
      refine (inner_sub_le (hyu i) (by rw [LinearIsometryEquiv.norm_map, hu'])).trans_lt ?_
      have := h'.2 i; have := h'.2 k
      have := norm_sub_rev (L' (Y' (c' i))) (y i); have := norm_sub_rev (L' (Y' (c' k))) (y k)
      linarith
    rw [LinearIsometryEquiv.inner_map_map] at e1 e2
    have h3 := abs_sub_le ⟪Y (c i), Y (c k)⟫ ⟪y i, y k⟫ ⟪Y' (c' i), Y' (c' k)⟫
    rw [abs_sub_comm ⟪y i, y k⟫] at h3
    linarith [hδ.2]
  obtain ⟨S, hS⟩ := exists_linearIsometryEquiv_of_inner_eq (Y ∘ c) (Y' ∘ c') hgram
  exact hnc (fun i => Y' (c' i)) ⟨S, c, h.1, fun i => (hS i).symm⟩
    ⟨LinearIsometryEquiv.refl ℝ _, c', h'.1, fun i => rfl⟩

/-- Distinct points of an injective configuration are uniformly apart. -/
theorem eventually_point_gap {Y : Fin q → Eu m} (hinj : Function.Injective Y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a a', a ≠ a' → 2 * δ ≤ ‖Y a - Y a'‖ := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun a' => ?_
  by_cases h : a = a'
  · exact Eventually.of_forall fun _ h' => absurd h h'
  · have hpos : 0 < ‖Y a - Y a'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne h))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with δ hδ _
    linarith [hδ.2]

variable {ι : Type*} {αt : ℝ} {C₀ : Finset (Eu m) → Prop} {X : ι → Σ q : ℕ, Fin q → Eu m}

/-- **A separating radius** for a finite family. -/
theorem RigidModelFamily.exists_sepRad [Finite ι] (hM : RigidModelFamily m αt C₀ X) :
    ∃ δ, 0 < δ ∧ (∀ j j' (N : ℕ) (y : Fin N → Eu m), (∀ i, ‖y i‖ = 1) →
      NearModel (X j).2 δ y → NearModel (X j').2 δ y → j = j') ∧
      ∀ j a a', a ≠ a' → 2 * δ ≤ ‖(X j).2 a - (X j).2 a'‖ := by
  have h1 : ∀ p : ι × ι, ∀ᶠ δ in 𝓝[>] (0 : ℝ), p.1 ≠ p.2 → ∀ (N : ℕ) (y : Fin N → Eu m),
      (∀ i, ‖y i‖ = 1) → NearModel (X p.1).2 δ y → ¬ NearModel (X p.2).2 δ y := by
    rintro ⟨j, j'⟩
    by_cases h : j = j'
    · exact Eventually.of_forall fun _ hne => absurd h hne
    · filter_upwards [eventually_not_near_both (hM.unit j) (hM.unit j') (hM.noncongr j j' h)]
        with δ hδ _ using hδ
  have h2 : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a a', a ≠ a' → 2 * δ ≤ ‖(X j).2 a - (X j).2 a'‖ :=
    fun j => eventually_point_gap (hM.inj j)
  obtain ⟨δ, ⟨h1δ, h2δ⟩, hδ⟩ :=
    (((eventually_all.mpr h1).and (eventually_all.mpr h2)).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun j j' N y hy hn hn' => ?_, h2δ⟩
  by_contra hne
  exact h1δ (j, j') hne N y hy hn hn'

/-! ## Nearness as a property of sets -/

/-- `S` is the set of points of a tuple that is within `δ` of a copy of `Y`, label by label. -/
def NearCopy (Y : Fin q → Eu m) (δ : ℝ) (S : Finset (Eu m)) : Prop :=
  ∃ (N : ℕ) (y : Fin N → Eu m), univ.image y = S ∧ NearModel Y δ y

/-- Below half the distance between distinct points of `Y`, nearness to a copy of `Y` depends
only on the set of points. -/
theorem nearCopy_image_iff {Y : Fin q → Eu m} {δ : ℝ}
    (hgap : ∀ a a', a ≠ a' → 2 * δ ≤ ‖Y a - Y a'‖) (y : Fin N → Eu m) :
    NearCopy Y δ (univ.image y) ↔ NearModel Y δ y := by
  refine ⟨fun ⟨N', y', hy', L, c', hc', hn'⟩ => ?_, fun h => ⟨N, y, rfl, h⟩⟩
  have hf : ∀ i, ∃ i', y' i' = y i := fun i => by
    have : y i ∈ univ.image y' := by rw [hy']; exact mem_image_of_mem y (mem_univ i)
    obtain ⟨i', -, hi'⟩ := mem_image.mp this
    exact ⟨i', hi'⟩
  choose f hf using hf
  refine ⟨L, fun i => c' (f i), fun a => ?_, fun i => ?_⟩
  · obtain ⟨i', hi'⟩ := hc' a
    have : y' i' ∈ univ.image y := by rw [← hy']; exact mem_image_of_mem y' (mem_univ i')
    obtain ⟨i, -, hi⟩ := mem_image.mp this
    refine ⟨i, ?_⟩
    by_contra hne
    have h1 := hgap _ _ hne
    have e : ‖Y (c' (f i)) - Y a‖ = ‖L (Y (c' (f i))) - L (Y a)‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have h4 := norm_sub_le_norm_sub_add_norm_sub (L (Y (c' (f i)))) (y' i') (L (Y a))
    have h2 := hn' (f i)
    rw [hf i, hi, norm_sub_rev] at h2
    have h3 := hn' i'
    rw [hi'] at h3
    linarith
  · rw [← hf i]; exact hn' (f i)

/-! ## The pieces -/

/-- The condition whose failure describes the piece of `Y`: property `C₀`, or not near a copy
of `Y`. -/
def pieceCond (C₀ : Finset (Eu m) → Prop) (Y : Fin q → Eu m) (δ : ℝ) (S : Finset (Eu m)) :
    Prop :=
  C₀ S ∨ ¬ NearCopy Y δ S

/-- The pieces: the sets with property `C₀`, and, for each `j`, the sets failing `C₀` near a
copy of `X j`. -/
def pieces (C₀ : Finset (Eu m) → Prop) (X : ι → Σ q : ℕ, Fin q → Eu m) (δ : ℝ) :
    Option ι → Finset (Eu m) → Prop
  | none => C₀
  | some j => fun S => ¬ pieceCond C₀ (X j).2 δ S

section Pieces

variable {δ : ℝ}
  (hsep : ∀ j j' (N : ℕ) (y : Fin N → Eu m), (∀ i, ‖y i‖ = 1) →
    NearModel (X j).2 δ y → NearModel (X j').2 δ y → j = j')
  (hgap : ∀ j a a', a ≠ a' → 2 * δ ≤ ‖(X j).2 a - (X j).2 a'‖)
include hsep hgap

/-- **Each configuration is a rigid model on its piece.** -/
theorem RigidModelFamily.rigidModel_piece (hM : RigidModelFamily m αt C₀ X) (hδ : 0 < δ)
    (j : ι) : RigidModel m (X j).1 αt (pieceCond C₀ (X j).2 δ) (X j).2 where
  spans := hM.spans j
  unit := hM.unit j
  bound := hM.bound j
  model y hy := by
    obtain ⟨L, c, hc, hL⟩ := hy
    rintro (h | h)
    · exact hM.model j y ⟨L, c, hc, hL⟩ h
    · exact h ((nearCopy_image_iff (hgap j) y).mpr ⟨L, c, IsModel.nearAt hδ hc hL⟩)
  classify y hy hF hC := by
    simp only [pieceCond, not_or, not_not] at hC
    obtain ⟨j', L, c, hc, hL⟩ := hM.classify y hy hF hC.1
    have hn := (nearCopy_image_iff (hgap j) y).mp hC.2
    obtain rfl := hsep j j' _ y hy.1 hn ⟨L, c, IsModel.nearAt hδ hc hL⟩
    exact ⟨L, c, hc, hL⟩

variable {α : ℝ} (hα : BandParam m α) (hadm : CAdm m N α C₀)
  (hcov : ∀ y ∈ bandTup m (Fin N) α, FullPosSpan y → ¬ C₀ (univ.image y) →
    ∃ j, NearModel (X j).2 δ y)
include hα hadm hcov

/-- **The pieces are admissible.** -/
theorem cAdm_piece (j : ι) : CAdm m N α fun S => ¬ pieceCond C₀ (X j).2 δ S := by
  set K := {x : bandTup m (Fin N) α |
    FullPosSpan (x : Fin N → Eu m) ∧ ¬ C₀ (univ.image (x : Fin N → Eu m))}
  have hK : IsClopen K := cAdm_not C₀ hα hadm
  set U : ι → Set (bandTup m (Fin N) α) := fun j => {x | NearModel (X j).2 δ (x : Fin N → Eu m)}
  have hU : ∀ j, IsOpen (U j) := fun j => (isOpen_nearModel δ).preimage continuous_subtype_val
  have e1 : {x : bandTup m (Fin N) α | FullPosSpan (x : Fin N → Eu m) ∧
      ¬ pieceCond C₀ (X j).2 δ (univ.image (x : Fin N → Eu m))} = K ∩ U j := by
    ext x
    simp only [pieceCond, not_or, not_not, Set.mem_inter_iff, Set.mem_ofPred_eq, K, U,
      nearCopy_image_iff (hgap j)]
    tauto
  have e2 : K ∩ U j = K ∩ (⋃ j' : {j' // j' ≠ j}, U j')ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · rintro ⟨hx, hxj⟩
      exact ⟨hx, fun j' hj' => j'.2 (hsep _ _ _ _ x.2.1 hj' hxj)⟩
    · rintro ⟨hx, hno⟩
      obtain ⟨j', hj'⟩ := hcov x x.2 hx.1 hx.2
      by_cases h : j' = j
      · subst h; exact ⟨hx, hj'⟩
      · exact absurd hj' (hno ⟨j', h⟩)
  have hcl : IsClopen (K ∩ U j) := by
    refine ⟨?_, hK.isOpen.inter (hU j)⟩
    rw [e2]
    exact hK.isClosed.inter (isOpen_iUnion fun j' : {j' // j' ≠ j} => hU j').isClosed_compl
  rw [← e1] at hcl
  exact hcl

/-- **The pieces partition the tuples with full positive span.** -/
theorem pieceCover_of : PieceCover m N α (pieces C₀ X δ) where
  cover x hx hF := by
    by_cases hC : C₀ (univ.image x)
    · exact ⟨none, hC⟩
    · obtain ⟨j, hj⟩ := hcov x hx hF hC
      refine ⟨some j, ?_⟩
      change ¬ pieceCond C₀ (X j).2 δ (univ.image x)
      simp only [pieceCond, not_or, not_not, nearCopy_image_iff (hgap j)]
      exact ⟨hC, hj⟩
  disj x hx _ o o' h h' := by
    rcases o with _ | j <;> rcases o' with _ | j'
    · rfl
    · exact absurd (h' (Or.inl h)) id
    · exact absurd (h (Or.inl h')) id
    · change ¬ pieceCond C₀ (X j).2 δ (univ.image x) at h
      change ¬ pieceCond C₀ (X j').2 δ (univ.image x) at h'
      simp only [pieceCond, not_or, not_not, nearCopy_image_iff (hgap _)] at h h'
      rw [hsep j j' _ x hx.1 h.2 h'.2]
  adm o := by
    rcases o with _ | j
    · exact hadm
    · exact cAdm_piece hsep hgap hα hadm hcov j

end Pieces

/-! ## Compactness -/

/-- **Tuples failing `C₀` right of the bound are near copies of the family.** -/
theorem exists_level_near_family (hM : RigidModelFamily m αt C₀ X) {αmax : ℝ}
    (hlt : αt < αmax) (hband : BandParam m αmax) (hadm : CAdm m N αmax C₀) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ α₁, αt < α₁ ∧ α₁ ≤ αmax ∧ ∀ y ∈ bandTup m (Fin N) α₁, FullPosSpan y →
      ¬ C₀ (univ.image y) → ∃ j, NearModel (X j).2 δ y := by
  set K := {x : Fin N → Eu m | x ∈ bandTup m (Fin N) αmax ∧ FullPosSpan x ∧
    ¬ C₀ (univ.image x)}
  have hK : IsClosed K := (cAdm_not C₀ hband hadm).cClosed
  set lev : ℕ → ℝ := fun k => αt + (αmax - αt) / (k + 1)
  have hlev_gt : ∀ k, αt < lev k := fun k => by
    simp only [lev]; have : 0 < (αmax - αt) / (k + 1) := by positivity
    linarith
  have hlev_le : ∀ k, lev k ≤ αmax := fun k => by
    simp only [lev]
    have : (αmax - αt) / (k + 1) ≤ αmax - αt :=
      div_le_self (by linarith) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
    linarith
  have hlev_anti : Antitone lev := fun k k' hkk' => by
    simp only [lev]
    have : (αmax - αt) / (k' + 1) ≤ (αmax - αt) / (k + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (by have : (k : ℝ) ≤ k' := by exact_mod_cast hkk'
            linarith)
    linarith
  set V : ℕ → Set (Fin N → Eu m) := fun k => bandTup m (Fin N) (lev k) ∩ K
  have hVc : ∀ k, IsClosed (V k) := fun k => (isClosed_bandTup _).inter hK
  have hVk : ∀ k, IsCompact (V k) := fun k =>
    (isCompact_bandTup (lev k)).of_isClosed_subset (hVc k) Set.inter_subset_left
  have hanti : ∀ k k', k ≤ k' → V k' ⊆ V k := fun k k' h x hx =>
    ⟨bandTup_mono (hlev_anti h) hx.1, hx.2⟩
  have hdir : Directed (· ⊇ ·) V := fun i j =>
    ⟨max i j, hanti _ _ (le_max_left _ _), hanti _ _ (le_max_right _ _)⟩
  have hopen : IsOpen {x : Fin N → Eu m | ∃ j, NearModel (X j).2 δ x} := by
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun j => isOpen_nearModel δ
  have hU : {x : Fin N → Eu m | ∃ j, NearModel (X j).2 δ x} ∈ 𝓝ˢ (⋂ k, V k) := by
    refine hopen.mem_nhdsSet.mpr fun y hy => ?_
    have hy' : ∀ k, y ∈ V k := Set.mem_iInter.mp hy
    have hyt : y ∈ bandTup m (Fin N) αt := by
      refine ⟨(hy' 0).1.1, fun i j hij => ?_⟩
      by_contra hc
      push Not at hc
      obtain ⟨k, hk⟩ := exists_nat_gt ((αmax - αt) / (-αt - ⟪y i, y j⟫))
      have hpos : 0 < -αt - ⟪y i, y j⟫ := by linarith
      have h1 := (hy' k).1.2 i j hij
      have h2 : (αmax - αt) / (k + 1) < -αt - ⟪y i, y j⟫ := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at hk
        nlinarith
      simp only [lev] at h1
      linarith
    obtain ⟨j, L, c, hc, hL⟩ := hM.classify y hyt (hy' 0).2.2.1 (hy' 0).2.2.2
    exact ⟨j, L, c, IsModel.nearAt hδ hc hL⟩
  obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' hdir hVk hVc hU
  refine ⟨lev k, hlev_gt k, hlev_le k, fun y hy hF hC => hk ⟨hy, ?_⟩⟩
  exact ⟨bandTup_mono (hlev_le k) hy, hF, hC⟩

/-! ## Pair data right of the bound -/

section Right

variable {n : ℕ}

/-- **Pair data right of a critical bound with finitely many rigid configurations**, for one
number of labels. -/
theorem exists_pairData_right_family [Finite ι] (hn : 1 ≤ n) {t b₂ : ℝ} (ht : zeta n < t)
    (htb : t < b₂) (hb₂ : b₂ < zeta (n - 1)) {C₀ : Finset (Eu (n + 1)) → Prop}
    {X : ι → Σ q : ℕ, Fin q → Eu (n + 1)} (hM : RigidModelFamily (n + 1) (-cos t) C₀ X)
    (hadm : ∀ N b, t ≤ b → b ≤ b₂ → CAdm (n + 1) N (-cos b) C₀)
    (hstC : ∀ N D, t ≤ D → D ≤ b₂ → ¬ StationaryC n N C₀ D)
    (hst : ∀ D, t < D → D ≤ b₂ → ¬ StationaryDiam n D) (N : ℕ) :
    ∃ b₁, t < b₁ ∧ b₁ < b₂ ∧ ∀ b, t < b → b ≤ b₁ → ∀ h : -cos t ≤ -cos b,
      Nonempty (PairData (n + 1) N (-cos t) (-cos b) (fun _ => True) h) := by
  have ht0 := pos_of_zeta_lt ht
  have hb₂π := lt_pi_of_lt_zeta hb₂
  have hαt : BandParam (n + 1) (-cos t) := bandParam_of_mem hn ht (htb.trans hb₂)
  have hα₂ : BandParam (n + 1) (-cos b₂) := bandParam_of_mem hn (ht.trans htb) hb₂
  have hlt : -cos t < -cos b₂ :=
    neg_lt_neg (cos_lt_cos_of_nonneg_of_le_pi ht0.le hb₂π.le htb)
  -- the separating radius, and a bound up to which the pieces are separated
  obtain ⟨δ₀, hδ₀, hsep, hgap⟩ := hM.exists_sepRad
  obtain ⟨α₀, hα₀gt, -, hnear₀⟩ :=
    exists_level_near_family hM hlt hα₂ (hadm N b₂ htb.le le_rfl) hδ₀
  have hev₀ : ∀ᶠ b in 𝓝[>] t, -cos b < α₀ ∧ b < b₂ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ((continuous_cos.neg.tendsto t).eventually (gt_mem_nhds hα₀gt)).and
      (gt_mem_nhds htb)
  obtain ⟨b₃, ⟨hb₃α, hb₃b₂⟩, hb₃t⟩ := (hev₀.and self_mem_nhdsWithin).exists
  have hb₃t : t < b₃ := hb₃t
  have hb₃π : b₃ < π := hb₃b₂.trans hb₂π
  have hband : ∀ b, t ≤ b → b ≤ b₃ → BandParam (n + 1) (-cos b) := fun b h1 h2 =>
    bandParam_of_mem hn (ht.trans_le h1) ((h2.trans hb₃b₂.le).trans_lt hb₂)
  have hcov : ∀ b, t ≤ b → b ≤ b₃ → ∀ y ∈ bandTup (n + 1) (Fin N) (-cos b), FullPosSpan y →
      ¬ C₀ (univ.image y) → ∃ j, NearModel (X j).2 δ₀ y := fun b h1 h2 y hy =>
    hnear₀ y (bandTup_mono ((neg_cos_le' (ht0.trans_le h1) h2 hb₃π).trans hb₃α.le) hy)
  have hpc : ∀ b, t ≤ b → b ≤ b₃ → PieceCover (n + 1) N (-cos b) (pieces C₀ X δ₀) :=
    fun b h1 h2 => pieceCover_of hsep hgap (hband b h1 h2) (hadm N b h1 (h2.trans hb₃b₂.le))
      (hcov b h1 h2)
  have hpadm : ∀ b, t ≤ b → b ≤ b₃ → ∀ j,
      CAdm (n + 1) N (-cos b) fun S => ¬ pieceCond C₀ (X j).2 δ₀ S := fun b h1 h2 j =>
    cAdm_piece hsep hgap (hband b h1 h2) (hadm N b h1 (h2.trans hb₃b₂.le)) (hcov b h1 h2) j
  -- the snapping data
  have hα₃ : BandParam (n + 1) (-cos b₃) := hband b₃ hb₃t.le le_rfl
  have hlt₃ : -cos t < -cos b₃ :=
    neg_lt_neg (cos_lt_cos_of_nonneg_of_le_pi ht0.le hb₃π.le hb₃t)
  set η := min (1 / 4) ((-cos b₃ - -cos t) / 8) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ (-cos b₃ - -cos t) / 8 := min_le_right _ _
  obtain ⟨δ, hδ, hδδ₀, hR⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ j, SnapRad (X j).2 N δ η := by
    have h1 : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), SnapRad (X j).2 N δ η := fun j => by
      obtain ⟨δj, hj⟩ := exists_snapRad (hM.spans j) N hη
      filter_upwards [Ioc_mem_nhdsGT hj.1] with δ hδ using hj.mono hδ.1 hδ.2
    obtain ⟨δ, hδ3, hδ1, hδ2⟩ := ((eventually_all.mpr h1).and (Ioc_mem_nhdsGT hδ₀)).exists
    exact ⟨δ, hδ1, hδ2, hδ3⟩
  obtain ⟨α₁, hα₁gt, -, hnear⟩ :=
    exists_level_near_family hM hlt₃ hα₃ (hadm N b₃ hb₃t.le hb₃b₂.le) hδ
  set α₁' := min α₁ (-cos t + 4 * η)
  have hα₁' : -cos t < α₁' := lt_min hα₁gt (by linarith)
  have hev : ∀ᶠ b in 𝓝[>] t, -cos b < α₁' ∧ b < b₃ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ((continuous_cos.neg.tendsto t).eventually (gt_mem_nhds hα₁')).and
      (gt_mem_nhds hb₃t)
  obtain ⟨b₁, ⟨hb₁α, hb₁b₃⟩, hb₁t⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨b₁, hb₁t, hb₁b₃.trans hb₃b₂, fun b htb' hbb₁ h => ?_⟩
  have hbb₃ : b ≤ b₃ := hbb₁.trans hb₁b₃.le
  have hαb : BandParam (n + 1) (-cos b) := hband b htb'.le hbb₃
  have hαbα : -cos b ≤ α₁' :=
    (neg_cos_le' (ht0.trans htb') hbb₁ (hb₁b₃.trans hb₃π)).trans hb₁α.le
  have h₂ : -cos b ≤ -cos b₃ := neg_cos_le' (ht0.trans htb') hbb₃ hb₃π
  -- the pieces near the configurations
  have D : ∀ j, Nonempty (PairData (n + 1) N (-cos t) (-cos b)
      (fun S => ¬ pieceCond C₀ (X j).2 δ₀ S) h) := fun j => by
    have hadmQ : CAdm (n + 1) N (-cos b₃) (pieceCond C₀ (X j).2 δ₀) := by
      have := cAdm_not _ hα₃ (hpadm b₃ hb₃t.le le_rfl j)
      simpa only [not_not] using this
    have H : SnapHyp (n + 1) (X j).1 N (-cos t) (-cos b) (-cos b₃) δ η
        (pieceCond C₀ (X j).2 δ₀) (X j).2 :=
      { model := hM.rigidModel_piece hsep hgap hδ₀ j
        rad := hR j
        eta := hη1
        room := by have := min_le_right α₁ (-cos t + 4 * η); linarith
        band₁ := hαb
        band₂ := hα₃
        adm₂ := hadmQ
        near := fun z => by
          have hF : FullPosSpan z.1.1 :=
            (fullPosSpan_iff_exists_isBal (hαb.noSmall z.2.1 univ)).mpr ⟨_, z.2.2.2⟩
          have hP : ¬ pieceCond C₀ (X j).2 δ₀ (univ.image z.1.1) := z.2.2.1
          simp only [pieceCond, not_or, not_not, nearCopy_image_iff (hgap j)] at hP
          obtain ⟨j', hj'⟩ :=
            hnear _ (bandTup_mono (hαbα.trans (min_le_left _ _)) z.2.1) hF hP.1
          obtain rfl := hsep j j' _ _ z.2.1.1 hP.2 (hj'.mono hδδ₀)
          exact hj' }
    obtain ⟨LJ⟩ := nonempty_labDescent (n := n) (N := N)
      (C := fun S => ¬ pieceCond C₀ (X j).2 δ₀ S) (ht0.trans htb') hbb₃ hb₃π hα₃
      (hpadm b₃ hb₃t.le le_rfl j)
      fun D h1 h2 hD => hst D (htb'.trans_le h1) (h2.trans hb₃b₂.le) hD.stationaryDiam
    exact ⟨pairDataSnap H hαt h h₂ (PairData.ofLabDescent LJ hαb hα₃)⟩
  -- the part with property `C₀`
  obtain ⟨L1⟩ := nonempty_labDescent (n := n) (N := N) (C := C₀) ht0 htb'.le (hbb₃.trans_lt hb₃π)
    hαb (hadm N b htb'.le (hbb₃.trans hb₃b₂.le))
    fun D h1 h2 => hstC N D h1 ((h2.trans hbb₃).trans hb₃b₂.le)
  refine ⟨PairData.pieceUnion (P := pieces C₀ X δ₀) hαt hαb (hpc t le_rfl hb₃t.le)
    (hpc b htb'.le hbb₃) fun o => ?_⟩
  rcases o with _ | j
  · exact PairData.ofLabDescent L1 hαt hαb
  · exact (D j).some

/-- The same, uniformly for all numbers of labels up to `N`. -/
theorem exists_pairData_right_family_le [Finite ι] (hn : 1 ≤ n) {t b₂ : ℝ} (ht : zeta n < t)
    (htb : t < b₂) (hb₂ : b₂ < zeta (n - 1)) {C₀ : Finset (Eu (n + 1)) → Prop}
    {X : ι → Σ q : ℕ, Fin q → Eu (n + 1)} (hM : RigidModelFamily (n + 1) (-cos t) C₀ X)
    (hadm : ∀ N b, t ≤ b → b ≤ b₂ → CAdm (n + 1) N (-cos b) C₀)
    (hstC : ∀ N D, t ≤ D → D ≤ b₂ → ¬ StationaryC n N C₀ D)
    (hst : ∀ D, t < D → D ≤ b₂ → ¬ StationaryDiam n D) (N : ℕ) :
    ∃ b₁, t < b₁ ∧ b₁ < b₂ ∧ ∀ N' ≤ N, ∀ b, t < b → b ≤ b₁ → ∀ h : -cos t ≤ -cos b,
      Nonempty (PairData (n + 1) N' (-cos t) (-cos b) (fun _ => True) h) := by
  induction N with
  | zero =>
    obtain ⟨b₁, h1, h2, h3⟩ := exists_pairData_right_family hn ht htb hb₂ hM hadm hstC hst 0
    exact ⟨b₁, h1, h2, fun N' hN' => by rw [Nat.le_zero.mp hN']; exact h3⟩
  | succ N ih =>
    obtain ⟨b₁, h1, h2, h3⟩ := ih
    obtain ⟨b₁', h1', h2', h3'⟩ :=
      exists_pairData_right_family hn ht htb hb₂ hM hadm hstC hst (N + 1)
    refine ⟨min b₁ b₁', lt_min h1 h1', (min_le_left _ _).trans_lt h2,
      fun N' hN' b hb hbb h => ?_⟩
    rcases Nat.le_succ_iff.mp hN' with hN' | rfl
    · exact h3 N' hN' b hb (hbb.trans (min_le_left _ _)) h
    · exact h3' b hb (hbb.trans (min_le_right _ _)) h

/-- **Proposition `prop:right` at a critical bound with finitely many rigid configurations**
(non-merging law spaces). Let `ζ_n < t < t + ε < ζ_{n-1}`, let `C₀` be admissible at every
closed bound in `[t, t + ε)` with no stationary configuration with property `C₀` of diameter in
`[t, t + ε)`, let the tuples failing `C₀` at the bound `t` be exactly the copies of finitely many
pairwise non-congruent rigid configurations (`RigidModelFamily`), and let no stationary diameter
lie in `(t, t + ε)`. Then `B'_N(t) ↪ B'_N(b)` is a homotopy equivalence for every `N` and every
`b ∈ (t, t + ε)`. -/
theorem bLaw_right_rigidFamily [Finite ι] (hn : 1 ≤ n) {t ε : ℝ} (ht : zeta n < t)
    (htε : t + ε < zeta (n - 1)) {C₀ : Finset (Eu (n + 1)) → Prop}
    {X : ι → Σ q : ℕ, Fin q → Eu (n + 1)} (hM : RigidModelFamily (n + 1) (-cos t) C₀ X)
    (hadm : ∀ N b, t ≤ b → b < t + ε → CAdm (n + 1) N (-cos b) C₀)
    (hstC : ∀ N D, t ≤ D → D < t + ε → ¬ StationaryC n N C₀ D)
    (hst : ∀ D, t < D → D < t + ε → ¬ StationaryDiam n D) (N : ℕ) {b : ℝ} (htb : t < b)
    (hb : b < t + ε) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos t) fun _ => True)
      (BLaw (n + 1) N (-cos b) fun _ => True),
      e.toFun = BLaw.mono (neg_cos_le' (pos_of_zeta_lt ht) htb.le
        (lt_pi_of_lt_zeta (hb.trans htε))) := by
  have ht0 := pos_of_zeta_lt ht
  set b₂ := t + ε / 2
  have htb₂ : t < b₂ := by simp only [b₂]; linarith
  have hb₂ε : b₂ < t + ε := by simp only [b₂]; linarith
  obtain ⟨b₁, hb₁t, hb₁b₂, hD⟩ := exists_pairData_right_family_le hn ht htb₂ (hb₂ε.trans htε) hM
    (fun N b h1 h2 => hadm N b h1 (h2.trans_lt hb₂ε))
    (fun N D h1 h2 => hstC N D h1 (h2.trans_lt hb₂ε))
    (fun D h1 h2 => hst D h1 (h2.trans_lt hb₂ε)) N
  set c := min b₁ b
  have hct : t < c := lt_min hb₁t htb
  have hcb : c ≤ b := min_le_right _ _
  have hbπ : b < π := lt_pi_of_lt_zeta (hb.trans htε)
  have hαt : BandParam (n + 1) (-cos t) :=
    bandParam_of_mem hn ht ((by linarith : t < t + ε).trans htε)
  have hαc : BandParam (n + 1) (-cos c) :=
    bandParam_of_mem hn (ht.trans hct) ((hcb.trans_lt hb).trans htε)
  have hαb : BandParam (n + 1) (-cos b) := bandParam_of_mem hn (ht.trans htb) (hb.trans htε)
  have h₁ : -cos t ≤ -cos c := neg_cos_le' ht0 hct.le (hcb.trans_lt hbπ)
  have h₂ : -cos c ≤ -cos b := neg_cos_le' (ht0.trans hct) hcb hbπ
  obtain ⟨e₁, he₁⟩ := exists_bLaw_homotopyEquiv_of_pairData hαt hαc h₁
    (fun _ _ _ _ => trivial) N (fun N' _ => cClosed_true _ hαt) (fun N' _ => cClosed_true _ hαc)
    fun N' hN' => hD N' hN' c hct (min_le_left _ _) h₁
  obtain ⟨e₂, he₂⟩ := bLaw_descent_true (n := n) (ht0.trans hct) hcb hbπ hαc hαb
    (fun D h1 h2 => hst D (hct.trans_le h1) (h2.trans_lt hb)) N
  refine ⟨e₁.trans e₂, ?_⟩
  change e₂.toFun.comp e₁.toFun = _
  rw [he₁, he₂, BLaw.mono_comp]

end Right

end SphericalRips.Law
