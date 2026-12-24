module

public import TopComb.TransformationGroups.FamilyJoin.Classifying

/-!
# Iterated contractions along a join, and a recognition principle for `E𝔉`

Let `L` and `Y` be `G`-spaces and let `c : I × L × Y → Y` be a `G`-homotopy with `c(0, l, y) = y`
for which `c(1, l, y)` does not depend on `y`. Composing the homotopies `c(s_n(m), l_n, -)`, where
`l_n` are the labels of a point `m = (t_n l_n)` of Milnor's join `L * L * ⋯` and `(s_n)` is a
locally finite system of cut-off functions, one of which is `1` at each point, gives a `G`-homotopy
`F : I × (L * L * ⋯) × Y → Y` with the same two properties (`exists_iterated_contraction`).

* `exists_orbit_contraction`: a homotopy `k_t : Y → Y` through `H`-maps from the identity to a
  constant map gives such a homotopy `c` for `L = G/H`;
* `exists_classifying_contraction`: if `Y` is `H`-contractible for every `H ∈ 𝔉`, there is such a
  homotopy `F : I × E(𝔉) × Y → Y`;
* `isClassifying_of_contraction`: **recognition of classifying spaces.** Let `Y` be an
  `𝔉`-numerable `G`-space such that for every `H ∈ 𝔉` the identity of `Y` is `H`-homotopic to a
  constant map. Then `Y` is `G`-homotopy equivalent to `E(𝔉)`.

The idea of composing the homotopies of a numerable cover is due to A. Dold; compare T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), Section I.6 and Theorem I.(8.13).
-/

@[expose] public section

noncomputable section

open Set Function unitInterval Topology

namespace TopComb

universe u v

section Iterated

variable {G L Y : Type*} [Group G] [TopologicalSpace L] [TopologicalSpace Y] [MulAction G L]
  [MulAction G Y]

/-- The weights of Milnor's join as continuous functions. -/
def milnorWeight (n : ℕ) : C(MilnorJoin L, ℝ) :=
  ⟨fun m => m.weight n, MilnorJoin.continuous_weight n⟩

theorem milnorWeight_nonneg (n : ℕ) (m : MilnorJoin L) : 0 ≤ milnorWeight n m :=
  m.nonneg n

theorem hasSum_milnorWeight (m : MilnorJoin L) : HasSum (fun n => milnorWeight n m) 1 :=
  m.sum

/-- Locally finite cut-off functions `s_n` on Milnor's join: `s_n` vanishes near the points at which
the `n`-th weight is zero, and at each point some `s_n` is `1`. -/
def joinCut (n : ℕ) (m : MilnorJoin L) : I :=
  projIcc 0 1 zero_le_one (doldAux milnorWeight n m / (doldSup milnorWeight m / 2))

theorem continuous_joinCut (n : ℕ) : Continuous (joinCut n : MilnorJoin L → I) :=
  continuous_projIcc.comp ((continuous_doldAux milnorWeight_nonneg hasSum_milnorWeight n).div
    ((continuous_doldSup milnorWeight_nonneg hasSum_milnorWeight).div_const 2) fun m =>
      (half_pos (doldSup_pos milnorWeight_nonneg hasSum_milnorWeight m)).ne')

omit [TopologicalSpace Y] [MulAction G Y] in
theorem joinCut_smul (n : ℕ) (g : G) (m : MilnorJoin L) : joinCut n (g • m) = joinCut n m := by
  have h1 : doldSup milnorWeight (g • m) = doldSup milnorWeight m := rfl
  simp only [joinCut, doldAux, h1]
  rfl

theorem joinCut_eq_zero {n : ℕ} {m : MilnorJoin L} (h : doldAux milnorWeight n m = 0) :
    joinCut n m = 0 := by
  rw [joinCut, h, zero_div]
  exact projIcc_left _

theorem exists_joinCut_eq_one (m : MilnorJoin L) : ∃ n, 0 < m.weight n ∧ joinCut n m = 1 := by
  obtain ⟨n, hn⟩ := exists_eq_doldSup milnorWeight_nonneg hasSum_milnorWeight m
  have hpos := doldSup_pos milnorWeight_nonneg hasSum_milnorWeight m
  refine ⟨n, show 0 < milnorWeight n m from hn ▸ hpos, projIcc_of_right_le _ ?_⟩
  rw [doldAux, hn, sub_half, max_eq_right (half_pos hpos).le, div_self (half_pos hpos).ne']

theorem eventually_joinCut_eq_zero {n : ℕ} {m : MilnorJoin L} (h : m.weight n = 0) :
    ∀ᶠ m' in 𝓝 m, joinCut n m' = 0 := by
  have hpos := doldSup_pos milnorWeight_nonneg hasSum_milnorWeight m
  have ho : IsOpen {m' : MilnorJoin L | milnorWeight n m' < doldSup milnorWeight m' / 2} :=
    isOpen_lt (milnorWeight n).continuous
      ((continuous_doldSup milnorWeight_nonneg hasSum_milnorWeight).div_const 2)
  filter_upwards [ho.mem_nhds (show milnorWeight n m < _ from
    (show milnorWeight n m = 0 from h) ▸ half_pos hpos)] with m' hm'
  exact joinCut_eq_zero (max_eq_left (sub_nonpos.2 (le_of_lt hm')))

theorem exists_joinCut_locally_zero (m : MilnorJoin L) :
    ∃ N, ∀ᶠ m' in 𝓝 m, ∀ n, N ≤ n → joinCut n m' = 0 := by
  obtain ⟨W, hW, hfin⟩ := locallyFinite_support_doldAux milnorWeight_nonneg hasSum_milnorWeight m
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, Filter.mem_of_superset hW fun m' hm' n hn => joinCut_eq_zero ?_⟩
  by_contra h
  exact absurd (hN ⟨m', h, hm'⟩) (not_le.2 hn)

variable (c : C(I × L × Y, Y))

open scoped Classical in
/-- The composite of the first `n` homotopies. -/
def contractionStage : ℕ → I × MilnorJoin L × Y → Y
  | 0, p => p.2.2
  | n + 1, p => if h : 0 < p.2.1.weight n then
      c (p.1 * joinCut n p.2.1, p.2.1.label n h, contractionStage n p) else contractionStage n p

theorem contractionStage_succ_of_pos {n : ℕ} {p : I × MilnorJoin L × Y}
    (h : 0 < p.2.1.weight n) : contractionStage c (n + 1) p =
      c (p.1 * joinCut n p.2.1, p.2.1.label n h, contractionStage c n p) :=
  dite_eq_left h

variable {c} (h0 : ∀ l y, c (0, l, y) = y)
include h0

theorem contractionStage_succ_of_zero {n : ℕ} {p : I × MilnorJoin L × Y}
    (h : p.1 * joinCut n p.2.1 = 0) :
    contractionStage c (n + 1) p = contractionStage c n p := by
  by_cases hp : 0 < p.2.1.weight n
  · rw [contractionStage_succ_of_pos c hp, h, h0]
  · exact dite_eq_right hp

theorem continuous_contractionStage (n : ℕ) : Continuous (contractionStage c n) := by
  induction n with
  | zero => exact continuous_snd.comp continuous_snd
  | succ n ih =>
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hw : Continuous fun p : I × MilnorJoin L × Y => p.2.1.weight n :=
      (MilnorJoin.continuous_weight n).comp (continuous_fst.comp continuous_snd)
    rcases (p.2.1.nonneg n).lt_or_eq with h | h
    · have hO : IsOpen {p : I × MilnorJoin L × Y | 0 < p.2.1.weight n} :=
        isOpen_lt continuous_const hw
      refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, h⟩)).1 ?_
      have hm : Continuous fun q : {p : I × MilnorJoin L × Y | 0 < p.2.1.weight n} =>
          q.1.2.1 := by fun_prop
      have hl : Continuous fun q : {p : I × MilnorJoin L × Y | 0 < p.2.1.weight n} =>
          q.1.2.1.label n q.2 :=
        (MilnorJoin.continuous_label n).comp (hm.subtype_mk fun q => q.2)
      have : Continuous fun q : {p : I × MilnorJoin L × Y | 0 < p.2.1.weight n} =>
          c (q.1.1 * joinCut n q.1.2.1, q.1.2.1.label n q.2, contractionStage c n q.1) :=
        c.continuous.comp (((by fun_prop : Continuous fun q :
          {p : I × MilnorJoin L × Y | 0 < p.2.1.weight n} => q.1.1).mul
            ((continuous_joinCut n).comp hm)).prodMk
              (hl.prodMk (ih.comp continuous_subtype_val)))
      exact this.continuousAt.congr (Filter.Eventually.of_forall fun q =>
        (contractionStage_succ_of_pos c q.2).symm)
    · refine ih.continuousAt.congr ?_
      have h1 : ∀ᶠ q : I × MilnorJoin L × Y in 𝓝 p, joinCut n q.2.1 = 0 :=
        (continuous_fst.comp continuous_snd).continuousAt.eventually
          (eventually_joinCut_eq_zero h.symm)
      filter_upwards [h1] with q hq
      exact (contractionStage_succ_of_zero h0 (by rw [hq, mul_zero])).symm

theorem contractionStage_eq_of_le {N n : ℕ} {p : I × MilnorJoin L × Y}
    (hN : ∀ n, N ≤ n → joinCut n p.2.1 = 0) (hn : N ≤ n) :
    contractionStage c n p = contractionStage c N p := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [contractionStage_succ_of_zero h0 (by rw [hN n hn, mul_zero]), ih]

/-- **Iterated contraction.** Let `c : I × L × Y → Y` be a `G`-homotopy with `c(0, l, y) = y` such
that `c(1, l, y)` does not depend on `y`. There is a `G`-homotopy `F : I × (L * L * ⋯) × Y → Y` with
`F(0, m, y) = y` such that `F(1, m, y)` does not depend on `y`, and every subset of `Y` which is
preserved by `c` is preserved by `F`. -/
theorem exists_iterated_contraction (hG : ∀ (g : G) t l y, c (t, g • l, g • y) = g • c (t, l, y))
    (h1 : ∀ l y y', c (1, l, y) = c (1, l, y')) :
    ∃ F : C(I × MilnorJoin L × Y, Y), (∀ (g : G) t m y, F (t, g • m, g • y) = g • F (t, m, y)) ∧
      (∀ m y, F (0, m, y) = y) ∧ (∀ m y y', F (1, m, y) = F (1, m, y')) ∧
      ∀ S : Set Y, (∀ t l, ∀ y ∈ S, c (t, l, y) ∈ S) → ∀ t m, ∀ y ∈ S, F (t, m, y) ∈ S := by
  choose N hN using fun m : MilnorJoin L => exists_joinCut_locally_zero m
  let F : I × MilnorJoin L × Y → Y := fun p => contractionStage c (N p.2.1) p
  have hF : ∀ k (p : I × MilnorJoin L × Y), (∀ n, k ≤ n → joinCut n p.2.1 = 0) →
      F p = contractionStage c k p := fun k p hk => by
    have hNp := (hN p.2.1).self_of_nhds
    rcases le_total k (N p.2.1) with h | h
    · exact contractionStage_eq_of_le h0 hk h
    · exact (contractionStage_eq_of_le h0 hNp h).symm
  have hstage : ∀ n (g : G) t m y, contractionStage c n (t, g • m, g • y) =
      g • contractionStage c n (t, m, y) := fun n g t m y => by
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases h : 0 < m.weight n
      · rw [contractionStage_succ_of_pos c (p := (t, m, y)) h,
          contractionStage_succ_of_pos c (p := (t, g • m, g • y)) h, ih]
        change c (t * joinCut n (g • m), g • m.label n h, _) = _
        rw [joinCut_smul, hG]
      · rw [show contractionStage c (n + 1) (t, m, y) = _ from dite_eq_right h,
          show contractionStage c (n + 1) (t, g • m, g • y) = _ from dite_eq_right h, ih]
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun p => ?_⟩, fun g t m y => ?_, fun m y => ?_,
    fun m y y' => ?_, fun S hS t m y hy => ?_⟩
  · refine (continuous_contractionStage h0 (N p.2.1)).continuousAt.congr ?_
    have := (continuous_fst.comp continuous_snd : Continuous fun q : I × MilnorJoin L × Y =>
      q.2.1).continuousAt.eventually (hN p.2.1)
    filter_upwards [this] with q hq
    exact (hF _ q hq).symm
  · have hNm := (hN m).self_of_nhds
    refine (hF (N m) (t, g • m, g • y) fun n hn => ?_).trans ((hstage _ g t m y).trans rfl)
    exact (joinCut_smul n g m).trans (hNm n hn)
  · change contractionStage c (N m) (0, m, y) = y
    generalize N m = k
    induction k with
    | zero => rfl
    | succ k ih => rw [contractionStage_succ_of_zero h0 (zero_mul _), ih]
  · obtain ⟨n, hn, hcut⟩ := exists_joinCut_eq_one m
    have key : ∀ k, n + 1 ≤ k → contractionStage c k (1, m, y) = contractionStage c k (1, m, y') :=
      fun k hk => by
        induction k, hk using Nat.le_induction with
        | base =>
          rw [contractionStage_succ_of_pos c (p := (1, m, y)) hn,
            contractionStage_succ_of_pos c (p := (1, m, y')) hn]
          change c (1 * joinCut n m, _, _) = c (1 * joinCut n m, _, _)
          rw [hcut, one_mul]
          exact h1 _ _ _
        | succ k hk ih =>
          by_cases h : 0 < m.weight k
          · rw [contractionStage_succ_of_pos c (p := (1, m, y)) h,
              contractionStage_succ_of_pos c (p := (1, m, y')) h, ih]
          · rw [show contractionStage c (k + 1) (1, m, y) = _ from dite_eq_right h,
              show contractionStage c (k + 1) (1, m, y') = _ from dite_eq_right h, ih]
    have hk : ∀ j, max (n + 1) (N m) ≤ j → joinCut j m = 0 := fun j hj =>
      (hN m).self_of_nhds j ((le_max_right _ _).trans hj)
    change F (1, m, y) = F (1, m, y')
    rw [hF _ (1, m, y) hk, hF _ (1, m, y') hk, key _ (le_max_left _ _)]
  · change contractionStage c (N m) (t, m, y) ∈ S
    generalize N m = k
    induction k with
    | zero => exact hy
    | succ k ih =>
      by_cases h : 0 < m.weight k
      · rw [contractionStage_succ_of_pos c (p := (t, m, y)) h]
        exact hS _ _ _ ih
      · rw [show contractionStage c (k + 1) (t, m, y) = _ from dite_eq_right h]
        exact ih

end Iterated

section Orbit

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- The `G`-homotopy `I × G/H × Y → Y`, `(t, g H, y) ↦ g k_t(g⁻¹ y)`, for a homotopy `k_t : Y → Y`
through `H`-maps. -/
theorem exists_orbit_contraction (H : Subgroup G) (k : C(I × Y, Y))
    (hk : ∀ t, ∀ a ∈ H, ∀ y, k (t, a • y) = a • k (t, y)) :
    ∃ c : C(I × (G ⧸ H) × Y, Y), ∀ t (g : G) y, c (t, (g : G ⧸ H), y) = g • k (t, g⁻¹ • y) := by
  let f : I × G × Y → Y := fun p => p.2.1 • k (p.1, p.2.1⁻¹ • p.2.2)
  have hf : Continuous f := by fun_prop
  let q : I × G × Y → I × (G ⧸ H) × Y := Prod.map id (Prod.map (QuotientGroup.mk) id)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id)
  have hfac : ∀ a b, q a = q b → f a = f b := by
    rintro ⟨t, g, y⟩ ⟨t', g', y'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    obtain rfl : y = y' := congrArg (fun p => p.2.2) h
    have hg : (g : G ⧸ H) = g' := congrArg (fun p => p.2.1) h
    have hg := QuotientGroup.eq.1 hg
    change g • k (t, g⁻¹ • y) = g' • k (t, g'⁻¹ • y)
    have h1 := hk t _ hg (g'⁻¹ • y)
    rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one] at h1
    rw [h1, smul_smul, mul_inv_cancel_left]
  refine ⟨⟨fun p => f (surjInv hq.surjective p), ?_⟩, fun t g y =>
    hfac _ (t, g, y) (surjInv_eq hq.surjective _)⟩
  refine hq.isQuotientMap.continuous_iff.2 (hf.congr fun p => ?_)
  exact hfac _ _ (surjInv_eq hq.surjective _).symm

end Orbit

section Recognition

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Contractions parametrized by `E(𝔉)`.** Let `Y` be a `G`-space such that for every `H ∈ 𝔉` the
identity of `Y` is `H`-homotopic to a constant map, by a homotopy which preserves a given
`G`-invariant subset `S`. Then there is a `G`-homotopy `F : I × E(𝔉) × Y → Y` from the projection to
a map which does not depend on `Y`, and `F` preserves `S`. -/
theorem exists_classifying_contraction {𝔉 : Set (Subgroup G)} {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (S : SubMulAction G Y)
    (hc : ∀ H ∈ 𝔉, ∃ (y₀ : Y) (k : C(I × Y, Y)),
      (∀ t, ∀ a ∈ H, ∀ y, k (t, a • y) = a • k (t, y)) ∧ (∀ y, k (0, y) = y) ∧
      (∀ y, k (1, y) = y₀) ∧ ∀ t, ∀ y ∈ S, k (t, y) ∈ S) :
    ∃ F : C(I × FamilyClassifyingSpace 𝔉 × Y, Y),
      (∀ (g : G) t m y, F (t, g • m, g • y) = g • F (t, m, y)) ∧ (∀ m y, F (0, m, y) = y) ∧
        (∀ m y y', F (1, m, y) = F (1, m, y')) ∧ ∀ t m, ∀ y ∈ S, F (t, m, y) ∈ S := by
  choose y₀ k hk hk0 hk1 hkS using fun H : 𝔉 => hc H.1 H.2
  choose c hcv using fun H : 𝔉 => exists_orbit_contraction H.1 (k H) (hk H)
  let L := Σ H : 𝔉, G ⧸ H.1
  let C : I × L × Y → Y := fun p => c p.2.1.1 (p.1, p.2.1.2, p.2.2)
  have hC : Continuous C := by
    refine continuous_iff_continuousAt.2 fun ⟨t, ⟨H, x⟩, y⟩ => ?_
    let s : G ⧸ H.1 → L := fun x => ⟨H, x⟩
    have hs : IsOpenEmbedding s := @IsOpenEmbedding.sigmaMk 𝔉 (fun H => G ⧸ H.1) _ H
    have he : IsOpenEmbedding (Prod.map id (Prod.map s id) : I × (G ⧸ H.1) × Y → I × L × Y) :=
      IsOpenEmbedding.id.prodMap (hs.prodMap IsOpenEmbedding.id)
    exact (he.continuousAt_iff (x := (t, x, y))).1 (c H).continuous.continuousAt
  have hCG : ∀ (g : G) t l y, C (t, g • l, g • y) = g • C (t, l, y) := by
    rintro g t ⟨H, x⟩ y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    change c H (t, ((g * x : G) : G ⧸ H.1), g • y) = g • c H (t, (x : G ⧸ H.1), y)
    rw [hcv, hcv, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
  have hC0 : ∀ l y, C (0, l, y) = y := by
    rintro ⟨H, x⟩ y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    change c H (0, (x : G ⧸ H.1), y) = y
    rw [hcv, hk0, smul_inv_smul]
  have hC1 : ∀ l y y', C (1, l, y) = C (1, l, y') := by
    rintro ⟨H, x⟩ y y'
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    change c H (1, (x : G ⧸ H.1), y) = c H (1, (x : G ⧸ H.1), y')
    rw [hcv, hcv, hk1, hk1]
  obtain ⟨F, hFG, hF0, hF1, hFS⟩ := exists_iterated_contraction (c := ⟨C, hC⟩) hC0 hCG hC1
  refine ⟨F, hFG, hF0, hF1, hFS S ?_⟩
  rintro t ⟨H, x⟩ y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  change c H (t, (x : G ⧸ H.1), y) ∈ S
  rw [hcv]
  exact S.smul_mem _ (hkS H _ _ (S.smul_mem _ hy))

/-- **Recognition of classifying spaces.** Let `Y` be an `𝔉`-numerable `G`-space such that for every
`H ∈ 𝔉` the identity of `Y` is `H`-homotopic to a constant map. Then `Y` is
`G`-homotopy equivalent to `E(𝔉)`. -/
theorem isClassifying_of_contraction {𝔉 : Set (Subgroup G)} {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (hY : IsFamilyNumerable 𝔉 Y)
    (hc : ∀ H ∈ 𝔉, ∃ (y₀ : Y) (k : C(I × Y, Y)),
      (∀ t, ∀ a ∈ H, ∀ y, k (t, a • y) = a • k (t, y)) ∧ (∀ y, k (0, y) = y) ∧
      ∀ y, k (1, y) = y₀) :
    Nonempty (EquivariantHomotopyEquiv G Y (FamilyClassifyingSpace 𝔉)) := by
  have hc' : ∀ H ∈ 𝔉, ∃ (y₀ : Y) (k : C(I × Y, Y)),
      (∀ t, ∀ a ∈ H, ∀ y, k (t, a • y) = a • k (t, y)) ∧ (∀ y, k (0, y) = y) ∧
      (∀ y, k (1, y) = y₀) ∧ ∀ t, ∀ y ∈ (⊤ : SubMulAction G Y), k (t, y) ∈ (⊤ : SubMulAction G Y) :=
    fun H hH => by
      obtain ⟨y₀, k, hk, hk0, hk1⟩ := hc H hH
      exact ⟨y₀, k, hk, hk0, hk1, fun _ _ _ => trivial⟩
  obtain ⟨F, hFG, hF0, hF1, -⟩ := exists_classifying_contraction ⊤ hc'
  -- a `G`-map `E(𝔉) → Y`
  have hi : Nonempty (EquivariantMap G (FamilyClassifyingSpace 𝔉) Y) := by
    rcases isEmpty_or_nonempty Y with hYe | ⟨⟨y⟩⟩
    · have : IsEmpty (FamilyClassifyingSpace 𝔉) := ⟨fun m => by
        obtain ⟨n, hn⟩ := m.exists_pos
        exact hYe.elim (hc _ (m.label n hn).1.2).choose⟩
      exact ⟨⟨⟨fun m => isEmptyElim m, continuous_of_const fun m => isEmptyElim m⟩,
        fun _ m => isEmptyElim m⟩⟩
    · exact ⟨⟨⟨fun m => F (1, m, y), by fun_prop⟩, fun g m =>
        (hF1 _ _ (g • y)).trans (hFG g 1 m y)⟩⟩
  refine ⟨familyClassifyingEquiv hY hi.some fun f g => ?_⟩
  -- every `G`-map `f : Y → Y` is `G`-homotopic to `y ↦ F(1, p(y), -)`
  let p := hY.classifyingMap
  have key : ∀ f f' : EquivariantMap G Y Y, ∃ e : EquivariantMap G Y Y,
      EquivariantHomotopic f e ∧ EquivariantHomotopic f' e := fun f f' => by
    let e : EquivariantMap G Y Y := ⟨⟨fun y => F (1, p y, f y),
      F.continuous.comp (continuous_const.prodMk (p.continuous.prodMk f.continuous))⟩, fun g y => by
        change F (1, p (g • y), f (g • y)) = _
        rw [p.map_smul, f.map_smul, hFG]
        rfl⟩
    refine ⟨e, ⟨⟨⟨⟨fun q => F (q.1, p q.2, f q.2), ?_⟩, fun y => hF0 _ _, fun y => rfl⟩,
      fun t g y => ?_⟩⟩, ⟨⟨⟨⟨fun q => F (q.1, p q.2, f' q.2), ?_⟩, fun y => hF0 _ _,
        fun y => hF1 _ _ _⟩, fun t g y => ?_⟩⟩⟩
    · exact F.continuous.comp (continuous_fst.prodMk ((p.continuous.comp continuous_snd).prodMk
        (f.continuous.comp continuous_snd)))
    · change F (t, p (g • y), f (g • y)) = g • F (t, p y, f y)
      rw [p.map_smul, f.map_smul, hFG]
    · exact F.continuous.comp (continuous_fst.prodMk ((p.continuous.comp continuous_snd).prodMk
        (f'.continuous.comp continuous_snd)))
    · change F (t, p (g • y), f' (g • y)) = g • F (t, p y, f' y)
      rw [p.map_smul, f'.map_smul, hFG]
  obtain ⟨e, h1, h2⟩ := key f g
  exact h1.trans h2.symm

end Recognition

end TopComb
