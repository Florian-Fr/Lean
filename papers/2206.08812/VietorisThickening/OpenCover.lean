module

public import VietorisThickening.Pumping

@[expose] public section

/-!
# An open cover of the Vietoris thickening that is good up to level `n`: Proposition 4.4

Let `𝒰 = (U i)_{i : ι}` be a cover of `X` by bounded open sets, `n ≥ 1` and `1 − 1/n < p < 1`.
Proposition 4.4 of arXiv:2206.08812 replaces each `M_{U i}` by an open set `M̃_{U i}` of `𝒱^m(𝒰)`
with the mass concentration property `MCP(p, U i)` that is `U i`-pumping convex.

The argument of the paper only uses these properties, so it is formalized for any family
`(V i)` of sets of laws in the thickening with `M_{U i} ⊆ V i`, `MCP(p, U i)`, `U i`-pumping
convexity and open preimages in `𝒱^m(𝒰)` (`IsPumpingFamily`):

* the sets `V i` cover `𝒱^m(𝒰)` (`IsPumpingFamily.iUnion_eq_univ`);
* a law in `V i` for all `i ∈ s` gives `⋂_{i ∈ s} U i` mass more than `1 − |s| (1 − p)`
  (`IsPumpingFamily.lt_mass_iInter`);
* for `1 ≤ |s| ≤ n`, the sets `V i`, `i ∈ s`, meet exactly when the `U i` do
  (`IsPumpingFamily.nonempty_iff`), so the nerves of `(V i)` and `𝒰` have the same faces with at
  most `n` vertices (`IsPumpingFamily.mem_nerve_iff`), and a nonempty intersection is contractible
  (`IsPumpingFamily.contractibleSpace`): the pump of Lemma 4.3 for the intersection `W` of the
  `U i` deforms it into `M_W`, which contracts to a Dirac mass.

The paper's sets `M̃_U` (`mTilde`) are built by alternately taking a ball `B(μ; r_μ)` around each
law of the previous stage, with any radii `0 < r_μ < (μ(U) − p) d(supp μ ∩ U, X ∖ U)`
(`IsAdmissibleRadius`), and closing under pumping into `U` (`mTildeStage`). For every admissible
choice they form such a family (`isPumpingFamily_mTilde`), which gives Proposition 4.4: for
`1 − 1/n < p < 1` the cover is good up to level `n` and the nerves have the same faces of
dimension at most `n − 1` (`proposition_4_4`), for `1 − 1/(n + 1) < p < 1` they have the same
`n`-skeleton, the faces of dimension at most `n` (`proposition_4_4_nerve`), and for
`1 − 1/n < p < 1` there are admissible radii for which the `n`-skeleta also agree
(`proposition_4_4_exists`): there are radii admissible for both `p` and some
`p' > 1 − 1/(n + 1)` (an admissible choice for `p'` on the laws with `μ(U) > p'`, and for `p` on
the others), and with them `proposition_4_4_nerve` applies at `p'`.

The family of the sets `{μ ∈ 𝒱^m(𝒰) : μ(U i) > p}` also has these properties
(`isPumpingFamily_massGt`).
-/

noncomputable section

open Set Metric TopComb TopComb.FiniteProbability unitInterval

namespace VietorisThickening

variable {X : Type*}

namespace FiniteProbability

theorem mass_empty (μ : FiniteProbability X) : mass μ ∅ = 0 :=
  mass_eq_zero fun _ _ h => h

theorem mass_union_le (μ : FiniteProbability X) (A B : Set X) :
    mass μ (A ∪ B) ≤ mass μ A + mass μ B := by
  rw [mass, mass, mass, ← linearExt_add]
  refine linearExt_mono μ fun x _ => ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [indicator_of_mem, indicator_of_notMem, *]

theorem mass_biUnion_le {κ : Type*} (μ : FiniteProbability X) (s : Finset κ) (A : κ → Set X) :
    mass μ (⋃ k ∈ s, A k) ≤ ∑ k ∈ s, mass μ (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_empty]
  | insert k s hk ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
    exact (mass_union_le μ _ _).trans (add_le_add (le_refl _) ih)

/-- Subadditivity of the mass of complements: `μ(⋂ Aₖ) ≥ 1 − ∑ (1 − μ(Aₖ))`. -/
theorem one_sub_sum_le_mass_iInter {κ : Type*} (μ : FiniteProbability X) (s : Finset κ)
    (A : κ → Set X) : 1 - ∑ k ∈ s, (1 - mass μ (A k)) ≤ mass μ (⋂ k ∈ s, A k) := by
  have h := mass_biUnion_le μ s fun k => (A k)ᶜ
  rw [← compl_iInter₂, mass_compl] at h
  simp only [mass_compl] at h
  linarith

end FiniteProbability

open FiniteProbability

/-- A function `φ : X → [0, 1]`, `1`-Lipschitz, vanishing exactly off the open set `W`. -/
theorem exists_cutoff [MetricSpace X] {W : Set X} (hW : IsOpen W) :
    ∃ φ : X → ℝ, (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ LipschitzWith 1 φ ∧
      ∀ x, φ x = 0 ↔ x ∉ W := by
  by_cases hc : (Wᶜ).Nonempty
  · refine ⟨fun x => min 1 (infDist x Wᶜ), fun x => le_min zero_le_one infDist_nonneg,
      fun x => min_le_left _ _, LipschitzWith.const_min (lipschitz_infDist_pt (s := Wᶜ)) 1,
      fun x => ?_⟩
    constructor
    · intro h
      have h0 : infDist x Wᶜ = 0 := by
        rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 one_ne_zero
        · exact h1
      have hcl := (mem_closure_iff_infDist_zero hc).mpr h0
      rwa [hW.isClosed_compl.closure_eq] at hcl
    · intro hx
      simp [infDist_zero_of_mem (show x ∈ Wᶜ from hx)]
  · refine ⟨fun _ => 1, fun _ => zero_le_one, fun _ => le_rfl,
      (LipschitzWith.const 1).weaken (by norm_num), fun x => ?_⟩
    simp only [one_ne_zero, false_iff, not_not]
    by_contra hx
    exact hc ⟨x, hx⟩

variable {ι : Type*}

/-- The laws whose supports are faces of the Vietoris complex. -/
def thick (U : ι → Set X) (hU : ⋃ i, U i = univ) : Set (FiniteProbability X) :=
  {μ | μ.weights.support ∈ vietorisComplex U hU}

theorem mem_thick_of_support_subset {U : ι → Set X} {hU : ⋃ i, U i = univ}
    {μ ν : FiniteProbability X} (hμ : μ ∈ thick U hU) (h : ν.weights.support ⊆ μ.weights.support) :
    ν ∈ thick U hU := by
  obtain ⟨_, i, hi⟩ := hμ
  exact ⟨ν.support_nonempty, i, (Finset.coe_subset.mpr h).trans hi⟩

theorem M_subset_thick {U : ι → Set X} {hU : ⋃ i, U i = univ} (i : ι) : M (U i) ⊆ thick U hU :=
  fun μ hμ => ⟨μ.support_nonempty, i, hμ⟩

/-- Pumping a law within its support toward `U`: `(1 − t) μ + t ν` with `supp ν ⊆ supp μ ∩ U` has
support in `supp μ` and gives `U` at least the mass `μ` gives it. -/
theorem support_mix_pump_subset {U : Set X} {μ ν : FiniteProbability X}
    (hν : (ν.weights.support : Set X) ⊆ ↑μ.weights.support ∩ U) (t : I) :
    (mix t μ ν).weights.support ⊆ μ.weights.support := fun _ hx =>
  Finset.mem_coe.mp (((support_mix_subset t μ ν) hx).elim id fun h => (hν h).1)

theorem mass_le_mass_mix_pump {U : Set X} {μ ν : FiniteProbability X}
    (hν : (ν.weights.support : Set X) ⊆ ↑μ.weights.support ∩ U) (t : I) :
    mass μ U ≤ mass (mix t μ ν) U := by
  rw [mass_mix, mass_of_subset (fun x hx => (hν hx).2)]
  have h1 := mass_le_one μ U
  nlinarith [t.2.1]

section Family

variable [MetricSpace X]

/-- The properties of the sets `M̃_{U i}` used in the proof of Proposition 4.4. -/
structure IsPumpingFamily (U : ι → Set X) (hU : ⋃ i, U i = univ) (p : ℝ)
    (V : ι → Set (FiniteProbability X)) : Prop where
  M_subset : ∀ i, M (U i) ⊆ V i
  subset_thick : ∀ i, V i ⊆ thick U hU
  mcp : ∀ i, MCP p (U i) (V i)
  pumpingConvex : ∀ i, PumpingConvex (U i) (V i)
  isOpen : ∀ i, IsOpen (Subtype.val ⁻¹' V i : Set (Thickening U hU))

namespace IsPumpingFamily

variable {U : ι → Set X} {hU : ⋃ i, U i = univ} {p : ℝ} {V : ι → Set (FiniteProbability X)}

/-- The sets `V i` cover the Vietoris thickening. -/
theorem iUnion_eq_univ (hV : IsPumpingFamily U hU p V) :
    ⋃ i, (Subtype.val ⁻¹' V i : Set (Thickening U hU)) = univ :=
  eq_univ_of_forall fun μ => by
    obtain ⟨i, hi⟩ :=
      mem_iUnion.mp ((iUnion_mCover U hU).symm ▸ mem_univ μ : μ ∈ ⋃ i, mCover U hU i)
    exact mem_iUnion.mpr ⟨i, hV.M_subset i hi⟩

/-- A law in `V i` for all `i ∈ s` gives `⋂_{i ∈ s} U i` mass more than `1 − |s| (1 − p)`. -/
theorem lt_mass_iInter (hV : IsPumpingFamily U hU p V) {s : Finset ι} (hs : s.Nonempty)
    {μ : FiniteProbability X} (hμ : μ ∈ ⋂ i ∈ s, V i) :
    1 - s.card * (1 - p) < mass μ (⋂ i ∈ s, U i) := by
  refine lt_of_lt_of_le ?_ (one_sub_sum_le_mass_iInter μ s U)
  have : ∑ i ∈ s, (1 - mass μ (U i)) < ∑ _i ∈ s, (1 - p) :=
    Finset.sum_lt_sum_of_nonempty hs fun i hi =>
      by linarith [hV.mcp i μ (mem_iInter₂.mp hμ i hi)]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  linarith

theorem card_mul_lt_one {n : ℕ} (hn : 1 ≤ n) (hpn : 1 - 1 / (n : ℝ) < p) {s : Finset ι}
    (hsn : s.card ≤ n) : (s.card : ℝ) * (1 - p) < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (1 - p) 0 with h | h
  · nlinarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]
  · calc (s.card : ℝ) * (1 - p) ≤ n * (1 - p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsn) h.le
      _ < n * (1 / n) := mul_lt_mul_of_pos_left (by linarith) hn'
      _ = 1 := by field_simp

/-- A law in all `V i`, `i ∈ s`, for `1 ≤ |s| ≤ n`, gives the intersection of the `U i` positive
mass. -/
theorem mass_iInter_pos (hV : IsPumpingFamily U hU p V) {n : ℕ} (hn : 1 ≤ n)
    (hpn : 1 - 1 / (n : ℝ) < p) {s : Finset ι} (hs : s.Nonempty) (hsn : s.card ≤ n)
    {μ : FiniteProbability X} (hμ : μ ∈ ⋂ i ∈ s, V i) : 0 < mass μ (⋂ i ∈ s, U i) := by
  have := hV.lt_mass_iInter hs hμ
  have := card_mul_lt_one hn hpn hsn
  linarith

omit [MetricSpace X] in
theorem preimage_biInter (s : Finset ι) :
    (⋂ i ∈ s, (Subtype.val ⁻¹' V i : Set (Thickening U hU))) =
      Subtype.val ⁻¹' (⋂ i ∈ s, V i) := by
  simp only [Set.preimage_iInter]

theorem iInter_subset_thick (hV : IsPumpingFamily U hU p V) {s : Finset ι} (hs : s.Nonempty) :
    (⋂ i ∈ s, V i) ⊆ thick U hU := by
  obtain ⟨i, hi⟩ := hs
  exact (biInter_subset_of_mem hi).trans (hV.subset_thick i)

/-- For `1 ≤ |s| ≤ n`, the sets `V i`, `i ∈ s`, meet in `𝒱^m(𝒰)` exactly when the sets `U i`
meet. -/
theorem nonempty_iff (hV : IsPumpingFamily U hU p V) {n : ℕ} (hn : 1 ≤ n)
    (hpn : 1 - 1 / (n : ℝ) < p) {s : Finset ι} (hs : s.Nonempty) (hsn : s.card ≤ n) :
    (⋂ i ∈ s, (Subtype.val ⁻¹' V i : Set (Thickening U hU))).Nonempty ↔
      (⋂ i ∈ s, U i).Nonempty := by
  rw [preimage_biInter]
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨x, _, hx⟩ :=
      exists_mem_support_of_mass_pos (hV.mass_iInter_pos hn hpn hs hsn hμ)
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have hmem : dirac x ∈ ⋂ i ∈ s, V i :=
      mem_iInter₂.mpr fun i hi => hV.M_subset i (dirac_mem_M.mpr (mem_iInter₂.mp hx i hi))
    exact ⟨⟨dirac x, hV.iInter_subset_thick hs hmem⟩, hmem⟩

/-- The nerves of `(V i)` and `𝒰` have the same faces with at most `n` vertices. -/
theorem mem_nerve_iff (hV : IsPumpingFamily U hU p V) {n : ℕ} (hn : 1 ≤ n)
    (hpn : 1 - 1 / (n : ℝ) < p) (hne : ∀ i, (U i).Nonempty)
    (hne' : ∀ i, (Subtype.val ⁻¹' V i : Set (Thickening U hU)).Nonempty) {s : Finset ι}
    (hsn : s.card ≤ n) :
    s ∈ AbstractSimplicialComplex.nerve
        (fun i => (Subtype.val ⁻¹' V i : Set (Thickening U hU))) hne' ↔
      s ∈ AbstractSimplicialComplex.nerve U hne := by
  change s.Nonempty ∧ _ ↔ s.Nonempty ∧ _
  exact and_congr_right fun hs => hV.nonempty_iff hn hpn hs hsn

/-- The contraction of a nonempty intersection `S` of at most `n` of the sets `V i`: the pump `a`
of Lemma 4.3 for the intersection `W` of the `U i` keeps supports, deforms `S` into `M_W` by the
linear homotopy `(1 − t) μ + t a(μ)`, and the linear homotopy from `a(μ)` to a Dirac mass at a
point of `W` stays in `S`. -/
theorem exists_contraction (hV : IsPumpingFamily U hU p V) (hUo : ∀ i, IsOpen (U i))
    (hB : ∀ i, Bornology.IsBounded (U i)) {n : ℕ} (hn : 1 ≤ n) (hpn : 1 - 1 / (n : ℝ) < p)
    {s : Finset ι} (hs : s.Nonempty) (hsn : s.card ≤ n) (h : (⋂ i ∈ s, V i).Nonempty) :
    ∃ (w : X) (a : FiniteProbability X → FiniteProbability X), dirac w ∈ ⋂ i ∈ s, V i ∧
      ContinuousOn a (⋂ i ∈ s, V i) ∧ (∀ μ, (a μ).weights.support ⊆ μ.weights.support) ∧
      (∀ μ ∈ ⋂ i ∈ s, V i, ∀ t : I, mix t μ (a μ) ∈ ⋂ i ∈ s, V i) ∧
      ∀ μ ∈ ⋂ i ∈ s, V i, ∀ t : I, mix t (a μ) (dirac w) ∈ ⋂ i ∈ s, V i := by
  set S := ⋂ i ∈ s, V i
  set W := ⋂ i ∈ s, U i
  obtain ⟨i₀, hi₀⟩ := hs
  have hWo : IsOpen W := isOpen_biInter_finset fun i _ => hUo i
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp ((hB i₀).subset (biInter_subset_of_mem hi₀))
  obtain ⟨φ, hφ0, hφ1, hφL, hφW⟩ := exists_cutoff hWo
  have hMS : M W ⊆ S := fun μ hμ => mem_iInter₂.mpr fun i hi =>
    hV.M_subset i (M_mono (biInter_subset_of_mem hi) hμ)
  have hmcp : MCP 0 W S := fun μ hμ =>
    hV.mass_iInter_pos hn hpn ⟨i₀, hi₀⟩ hsn hμ
  have hconv : PumpingConvex W S := fun μ hμ ν hν t => mem_iInter₂.mpr fun i hi =>
    hV.pumpingConvex i μ (mem_iInter₂.mp hμ i hi) ν
      (fun x hx => ⟨(hν hx).1, mem_iInter₂.mp (hν hx).2 i hi⟩) t
  have h43 := lemma_4_3 (U := W) (A := S) (p := 0) le_rfl hmcp (fun x hx y hy => hD hx hy) hφ0
    hφ1 hφL hφW
  have hmaps : MapsTo (pump φ hφ0) S (M W) := h43.2.1
  have hmapsH := (h43.2.2 hconv).2
  obtain ⟨μ₀, hμ₀⟩ := h
  obtain ⟨w, hw⟩ : W.Nonempty := by
    obtain ⟨x, _, hx⟩ := exists_mem_support_of_mass_pos (hmcp μ₀ hμ₀)
    exact ⟨x, hx⟩
  refine ⟨w, pump φ hφ0, hMS (dirac_mem_M.mpr hw), h43.1, support_pump_subset, fun μ hμ t => ?_,
    fun μ hμ t => ?_⟩
  · have h := hmapsH (show (μ, t) ∈ S ×ˢ univ from ⟨hμ, mem_univ _⟩)
    change mix t μ (pump φ hφ0 μ) ∈ S
    exact h
  · refine hMS ((support_mix_subset t _ _).trans (union_subset (hmaps hμ) ?_))
    simpa [FiniteProbability.support_dirac] using hw

/-- For `1 ≤ |s| ≤ n`, a nonempty intersection of the sets `V i`, `i ∈ s`, is contractible. -/
theorem contractibleSpace_inter (hV : IsPumpingFamily U hU p V) (hUo : ∀ i, IsOpen (U i))
    (hB : ∀ i, Bornology.IsBounded (U i)) {n : ℕ} (hn : 1 ≤ n) (hpn : 1 - 1 / (n : ℝ) < p)
    {s : Finset ι} (hs : s.Nonempty) (hsn : s.card ≤ n) (h : (⋂ i ∈ s, V i).Nonempty) :
    ContractibleSpace (⋂ i ∈ s, V i : Set (FiniteProbability X)) := by
  obtain ⟨w, a, hw, hac, -, h1, h2⟩ := hV.exists_contraction hUo hB hn hpn hs hsn h
  set S := ⋂ i ∈ s, V i
  have hgc : Continuous fun μ : S => (⟨a μ.1, by simpa using h1 μ.1 μ.2 1⟩ : S) :=
    hac.domRestrict.subtype_mk _
  let g : C(S, S) := ⟨_, hgc⟩
  have hg1 : (ContinuousMap.id S).Homotopic g := homotopic_of_mix _ _ fun μ t => h1 μ.1 μ.2 t
  have hg2 : g.Homotopic (ContinuousMap.const S ⟨dirac w, hw⟩) :=
    homotopic_of_mix _ _ fun μ t => h2 μ.1 μ.2 t
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨_, hg1.trans hg2⟩

/-- For `1 ≤ |s| ≤ n`, a nonempty intersection of the sets `V i`, `i ∈ s`, in the Vietoris
thickening is contractible. -/
theorem contractibleSpace (hV : IsPumpingFamily U hU p V) (hUo : ∀ i, IsOpen (U i))
    (hB : ∀ i, Bornology.IsBounded (U i)) {n : ℕ} (hn : 1 ≤ n) (hpn : 1 - 1 / (n : ℝ) < p)
    {s : Finset ι} (hs : s.Nonempty) (hsn : s.card ≤ n)
    (h : (⋂ i ∈ s, (Subtype.val ⁻¹' V i : Set (Thickening U hU))).Nonempty) :
    ContractibleSpace (⋂ i ∈ s, (Subtype.val ⁻¹' V i : Set (Thickening U hU))) := by
  rw [preimage_biInter] at h ⊢
  have := hV.contractibleSpace_inter hUo hB hn hpn hs hsn (h.image Subtype.val |>.mono
    (image_preimage_subset _ _))
  exact contractibleSpace_preimage fun μ hμ => hV.iInter_subset_thick hs hμ

end IsPumpingFamily

variable {U : ι → Set X} {hU : ⋃ i, U i = univ}

/-! ### The sets `{μ : μ(U i) > p}` -/

/-- The laws of the thickening that give `U i` mass more than `p`. -/
def massGt (U : ι → Set X) (hU : ⋃ i, U i = univ) (p : ℝ) (i : ι) : Set (FiniteProbability X) :=
  {μ | μ ∈ thick U hU ∧ p < mass μ (U i)}

theorem isPumpingFamily_massGt (hUo : ∀ i, IsOpen (U i)) {p : ℝ} (hp1 : p < 1) :
    IsPumpingFamily U hU p (massGt U hU p) where
  M_subset i μ hμ := ⟨M_subset_thick i hμ, (mass_of_subset hμ).symm ▸ hp1⟩
  subset_thick _ _ hμ := hμ.1
  mcp _ _ hμ := hμ.2
  pumpingConvex i μ hμ ν hν t :=
    ⟨mem_thick_of_support_subset hμ.1 (support_mix_pump_subset hν t),
      hμ.2.trans_le (mass_le_mass_mix_pump hν t)⟩
  isOpen i := by
    have : (Subtype.val ⁻¹' massGt U hU p i : Set (Thickening U hU)) =
        Subtype.val ⁻¹' {μ | p < mass μ (U i)} := by
      ext μ
      exact ⟨fun h => h.2, fun h => ⟨μ.2, h⟩⟩
    rw [this]
    exact (isOpen_lt_mass (hUo i) p).preimage continuous_subtype_val

/-! ### The paper's sets `M̃_U` -/

/-- **Admissible radii.** A choice of radii `r_μ` for the construction of `M̃_Y` with `p`: for every
law with `μ(Y) > p`, `0 < r_μ < (μ(Y) − p) d(supp μ ∩ Y, X ∖ Y)`, the distance being the infimum
of `dist x y` over `x ∈ supp μ ∩ Y` and `y ∉ Y` (any positive `r_μ` when `Y = X`). -/
def IsAdmissibleRadius (Y : Set X) (p : ℝ) (r : FiniteProbability X → ℝ) : Prop :=
  ∀ μ : FiniteProbability X, p < mass μ Y → 0 < r μ ∧
    ∃ ε, r μ < (mass μ Y - p) * ε ∧ ∀ x ∈ μ.weights.support, x ∈ Y → ∀ y ∉ Y, ε ≤ dist x y

/-- A separation radius for the support of `μ` and the complement of the open set `Y`. -/
def sepRadius {Y : Set X} (hY : IsOpen Y) (μ : FiniteProbability X) : ℝ :=
  Classical.choose (exists_pos_sep μ.weights.support hY)

theorem sepRadius_pos {Y : Set X} (hY : IsOpen Y) (μ : FiniteProbability X) :
    0 < sepRadius hY μ :=
  (Classical.choose_spec (exists_pos_sep μ.weights.support hY)).1

theorem sepRadius_spec {Y : Set X} (hY : IsOpen Y) (μ : FiniteProbability X) :
    ∀ x ∈ μ.weights.support, x ∈ Y → ∀ y ∉ Y, sepRadius hY μ ≤ dist x y :=
  (Classical.choose_spec (exists_pos_sep μ.weights.support hY)).2

/-- One admissible choice of radii, `r_μ = (μ(Y) − p) ε_μ / 2` with a separation radius
`ε_μ ≤ d(supp μ ∩ Y, X ∖ Y)`. -/
def tildeRadius {Y : Set X} (hY : IsOpen Y) (p : ℝ) (μ : FiniteProbability X) : ℝ :=
  (mass μ Y - p) * sepRadius hY μ / 2

theorem isAdmissibleRadius_tildeRadius {Y : Set X} (hY : IsOpen Y) (p : ℝ) :
    IsAdmissibleRadius Y p (tildeRadius hY p) := by
  intro μ hμ
  have h1 := sepRadius_pos hY μ
  have h2 : 0 < mass μ Y - p := by linarith
  refine ⟨by unfold tildeRadius; positivity, sepRadius hY μ, ?_, sepRadius_spec hY μ⟩
  unfold tildeRadius
  nlinarith [mul_pos h2 h1]

/-- The stages `Q_k` of the construction of `M̃_Y` inside a set `Th` of laws, with radii `r`:
`Q_0 = M_Y`, and `Q_{k+1}` is the closure under pumping into `Y` of `N_{k+1}`, the laws of `Th`
within `r_ν` of some `ν ∈ Q_k`. -/
def mTildeStage (Th : Set (FiniteProbability X)) (Y : Set X) (r : FiniteProbability X → ℝ) :
    ℕ → Set (FiniteProbability X)
  | 0 => M Y
  | k + 1 =>
    {l | ∃ μ ∈ Th, (∃ ν ∈ mTildeStage Th Y r k, dist μ ν < r ν) ∧
      ∃ ν : FiniteProbability X, (ν.weights.support : Set X) ⊆ ↑μ.weights.support ∩ Y ∧
        ∃ t : I, l = mix t μ ν}

theorem mTildeStage_zero (Th : Set (FiniteProbability X)) (Y : Set X)
    (r : FiniteProbability X → ℝ) : mTildeStage Th Y r 0 = M Y := rfl

theorem mem_mTildeStage_succ_iff {Th : Set (FiniteProbability X)} {Y : Set X}
    {r : FiniteProbability X → ℝ} {k : ℕ} {l : FiniteProbability X} :
    l ∈ mTildeStage Th Y r (k + 1) ↔
      ∃ μ ∈ Th, (∃ ν ∈ mTildeStage Th Y r k, dist μ ν < r ν) ∧
        ∃ ν : FiniteProbability X, (ν.weights.support : Set X) ⊆ ↑μ.weights.support ∩ Y ∧
          ∃ t : I, l = mix t μ ν := Iff.rfl

/-- The set `M̃_Y = ⋃ₖ Q_k`. -/
def mTilde (Th : Set (FiniteProbability X)) (Y : Set X) (r : FiniteProbability X → ℝ) :
    Set (FiniteProbability X) :=
  ⋃ k, mTildeStage Th Y r k

/-- The sets `M̃_{U i}` of Proposition 4.4, built with the radii `r i`. -/
def mTildeCover (U : ι → Set X) (hU : ⋃ i, U i = univ) (r : ι → FiniteProbability X → ℝ)
    (i : ι) : Set (FiniteProbability X) :=
  mTilde (thick U hU) (U i) (r i)

section MTilde

variable {Th : Set (FiniteProbability X)} {Y : Set X} {p : ℝ} {r : FiniteProbability X → ℝ}

theorem mem_ball_of_isAdmissibleRadius (hr : IsAdmissibleRadius Y p r) {μ ν : FiniteProbability X}
    (hν : p < mass ν Y) (h : dist μ ν < r ν) : p < mass μ Y := by
  obtain ⟨hpos, ε, hε, hsep⟩ := hr ν hν
  have hε0 : 0 < ε := by
    by_contra hc
    have : (mass ν Y - p) * ε ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hc)
    linarith
  refine lt_mass_of_dist_lt hε0 hsep ?_
  rw [dist_comm]
  linarith

/-- Every stage lies in `Th` and has `MCP(p, Y)`, when `Th` contains `M_Y`, is closed under passing
to laws with smaller support, the radii are admissible and `p < 1`. -/
theorem mTildeStage_subset (hTh : ∀ μ ∈ Th, ∀ ν : FiniteProbability X,
      ν.weights.support ⊆ μ.weights.support → ν ∈ Th) (hMTh : M Y ⊆ Th)
    (hr : IsAdmissibleRadius Y p r) (hp1 : p < 1) :
    ∀ k, ∀ μ ∈ mTildeStage Th Y r k, μ ∈ Th ∧ p < mass μ Y
  | 0, μ, hμ => by
    rw [mTildeStage_zero] at hμ
    exact ⟨hMTh hμ, (mass_of_subset hμ).symm ▸ hp1⟩
  | k + 1, l, hl => by
    obtain ⟨μ, hμTh, ⟨ν, hνk, hdist⟩, ν', hν', t, rfl⟩ := mem_mTildeStage_succ_iff.mp hl
    exact ⟨hTh μ hμTh _ (support_mix_pump_subset hν' t),
      (mem_ball_of_isAdmissibleRadius hr (mTildeStage_subset hTh hMTh hr hp1 k ν hνk).2
        hdist).trans_le (mass_le_mass_mix_pump hν' t)⟩

theorem mem_mTildeStage_succ {μ : FiniteProbability X} (hμTh : μ ∈ Th) {k : ℕ}
    {ν : FiniteProbability X} (hν : ν ∈ mTildeStage Th Y r k)
    (hdist : dist μ ν < r ν)
    {ν' : FiniteProbability X} (hν' : (ν'.weights.support : Set X) ⊆ ↑μ.weights.support ∩ Y)
    (t : I) : mix t μ ν' ∈ mTildeStage Th Y r (k + 1) :=
  mem_mTildeStage_succ_iff.mpr ⟨μ, hμTh, ⟨ν, hν, hdist⟩, ν', hν', t, rfl⟩

end MTilde

omit [MetricSpace X] in
theorem thick_down_closed (μ : FiniteProbability X) (hμ : μ ∈ thick U hU) (ν : FiniteProbability X)
    (h : ν.weights.support ⊆ μ.weights.support) : ν ∈ thick U hU :=
  mem_thick_of_support_subset hμ h

/-- The sets `M̃_{U i}`, for any admissible radii, have the properties used in Proposition 4.4. -/
theorem isPumpingFamily_mTilde {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {r : ι → FiniteProbability X → ℝ} (hr : ∀ i, IsAdmissibleRadius (U i) p (r i)) :
    IsPumpingFamily U hU p (mTildeCover U hU r) := by
  have hsub := fun i => mTildeStage_subset (Th := thick U hU) (Y := U i)
    thick_down_closed (M_subset_thick i) (hr i) hp1
  -- a law of the thickening near a law of a stage lies in the next stage
  have hnext : ∀ i k (μ ν : FiniteProbability X), μ ∈ thick U hU →
      ν ∈ mTildeStage (thick U hU) (U i) (r i) k → dist μ ν < r i ν →
      μ ∈ mTildeStage (thick U hU) (U i) (r i) (k + 1) := fun i k μ ν hμTh hν hdist => by
    obtain ⟨x, hxs, hxU⟩ := exists_mem_support_of_mass_pos
      (hp0.trans_lt (mem_ball_of_isAdmissibleRadius (hr i) (hsub i k ν hν).2 hdist))
    have hx : ((dirac x).weights.support : Set X) ⊆ ↑μ.weights.support ∩ U i := by
      intro y hy
      simp only [FiniteProbability.support_dirac, Finset.coe_singleton, mem_singleton_iff] at hy
      subst hy
      exact ⟨hxs, hxU⟩
    simpa using mem_mTildeStage_succ hμTh hν hdist hx 0
  have hself : ∀ i k μ, μ ∈ mTildeStage (thick U hU) (U i) (r i) k →
      dist μ μ < r i μ := fun i k μ hμ => by
    rw [dist_self]; exact (hr i μ (hsub i k μ hμ).2).1
  refine ⟨fun i μ hμ => mem_iUnion.mpr ⟨0, (mTildeStage_zero (thick U hU) (U i) (r i)).symm ▸ hμ⟩,
    fun i μ hμ => ?_, fun i μ hμ => ?_, fun i μ hμ ν hν t => ?_, fun i => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hμ
    exact (hsub i k μ hk).1
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hμ
    exact (hsub i k μ hk).2
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hμ
    exact mem_iUnion.mpr ⟨k + 1, mem_mTildeStage_succ (hsub i k μ hk).1 hk (hself i k μ hk) hν t⟩
  · have : (Subtype.val ⁻¹' mTildeCover U hU r i : Set (Thickening U hU)) =
        ⋃ k, ⋃ ν ∈ mTildeStage (thick U hU) (U i) (r i) k,
          Subtype.val ⁻¹' ball ν (r i ν) := by
      ext μ
      simp only [mTildeCover, mTilde, mem_preimage, mem_iUnion, mem_ball, exists_prop]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, μ.1, hk, hself i k μ.1 hk⟩
      · rintro ⟨k, ν, hν, hdist⟩
        exact ⟨k + 1, hnext i k μ.1 ν μ.2 hν hdist⟩
    rw [this]
    exact isOpen_iUnion fun k => isOpen_biUnion fun ν _ =>
      isOpen_ball.preimage continuous_subtype_val

/-- The sets `M̃_{U i}` as subsets of the Vietoris thickening. -/
def mTildeOpen (U : ι → Set X) (hU : ⋃ i, U i = univ) (r : ι → FiniteProbability X → ℝ)
    (i : ι) : Set (Thickening U hU) :=
  Subtype.val ⁻¹' mTildeCover U hU r i

/-- Each `M̃_{U i}` contains the Dirac masses at the points of `U i`, so it is nonempty when
`U i` is. -/
theorem nonempty_mTildeOpen (r : ι → FiniteProbability X → ℝ) (hne : ∀ i, (U i).Nonempty)
    (i : ι) : (mTildeOpen U hU r i).Nonempty := by
  obtain ⟨x, hx⟩ := hne i
  have hd : dirac x ∈ M (U i) := dirac_mem_M.mpr hx
  exact ⟨⟨dirac x, M_subset_thick (hU := hU) i hd⟩, mem_iUnion.mpr ⟨0, hd⟩⟩

theorem nonneg_of_one_sub_inv_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hpn : 1 - 1 / (n : ℝ) < p) :
    0 ≤ p := by
  have : (1 : ℝ) / n ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
  linarith

/-- **Proposition 4.4.** Let `𝒰` be a cover of `X` by bounded open sets, `n ≥ 1`,
`1 − 1/n < p < 1`, and let `M̃_{U i}` be built with any admissible radii. The sets `M̃_{U i}` form
an open cover of `𝒱^m(𝒰)` that is good up to level `n`: each contains `M_{U i}`, has `MCP(p, U i)`
and is `U i`-pumping convex, and every nonempty intersection of at most `n` of them is
contractible. Moreover, at most `n` of the sets `M̃_{U i}` meet exactly when the corresponding
`U i` do, so the nerves of `(M̃_{U i})` and `𝒰` have the same faces of dimension at most `n − 1`.
The faces of dimension at most `n` are compared in `proposition_4_4_nerve` and
`proposition_4_4_exists`. -/
theorem proposition_4_4 (hUo : ∀ i, IsOpen (U i)) (hB : ∀ i, Bornology.IsBounded (U i)) {n : ℕ}
    (hn : 1 ≤ n) {p : ℝ} (hpn : 1 - 1 / (n : ℝ) < p) (hp1 : p < 1)
    {r : ι → FiniteProbability X → ℝ} (hr : ∀ i, IsAdmissibleRadius (U i) p (r i)) :
    (∀ i, IsOpen (mTildeOpen U hU r i)) ∧ (⋃ i, mTildeOpen U hU r i = univ) ∧
    (∀ i, M (U i) ⊆ mTildeCover U hU r i) ∧ (∀ i, MCP p (U i) (mTildeCover U hU r i)) ∧
    (∀ i, PumpingConvex (U i) (mTildeCover U hU r i)) ∧
    ∀ s : Finset ι, s.Nonempty → s.card ≤ n →
      ((⋂ i ∈ s, mTildeOpen U hU r i).Nonempty ↔ (⋂ i ∈ s, U i).Nonempty) ∧
      ((⋂ i ∈ s, mTildeOpen U hU r i).Nonempty →
        ContractibleSpace (⋂ i ∈ s, mTildeOpen U hU r i)) := by
  have hV := isPumpingFamily_mTilde (hU := hU) (nonneg_of_one_sub_inv_lt hn hpn) hp1 hr
  exact ⟨hV.isOpen, hV.iUnion_eq_univ, hV.M_subset, hV.mcp, hV.pumpingConvex,
    fun s hs hsn => ⟨hV.nonempty_iff hn hpn hs hsn, hV.contractibleSpace hUo hB hn hpn hs hsn⟩⟩

/-- **Proposition 4.4**, the `n`-skeleta. For `1 − 1/(n + 1) < p < 1` and any admissible radii, the
nerves of `(M̃_{U i})` and of a cover `𝒰` by nonempty open sets have the same `n`-skeleton: the
same faces of dimension at most `n`, that is, with at most `n + 1` vertices. -/
theorem proposition_4_4_nerve (hne : ∀ i, (U i).Nonempty) {n : ℕ}
    {p : ℝ} (hpn : 1 - 1 / ((n : ℝ) + 1) < p) (hp1 : p < 1)
    {r : ι → FiniteProbability X → ℝ} (hr : ∀ i, IsAdmissibleRadius (U i) p (r i))
    {s : Finset ι} (hsn : s.card ≤ n + 1) :
    s ∈ AbstractSimplicialComplex.nerve (mTildeOpen U hU r) (nonempty_mTildeOpen r hne) ↔
      s ∈ AbstractSimplicialComplex.nerve U hne :=
  (isPumpingFamily_mTilde (hU := hU)
    (nonneg_of_one_sub_inv_lt (n := n + 1) (Nat.le_add_left 1 n) (by push_cast; exact hpn))
    hp1 hr).mem_nerve_iff (n := n + 1) (Nat.le_add_left 1 n) (by push_cast; exact hpn) hne
    (nonempty_mTildeOpen r hne) hsn

/-- Radii admissible for `p'` on the laws with `μ(Y) > p'`, and for `p ≤ p'` on the others. -/
def tildeRadius₂ {Y : Set X} (hY : IsOpen Y) (p p' : ℝ) (μ : FiniteProbability X) : ℝ :=
  open Classical in if p' < mass μ Y then tildeRadius hY p' μ else tildeRadius hY p μ

theorem isAdmissibleRadius_tildeRadius₂ {Y : Set X} (hY : IsOpen Y) {p p' : ℝ} (hpp' : p ≤ p') :
    IsAdmissibleRadius Y p (tildeRadius₂ hY p p') ∧
      IsAdmissibleRadius Y p' (tildeRadius₂ hY p p') := by
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩
  · unfold tildeRadius₂
    split_ifs with h
    · obtain ⟨hpos, ε, hε, hsep⟩ := isAdmissibleRadius_tildeRadius hY p' μ h
      have hε0 : 0 < ε := by
        by_contra hc
        have : (mass μ Y - p') * ε ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hc)
        linarith
      exact ⟨hpos, ε, by nlinarith, hsep⟩
    · exact isAdmissibleRadius_tildeRadius hY p μ hμ
  · unfold tildeRadius₂
    rw [ite_eq_left hμ]
    exact isAdmissibleRadius_tildeRadius hY p' μ hμ

/-- **Proposition 4.4** with the printed bound `1 − 1/n < p < 1`, for a suitable choice of radii.
Let `𝒰` be a cover of `X` by nonempty bounded open sets. There are admissible radii for `p` for
which the sets `M̃_{U i}` have all the properties of `proposition_4_4` and, in addition, the
nerves of `(M̃_{U i})` and `𝒰` have the same `n`-skeleton (the faces of dimension at most `n`). -/
theorem proposition_4_4_exists (hUo : ∀ i, IsOpen (U i)) (hB : ∀ i, Bornology.IsBounded (U i))
    (hne : ∀ i, (U i).Nonempty) {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hpn : 1 - 1 / (n : ℝ) < p)
    (hp1 : p < 1) :
    ∃ r : ι → FiniteProbability X → ℝ, (∀ i, IsAdmissibleRadius (U i) p (r i)) ∧
      ((∀ i, IsOpen (mTildeOpen U hU r i)) ∧ (⋃ i, mTildeOpen U hU r i = univ) ∧
        (∀ i, M (U i) ⊆ mTildeCover U hU r i) ∧ (∀ i, MCP p (U i) (mTildeCover U hU r i)) ∧
        (∀ i, PumpingConvex (U i) (mTildeCover U hU r i)) ∧
        ∀ s : Finset ι, s.Nonempty → s.card ≤ n →
          ((⋂ i ∈ s, mTildeOpen U hU r i).Nonempty ↔ (⋂ i ∈ s, U i).Nonempty) ∧
          ((⋂ i ∈ s, mTildeOpen U hU r i).Nonempty →
            ContractibleSpace (⋂ i ∈ s, mTildeOpen U hU r i))) ∧
      ∀ s : Finset ι, s.card ≤ n + 1 →
        (s ∈ AbstractSimplicialComplex.nerve (mTildeOpen U hU r) (nonempty_mTildeOpen r hne) ↔
          s ∈ AbstractSimplicialComplex.nerve U hne) := by
  set q : ℝ := 1 - 1 / (2 * ((n : ℝ) + 1))
  set p' : ℝ := max p q
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq1 : q < 1 := by
    have : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    linarith
  have hqn : 1 - 1 / ((n : ℝ) + 1) < q := by
    have : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff_of_pos_left one_pos (by positivity) hn0]
      linarith
    linarith
  have hp'1 : p' < 1 := max_lt hp1 hq1
  have hp'n : 1 - 1 / ((n : ℝ) + 1) < p' := hqn.trans_le (le_max_right _ _)
  have hr := fun i => isAdmissibleRadius_tildeRadius₂ (hUo i) (le_max_left p q)
  exact ⟨fun i => tildeRadius₂ (hUo i) p p', fun i => (hr i).1,
    proposition_4_4 hUo hB hn hpn hp1 fun i => (hr i).1,
    fun s hs => proposition_4_4_nerve hne hp'n hp'1 (fun i => (hr i).2) hs⟩

end Family

end VietorisThickening
