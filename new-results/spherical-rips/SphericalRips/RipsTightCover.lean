import SphericalRips.RipsTightBridge
import SphericalRips.RipsTightMinor
import SphericalRips.RipsTightEnum
import SphericalRips.RipsKatzConnect
import SphericalRips.RipsSpecSpectrum
import SphericalRips.RipsSevenPattern
import SphericalRips.RipsAreaTiling

/-!
# The graph enumeration of Appendix A: `TightGraphCover` is proved

Manuscript, Appendix A, §"Reduction to graphs", and Proposition `prop:cert`. Let `S` be a
positively stressed set of `q ∈ {8, 9}` points on `S²` at `a ∈ [a₇, a₉]`. Its tight graph has
* `2q - 2` edges (Katz's count, property (1): the only input, taken from `KatzTiling` or from
  the Katz clause of `HasPolarTiling`),
* minimum degree at least three (property (2), `IsStressedSet.three_le_card_tightNbrs`),
* at most two common neighbours per pair (property (3), `card_inter_tightNbrs_le_two`),
* a planar bipartite double cover (property (4), `IsStressedSet.isPlanarGraph_tightCover`).

Label the points so that the bit sequence of the tight graph is lexicographically largest
(`exists_lexMax`). The kernel-checked search (`nodeSound8`, `nodeSound9`) then gives a leaf
certificate: a `K_{3,3}` minor of the double cover, which contradicts planarity, or an embedding
of one of the seven graphs of Appendix A. This proves the named proposition `TightGraphCover`
(`tightGraphCover_of_count`, `tightGraphCover_of_katzTiling`,
`tightGraphCover_of_polarTiling`), which replaces the computer enumeration with `nauty`.

Consequently Proposition `prop:cert`, the classification of positively stressed sets with
diameter in `(r₅, r₉]` and Theorem `thm:s2spectrum` on `(r₅, r₉]` hold without the hypothesis
`TightGraphCover` (`prop_cert_of_polarTiling`, `s2_classify_of_polarTiling`,
`s2_spectrum_r5_r9_of_polarTiling`); with `sevenPattern` (module `RipsSevenPattern`) their only
hypothesis is `HasPolarTiling`. Since `HasPolarTiling` follows from Katz's tiling lemma
(`hasPolarTiling_of_katzTiling`, module `RipsAreaTiling`), the variants
`prop_cert_of_katzTiling`, `s2_classify_of_katzTiling` and `s2_spectrum_r5_r9_of_katzTiling`
depend only on the named proposition `KatzTiling` (Katz 1989, Lemma 3.2). Connectivity of the
double cover is not needed.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

open TightEnum

variable {S : Finset (Eu 3)} {a : ℝ}

/-- Tightness of two points at pair bound `-a`. -/
def TightRel (a : ℝ) (x y : Eu 3) : Prop := ⟪x, y⟫ = -a

instance (a : ℝ) : DecidableRel (TightRel a) := fun _ _ => Classical.dec _

theorem tightRel_symm : ∀ x y : Eu 3, TightRel a x y → TightRel a y x := fun x y h => by
  unfold TightRel at *; rwa [real_inner_comm]

theorem sevenL_edges_lt : ∀ n < 7, ∀ e ∈ (sevenL.getD n (0, [])).2,
    e.1 < (sevenL.getD n (0, [])).1 ∧ e.2 < (sevenL.getD n (0, [])).1 := by decide

theorem sevenGraphs_eq : sevenGraphs = sevenL := by decide

/-- **The graph enumeration for one `q`**: from the search `NodeSound q 0 0`, a positively
stressed set of `q` points with Katz's count contains one of the seven graphs. -/
theorem exists_seven_of_search {q : ℕ} (hF : QFacts q) (hN : NodeSound q 0 0)
    (hS : IsStressedSet S a) (ha : a < 1 / 2) (hc : S.card = q)
    (hsum : ∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4) :
    ∃ n < 7, (sevenL.getD n (0, [])).1 = q ∧ ∃ x : ℕ → Eu 3, (∀ i < q, x i ∈ S) ∧
      (∀ i < q, ∀ j < q, i ≠ j → x i ≠ x j) ∧
        ∀ e ∈ (sevenL.getD n (0, [])).2, ⟪x e.1, x e.2⟫ = -a := by
  classical
  have hq := hF.pos
  -- a lexicographically largest labelling `g` of `S`
  let e₀ : Fin q ≃ S := (S.equivFin.trans (finCongr hc)).symm
  let g₀ : Fin q → Eu 3 := fun i => (e₀ i : Eu 3)
  obtain ⟨ρ, hρ⟩ := exists_lexMax (R := TightRel a) hF tightRel_symm g₀
  set g := extL hq (g₀ ∘ ρ) with hg
  have hgv : ∀ n (hn : n < q), g n = (e₀ (ρ ⟨n, hn⟩) : Eu 3) := fun n hn => by
    simp only [hg, extL, hn, dite_true, Function.comp, g₀]
  have hgS : ∀ n < q, g n ∈ S := fun n hn => by rw [hgv n hn]; exact (e₀ _).2
  have hginj : ∀ i < q, ∀ j < q, g i = g j → i = j := fun i hi j hj h => by
    rw [hgv i hi, hgv j hj] at h
    have := ρ.injective (e₀.injective (Subtype.ext h))
    simpa using this
  have hgsurj : S = (range q).image g := by
    ext y
    simp only [mem_image, mem_range]
    constructor
    · intro hy
      refine ⟨(ρ.symm (e₀.symm ⟨y, hy⟩) : ℕ), (ρ.symm (e₀.symm ⟨y, hy⟩)).2, ?_⟩
      rw [hgv _ (ρ.symm (e₀.symm ⟨y, hy⟩)).2]
      simp
    · rintro ⟨n, hn, rfl⟩; exact hgS n hn
  have hinjOn : Set.InjOn g (range q : Set ℕ) := fun i hi j hj h =>
    hginj i (mem_range.1 hi) j (mem_range.1 hj) h
  set b := bitsR (TightRel a) q g with hb
  have hadj : ∀ i < q, ∀ j < q, adjF q b i j = true ↔ i ≠ j ∧ ⟪g i, g j⟫ = -a :=
    fun i hi j hj => adjF_bitsR hF tightRel_symm g hi hj
  -- the neighbours of `g v`
  have hnbr : ∀ v < q,
      tightNbrs S a (g v) = ((range q).filter fun u => adjF q b v u = true).image g := by
    intro v hv
    ext y
    simp only [mem_tightNbrs, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨hy, hyv, hin⟩
      rw [hgsurj, mem_image] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      rw [mem_range] at hu
      exact ⟨u, ⟨hu, (hadj v hv u hu).2 ⟨fun e => hyv (by rw [e]), hin⟩⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hvu⟩, rfl⟩
      obtain ⟨hne, hin⟩ := (hadj v hv u hu).1 hvu
      exact ⟨hgS u hu, fun e => hne (hginj v hv u hu e.symm), hin⟩
  have hcard : ∀ v < q, ((range q).filter fun u => adjF q b v u = true).card =
      (tightNbrs S a (g v)).card := fun v hv => by
    rw [hnbr v hv, card_image_of_injOn (hinjOn.mono (coe_subset.2 (filter_subset _ _)))]
  have hgood : Good q b := by
    refine ⟨?_, fun v hv => ?_, fun u hu v hv huv => ?_, hρ⟩
    · have h1 := sum_deg_eq hF b
      have h2 : ∑ v ∈ range q, ((range q).filter fun u => adjF q b v u = true).card =
          ∑ x ∈ S, (tightNbrs S a x).card := by
        rw [sum_congr rfl fun v hv => hcard v (mem_range.1 hv), hgsurj,
          sum_image fun i hi j hj h => hinjOn hi hj h, ← hgsurj]
      rw [h2, hsum, hc] at h1
      unfold nE
      omega
    · rw [hcard v hv]; exact hS.three_le_card_tightNbrs ha (hgS v hv)
    · have hne : g u ≠ g v := fun e => huv (hginj u hu v hv e)
      have himg : ((range q).filter fun w => adjF q b u w = true ∧ adjF q b v w = true).image g =
          tightNbrs S a (g u) ∩ tightNbrs S a (g v) := by
        rw [hnbr u hu, hnbr v hv, filter_and,
          image_inter_of_injOn _ _ (hinjOn.mono (by
            rw [← coe_union]; exact coe_subset.2 (union_subset (filter_subset _ _)
              (filter_subset _ _))))]
      rw [← card_image_of_injOn (hinjOn.mono (coe_subset.2 (filter_subset _ _))), himg]
      exact card_inter_tightNbrs_le_two hS.2.1 hS.alpha_pos.ne' hne
  -- the search
  obtain ⟨p', c, hag, hleaf⟩ := hN b (fun k hk => absurd hk (Nat.not_lt_zero k)) hgood
  have hcong : ∀ i < q, ∀ j < q, adjF q p'.testBit i j = adjF q b i j := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; simp [adjF]
    · simp only [adjF, hag _ (hF.lt i hi j hj hij)]
  cases c with
  | k33 bs =>
    exfalso
    simp only [leafB] at hleaf
    let sS : ℕ → S := fun n => if h : n < q then ⟨g n, hgS n h⟩ else ⟨g 0, hgS 0 hq⟩
    have hsS : ∀ n (hn : n < q), (sS n : Eu 3) = g n := fun n hn => by simp [sS, hn]
    let φ : ℕ → S ⊕ S := fun u => if u < q then Sum.inl (sS u) else Sum.inr (sS (u - q))
    have hφ : ∀ u < 2 * q, ∀ v < 2 * q, φ u = φ v → u = v := by
      intro u hu v hv h
      by_cases hu' : u < q <;> by_cases hv' : v < q <;> simp only [φ, hu', hv', ite_true,
        ite_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
      · have := congrArg Subtype.val h
        rw [hsS u hu', hsS v hv'] at this
        exact hginj u hu' v hv' this
      · have := congrArg Subtype.val h
        rw [hsS (u - q) (by omega), hsS (v - q) (by omega)] at this
        have := hginj _ (by omega) _ (by omega) this
        omega
    have hedge : ∀ u < q, ∀ w < q, adjF q p'.testBit u w = true →
        (tightCover S a).Adj (Sum.inl (sS u)) (Sum.inr (sS w)) := by
      intro u hu w hw h
      rw [hcong u hu w hw, hadj u hu w hw] at h
      apply tightCover_adj_inl_inr
      rw [mem_tightNbrs, hsS u hu, hsS w hw]
      refine ⟨hgS u hu, fun e => h.1 (hginj u hu w hw e), ?_⟩
      rw [real_inner_comm]; exact h.2
    have hadj' : ∀ u v, covAdj q p'.testBit u v = true → (tightCover S a).Adj (φ u) (φ v) := by
      intro u v h
      simp only [covAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hu, hv⟩, hv'⟩, h⟩ | ⟨⟨⟨hv, hu⟩, hu'⟩, h⟩
      · have h1 : φ u = Sum.inl (sS u) := by simp [φ, hu]
        have h2 : φ v = Sum.inr (sS (v - q)) := by simp [φ, show ¬ v < q by omega]
        rw [h1, h2]; exact hedge u hu (v - q) (by omega) h
      · have h1 : φ v = Sum.inl (sS v) := by simp [φ, hv]
        have h2 : φ u = Sum.inr (sS (u - q)) := by simp [φ, show ¬ u < q by omega]
        rw [h1, h2]; exact (hedge v hv (u - q) (by omega) h).symm
    exact TopComb.not_isMinorOf_completeBipartite (hS.isPlanarGraph_tightCover ha)
      (isMinorOf_k33 hleaf φ hφ hadj')
  | sv n τ =>
    simp only [leafB, sevenB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true] at hleaf
    obtain ⟨⟨⟨hn, hq'⟩, hτ⟩, he⟩ := hleaf
    obtain ⟨hτ1, hτ2⟩ := permB_spec hτ
    refine ⟨n, hn, hq', fun i => g (lk τ i), fun i hi => hgS _ (hτ1 i hi),
      fun i hi j hj hij e => hij (hτ2 i hi j hj (hginj _ (hτ1 i hi) _ (hτ1 j hj) e)), ?_⟩
    intro e hem
    obtain ⟨h1, h2⟩ := sevenL_edges_lt n hn e hem
    rw [hq'] at h1 h2
    have := he e hem
    rw [hcong _ (hτ1 _ h1) _ (hτ1 _ h2), hadj _ (hτ1 _ h1) _ (hτ1 _ h2)] at this
    exact this.2

/-- **`TightGraphCover` from Katz's count.** -/
theorem tightGraphCover_of_count (hc : ∀ (S : Finset (Eu 3)) (a : ℝ), aP 7 ≤ a → a ≤ aP 9 →
    IsStressedSet S a → (S.card = 8 ∨ S.card = 9) →
      ∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4) : TightGraphCover := by
  intro S a h7 h9 hS hq
  have h12 : a < 1 / 2 := h9.trans_lt (aP_lt_half (by norm_num))
  have hsum := hc S a h7 h9 hS hq
  obtain ⟨n, hn, hnq, x, hxS, hxi, hxe⟩ : ∃ n < 7, (sevenL.getD n (0, [])).1 = S.card ∧
      ∃ x : ℕ → Eu 3, (∀ i < S.card, x i ∈ S) ∧
        (∀ i < S.card, ∀ j < S.card, i ≠ j → x i ≠ x j) ∧
          ∀ e ∈ (sevenL.getD n (0, [])).2, ⟪x e.1, x e.2⟫ = -a := by
    rcases hq with hq | hq
    · rw [hq]; exact exists_seven_of_search qFacts8 nodeSound8 hS h12 hq hsum
    · rw [hq]; exact exists_seven_of_search qFacts9 nodeSound9 hS h12 hq hsum
  refine ⟨sevenL.getD n (0, []), ?_, hnq, x, hnq ▸ hxS, hnq ▸ hxi, hxe⟩
  rw [sevenGraphs_eq, List.getD_eq_getElem _ _ (by simpa [sevenL] using hn)]
  exact List.getElem_mem _

/-- **`TightGraphCover` holds**, given Katz's tiling lemma `KatzTiling` (which gives Katz's count
`2q - 2`). -/
theorem tightGraphCover_of_katzTiling (hK : KatzTiling) : TightGraphCover :=
  tightGraphCover_of_count fun _ _ _ h9 hS _ =>
    hS.sum_card_tightNbrs_eq hK (h9.trans_lt (aP_lt_half (by norm_num)))

/-- **`TightGraphCover` holds**, given `HasPolarTiling` (its Katz clause gives the count). -/
theorem tightGraphCover_of_polarTiling (hT : HasPolarTiling) : TightGraphCover :=
  tightGraphCover_of_count fun S a h7 h9 hS _ =>
    (hT S a ((aP_three_lt_aP (by norm_num : 3 < 7)).le.trans h7)
      (h9.trans_lt (aP_lt_half (by norm_num))) hS).1

/-- **Proposition `prop:cert`** without `TightGraphCover`, given `HasPolarTiling` (used for
the Katz count, (MW4) and the heptagonal pyramid): a positively stressed set of eight or nine
points on `S²` at `a ∈ [a₇, a₉]` has `a = a₇`, eight points, and is the regular heptagonal
pyramid. -/
theorem prop_cert_of_polarTiling (hT : HasPolarTiling) {S : Finset (Eu 3)} {a : ℝ}
    (h7 : aP 7 ≤ a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) (hq : S.card = 8 ∨ S.card = 9) :
    a = aP 7 ∧ S.card = 8 ∧
      ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i :=
  prop_cert hT (tightGraphCover_of_polarTiling hT) h7 h9 hS hq

/-- **Theorem `thm:s2spectrum` on `(r₅, r₉]`** without `TightGraphCover` and `SevenPattern`
(`sevenPattern`, module `RipsSevenPattern`), given only the named proposition `HasPolarTiling`:
`r₇` and `r₉` are stationary diameters of `S²`, they are the only ones in `(r₅, r₉]`, the
stressed supports at `r₇` are regular heptagonal pyramids, and those at `r₉` are triangular stacks
`Σ` or regular nonagonal pyramids. -/
theorem s2_spectrum_r5_r9_of_polarTiling (hT : HasPolarTiling) :
    (StationaryDiam 2 (rP 7) ∧ StationaryDiam 2 (rP 9)) ∧
      (∀ D, rP 5 < D → D ≤ rP 9 → StationaryDiam 2 D → D = rP 7 ∨ D = rP 9) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 7) →
        ∀ w, IsStress x (aP 7) w → w ≠ 0 →
          ∃ e : Option (Fin 7) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 7 i) = e i) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 9) →
        ∀ w, IsStress x (aP 9) w → w ≠ 0 →
          (∃ e : StackIdx ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ I, L (stack I) = e I) ∨
          (∃ e : Option (Fin 9) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 9 i) = e i)) :=
  s2_spectrum_r5_r9 hT sevenPattern (tightGraphCover_of_polarTiling hT)

/-- The classification of positively stressed sets on `S²` with `a ∈ (a₅, a₉]` (diameter in
`(r₅, r₉]`) without `SevenPattern` and `TightGraphCover`, given only `HasPolarTiling`: the regular
heptagonal pyramid at `a₇`, and the triangular stack `Σ` or the regular nonagonal pyramid at
`a₉`. -/
theorem s2_classify_of_polarTiling (hT : HasPolarTiling) {S : Finset (Eu 3)} {a : ℝ}
    (h5 : aP 5 < a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) :
    (a = aP 7 ∧ ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i) ∨
    (a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = e I) ∨
    (a = aP 9 ∧ ∃ e : Option (Fin 9) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 9 i) = e i) :=
  s2_classify hT sevenPattern (tightGraphCover_of_polarTiling hT) h5 h9 hS

/-! ## The variants depending only on Katz's tiling lemma -/

/-- **Proposition `prop:cert`**, given only Katz's tiling lemma `KatzTiling`: a positively
stressed set of eight or nine points on `S²` at `a ∈ [a₇, a₉]` has `a = a₇`, eight points, and is
the regular heptagonal pyramid. -/
theorem prop_cert_of_katzTiling (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ}
    (h7 : aP 7 ≤ a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) (hq : S.card = 8 ∨ S.card = 9) :
    a = aP 7 ∧ S.card = 8 ∧
      ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i :=
  prop_cert_of_polarTiling (hasPolarTiling_of_katzTiling hK) h7 h9 hS hq

/-- The classification of positively stressed sets on `S²` with `a ∈ (a₅, a₉]` (diameter in
`(r₅, r₉]`), given only Katz's tiling lemma `KatzTiling`. -/
theorem s2_classify_of_katzTiling (hK : KatzTiling) {S : Finset (Eu 3)} {a : ℝ}
    (h5 : aP 5 < a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) :
    (a = aP 7 ∧ ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i) ∨
    (a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = e I) ∨
    (a = aP 9 ∧ ∃ e : Option (Fin 9) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 9 i) = e i) :=
  s2_classify_of_polarTiling (hasPolarTiling_of_katzTiling hK) h5 h9 hS

/-- **Theorem `thm:s2spectrum` on `(r₅, r₉]`**, given only Katz's tiling lemma `KatzTiling`:
`r₇` and `r₉` are stationary diameters of `S²`, they are the only ones in `(r₅, r₉]`, the
stressed supports at `r₇` are regular heptagonal pyramids, and those at `r₉` are triangular stacks
`Σ` or regular nonagonal pyramids. -/
theorem s2_spectrum_r5_r9_of_katzTiling (hK : KatzTiling) :
    (StationaryDiam 2 (rP 7) ∧ StationaryDiam 2 (rP 9)) ∧
      (∀ D, rP 5 < D → D ≤ rP 9 → StationaryDiam 2 D → D = rP 7 ∨ D = rP 9) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 7) →
        ∀ w, IsStress x (aP 7) w → w ≠ 0 →
          ∃ e : Option (Fin 7) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 7 i) = e i) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 9) →
        ∀ w, IsStress x (aP 9) w → w ≠ 0 →
          (∃ e : StackIdx ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ I, L (stack I) = e I) ∨
          (∃ e : Option (Fin 9) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 9 i) = e i)) :=
  s2_spectrum_r5_r9_of_polarTiling (hasPolarTiling_of_katzTiling hK)

end SphericalRips
