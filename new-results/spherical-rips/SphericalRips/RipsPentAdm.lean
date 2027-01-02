import SphericalRips.RipsPentColor
import SphericalRips.RipsLawDesc
import SphericalRips.RipsGap

/-!
# Pentagon-freeness is an admissible condition

Manuscript, Section `sec:second`, §"Pentagon-free laws", and Proposition `prop:nopent` (first
part). A finite set of points is *pentagon-free* (`PentFreePts`, module `RipsGap`) if no `d + 3`
of its points have a balancing polytope with five or more vertices.

* `pentFree_iff_fewVerts`: for a labeled tuple in the no-small-circuit band, the set of its
  points is pentagon-free exactly when no two-face of the labeled balancing polytope has five or
  more vertices (`FewVerts x univ`). As in the manuscript, a two-face on `d + 3` labels with a
  repetition has at most four vertices (`card_basesIn_le_four_of_eq`), so "some `d + 3` distinct
  points have a pentagonal polytope" is the same as "the labeled polytope has a pentagonal
  two-face".
* `fewVerts_iff_posBases`: this is a property of the list of positive bases among the labels.
* `cAdm_pentFree`: **pentagon-freeness satisfies the open-and-closed clause of admissibility**
  (`CAdm`; the semialgebraic clause of admissibility is not formalized): by local constancy of the
  list of positive bases (Lemma `lem:band`(2), `eventually_posBases_eq`) it is open and closed
  among the labeled tuples of the band with full positive span; `hereditary_pentFree`: it passes
  to subsets.
* `not_stationaryC_pentFree`: by Corollary `cor:nopentstat` no pentagon-free stationary
  configuration has diameter in `(ζ_n, ζ_{n-1})`.
* `pentFree_descent`: **Proposition `prop:nopent`, first assertion**, for the non-merging
  balanced law spaces `B'⁰_N = BLaw (n + 1) N _ PentFreePts` (not the manuscript's `B⁰_N`): for
  `ζ_n < a ≤ b < ζ_{n-1}` the inclusion `B'⁰_N(a) ↪ B'⁰_N(b)` of pentagon-free law spaces is a
  homotopy equivalence, for every `N` (Proposition `prop:descent` with the pentagon-free
  condition).

Point-level and label-level positive bases are compared by `isPosBasis_iff_image`.
-/

noncomputable section

open Finset Real Topology Filter

namespace SphericalRips.Law

/-! ## Labels and points -/

section Image

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m}

omit [DecidableEq ι] in
/-- A positive dependence on labels pushes forward to one on their points. -/
theorem exists_isBal_image {B : Finset ι} (h : ∃ q, IsBal x B q) :
    ∃ q, IsBal (id : Eu m → Eu m) (B.image x) q := by
  classical
  obtain ⟨q, hq⟩ := h
  refine ⟨fun v => ∑ i ∈ B.filter (fun i => x i = v), q i, fun v => sum_nonneg fun i _ =>
    hq.1 i, fun v hv => sum_eq_zero fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨hiB, rfl⟩ := mem_filter.mp hi
    exact absurd (mem_image_of_mem x hiB) hv
  · rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem x hi)]; exact hq.2.2.1
  · have : ∀ v ∈ B.image x, (∑ i ∈ B.filter (fun i => x i = v), q i) • id v =
        ∑ i ∈ B.filter (fun i => x i = v), q i • x i := fun v _ => by
      rw [sum_smul]; exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; rfl
    rw [sum_congr rfl this, sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem x hi)]
    exact hq.2.2.2

/-- A positive dependence on distinct points pulls back to one on labels. -/
theorem exists_isBal_of_image {B : Finset ι} (hinj : Set.InjOn x B)
    (h : ∃ q, IsBal (id : Eu m → Eu m) (B.image x) q) : ∃ q, IsBal x B q := by
  obtain ⟨q, hq⟩ := h
  have hin : ∀ i ∈ B, (if i ∈ B then q (x i) else 0) = q (x i) := fun i hi => by simp [hi]
  refine ⟨fun i => if i ∈ B then q (x i) else 0, fun i => ?_, fun i hi => by simp [hi], ?_, ?_⟩
  · by_cases hi : i ∈ B
    · simp only [hi]; exact hq.1 _
    · simp [hi]
  · rw [sum_congr rfl hin, ← sum_image (f := q) hinj]
    exact hq.2.2.1
  · have h3 : ∑ i ∈ B, (if i ∈ B then q (x i) else 0) • x i = ∑ i ∈ B, q (x i) • id (x i) :=
      sum_congr rfl fun i hi => by rw [hin i hi]; rfl
    rw [h3, ← sum_image (f := fun v => q v • id v) hinj]
    exact hq.2.2.2

/-- **Label and point positive bases.** In the band, a set of labels with distinct points is a
positive basis exactly when its set of points is. -/
theorem isPosBasis_iff_image {S : Finset ι} {P : Finset (Eu m)} (hN : NoSmall x S)
    (hN' : NoSmall (id : Eu m → Eu m) P) {B : Finset ι} (hBS : B ⊆ S) (hBP : B.image x ⊆ P)
    (hinj : Set.InjOn x B) : IsPosBasis x B ↔ IsPosBasis (id : Eu m → Eu m) (B.image x) := by
  rw [isPosBasis_iff_of_noSmall hN hBS, isPosBasis_iff_of_noSmall hN' hBP,
    card_image_of_injOn hinj]
  exact and_congr Iff.rfl ⟨fun h => exists_isBal_image h, fun h => exists_isBal_of_image hinj h⟩

omit [DecidableEq ι] in
/-- Images under a map injective on `T` determine subsets of `T`. -/
theorem eq_of_image_eq {α β : Type*} [DecidableEq β] {x : α → β} {T B B' : Finset α}
    (hinj : Set.InjOn x T) (hB : B ⊆ T) (hB' : B' ⊆ T)
    (h : B.image x = B'.image x) : B = B' := by
  classical
  ext l
  constructor
  · intro hl
    obtain ⟨l', hl', he⟩ := mem_image.mp (h ▸ mem_image_of_mem x hl)
    rwa [hinj (hB' hl') (hB hl) he] at hl'
  · intro hl
    obtain ⟨l', hl', he⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem x hl)
    rwa [hinj (hB hl') (hB' hl) he] at hl'

/-- A positive basis has distinct points. -/
theorem IsPosBasis.injOn {B : Finset ι} (hB : IsPosBasis x B) : Set.InjOn x B := by
  intro i hi j hj hij
  by_contra hne
  exact not_isPosBasis_of_eq hi hj hne hij hB

end Image

/-! ## Pentagon-freeness of points and of labels -/

section PentFree

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m}

/-- `m + 2` labels contain at most two positive bases. -/
theorem card_basesIn_le_two {S U : Finset ι} (hN : NoSmall x S) (hUS : U ⊆ S)
    (hU : U.card = m + 2) : (basesIn x U).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨B₁, B₂, B₃, h₁, h₂, h₃, n₁₂, n₁₃, n₂₃⟩ := two_lt_card_iff.mp h
  rw [mem_basesIn] at h₁ h₂ h₃
  exact basis_three hN hUS hU h₁.2 h₂.2 h₃.2 h₁.1 h₂.1 h₃.1 n₁₂ n₁₃ n₂₃

/-- A two-face on `m + 3` labels with a repeated point has at most four vertices. -/
theorem card_basesIn_le_four_of_eq {S T : Finset ι} (hN : NoSmall x S) (hTS : T ⊆ S)
    (hT : T.card = m + 3) {i j : ι} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) (hx : x i = x j) :
    (basesIn x T).card ≤ 4 := by
  have hsub : basesIn x T ⊆ basesIn x (T.erase i) ∪ basesIn x (T.erase j) := by
    intro B hB
    obtain ⟨hBT, hB⟩ := mem_basesIn.mp hB
    by_cases hiB : i ∈ B
    · have hjB : j ∉ B := fun hjB => not_isPosBasis_of_eq hiB hjB hij hx hB
      refine mem_union_right _ (mem_basesIn.mpr ⟨fun l hl => mem_erase.mpr ⟨?_, hBT hl⟩, hB⟩)
      rintro rfl; exact hjB hl
    · refine mem_union_left _ (mem_basesIn.mpr ⟨fun l hl => mem_erase.mpr ⟨?_, hBT hl⟩, hB⟩)
      rintro rfl; exact hiB hl
  have h1 := card_basesIn_le_two hN ((erase_subset i T).trans hTS)
    (by rw [card_erase_of_mem hi, hT]; rfl)
  have h2 := card_basesIn_le_two hN ((erase_subset j T).trans hTS)
    (by rw [card_erase_of_mem hj, hT]; rfl)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- Pentagon-freeness of a set of points is `FewVerts` for the identity labeling. -/
theorem pentFreePts_iff_fewVerts (P : Finset (Eu m)) :
    PentFreePts P ↔ FewVerts (id : Eu m → Eu m) P := by
  constructor
  · exact fewVerts_of_pentFree
  · intro h T hTP hT
    rw [← vertSupps_eq_posBases hTP]; exact h T hTP hT

variable [Fintype ι]

/-- **Labeled pentagon-freeness.** For a labeled tuple in the band, its set of points is
pentagon-free exactly when no two-face of the labeled balancing polytope has five or more
vertices. -/
theorem pentFree_iff_fewVerts (hN : NoSmall x univ)
    (hN' : NoSmall (id : Eu m → Eu m) (univ.image x)) :
    PentFreePts (univ.image x) ↔ FewVerts x univ := by
  classical
  rw [pentFreePts_iff_fewVerts, fewVerts_iff hN, fewVerts_iff hN']
  constructor
  · intro h T _ hT
    by_cases hinj : Set.InjOn x T
    · have hTc : (T.image x).card = m + 3 := by rw [card_image_of_injOn hinj, hT]
      refine le_trans ?_ (h (T.image x) (image_subset_image (subset_univ T)) hTc)
      refine card_le_card_of_injOn (fun B => B.image x) (fun B hB => ?_) ?_
      · obtain ⟨hBT, hB⟩ := mem_basesIn.mp hB
        refine mem_basesIn.mpr ⟨image_subset_image hBT, ?_⟩
        exact (isPosBasis_iff_image hN hN' (subset_univ B)
          (image_subset_image (subset_univ B)) (hinj.mono hBT)).mp hB
      · intro B hB B' hB' he
        obtain ⟨hBT, -⟩ := mem_basesIn.mp hB
        obtain ⟨hB'T, -⟩ := mem_basesIn.mp hB'
        exact eq_of_image_eq hinj hBT hB'T he
    · simp only [Set.InjOn, not_forall] at hinj
      obtain ⟨i, hi, j, hj, hx, hij⟩ := hinj
      exact card_basesIn_le_four_of_eq hN (subset_univ T) hT hi hj hij hx
  · intro h T hTP hT
    have hsec : ∀ v ∈ univ.image x, ∃ i, x i = v := fun v hv => by
      obtain ⟨i, -, hi⟩ := mem_image.mp hv; exact ⟨i, hi⟩
    obtain ⟨v₀, hv₀⟩ : T.Nonempty := by rw [← card_pos, hT]; omega
    have : Nonempty ι := ⟨(hsec v₀ (hTP hv₀)).choose⟩
    let s' : Eu m → ι := fun v =>
      if hv : v ∈ univ.image x then Classical.choose (hsec v hv) else Classical.arbitrary ι
    have hs' : ∀ v ∈ univ.image x, x (s' v) = v := fun v hv => by
      have : s' v = Classical.choose (hsec v hv) := by
        simp only [s']; split_ifs; rfl
      rw [this]; exact Classical.choose_spec (hsec v hv)
    have hsinj : Set.InjOn s' T := fun v hv w hw he => by
      rw [← hs' v (hTP hv), ← hs' w (hTP hw), he]
    have hLc : (T.image s').card = m + 3 := by rw [card_image_of_injOn hsinj, hT]
    refine le_trans ?_ (h (T.image s') (subset_univ _) hLc)
    refine card_le_card_of_injOn (fun B => B.image s') (fun B hB => ?_) ?_
    · obtain ⟨hBT, hB⟩ := mem_basesIn.mp hB
      have hxs : (B.image s').image x = B := by
        rw [image_image]
        conv_rhs => rw [← image_id (s := B)]
        exact image_congr fun v hv => hs' v (hTP (hBT hv))
      have hinj' : Set.InjOn x (B.image s') := by
        intro i hi j hj he
        obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_coe.mp hi)
        obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_coe.mp hj)
        rw [hs' v (hTP (hBT hv)), hs' w (hTP (hBT hw))] at he
        rw [he]
      refine mem_basesIn.mpr ⟨image_subset_image hBT, ?_⟩
      refine (isPosBasis_iff_image hN hN' (subset_univ _) (by rw [hxs]; exact hBT.trans hTP)
        hinj').mpr ?_
      rwa [hxs]
    · intro B hB B' hB' he
      obtain ⟨hBT, -⟩ := mem_basesIn.mp hB
      obtain ⟨hB'T, -⟩ := mem_basesIn.mp hB'
      exact eq_of_image_eq hsinj hBT hB'T he

theorem basesIn_eq_filter (T : Finset ι) :
    basesIn x T = (posBasesOf x).filter (· ⊆ T) := by
  classical
  ext B; rw [mem_basesIn, mem_filter, mem_posBasesOf, and_comm]

/-- `FewVerts` on all labels is a property of the list of positive bases. -/
theorem fewVerts_iff_posBases (hN : NoSmall x univ) :
    FewVerts x univ ↔ ∀ T : Finset ι, T.card = m + 3 →
      ((posBasesOf x).filter (· ⊆ T)).card ≤ 4 := by
  rw [fewVerts_iff hN]
  exact ⟨fun h T hT => basesIn_eq_filter (x := x) T ▸ h T (subset_univ T) hT,
    fun h T _ hT => (basesIn_eq_filter (x := x) T).symm ▸ h T hT⟩

omit [DecidableEq ι] in
/-- Points of a tuple in the band with pair bound `-α` have no small circuits. -/
theorem noSmall_image_of_mem_bandTup {α : ℝ} (hα : BandParam m α) (hx : x ∈ bandTup m ι α) :
    NoSmall (id : Eu m → Eu m) (univ.image x) := by
  classical
  refine noSmall_of_pairBound (fun v hv => ?_) hα.1 hα.2 fun v hv w hw hvw => ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hx.1 i
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hw
    exact hx.2 i j fun e => hvw (by rw [e])

/-- Pentagon-freeness of a tuple in the band as `FewVerts`. -/
theorem pentFree_iff_fewVerts_of_mem {α : ℝ} (hα : BandParam m α) (hx : x ∈ bandTup m ι α) :
    PentFreePts (univ.image x) ↔ FewVerts x univ :=
  pentFree_iff_fewVerts (hα.noSmall hx univ) (noSmall_image_of_mem_bandTup hα hx)

end PentFree

/-! ## Admissibility -/

section Adm

variable {m N : ℕ} {α : ℝ}

/-- Pentagon-freeness passes to subsets. -/
theorem hereditary_pentFree : Hereditary (PentFreePts (m := m)) :=
  fun _ _ h hT => hT.mono h

/-- **Pentagon-freeness is admissible** (manuscript, §"Pentagon-free laws"), open-and-closed
clause (`CAdm`; the semialgebraic clause of admissibility is not formalized): among the labeled
`N`-tuples with pair bound `-α` in the band and full positive span, the pentagon-free ones form
an open and closed set, because the list of positive bases is locally constant. -/
theorem cAdm_pentFree (hα : BandParam m α) : CAdm m N α PentFreePts := by
  classical
  refine cAdm_of_eventually hα fun x hx _ => ?_
  filter_upwards [eventually_posBases_eq (hα.noSmall hx univ)] with y hy hyb
  rw [pentFree_iff_fewVerts_of_mem hα hyb, pentFree_iff_fewVerts_of_mem hα hx,
    fewVerts_iff_posBases (hα.noSmall hyb univ), fewVerts_iff_posBases (hα.noSmall hx univ), hy]

end Adm

/-! ## No pentagon-free stationary configurations in the band -/

section Stat

variable {n N : ℕ}

/-- **Corollary `cor:nopentstat`** in the form of Proposition `prop:descent`: no pentagon-free
stationary labeled configuration has diameter in `(ζ_n, ζ_{n-1})`. -/
theorem not_stationaryC_pentFree (hn : 1 ≤ n) {D : ℝ} (h1 : zeta n < D)
    (h2 : D < zeta (n - 1)) : ¬ StationaryC n N PentFreePts D := by
  rintro ⟨-, -, x, ⟨-, hpf⟩, hx, hb, w, hw, hw0⟩
  exact not_stationary_of_pentFree hn h1 h2 x hx hb hw hw0 hpf

/-- A closed bound in the no-small-circuit band gives a band parameter. -/
theorem bandParam_of_mem (hn : 1 ≤ n) {t : ℝ} (h1 : zeta n < t) (h2 : t < zeta (n - 1)) :
    BandParam (n + 1) (-cos t) := by
  obtain ⟨hlo, hhi⟩ := band_of_mem hn h1 h2
  refine ⟨le_of_lt (lt_trans (by positivity) hlo), ?_⟩
  push_cast; simpa using hhi

theorem pos_of_zeta_lt {t : ℝ} (h1 : zeta n < t) : 0 < t :=
  lt_of_le_of_lt (arccos_nonneg _) h1

theorem lt_pi_of_lt_zeta {t : ℝ} (h2 : t < zeta (n - 1)) : t < π :=
  lt_of_lt_of_le h2 (arccos_le_pi _)

/-- **Proposition `prop:nopent`, first assertion.** For `ζ_n < a ≤ b < ζ_{n-1}` and every `N`,
the inclusion `B'⁰_N(a) ↪ B'⁰_N(b)` of the pentagon-free non-merging law spaces (`BLaw`) is a
homotopy equivalence. -/
theorem pentFree_descent (hn : 1 ≤ n) {a b : ℝ} (ha : zeta n < a) (hab : a ≤ b)
    (hb : b < zeta (n - 1)) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) PentFreePts)
        (BLaw (n + 1) N (-cos b) PentFreePts),
      e.toFun = BLaw.mono (neg_cos_le_of_le (pos_of_zeta_lt ha).le hab
        (lt_pi_of_lt_zeta hb).le) :=
  bLaw_descent_all (pos_of_zeta_lt ha) hab (lt_pi_of_lt_zeta hb)
    (bandParam_of_mem hn ha (lt_of_le_of_lt hab hb))
    (bandParam_of_mem hn (lt_of_lt_of_le ha hab) hb)
    hereditary_pentFree (fun _ => cAdm_pentFree (bandParam_of_mem hn (lt_of_lt_of_le ha hab) hb))
    (fun _ _ hD1 hD2 => not_stationaryC_pentFree hn (lt_of_lt_of_le ha hD1)
      (lt_of_le_of_lt hD2 hb)) N

end Stat

end SphericalRips.Law
