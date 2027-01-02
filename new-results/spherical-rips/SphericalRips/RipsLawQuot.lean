import SphericalRips.RipsLawSpace

/-!
# Non-merging balanced law spaces `B'^C_N`

Preparation for Proposition `prop:descent` and the later law-space arguments. A *non-merging
balanced law* with at most `N` atoms is a point `(x, p)` of the labeled balanced space `E_N`
(module `RipsLawSpace`) up to relabeling and deletion of labels of weight zero; labels at equal
points are **not** merged. Two pairs represent the same law iff their *keys* agree: the multisets
`{(xᵢ, pᵢ) | pᵢ ≠ 0}` (`lawKey`).

* `BLaw m N α C` (`B'^C_N`): the quotient of `E_N` by equality of keys; `BLaw.mk`.
* `BLaw.mk_smul`, `BLaw.ofQ`: it is a quotient of `E_N / S_N`.
* `t2Space_bLaw`: it is Hausdorff. The continuous functions `(x, p) ↦ ∑ᵢ pᵢ f(xᵢ, pᵢ)`,
  `f ∈ C(ℝ^m × ℝ, ℝ)`, separate non-merging laws (`lawKey_eq_of_lawFun_eq`).
* `compactSpace_bLaw`: it is compact when `C` is closed.
* `BLaw.mono`, `isClosedEmbedding_bLawMono`: the level inclusions `B'_N(a) ↪ B'_N(b)`.
* `BLaw.pad`, `isClosedEmbedding_bLawPad`: the inclusions `B'_N ↪ B'_{N+1}` (padding by a label
  of weight zero).
* `range_bLawPad`: for a hereditary condition, the image of `B'_N` in `B'_{N+1}` is the image of
  the zero stratum `A_{N+1}`, and `exists_smul_eq_of_mk_eq`: off the zero stratum, two pairs
  represent the same law iff they differ by a relabeling. With the cofibration
  `A_{N+1}/S_{N+1} ⊂ E_{N+1}/S_{N+1}` (`hasHomotopyExtensionProperty_zeroStrQ`) these are the
  data of the support-filtration pushout `B'_{N+1} = B'_N ∪_{A/S} E/S` of `prop:descent`.
* `BLaw.lift`: continuous functions of `(x, p)` that depend only on the key descend (e.g. the
  merging map to measures, Theorem `thm:join`, and the maps of Lemma `lem:attach`).
-/

noncomputable section

open Finset Filter Topology
open scoped RealInnerProductSpace

namespace SphericalRips.Law

variable {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop}

/-! ## Keys -/

/-- The key of a weighted labeled tuple: the multiset of its (point, weight) pairs of nonzero
weight. -/
def lawKey (z : (Fin N → Eu m) × (Fin N → ℝ)) : Multiset (Eu m × ℝ) :=
  (Finset.univ.val.map fun i => (z.1 i, z.2 i)).filter fun a => a.2 ≠ 0

theorem mem_lawKey {z : (Fin N → Eu m) × (Fin N → ℝ)} {a : Eu m × ℝ} :
    a ∈ lawKey z ↔ ∃ i, (z.1 i, z.2 i) = a ∧ z.2 i ≠ 0 := by
  simp only [lawKey, Multiset.mem_filter, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, rfl, h⟩
  · rintro ⟨i, rfl, h⟩; exact ⟨⟨i, rfl⟩, h⟩

theorem lawKey_comp_equiv (z : (Fin N → Eu m) × (Fin N → ℝ)) (ρ : Equiv.Perm (Fin N)) :
    lawKey (z.1 ∘ ρ, z.2 ∘ ρ) = lawKey z := by
  unfold lawKey
  congr 1
  have : (Finset.univ.val.map fun i => ((z.1 ∘ ρ) i, (z.2 ∘ ρ) i)) =
      (Finset.univ.val.map ρ).map fun i => (z.1 i, z.2 i) := by
    rw [Multiset.map_map]; rfl
  rw [this, Multiset.map_univ_val_equiv]

/-- The weighted sums `∑ᵢ pᵢ f(xᵢ, pᵢ)` only see the key. -/
theorem sum_eq_lawKey (z : (Fin N → Eu m) × (Fin N → ℝ)) (f : Eu m × ℝ → ℝ) :
    ∑ i, z.2 i * f (z.1 i, z.2 i) = ((lawKey z).map fun a => a.2 * f a).sum := by
  set M := Finset.univ.val.map fun i => (z.1 i, z.2 i)
  set g : Eu m × ℝ → ℝ := fun a => a.2 * f a
  have h1 : ∑ i, z.2 i * f (z.1 i, z.2 i) = (M.map g).sum := by
    rw [Multiset.map_map]; rfl
  have h2 : (M.map g).sum = ((M.filter fun a => a.2 ≠ 0).map g).sum +
      ((M.filter fun a => ¬ a.2 ≠ 0).map g).sum := by
    rw [← Multiset.sum_add, ← Multiset.map_add, Multiset.filter_add_not]
  have h3 : ((M.filter fun a => ¬ a.2 ≠ 0).map g).sum = 0 := by
    refine Multiset.sum_eq_zero fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    have := (Multiset.mem_filter.mp ha).2
    push Not at this
    simp [g, this]
  rw [h1, h2, h3, add_zero]; rfl

/-- **Separation of non-merging laws**: two multisets of (point, nonzero weight) pairs with the
same weighted sums for every continuous `f` are equal. -/
theorem multiset_eq_of_sum_eq {K K' : Multiset (Eu m × ℝ)} (hK : ∀ a ∈ K, a.2 ≠ 0)
    (hK' : ∀ a ∈ K', a.2 ≠ 0)
    (h : ∀ f : C(Eu m × ℝ, ℝ), (K.map fun a => a.2 * f a).sum = (K'.map fun a => a.2 * f a).sum) :
    K = K' := by
  classical
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, K.count a ≠ K'.count a := by
    by_contra hc; push Not at hc; exact hne (Multiset.ext.mpr hc)
  have ha2 : a.2 ≠ 0 := by
    by_cases hKa : a ∈ K
    · exact hK a hKa
    · have : a ∈ K' := by
        by_contra hK'a
        rw [Multiset.count_eq_zero.mpr hKa, Multiset.count_eq_zero.mpr hK'a] at ha
        exact ha rfl
      exact hK' a this
  set T := (K + K').toFinset.erase a
  let f : C(Eu m × ℝ, ℝ) := ⟨fun y => ∏ b ∈ T, dist y b / dist a b, by fun_prop⟩
  have hfa : f a = 1 := by
    refine prod_eq_one fun b hb => div_self ?_
    exact dist_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
  have hfb : ∀ b ∈ K + K', b ≠ a → f b = 0 := by
    intro b hb hba
    refine prod_eq_zero (i := b) (Finset.mem_erase.mpr ⟨hba, Multiset.mem_toFinset.mpr hb⟩) ?_
    simp
  have hsum : ∀ L : Multiset (Eu m × ℝ), L ≤ K + K' →
      (L.map fun b => b.2 * f b).sum = L.count a • (a.2 * f a) := by
    intro L hL
    refine Multiset.sum_map_eq_nsmul_single a fun b hba hb => ?_
    rw [hfb b (Multiset.mem_of_le hL hb) hba, mul_zero]
  have := h f
  rw [hsum K (Multiset.le_add_right K K'), hsum K' (Multiset.le_add_left K' K), hfa, mul_one,
    nsmul_eq_mul, nsmul_eq_mul] at this
  exact ha (by exact_mod_cast mul_right_cancel₀ ha2 this)

theorem lawKey_eq_of_lawFun_eq {z z' : (Fin N → Eu m) × (Fin N → ℝ)}
    (h : ∀ f : C(Eu m × ℝ, ℝ),
      ∑ i, z.2 i * f (z.1 i, z.2 i) = ∑ i, z'.2 i * f (z'.1 i, z'.2 i)) :
    lawKey z = lawKey z' := by
  refine multiset_eq_of_sum_eq (fun a ha => ?_) (fun a ha => ?_) fun f => ?_
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha; exact hi
  · rw [← sum_eq_lawKey, ← sum_eq_lawKey]; exact h f

/-! ## The non-merging law space -/

/-- Equality of keys on `E_N`. -/
def lawSetoid (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) : Setoid (BalLab m N α C) :=
  Setoid.ker fun z => lawKey (z : (Fin N → Eu m) × (Fin N → ℝ))

/-- **The non-merging balanced law space `B'^C_N`** (at closed pair bound `-α`): weighted labeled
tuples up to relabeling and deletion of zero weights; equal points are never merged. -/
def BLaw (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) : Type := Quotient (lawSetoid m N α C)

instance : TopologicalSpace (BLaw m N α C) := by unfold BLaw; infer_instance

namespace BLaw

/-- The law of a point of `E_N`. -/
def mk (z : BalLab m N α C) : BLaw m N α C := Quotient.mk _ z

theorem mk_eq_mk_iff {z z' : BalLab m N α C} :
    mk z = mk z' ↔ lawKey z.1 = lawKey z'.1 := Quotient.eq

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk : BalLab m N α C → BLaw m N α C) :=
  isQuotientMap_quotient_mk'

theorem continuous_mk : Continuous (mk : BalLab m N α C → BLaw m N α C) :=
  isQuotientMap_mk.continuous

theorem mk_surjective : Function.Surjective (mk : BalLab m N α C → BLaw m N α C) :=
  isQuotientMap_mk.surjective

theorem mk_smul (ρ : Equiv.Perm (Fin N)) (z : BalLab m N α C) : mk (ρ • z) = mk z :=
  mk_eq_mk_iff.mpr (lawKey_comp_equiv z.1 ρ.symm)

theorem ind {P : BLaw m N α C → Prop} (h : ∀ z, P (mk z)) (q : BLaw m N α C) : P q :=
  Quotient.ind h q

/-- Continuous functions of `(x, p)` that depend only on the key descend to `B'_N`. -/
def lift {Y : Type*} [TopologicalSpace Y] (F : C(BalLab m N α C, Y))
    (hF : ∀ z z' : BalLab m N α C, lawKey z.1 = lawKey z'.1 → F z = F z') :
    C(BLaw m N α C, Y) :=
  ⟨Quotient.lift F hF, isQuotientMap_mk.continuous_iff.mpr F.continuous⟩

@[simp] theorem lift_mk {Y : Type*} [TopologicalSpace Y] (F : C(BalLab m N α C, Y))
    (hF : ∀ z z' : BalLab m N α C, lawKey z.1 = lawKey z'.1 → F z = F z')
    (z : BalLab m N α C) : lift F hF (mk z) = F z := rfl

/-- `B'_N` is a quotient of `E_N / S_N`. -/
def ofQ : C(BalLabQ m N α C, BLaw m N α C) :=
  ⟨Quotient.lift mk fun a b hab => by
    obtain ⟨ρ, hρ⟩ := MulAction.orbitRel_apply.mp hab
    rw [← hρ, mk_smul], by
    refine (MulAction.isOpenQuotientMap_quotientMk).isQuotientMap.continuous_iff.mpr ?_
    exact continuous_mk⟩

theorem ofQ_mk (z : BalLab m N α C) :
    ofQ (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin N)) (BalLab m N α C)) z) = mk z :=
  rfl

end BLaw

/-- The separating functionals `[(x, p)] ↦ ∑ᵢ pᵢ f(xᵢ, pᵢ)`. -/
def lawFun (f : C(Eu m × ℝ, ℝ)) : C(BLaw m N α C, ℝ) :=
  BLaw.lift ⟨fun z => ∑ i, z.1.2 i * f (z.1.1 i, z.1.2 i), by fun_prop⟩ fun z z' h => by
    simp only [ContinuousMap.coe_mk]
    rw [sum_eq_lawKey, sum_eq_lawKey, h]

/-- **`B'^C_N` is Hausdorff.** -/
instance t2Space_bLaw : T2Space (BLaw m N α C) := by
  let Φ : BLaw m N α C → (C(Eu m × ℝ, ℝ) → ℝ) := fun q f => lawFun f q
  refine T2Space.of_injective_continuous (f := Φ) ?_ (continuous_pi fun f => (lawFun f).continuous)
  intro q q' hqq
  induction q using BLaw.ind with
  | h z =>
  induction q' using BLaw.ind with
  | h z' =>
  refine BLaw.mk_eq_mk_iff.mpr (lawKey_eq_of_lawFun_eq fun f => ?_)
  exact congrFun hqq f

/-- **`B'^C_N` is compact** when `C` is closed. -/
theorem compactSpace_bLaw (hα : BandParam m α) (hC : CClosed m N α C) :
    CompactSpace (BLaw m N α C) := by
  have : CompactSpace (BalLab m N α C) :=
    isCompact_iff_compactSpace.mp (isCompact_balLab hα hC)
  exact ⟨by
    rw [← BLaw.mk_surjective.range_eq]
    exact isCompact_range BLaw.continuous_mk⟩

/-! ## The level inclusions -/

section Mono

variable {α' : ℝ}

/-- The level inclusion `E_N(α) ⊆ E_N(α')` for `α ≤ α'`. -/
def balLabMono (h : α ≤ α') : C(BalLab m N α C, BalLab m N α' C) :=
  ⟨fun z => ⟨z.1, bandTup_mono h z.2.1, z.2.2⟩, by fun_prop⟩

/-- **The level inclusion `B'_N(a) ↪ B'_N(b)`.** -/
def BLaw.mono (h : α ≤ α') : C(BLaw m N α C, BLaw m N α' C) :=
  BLaw.lift ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(BalLab m N α' C, BLaw m N α' C)).comp
    (balLabMono h)) fun _ _ hzz => BLaw.mk_eq_mk_iff.mpr hzz

@[simp] theorem BLaw.mono_mk (h : α ≤ α') (z : BalLab m N α C) :
    BLaw.mono h (BLaw.mk z) = BLaw.mk (balLabMono h z) := rfl

theorem BLaw.mono_injective (h : α ≤ α') :
    Function.Injective (BLaw.mono h : BLaw m N α C → BLaw m N α' C) := by
  intro q q' hqq
  induction q using BLaw.ind with
  | h z =>
  induction q' using BLaw.ind with
  | h z' =>
  have h1 : lawKey (balLabMono h z).1 = lawKey (balLabMono h z').1 :=
    BLaw.mk_eq_mk_iff.mp (show BLaw.mk (balLabMono h z) = BLaw.mk (balLabMono h z') from hqq)
  exact BLaw.mk_eq_mk_iff.mpr h1

theorem isClosedEmbedding_bLawMono (hα : BandParam m α) (hC : CClosed m N α C) (h : α ≤ α') :
    Topology.IsClosedEmbedding (BLaw.mono h : BLaw m N α C → BLaw m N α' C) := by
  have := compactSpace_bLaw hα hC
  exact (BLaw.mono h).continuous.isClosedEmbedding (BLaw.mono_injective h)

end Mono

/-! ## Padding by a label of weight zero -/

section Pad

/-- The padding point: the first point of the tuple. -/
def padPt (x : Fin N → Eu m) : Eu m := if h : 0 < N then x ⟨0, h⟩ else 0

/-- Padding by a label of weight zero at the first point. -/
def padTup (z : (Fin N → Eu m) × (Fin N → ℝ)) : (Fin (N + 1) → Eu m) × (Fin (N + 1) → ℝ) :=
  (Fin.snoc z.1 (padPt z.1), Fin.snoc z.2 0)

theorem lawKey_padTup (z : (Fin N → Eu m) × (Fin N → ℝ)) : lawKey (padTup z) = lawKey z := by
  unfold lawKey padTup
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, ← Multiset.coe_add,
    Multiset.filter_add]
  have : Multiset.filter (fun a : Eu m × ℝ => a.2 ≠ 0) ↑[(padPt z.1, (0 : ℝ))] = 0 := by
    simp
  rw [this, add_zero]

theorem padTup_mem (hα : BandParam m α) {z : (Fin N → Eu m) × (Fin N → ℝ)}
    (hz : z ∈ balLab m N α C) : padTup z ∈ balLab m (N + 1) α C := by
  have hN : 0 < N := BalLab.pos_card (⟨z, hz⟩ : BalLab m N α C)
  obtain ⟨⟨hu, hb⟩, hC, hp⟩ := hz
  have hpad : padPt z.1 = z.1 ⟨0, hN⟩ := by simp [padPt, hN]
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [padTup, Fin.snoc_last, hpad]; exact hu _
    · simp only [padTup, Fin.snoc_castSucc]; exact hu i
  · have hpair : ∀ a b : Fin N, -α ≤ ⟪z.1 a, z.1 b⟫ := by
      intro a b
      by_cases hab : a = b
      · subst hab
        rw [real_inner_self_eq_norm_sq, hu a]; linarith [hα.1]
      · exact hb a b hab
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simp only [padTup, Fin.snoc_last, Fin.snoc_castSucc, hpad]; exact hpair _ _
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp only [padTup, Fin.snoc_last, Fin.snoc_castSucc, hpad]; exact hpair _ _
      | cast j => simp only [padTup, Fin.snoc_castSucc]; exact hpair _ _
  · have : Finset.univ.image (padTup z).1 = Finset.univ.image z.1 := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last => exact ⟨⟨0, hN⟩, by simp [padTup, hpad]⟩
        | cast i => exact ⟨i, by simp [padTup]⟩
      · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, by simp [padTup]⟩
    rw [this]; exact hC
  · refine ⟨fun i => ?_, fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => simp [padTup]
      | cast i => simp only [padTup, Fin.snoc_castSucc]; exact hp.1 i
    · rw [Fin.sum_univ_castSucc]; simp only [padTup, Fin.snoc_castSucc, Fin.snoc_last,
        add_zero]; exact hp.2.2.1
    · rw [Fin.sum_univ_castSucc]; simp only [padTup, Fin.snoc_castSucc, Fin.snoc_last,
        zero_smul, add_zero]; exact hp.2.2.2

/-- The padding map `E_N → E_{N+1}`. -/
def balLabPad (hα : BandParam m α) : C(BalLab m N α C, BalLab m (N + 1) α C) :=
  ⟨fun z => ⟨padTup z.1, padTup_mem hα z.2⟩, by
    refine Continuous.subtype_mk ?_ _
    have hpad : Continuous fun z : BalLab m N α C => padPt z.1.1 := by
      by_cases hN : 0 < N
      · simp only [padPt, hN, ↓reduceDIte]
        exact (continuous_apply _).comp continuous_subtype_val.fst
      · simp only [padPt, hN, ↓reduceDIte]; exact continuous_const
    refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
    · induction i using Fin.lastCases with
      | last => simpa [padTup] using hpad
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    · induction i using Fin.lastCases with
      | last => simpa [padTup] using continuous_const
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)⟩

theorem balLabPad_mem_zeroStr (hα : BandParam m α) (z : BalLab m N α C) :
    balLabPad hα z ∈ zeroStr m (N + 1) α C :=
  ⟨Fin.last N, by simp [balLabPad, padTup]⟩

/-- **The inclusion `B'_N ↪ B'_{N+1}`** by padding with a label of weight zero. -/
def BLaw.pad (hα : BandParam m α) : C(BLaw m N α C, BLaw m (N + 1) α C) :=
  BLaw.lift ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(BalLab m (N + 1) α C, BLaw m (N + 1) α C)).comp
    (balLabPad hα)) fun z z' hzz => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      refine BLaw.mk_eq_mk_iff.mpr ?_
      change lawKey (padTup z.1) = lawKey (padTup z'.1)
      rw [lawKey_padTup, lawKey_padTup, hzz]

@[simp] theorem BLaw.pad_mk (hα : BandParam m α) (z : BalLab m N α C) :
    BLaw.pad hα (BLaw.mk z) = BLaw.mk (balLabPad hα z) := rfl

theorem BLaw.pad_injective (hα : BandParam m α) :
    Function.Injective (BLaw.pad hα : BLaw m N α C → BLaw m (N + 1) α C) := by
  intro q q' hqq
  induction q using BLaw.ind with
  | h z =>
  induction q' using BLaw.ind with
  | h z' =>
  have := BLaw.mk_eq_mk_iff.mp hqq
  change lawKey (padTup z.1) = lawKey (padTup z'.1) at this
  rw [lawKey_padTup, lawKey_padTup] at this
  exact BLaw.mk_eq_mk_iff.mpr this

theorem isClosedEmbedding_bLawPad (hα : BandParam m α) (hC : CClosed m N α C) :
    Topology.IsClosedEmbedding (BLaw.pad hα : BLaw m N α C → BLaw m (N + 1) α C) := by
  have := compactSpace_bLaw hα hC
  exact (BLaw.pad hα).continuous.isClosedEmbedding (BLaw.pad_injective hα)

/-- A hereditary condition on finite point sets (every subset of a set with the property has
it), as for admissible conditions. -/
def Hereditary (C : Finset (Eu m) → Prop) : Prop := ∀ S T : Finset (Eu m), S ⊆ T → C T → C S

/-- Deleting the last label of a point of `E_{N+1}` whose last weight vanishes. -/
theorem init_mem_balLab (hCh : Hereditary C) {z : (Fin (N + 1) → Eu m) × (Fin (N + 1) → ℝ)}
    (hz : z ∈ balLab m (N + 1) α C) (hlast : z.2 (Fin.last N) = 0) :
    (z.1 ∘ Fin.castSucc, z.2 ∘ Fin.castSucc) ∈ balLab m N α C := by
  obtain ⟨⟨hu, hb⟩, hC, hp⟩ := hz
  refine ⟨⟨fun i => hu _, fun i j hij => hb _ _ (Fin.castSucc_injective N |>.ne hij)⟩, ?_, ?_⟩
  · refine hCh _ _ (fun y hy => ?_) hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩
  · refine ⟨fun i => hp.1 _, fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩
    · have := hp.2.2.1; rw [Fin.sum_univ_castSucc, hlast, add_zero] at this; exact this
    · have := hp.2.2.2
      rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at this; exact this

theorem padTup_init (z : (Fin (N + 1) → Eu m) × (Fin (N + 1) → ℝ))
    (hlast : z.2 (Fin.last N) = 0) :
    lawKey (padTup (z.1 ∘ Fin.castSucc, z.2 ∘ Fin.castSucc)) = lawKey z := by
  rw [lawKey_padTup]
  unfold lawKey
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ' (fun i => (z.1 i, z.2 i))]
  simp only [List.concat_eq_append, ← Multiset.coe_add, Multiset.filter_add, Function.comp_apply]
  have : Multiset.filter (fun a : Eu m × ℝ => a.2 ≠ 0)
      ↑[(z.1 (Fin.last N), z.2 (Fin.last N))] = 0 := by simp [hlast]
  rw [this, add_zero]

/-- **The image of `B'_N` in `B'_{N+1}` is the image of the zero stratum** (hereditary `C`). -/
theorem range_bLawPad (hα : BandParam m α) (hCh : Hereditary C) :
    Set.range (BLaw.pad hα : BLaw m N α C → BLaw m (N + 1) α C) =
      BLaw.mk '' zeroStr m (N + 1) α C := by
  ext q
  constructor
  · rintro ⟨q, rfl⟩
    induction q using BLaw.ind with
    | h z => exact ⟨_, balLabPad_mem_zeroStr hα z, rfl⟩
  · rintro ⟨z, ⟨i, hi⟩, rfl⟩
    -- move the zero weight to the last label, then delete it
    set ρ : Equiv.Perm (Fin (N + 1)) := Equiv.swap i (Fin.last N)
    set w : BalLab m (N + 1) α C := ρ • z
    have hw : (w : (Fin (N + 1) → Eu m) × (Fin (N + 1) → ℝ)).2 (Fin.last N) = 0 := by
      simp [w, coe_smul, ρ, hi]
    have hmem := init_mem_balLab hCh w.2 hw
    refine ⟨BLaw.mk ⟨_, hmem⟩, ?_⟩
    rw [BLaw.pad_mk, ← BLaw.mk_smul ρ z]
    refine BLaw.mk_eq_mk_iff.mpr ?_
    exact padTup_init w.1 hw

end Pad

/-! ## Injectivity off the zero stratum -/

section Injective

theorem lawKey_eq_map_of_pos {z : (Fin N → Eu m) × (Fin N → ℝ)} (hz : ∀ i, z.2 i ≠ 0) :
    lawKey z = Finset.univ.val.map fun i => (z.1 i, z.2 i) :=
  Multiset.filter_eq_self.mpr fun a ha => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha; exact hz i

/-- Two labelings with the same multiset of values differ by a permutation. -/
theorem exists_perm_of_map_eq {β : Type*} {f g : Fin N → β}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ ρ : Equiv.Perm (Fin N), g = f ∘ ρ := by
  classical
  have h1 : ∀ (φ : Fin N → β) (c : β),
      Fintype.card {i // φ i = c} = Multiset.count c (Finset.univ.val.map φ) := by
    intro φ c
    rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun x _ => eq_comm
  have hcard : ∀ c, Fintype.card {i // g i = c} = Fintype.card {i // f i = c} := by
    intro c; rw [h1, h1, h]
  let e : ∀ c, {i // g i = c} ≃ {i // f i = c} := fun c => Fintype.equivOfCardEq (hcard c)
  refine ⟨Equiv.ofFiberEquiv e, funext fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map e i).symm

/-- **Off the zero stratum the law determines the labeled pair up to relabeling**: the map
`(E_N \ A_N)/S_N → B'_N` is injective. -/
theorem exists_smul_eq_of_mk_eq {z z' : BalLab m N α C} (hz : z ∉ zeroStr m N α C)
    (h : BLaw.mk z = BLaw.mk z') : ∃ ρ : Equiv.Perm (Fin N), z' = ρ • z := by
  have hzpos : ∀ i, z.1.2 i ≠ 0 := fun i hi => hz ⟨i, hi⟩
  have hk := BLaw.mk_eq_mk_iff.mp h
  rw [lawKey_eq_map_of_pos hzpos] at hk
  have hcard : Multiset.card (lawKey z'.1) = N := by
    rw [← hk]; simp
  have hz'pos : ∀ i, z'.1.2 i ≠ 0 := by
    have hc' : (Finset.univ.filter fun i => z'.1.2 i ≠ 0).card = N := by
      refine Eq.trans ?_ hcard
      unfold lawKey
      rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
      rfl
    have huniv := Finset.eq_univ_of_card _ (by rw [hc', Fintype.card_fin])
    intro i
    have hi : i ∈ Finset.univ.filter fun i => z'.1.2 i ≠ 0 := by rw [huniv]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  rw [lawKey_eq_map_of_pos hz'pos] at hk
  obtain ⟨ρ, hρ⟩ := exists_perm_of_map_eq hk
  refine ⟨ρ.symm, Subtype.ext ?_⟩
  rw [coe_smul, Equiv.symm_symm]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (congrArg Prod.fst (congrFun hρ i))
  · exact (congrArg Prod.snd (congrFun hρ i))

end Injective

end SphericalRips.Law
