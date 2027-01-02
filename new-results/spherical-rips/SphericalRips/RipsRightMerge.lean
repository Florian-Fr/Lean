import SphericalRips.RipsJoinDecCompare
import SphericalRips.RipsLawQuot

/-!
# The merged law of a non-merging balanced law

Manuscript, §`subsec:compare` and proof of Corollary `cor:rightplateau`. A point of the
non-merging law space `B'_N(b)` (module `RipsLawQuot`) determines a finitely supported
probability measure `∑ᵢ pᵢ δ_{xᵢ}` on the geodesic sphere `S^n`, in which equal points are merged
(`mergeB`). This is the bridge from the non-merging spaces `B'_N` to the merged law spaces
`B_N(b)` (`JoinDec.lawSpace`) and to the zero slice `Z_r`:

* `mergeB` is continuous and depends only on the key of a labeled representative;
* `mergeB_mem_lawSpace`: its values are balanced laws with at most `N` atoms and support of
  diameter at most `b` (for the closed pair bound `-cos b`);
* `mergeB_mono`, `mergeB_pad`: it commutes with the level and label inclusions;
* `BLaw.key`: the key of a point of `B'_N` (points are equal iff keys are equal,
  `BLaw.eq_of_key_eq`), and `exists_mk_supp`: every point has a representative whose labels all
  carry positive weight or repeat such a label.
-/

noncomputable section

open Finset Topology Real TopComb TopComb.Rips
open scoped RealInnerProductSpace

namespace SphericalRips.Law

open JoinDec

variable {n N : ℕ} {α : ℝ} {C : Finset (Eu (n + 1)) → Prop}

/-! ## Points of the geodesic sphere -/

/-- A unit vector as a point of the geodesic sphere `S^n`. -/
def geoUnit (v : Eu (n + 1)) (hv : ‖v‖ = 1) : GeoSphere n :=
  GeoSphere.ofSphere ⟨v, by simpa using hv⟩

@[simp] theorem Eg_geoUnit (v : Eu (n + 1)) (hv : ‖v‖ = 1) : Eg (geoUnit v hv) = v := rfl

theorem continuous_geoUnit {Z : Type*} [TopologicalSpace Z] {f : Z → Eu (n + 1)}
    (hf : Continuous f) (hu : ∀ z, ‖f z‖ = 1) : Continuous fun z => geoUnit (f z) (hu z) :=
  (GeoSphere.homeomorph n).symm.continuous.comp (hf.subtype_mk fun z => by simpa using hu z)

theorem geoUnit_Eg (y : GeoSphere n) : geoUnit (Eg y) (norm_Eg y) = y := rfl

/-! ## The merged law of a point of `E_N` -/

theorem weights_mem_simplexWeights' (z : BalLab (n + 1) N α C) :
    z.1.2 ∈ FiniteProbability.simplexWeights N :=
  ⟨z.2.2.2.1, by simpa using z.2.2.2.2.2.1⟩

/-- The labels of a point of `E_N` as points of `S^n`. -/
def geoPts (z : BalLab (n + 1) N α C) : Fin N → GeoSphere n :=
  fun j => geoUnit (z.1.1 j) (z.2.1.1 j)

/-- **The merged law** `∑ᵢ pᵢ δ_{xᵢ}` of a point of `E_N`. -/
def mergeLab (z : BalLab (n + 1) N α C) : FiniteProbability (GeoSphere n) :=
  FiniteProbability.simplexLaw (geoPts z) z.1.2 (weights_mem_simplexWeights' z)

theorem dist_mergeLab_le (z z' : BalLab (n + 1) N α C) :
    dist (mergeLab z) (mergeLab z') ≤
      ∑ i, z.1.2 i * (π / 2 * ‖z.1.1 i - z'.1.1 i‖) + π * ∑ i, |z.1.2 i - z'.1.2 i| := by
  have h1 := FiniteProbability.dist_simplexLaw_points_le (geoPts z) (geoPts z') z.1.2
    (weights_mem_simplexWeights' z)
  have h2 := FiniteProbability.dist_simplexLaw_weights_le (geoPts z') z.1.2 z'.1.2
    (weights_mem_simplexWeights' z) (weights_mem_simplexWeights' z')
    (fun a b => GeoSphere.dist_le_pi a b) pi_pos.le
  have h3 : ∑ i, z.1.2 i * dist (geoPts z i) (geoPts z' i) ≤
      ∑ i, z.1.2 i * (π / 2 * ‖z.1.1 i - z'.1.1 i‖) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (dist_le_norm_Eg_sub (geoPts z i) (geoPts z' i)) (z.2.2.2.1 i)
  calc dist (mergeLab z) (mergeLab z') ≤ dist (mergeLab z)
        (FiniteProbability.simplexLaw (geoPts z') z.1.2 (weights_mem_simplexWeights' z)) +
        dist (FiniteProbability.simplexLaw (geoPts z') z.1.2 (weights_mem_simplexWeights' z))
          (mergeLab z') := dist_triangle _ _ _
    _ ≤ _ := add_le_add (h1.trans h3) h2

theorem continuous_mergeLab :
    Continuous (mergeLab : BalLab (n + 1) N α C → FiniteProbability (GeoSphere n)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun z : BalLab (n + 1) N α C =>
      ∑ i, z.1.2 i * (π / 2 * ‖z.1.1 i - z₀.1.1 i‖) + π * ∑ i, |z.1.2 i - z₀.1.2 i| := by
    fun_prop
  have hlim := hc.tendsto z₀
  simp only [sub_self, norm_zero, mul_zero, abs_zero, Finset.sum_const_zero, add_zero] at hlim
  exact squeeze_zero (fun _ => dist_nonneg) (fun z => dist_mergeLab_le z z₀) hlim

theorem mergeLab_weights_apply (z : BalLab (n + 1) N α C) (a : GeoSphere n) :
    (mergeLab z).weights a = ∑ i, z.1.2 i * (if z.1.1 i = Eg a then 1 else 0) := by
  classical
  rw [mergeLab, FiniteProbability.weights_simplexLaw, Finsupp.mapDomain,
    Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finsupp.single_apply]
  by_cases h : z.1.1 i = Eg a
  · have : geoPts z i = a := Eg_injective h
    simp [this, h]
  · have : geoPts z i ≠ a := fun h' => h (by rw [← h']; rfl)
    simp [this, h]

/-- Sums over the labels with vanishing contribution of zero weights depend only on the key. -/
theorem sum_key_eq {M : Type*} [AddCommMonoid M] {m N' : ℕ} {z : (Fin N → Eu m) × (Fin N → ℝ)}
    {z' : (Fin N' → Eu m) × (Fin N' → ℝ)}
    (h : lawKey z = lawKey z') (F : Eu m × ℝ → M) (hF : ∀ x, F (x, 0) = 0) :
    ∑ i, F (z.1 i, z.2 i) = ∑ i, F (z'.1 i, z'.2 i) := by
  have key : ∀ {K : ℕ} (y : (Fin K → Eu m) × (Fin K → ℝ)),
      ∑ i, F (y.1 i, y.2 i) = ((lawKey y).map F).sum := by
    intro K y
    set M0 := Finset.univ.val.map fun i => (y.1 i, y.2 i)
    have h1 : ∑ i, F (y.1 i, y.2 i) = (M0.map F).sum := by rw [Multiset.map_map]; rfl
    have h2 : (M0.map F).sum = ((M0.filter fun a => a.2 ≠ 0).map F).sum +
        ((M0.filter fun a => ¬ a.2 ≠ 0).map F).sum := by
      rw [← Multiset.sum_add, ← Multiset.map_add, Multiset.filter_add_not]
    have h3 : ((M0.filter fun a => ¬ a.2 ≠ 0).map F).sum = 0 := by
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      have ha2 := (Multiset.mem_filter.mp ha).2
      push Not at ha2
      rw [show a = (a.1, 0) from Prod.ext rfl ha2, hF]
    rw [h1, h2, h3, add_zero]; rfl
  rw [key, key, h]

theorem mergeLab_eq_of_lawKey_eq {N' : ℕ} {α' : ℝ} {C' : Finset (Eu (n + 1)) → Prop}
    {z : BalLab (n + 1) N α C} {z' : BalLab (n + 1) N' α' C'} (h : lawKey z.1 = lawKey z'.1) :
    mergeLab z = mergeLab z' := by
  classical
  refine FiniteProbability.ext (Finsupp.ext fun a => ?_)
  rw [mergeLab_weights_apply, mergeLab_weights_apply]
  exact sum_key_eq h (fun b => b.2 * (if b.1 = Eg a then 1 else 0)) fun x => zero_mul _

theorem mem_support_mergeLab {z : BalLab (n + 1) N α C} {a : GeoSphere n} :
    a ∈ (mergeLab z).weights.support ↔ ∃ i, z.1.2 i ≠ 0 ∧ z.1.1 i = Eg a := by
  classical
  rw [Finsupp.mem_support_iff, mergeLab_weights_apply]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hx : z.1.1 i = Eg a
    · exact ⟨i, fun h0 => hi (by simp [h0]), hx⟩
    · simp [hx] at hi
  · rintro ⟨i, hi, hx⟩
    refine ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (z.2.2.2.1 i) (Ne.symm hi)) ?_)
    have := Finset.single_le_sum (f := fun j => z.1.2 j *
      (if z.1.1 j = Eg a then 1 else 0)) (fun j _ => by
        split_ifs <;> simp [z.2.2.2.1 j]) (Finset.mem_univ i)
    simpa [hx] using this

theorem lawMean_mergeLab (z : BalLab (n + 1) N α C) : lawMean (mergeLab z) = 0 := by
  rw [lawMean, mergeLab, FiniteProbability.weights_simplexLaw,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum_fintype _ _ fun _ => by simp]
  have h := z.2.2.2.2.2.2
  simpa [geoPts] using h

theorem card_support_mergeLab_le (z : BalLab (n + 1) N α C) :
    (mergeLab z).weights.support.card ≤ N := by
  classical
  have hsub : (mergeLab z).weights.support ⊆ univ.image (geoPts z) := fun a ha => by
    obtain ⟨i, -, hi⟩ := mem_support_mergeLab.mp ha
    exact mem_image.mpr ⟨i, mem_univ _, Eg_injective hi⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

theorem dist_le_of_mem_support_mergeLab {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ π)
    (z : BalLab (n + 1) N (-cos b) C) {a a' : GeoSphere n}
    (ha : a ∈ (mergeLab z).weights.support) (ha' : a' ∈ (mergeLab z).weights.support) :
    dist a a' ≤ b := by
  obtain ⟨i, -, hi⟩ := mem_support_mergeLab.mp ha
  obtain ⟨j, -, hj⟩ := mem_support_mergeLab.mp ha'
  rw [dist_eq_arccos_Eg, ← hi, ← hj]
  by_cases hij : i = j
  · rw [hij, real_inner_self_eq_norm_sq, z.2.1.1 j, one_pow, arccos_one]; exact hb0
  · have h := z.2.1.2 i j hij
    rw [neg_neg] at h
    calc arccos ⟪z.1.1 i, z.1.1 j⟫ ≤ arccos (cos b) := arccos_le_arccos h
      _ = b := arccos_cos hb0 hbπ

/-! ## The merged law on `B'_N` -/

/-- **The merged law of a point of `B'_N`.** -/
def mergeB : C(BLaw (n + 1) N α C, FiniteProbability (GeoSphere n)) :=
  BLaw.lift ⟨mergeLab, continuous_mergeLab⟩ fun _ _ h => mergeLab_eq_of_lawKey_eq h

@[simp] theorem mergeB_mk (z : BalLab (n + 1) N α C) : mergeB (BLaw.mk z) = mergeLab z := rfl

theorem mergeB_mem_lawSpace {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ π)
    (q : BLaw (n + 1) N (-cos b) C) : mergeB q ∈ lawSpace n N b := by
  induction q using BLaw.ind with
  | h z =>
    exact ⟨card_support_mergeLab_le z, lawMean_mergeLab z,
      fun a ha a' ha' => dist_le_of_mem_support_mergeLab hb0 hbπ z ha ha'⟩

theorem mergeB_mono {α' : ℝ} (h : α ≤ α') (q : BLaw (n + 1) N α C) :
    mergeB (BLaw.mono h q) = mergeB q := by
  induction q using BLaw.ind with
  | h z => rfl

theorem mergeB_pad (hα : BandParam (n + 1) α) (q : BLaw (n + 1) N α C) :
    mergeB (BLaw.pad hα q) = mergeB q := by
  induction q using BLaw.ind with
  | h z =>
    change mergeLab (balLabPad hα z) = mergeLab z
    exact mergeLab_eq_of_lawKey_eq (z := balLabPad hα z) (z' := z) (lawKey_padTup z.1)

/-! ## Keys of points of `B'_N` -/

/-- The key of a point of `B'_N`. -/
def BLaw.key {m : ℕ} {C : Finset (Eu m) → Prop} (q : BLaw m N α C) : Multiset (Eu m × ℝ) :=
  Quotient.lift (fun z : BalLab m N α C => lawKey z.1) (fun _ _ h => h) q

@[simp] theorem BLaw.key_mk {m : ℕ} {C : Finset (Eu m) → Prop} (z : BalLab m N α C) :
    BLaw.key (BLaw.mk z) = lawKey z.1 := rfl

theorem BLaw.eq_of_key_eq {m : ℕ} {C : Finset (Eu m) → Prop} {q q' : BLaw m N α C}
    (h : q.key = q'.key) : q = q' := by
  induction q using BLaw.ind with
  | h z =>
  induction q' using BLaw.ind with
  | h z' => exact BLaw.mk_eq_mk_iff.mpr h

theorem BLaw.key_mono {m : ℕ} {C : Finset (Eu m) → Prop} {α' : ℝ} (h : α ≤ α')
    (q : BLaw m N α C) : (BLaw.mono h q).key = q.key := by
  induction q using BLaw.ind with
  | h z => rfl

theorem BLaw.key_pad {m : ℕ} {C : Finset (Eu m) → Prop} (hα : BandParam m α)
    (q : BLaw m N α C) : (BLaw.pad hα q).key = q.key := by
  induction q using BLaw.ind with
  | h z => exact lawKey_padTup z.1

end SphericalRips.Law
