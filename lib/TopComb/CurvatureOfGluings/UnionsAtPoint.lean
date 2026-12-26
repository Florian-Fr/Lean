module

public import TopComb.CurvatureOfGluings.Bouquets
public import TopComb.LengthStructures.LocalProperties
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Unions of sets with one common point

Let `C i` be finitely many closed subsets of a metric space such that every two of them have only
the point `o` in common, each with its induced length metric. The union of the sets with its induced
length metric is the metric bouquet of the sets `C i` (`exists_equiv_iUnion`). For convex subsets of
a normed space the induced length metric is the given metric (`exists_equiv_iUnion_of_convex`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 4.2.2.
-/

@[expose] public section

open Real Set Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures
open scoped ENNReal Topology

namespace TopComb.CurvatureOfGluings

section Paths

variable {Z : Type*} [MetricSpace Z] {A B U : Set Z} {o : Z} {γ : ℝ → U} {a b : ℝ}

/-- A path in `A` is at least as long as the distance of its ends in the length metric of `A`. -/
private theorem intrinsicEDist_le_of_mapsTo (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hA : ∀ t ∈ Icc a b, (γ t : Z) ∈ A) (ha : (γ a : Z) ∈ A) (hb : (γ b : Z) ∈ A) :
    intrinsicEDist (⟨γ a, ha⟩ : A) ⟨γ b, hb⟩ ≤ eVariationOn γ (Icc a b) := by
  classical
  let δ : ℝ → A := fun t => if h : (γ t : Z) ∈ A then ⟨γ t, h⟩ else ⟨γ a, ha⟩
  have hδ {t : ℝ} (ht : t ∈ Icc a b) : (δ t : Z) = γ t := by
    simp only [δ, dite_eq_left (hA t ht)]
  have hc : ContinuousOn δ (Icc a b) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (continuous_subtype_val.comp_continuousOn hγ).congr fun t ht => hδ ht
  have h1 := intrinsicEDist_le_eVariationOn_Icc hab hc
  have e1 : δ a = ⟨γ a, ha⟩ := Subtype.ext (hδ (left_mem_Icc.2 hab))
  have e2 : δ b = ⟨γ b, hb⟩ := Subtype.ext (hδ (right_mem_Icc.2 hab))
  rw [e1, e2] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : eVariationOn (Subtype.val ∘ δ) (Icc a b) = eVariationOn δ (Icc a b) := rfl
  have h3 : eVariationOn (Subtype.val ∘ γ) (Icc a b) = eVariationOn γ (Icc a b) := rfl
  rw [← h2, ← h3]
  exact eVariationOn.congr fun t ht => hδ ht

/-- A path that starts in `A` and does not meet the common point of `A` and `B` remains in `A`. -/
private theorem forall_mem_of_forall_ne (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∩ B ⊆ {o})
    (hU : U ⊆ A ∪ B) (hγ : ContinuousOn γ (Icc a b)) (ha : (γ a : Z) ∈ A)
    (ho : ∀ t ∈ Icc a b, (γ t : Z) ≠ o) : ∀ t ∈ Icc a b, (γ t : Z) ∈ A := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have h1 : IsPreconnected ((fun t => (γ t : Z)) '' Icc a b) :=
    isPreconnected_Icc.image _ (continuous_subtype_val.comp_continuousOn hγ)
  have h2 := isPreconnected_iff_subset_of_disjoint_closed.1 h1 A B hA hB ?_ ?_
  · rcases h2 with h2 | h2
    · exact h2 ⟨t, ht, rfl⟩
    · exact absurd (hAB ⟨ha, h2 ⟨a, left_mem_Icc.2 hab, rfl⟩⟩) (ho a (left_mem_Icc.2 hab))
  · rintro _ ⟨s, -, rfl⟩
    exact hU (γ s).2
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨s, hs, rfl⟩, h⟩
    exact ho s hs (hAB h)

/-- A path from a point of `A` to the common point `o` of `A` and `B`. -/
private theorem intrinsicEDist_le_of_eq_right (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∩ B ⊆ {o}) (hU : U ⊆ A ∪ B) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (ha : (γ a : Z) ∈ A) (ho : o ∈ A) (hb : (γ b : Z) = o) :
    intrinsicEDist (⟨γ a, ha⟩ : A) ⟨o, ho⟩ ≤ eVariationOn γ (Icc a b) := by
  have hc : ContinuousOn (fun t => (γ t : Z)) (Icc a b) :=
    continuous_subtype_val.comp_continuousOn hγ
  have hK : IsCompact (Icc a b ∩ (fun t => (γ t : Z)) ⁻¹' {o}) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨s, ⟨hs, hso⟩, hmin⟩ := hK.exists_isLeast ⟨b, right_mem_Icc.2 hab, hb⟩
  have hso : (γ s : Z) = o := hso
  have hmem : ∀ t ∈ Icc a s, (γ t : Z) ∈ A := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hts
    · exact hso ▸ ho
    · refine forall_mem_of_forall_ne hA hB hAB hU
        (hγ.mono (Icc_subset_Icc_right (hts.le.trans hs.2))) ha (fun u hu h => ?_) t
        (right_mem_Icc.2 ht.1)
      exact (hu.2.trans_lt hts).not_ge (hmin ⟨⟨hu.1, hu.2.trans (hts.le.trans hs.2)⟩, h⟩)
  have h1 := intrinsicEDist_le_of_mapsTo hs.1 (hγ.mono (Icc_subset_Icc_right hs.2)) hmem ha
    (hso ▸ ho)
  have e : (⟨γ s, hso ▸ ho⟩ : A) = ⟨o, ho⟩ := Subtype.ext hso
  rw [e] at h1
  exact h1.trans (eVariationOn.mono _ (Icc_subset_Icc_right hs.2))

/-- A path from the common point `o` of `A` and `B` to a point of `A`. -/
private theorem intrinsicEDist_le_of_eq_left (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∩ B ⊆ {o}) (hU : U ⊆ A ∪ B) (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hb : (γ b : Z) ∈ A) (ho : o ∈ A) (ha : (γ a : Z) = o) :
    intrinsicEDist (⟨o, ho⟩ : A) ⟨γ b, hb⟩ ≤ eVariationOn γ (Icc a b) := by
  have him : (fun t => a + b - t) '' Icc a b = Icc a b := by
    rw [image_const_sub_Icc]
    congr 1 <;> ring
  have hm : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := mapsTo_iff_image_subset.2 him.le
  have h1 := intrinsicEDist_le_of_eq_right (γ := γ ∘ fun t => a + b - t) hA hB hAB hU hab
    (hγ.comp (by fun_prop) hm) (by simpa using hb) ho (by simpa using ha)
  rw [eVariationOn.comp_eq_of_antitoneOn _ _ fun x _ y _ h => sub_le_sub_left h _, him,
    intrinsicEDist_comm] at h1
  simpa using h1

/-- A path between points of `A` and `A'` that passes through `o`. -/
private theorem add_le_eVariationOn {A' B' : Set Z} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∩ B ⊆ {o}) (hU : U ⊆ A ∪ B) (hA' : IsClosed A') (hB' : IsClosed B')
    (hAB' : A' ∩ B' ⊆ {o}) (hU' : U ⊆ A' ∪ B') (hγ : ContinuousOn γ (Icc a b))
    (ha : (γ a : Z) ∈ A) (hb : (γ b : Z) ∈ A') (ho : o ∈ A) (ho' : o ∈ A') {s : ℝ}
    (hs : s ∈ Icc a b) (hso : (γ s : Z) = o) :
    intrinsicEDist (⟨γ a, ha⟩ : A) ⟨o, ho⟩ + intrinsicEDist (⟨o, ho'⟩ : A') ⟨γ b, hb⟩ ≤
      eVariationOn γ (Icc a b) := by
  have h := eVariationOn.Icc_add_Icc γ (s := univ) hs.1 hs.2 (mem_univ s)
  simp only [univ_inter] at h
  rw [← h]
  exact add_le_add
    (intrinsicEDist_le_of_eq_right hA hB hAB hU hs.1 (hγ.mono (Icc_subset_Icc_right hs.2)) ha ho
      hso)
    (intrinsicEDist_le_of_eq_left hA' hB' hAB' hU' hs.2 (hγ.mono (Icc_subset_Icc_left hs.1)) hb ho'
      hso)

/-- The length metric of a larger set is smaller. -/
theorem intrinsicEDist_inclusion_le (h : A ⊆ U) (x y : A) :
    intrinsicEDist (inclusion h x) (inclusion h y) ≤ intrinsicEDist x y := by
  rw [le_intrinsicEDist_iff]
  exact fun γ => (γ.map (continuous_inclusion h)).intrinsicEDist_le_eVariationOn

end Paths

section Union

variable {ι : Type*} [Finite ι] {Z : Type*} [MetricSpace Z] {C : ι → Set Z} {o : Z}
  {Y : ι → Type*} [∀ i, MetricSpace (Y i)]

/-- **A union of sets with one common point is a bouquet**: let `C i` be finitely many closed sets
such that `C i ∩ C j = {o}` for `i ≠ j`, and let `Y i` be the set `C i` with its induced length
metric. Then the bouquet of the spaces `Y i` is the union of the sets `C i` with its induced length
metric. -/
theorem exists_equiv_iUnion (hC : ∀ i, IsClosed (C i)) (ho : ∀ i, o ∈ C i)
    (hd : ∀ i j, i ≠ j → C i ∩ C j ⊆ {o}) (e : ∀ i, Y i ≃ C i)
    (he : ∀ i y y', edist y y' = intrinsicEDist (e i y) (e i y')) :
    ∃ f : MetricBouquet (fun i => (e i).symm ⟨o, ho i⟩) ≃ (⋃ i, C i : Set Z),
      (∀ i y, (f (MetricBouquet.mk _ i y) : Z) = e i y) ∧
      ∀ p q, edist p q = intrinsicEDist (f p) (f q) := by
  let a : ∀ i, Y i := fun i => (e i).symm ⟨o, ho i⟩
  have hea (i : ι) : e i (a i) = ⟨o, ho i⟩ := (e i).apply_symm_apply _
  let F (i : ι) (y : Y i) : (⋃ i, C i : Set Z) := inclusion (subset_iUnion C i) (e i y)
  let R (i : ι) : Set Z := ⋃ j ∈ {j | j ≠ i}, C j
  have hR (i : ι) : IsClosed (R i) := (toFinite _).isClosed_biUnion fun j _ => hC j
  have hCR (i : ι) : C i ∩ R i ⊆ {o} := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨j, hj, hz'⟩ := mem_iUnion₂.1 hz'
    exact hd i j (Ne.symm hj) ⟨hz, hz'⟩
  have hUR (i : ι) : (⋃ i, C i) ⊆ C i ∪ R i := by
    refine iUnion_subset fun j z hz => ?_
    by_cases hj : j = i
    · exact .inl (hj ▸ hz)
    · exact .inr (mem_iUnion₂.2 ⟨j, hj, hz⟩)
  -- the distances
  have hF (i j : ι) (x : Y i) (y : Y j) :
      edist (MetricBouquet.mk a i x) (MetricBouquet.mk a j y) = intrinsicEDist (F i x) (F j y) := by
    refine le_antisymm ?_ ?_
    · rw [intrinsicEDist_eq_iInf_isCurveJoining]
      refine le_iInf₂ fun γ hγ => ?_
      have hx : (γ 0 : Z) = e i x := congrArg Subtype.val hγ.source
      have hy : (γ 1 : Z) = e j y := congrArg Subtype.val hγ.target
      have hx' : (γ 0 : Z) ∈ C i := hx ▸ (e i x).2
      have hy' : (γ 1 : Z) ∈ C j := hy ▸ (e j y).2
      have ex : (⟨γ 0, hx'⟩ : C i) = e i x := Subtype.ext hx
      have ey : (⟨γ 1, hy'⟩ : C j) = e j y := Subtype.ext hy
      by_cases h : ∃ s ∈ Icc (0 : ℝ) 1, (γ s : Z) = o
      · obtain ⟨s, hs, hso⟩ := h
        have h1 := add_le_eVariationOn (hC i) (hR i) (hCR i) (hUR i) (hC j) (hR j) (hCR j) (hUR j)
          hγ.continuousOn hx' hy' (ho i) (ho j) hs hso
        rw [ex, ey, ← hea i, ← hea j, ← he, ← he] at h1
        refine (edist_triangle _ (MetricBouquet.mk a i (a i)) _).trans (le_trans (le_of_eq ?_) h1)
        rw [MetricBouquet.isometry_mk a i |>.edist_eq, MetricBouquet.mk_base i j,
          MetricBouquet.isometry_mk a j |>.edist_eq]
      · push Not at h
        have h1 := forall_mem_of_forall_ne (hC i) (hR i) (hCR i) (hUR i) hγ.continuousOn hx' h
        by_cases hij : i = j
        · subst hij
          have h2 := intrinsicEDist_le_of_mapsTo zero_le_one hγ.continuousOn h1 hx' hy'
          rwa [ex, ey, ← he, ← (MetricBouquet.isometry_mk a i).edist_eq] at h2
        · exact absurd (hd i j hij ⟨h1 1 (right_mem_Icc.2 zero_le_one), hy'⟩)
            (h 1 (right_mem_Icc.2 zero_le_one))
    · have hle (k : ι) (u v : Y k) : intrinsicEDist (F k u) (F k v) ≤ edist u v :=
        (intrinsicEDist_inclusion_le (subset_iUnion C k) _ _).trans (he k u v).ge
      by_cases hij : i = j
      · subst hij
        rw [(MetricBouquet.isometry_mk a i).edist_eq]
        exact hle i x y
      · have h1 : F i (a i) = F j (a j) := by
          simp only [F, hea]
        have h2 : edist (MetricBouquet.mk a i x) (MetricBouquet.mk a j y) =
            edist x (a i) + edist (a j) y := by
          rw [edist_dist, MetricBouquet.dist_mk_of_ne hij, ENNReal.ofReal_add dist_nonneg
            dist_nonneg, ← edist_dist, ← edist_dist]
        rw [h2]
        refine (intrinsicEDist_triangle _ (F i (a i)) _).trans (add_le_add (hle i _ _) ?_)
        rw [h1]
        exact hle j _ _
  choose g s hgs using MetricBouquet.exists_mk (a := a)
  have key (p q : MetricBouquet a) :
      edist p q = intrinsicEDist (F (g p) (s p)) (F (g q) (s q)) := by
    rw [← hF, hgs, hgs]
  have hval (i : ι) (y : Y i) : F (g (MetricBouquet.mk a i y)) (s (MetricBouquet.mk a i y)) =
      F i y := by
    refine edist_eq_zero.1 (le_antisymm ((edist_le_intrinsicEDist _ _).trans ?_) zero_le)
    rw [← hF, hgs, edist_self]
  refine ⟨.ofBijective (fun p => F (g p) (s p)) ⟨fun p q h => ?_, fun z => ?_⟩, fun i y => ?_, key⟩
  · refine edist_eq_zero.1 ((key p q).trans ?_)
    rw [show F (g p) (s p) = F (g q) (s q) from h, intrinsicEDist_self]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 z.2
    refine ⟨MetricBouquet.mk a i ((e i).symm ⟨z, hi⟩), (hval _ _).trans (Subtype.ext ?_)⟩
    simp only [F, Equiv.apply_symm_apply]
  · exact congrArg Subtype.val (hval i y)

/-- **A union of closed convex sets with one common point is a bouquet** of the sets with their
given metrics, if it has the induced length metric. -/
theorem exists_equiv_iUnion_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ι → Set E} {o : E} (hC : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (ho : ∀ i, o ∈ C i) (hd : ∀ i j, i ≠ j → C i ∩ C j ⊆ {o}) :
    ∃ f : MetricBouquet (fun i => (⟨o, ho i⟩ : C i)) ≃ (⋃ i, C i : Set E),
      (∀ i y, (f (MetricBouquet.mk _ i y) : E) = y) ∧
      ∀ p q, edist p q = intrinsicEDist (f p) (f q) :=
  exists_equiv_iUnion hC ho hd (fun _ => Equiv.refl _) fun i y y' =>
    (intrinsicEDist_eq_edist_of_convex (hconv i) y y').symm

end Union

end TopComb.CurvatureOfGluings
