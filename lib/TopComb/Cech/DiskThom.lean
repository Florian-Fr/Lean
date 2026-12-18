module

public import TopComb.Cech.ThomMaps
public import TopComb.Cech.TripleGluing
public import TopComb.Cech.CircleProduct

@[expose] public section

/-!
# The Thom class of the product disk bundle

For a paracompact Hausdorff space `C` the projection `C × D² → C` with the circle bundle
`C × S¹` is the trivial `2`-disk bundle. This file constructs its Thom class
`U_C ∈ Ȟ²(C × D², C × S¹; R)`, the pullback of one class `V` of `(PUnit × D², PUnit × S¹)`, and
proves the Thom isomorphism for it (Bredon, *Introduction to Compact Transformation Groups*,
p. 161, where it is assumed for `2`-disk bundles):

* `Cech.diskThomClass`: the class `U_C`; `Cech.cohomologyMap_diskThomClass`: it is natural for
  the maps `f × id : C' × D² → C × D²`;
* `Cech.isThom_diskThomClass`: for every closed `K ⊆ C` and every `R`-module `M` the map
  `a ↦ U_C ∪ pr^*a`, `Ȟⁱ(C, K; M) → Ȟⁱ⁺²(C × D², C × S¹ ∪ K × D²; M)`, is bijective, and the
  groups of degrees `0` and `1` of the pair vanish.

**Proof.** The class `U_C` is built from two suspensions given by connecting maps of triples:
`δ : Ȟⁿ_{C × [-1, 1]}(C × {±1}, C × {1}) → Ȟⁿ⁺¹(C × [-1, 1], C × {±1})`, bijective since
`C × [-1, 1]` deforms into `C × {1}`, and `δ : Ȟᵐ_{C × D²}(C × S¹, C × S¹₋) → Ȟᵐ⁺¹(C × D², C × S¹)`
for the lower half circle `S¹₋`, bijective since `D²` deforms into `S¹₋`. By excision and the
closed embeddings `c ↦ (c, -1)` and `(c, t) ↦ (c, t + i √(1 - t²))` onto the upper half circle,
the sources are `Ȟⁿ(C)` and `Ȟᵐ(C × [-1, 1], C × {±1})`. The products with classes pulled back
from `C` commute with these maps (`Cech.cohomologyInConnecting_cupIn`,
`Cech.cohomologyInMap_cupIn`), so the composite of the two suspensions applied to `a` is
`U_C ∪ pr^*a`, with `U_C` the composite applied to `1`. The relative case follows from the
absolute case for `C` and `K` along the triple `(C, K, ∅)` (`Cech.IsThom.of_isThomIn_right`,
`Cech.IsThomIn.of_isThom`).
-/

noncomputable section

open Set CategoryTheory Topology unitInterval

namespace TopComb.Cech

universe u v

section Unit

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {R : Type v} [CommRing R]

/-- **Pullbacks preserve the unit**: `f^* 1 = 1` in `Ȟ⁰(X; R)`. -/
theorem cohomologyMap_one {f : X → Y} (hf : Continuous f) :
    (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) 0 hf (punit_equivariant _)
      (empty_subset _ : (∅ : Set X) ⊆ f ⁻¹' ∅)).hom (one PUnit.{1} Y R) =
      one PUnit.{1} X R := by
  let 𝒰 : Covering Y := Classical.arbitrary _
  rw [← toCohomology_unitClass 𝒰, toCohomology_cohomologyMap_apply hf (punit_equivariant _)
    (GCovering.isProjectionAlong_comapProjection hf (punit_equivariant _) 𝒰),
    GCovering.IsProjectionAlong.cohomologyMap]
  exact (congrArg _ (Smith.cohomologyMap_unitClass _ _ _ _)).trans (toCohomology_unitClass _)

end Unit

section Connecting

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
  {A B : Set X} (hBA : B ⊆ A)

/-- **The connecting map of a triple `(X, A, B)` is bijective when `Ȟ(X, B) = 0`.** -/
theorem bijective_cohomologyInConnecting (hB : ∀ n, Subsingleton (cohomology PUnit.{1} X B M n))
    (n : ℕ) : Function.Bijective (cohomologyInConnecting PUnit.{1} .rel hBA M n).hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨w, rfl⟩ := (exact_cohomologyToIn_connecting PUnit.{1} .rel hBA M n x).1 hx
    rw [Subsingleton.elim w 0, map_zero]
  · exact (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hBA M n y).1
      (Subsingleton.elim _ _)

end Connecting

section Sets

variable {C : Type u} [TopologicalSpace C]

/-- The ends `C × {±1}` of `C × [-1, 1]`. -/
def segEnds : Set (C × Seg) :=
  {p | |(p.2 : ℝ)| = 1}

/-- The top `C × {1}` of `C × [-1, 1]`. -/
def segTop : Set (C × Seg) :=
  {p | (p.2 : ℝ) = 1}

/-- The lower half circle `C × S¹₋` in `C × D²`. -/
def diskLow : Set (C × Disk) :=
  {p | ‖(p.2 : ℂ)‖ = 1 ∧ (p.2 : ℂ).im ≤ 0}

theorem isClosed_segEnds : IsClosed (segEnds (C := C)) :=
  isClosed_eq (continuous_abs.comp (continuous_subtype_val.comp continuous_snd)) continuous_const

theorem isClosed_segTop : IsClosed (segTop (C := C)) :=
  isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const

theorem isClosed_diskLow : IsClosed (diskLow (C := C)) :=
  (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
    continuous_const).inter (isClosed_le (Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const)

omit [TopologicalSpace C] in
theorem segTop_subset_segEnds : segTop (C := C) ⊆ segEnds := fun p (hp : (p.2 : ℝ) = 1) => by
  change |(p.2 : ℝ)| = 1
  rw [hp, abs_one]

omit [TopologicalSpace C] in
theorem diskLow_subset_diskCircle : diskLow (C := C) ⊆ diskCircle := fun _ hp =>
  mem_diskCircle.2 hp.1

/-- The bottom `c ↦ (c, -1)` of `C × [-1, 1]`. -/
def segBot (c : C) : C × Seg :=
  (c, ⟨-1, by norm_num, by norm_num⟩)

theorem continuous_segBot : Continuous (segBot (C := C)) :=
  continuous_id.prodMk continuous_const

theorem isClosedEmbedding_segBot [T2Space C] : IsClosedEmbedding (segBot (C := C)) :=
  Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
    continuous_segBot

omit [TopologicalSpace C] in
theorem range_segBot_subset : range (segBot (C := C)) ⊆ segEnds := by
  rintro _ ⟨c, rfl⟩
  change |(-1 : ℝ)| = 1
  norm_num

omit [TopologicalSpace C] in
theorem segEnds_subset : segEnds (C := C) ⊆ range segBot ∪ segTop := by
  rintro ⟨c, t, ht⟩ (h : |t| = 1)
  rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h
  · exact Or.inr h
  · subst h
    exact Or.inl ⟨c, rfl⟩

omit [TopologicalSpace C] in
theorem segBot_preimage_segTop : segBot ⁻¹' segTop (C := C) = ∅ := by
  ext c
  simp only [mem_preimage, mem_empty_iff_false, iff_false]
  change ¬ (-1 : ℝ) = 1
  norm_num

/-- The point `t + i √(1 - t²)` of the upper half circle. -/
def arcPoint (t : Seg) : Disk :=
  ⟨(t : ℂ) + ((√(1 - (t : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I, by
    have ht := t.2
    have h0 : 0 ≤ 1 - (t : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq]
    simp [Real.sq_sqrt h0]⟩

theorem arcPoint_re (t : Seg) : (arcPoint t : ℂ).re = t := by
  simp [arcPoint]

theorem arcPoint_im (t : Seg) : (arcPoint t : ℂ).im = √(1 - (t : ℝ) ^ 2) := by
  simp [arcPoint]

theorem norm_arcPoint (t : Seg) : ‖(arcPoint t : ℂ)‖ = 1 := by
  have ht := t.2
  have h0 : 0 ≤ 1 - (t : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
  have h2 : ‖(arcPoint t : ℂ)‖ ^ 2 = 1 := by
    rw [norm_sq_eq, arcPoint_re, arcPoint_im, Real.sq_sqrt h0]
    ring
  nlinarith [norm_nonneg (arcPoint t : ℂ)]

theorem continuous_arcPoint : Continuous arcPoint := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem injective_arcPoint : Function.Injective arcPoint := fun s t h => by
  have := congrArg (fun z : Disk => (z : ℂ).re) h
  simp only [arcPoint_re] at this
  exact Subtype.ext this

/-- The upper half circle `(c, t) ↦ (c, t + i √(1 - t²))`. -/
def segArc : C × Seg → C × Disk :=
  Prod.map id arcPoint

theorem continuous_segArc : Continuous (segArc (C := C)) :=
  continuous_id.prodMap continuous_arcPoint

theorem isClosedEmbedding_segArc : IsClosedEmbedding (segArc (C := C)) :=
  IsClosedEmbedding.id.prodMap (continuous_arcPoint.isClosedEmbedding injective_arcPoint)

omit [TopologicalSpace C] in
theorem range_segArc_subset : range (segArc (C := C)) ⊆ diskCircle := by
  rintro _ ⟨p, rfl⟩
  exact mem_diskCircle.2 (norm_arcPoint p.2)

omit [TopologicalSpace C] in
theorem diskCircle_subset : diskCircle (C := C) ⊆ range segArc ∪ diskLow := by
  rintro ⟨c, z⟩ hz
  have hz1 := mem_diskCircle.1 hz
  by_cases him : (z : ℂ).im ≤ 0
  · exact Or.inr ⟨hz1, him⟩
  · refine Or.inl ⟨(c, ⟨(z : ℂ).re, ?_⟩), ?_⟩
    · have hn := norm_sq_eq (z : ℂ)
      rw [hz1] at hn
      constructor <;> nlinarith [sq_nonneg (z : ℂ).im, sq_nonneg ((z : ℂ).re + 1),
        sq_nonneg ((z : ℂ).re - 1)]
    · have hn := norm_sq_eq (z : ℂ)
      rw [hz1] at hn
      refine Prod.ext rfl (Subtype.ext (Complex.ext ?_ ?_))
      · exact arcPoint_re _
      · change (arcPoint _ : ℂ).im = (z : ℂ).im
        rw [arcPoint_im]
        change √(1 - (z : ℂ).re ^ 2) = (z : ℂ).im
        rw [show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith]
        exact Real.sqrt_sq (le_of_lt (not_le.1 him))

omit [TopologicalSpace C] in
theorem segArc_preimage_diskLow : segArc ⁻¹' diskLow (C := C) = segEnds := by
  ext ⟨c, t⟩
  change (‖(arcPoint t : ℂ)‖ = 1 ∧ (arcPoint t : ℂ).im ≤ 0) ↔ |(t : ℝ)| = 1
  rw [arcPoint_im, norm_arcPoint]
  have ht := t.2
  constructor
  · rintro ⟨-, h⟩
    have h0 : 1 - (t : ℝ) ^ 2 = 0 := by
      have := Real.sqrt_nonneg (1 - (t : ℝ) ^ 2)
      have hs : √(1 - (t : ℝ) ^ 2) = 0 := le_antisymm h this
      rwa [Real.sqrt_eq_zero (by nlinarith [ht.1, ht.2])] at hs
    have : |(t : ℝ)| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (t : ℝ)]
  · intro h
    refine ⟨rfl, ?_⟩
    rw [show 1 - (t : ℝ) ^ 2 = 0 by rw [← sq_abs, h]; ring, Real.sqrt_zero]

end Sets

section Vanishing

variable {C : Type u} [TopologicalSpace C] [ParacompactSpace C] [T2Space C] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R)

theorem segShift_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : Seg) :
    (1 - s) * (t : ℝ) + s ∈ Icc (-1 : ℝ) 1 := by
  have ht := t.2
  constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]

/-- The push of `C × [-1, 1]` to its top. -/
def segShift : C((C × Seg), (C × Seg)) where
  toFun p := (p.1, ⟨1, by norm_num, le_rfl⟩)
  continuous_toFun := continuous_fst.prodMk continuous_const

/-- The homotopy pushing `C × [-1, 1]` to its top. -/
def segShiftHomotopy : (ContinuousMap.id (C × Seg)).Homotopy segShift where
  toFun q := (q.2.1, ⟨(1 - (q.1 : ℝ)) * (q.2.2 : ℝ) + q.1, segShift_mem q.1.2 q.2.2⟩)
  continuous_toFun := by
    refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  map_zero_left q := by
    refine Prod.ext rfl (Subtype.ext ?_)
    simp
  map_one_left q := by
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [segShift]

/-- `Ȟⁿ(C × [-1, 1], C × {1}; M) = 0`. -/
theorem subsingleton_cohomology_segTop (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} (C × Seg) segTop M n) :=
  subsingleton_cohomology_of_homotopy segShiftHomotopy (fun _ => rfl) (fun t q hq => by
    change (1 - (t : ℝ)) * (q.2 : ℝ) + t = 1
    rw [show (q.2 : ℝ) = 1 from hq]
    ring) .rel M n

/-- The vertical push stays in the disk. -/
theorem norm_diskPush_le {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {x : ℂ}
    (hx : ‖x‖ ≤ 1) : ‖diskPush s t x‖ ≤ 1 := by
  have hn := norm_sq_eq x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have ha : 0 ≤ 1 - x.re ^ 2 := by nlinarith [sq_nonneg x.im]
  set q := √(1 - x.re ^ 2)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = 1 - x.re ^ 2 := Real.sq_sqrt ha
  have hyq : |x.im| ≤ q := Real.abs_le_sqrt (by nlinarith)
  have hsq : |s * q| = q := by
    rcases hs with rfl | rfl <;> simp [abs_of_nonneg hq0]
  have him : |(diskPush s t x).im| ≤ q := by
    rw [diskPush_im]
    calc |(1 - t) * x.im + t * (s * q)| ≤ |(1 - t) * x.im| + |t * (s * q)| := abs_add_le _ _
      _ = (1 - t) * |x.im| + t * q := by
          rw [abs_mul, abs_mul, hsq, abs_of_nonneg (by linarith), abs_of_nonneg ht₀]
      _ ≤ (1 - t) * q + t * q := by nlinarith
      _ = q := by ring
  have h2 : ‖diskPush s t x‖ ^ 2 ≤ 1 := by
    rw [norm_sq_eq, diskPush_re]
    nlinarith [sq_abs (diskPush s t x).im, abs_nonneg (diskPush s t x).im]
  nlinarith [norm_nonneg (diskPush s t x)]

/-- The push of `C × D²` to the lower half circle. -/
def diskLowPush : C((C × Disk), (C × Disk)) where
  toFun p := (p.1, ⟨diskPush (-1) 1 p.2, mem_closedBall_zero_iff.2
    (norm_diskPush_le (Or.inr rfl) zero_le_one le_rfl (norm_le_one_of_mem_disk p.2))⟩)
  continuous_toFun := continuous_fst.prodMk (Continuous.subtype_mk ((continuous_diskPush (-1)).comp
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))) _)

/-- The homotopy pushing `C × D²` vertically to the lower half circle. -/
def diskLowHomotopy : (ContinuousMap.id (C × Disk)).Homotopy diskLowPush where
  toFun q := (q.2.1, ⟨diskPush (-1) q.1 q.2.2, mem_closedBall_zero_iff.2
    (norm_diskPush_le (Or.inr rfl) q.1.2.1 q.1.2.2 (norm_le_one_of_mem_disk q.2.2))⟩)
  continuous_toFun := (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk
    ((continuous_diskPush (-1)).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))) _)
  map_zero_left _ := Prod.ext rfl (Subtype.ext (diskPush_zero _ _))
  map_one_left _ := rfl

/-- `Ȟⁿ(C × D², C × S¹₋; M) = 0`. -/
theorem subsingleton_cohomology_diskLow (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} (C × Disk) diskLow M n) := by
  refine subsingleton_cohomology_of_homotopy (B := diskLow) diskLowHomotopy
    (fun p => (⟨?_, ?_⟩ : _ ∧ _)) (fun t p hp => ?_) .rel M n
  · exact norm_diskPush_one (Or.inr rfl) (norm_le_one_of_mem_disk p.2)
  · change (diskPush (-1) 1 (p.2 : ℂ)).im ≤ 0
    rw [diskPush_im]
    nlinarith [Real.sqrt_nonneg (1 - (p.2 : ℂ).re ^ 2)]
  · have h := diskPush_eq_self (s := -1) (t := t) (Or.inr rfl) hp.1 (by linarith [hp.2])
    change (‖diskPush (-1) t (p.2 : ℂ)‖ = 1 ∧ (diskPush (-1) t (p.2 : ℂ)).im ≤ 0)
    rw [h]
    exact hp

end Vanishing

section Maps

variable {R : Type v} [CommRing R] (C : Type u) [TopologicalSpace C]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- `i^*` and the maps of spaces, for the groups of a space relative to a set. -/
theorem cohomologyInMap_cohomologyToIn' {Y Y' : Type u} [TopologicalSpace Y]
    [TopologicalSpace Y'] {k : Y' → Y} (hk : Continuous k) {B : Set Y} {B' : Set Y'}
    (hA : univ ⊆ k ⁻¹' univ) (hB : B' ⊆ k ⁻¹' B) (w : cohomology PUnit.{1} Y B M n) :
    (cohomologyInMap .rel M n hk (punit_equivariant _) (subset_univ B') (subset_univ B) hA
        hB).hom ((cohomologyToIn PUnit.{1} .rel (subset_univ B) M n).hom w) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ B') M n).hom
        ((cohomologyMap .rel M n hk (punit_equivariant _) hB).hom w) := by
  have e := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := n) hk
    (punit_equivariant _) (hBA := subset_univ B') (hBA' := subset_univ B) hA hB
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) w).symm

/-- The restriction to the bottom, `Ȟⁿ_{C × [-1, 1]}(C × {±1}, C × {1}; M) → Ȟⁿ_C(C, ∅; M)`. -/
abbrev segBotMap :
    cohomologyIn PUnit.{1} (C × Seg) (segTop_subset_segEnds (C := C)) M n ⟶
      cohomologyIn PUnit.{1} C (subset_univ (∅ : Set C)) M n :=
  cohomologyInMap .rel M n continuous_segBot (punit_equivariant _) (subset_univ ∅)
    segTop_subset_segEnds (fun c _ => range_segBot_subset ⟨c, rfl⟩) segBot_preimage_segTop.ge

/-- The restriction to the upper half circle,
`Ȟⁿ_{C × D²}(C × S¹, C × S¹₋; M) → Ȟⁿ_{C × [-1, 1]}(C × [-1, 1], C × {±1}; M)`. -/
abbrev segArcMap :
    cohomologyIn PUnit.{1} (C × Disk) (diskLow_subset_diskCircle (C := C)) M n ⟶
      cohomologyIn PUnit.{1} (C × Seg) (subset_univ (segEnds (C := C))) M n :=
  cohomologyInMap .rel M n continuous_segArc (punit_equivariant _) (subset_univ segEnds)
    diskLow_subset_diskCircle (fun p _ => range_segArc_subset ⟨p, rfl⟩)
    segArc_preimage_diskLow.ge

variable [ParacompactSpace C] [T2Space C]

theorem bijective_segBotMap : Function.Bijective (segBotMap C M n).hom :=
  bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M n isClosedEmbedding_segBot
    isClosed_segTop segTop_subset_segEnds range_segBot_subset segEnds_subset
    segBot_preimage_segTop

theorem bijective_segArcMap : Function.Bijective (segArcMap C M n).hom :=
  bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M n isClosedEmbedding_segArc
    isClosed_diskLow diskLow_subset_diskCircle range_segArc_subset diskCircle_subset
    segArc_preimage_diskLow

theorem bijective_segTopConnecting :
    Function.Bijective (cohomologyInConnecting PUnit.{1} .rel
      (segTop_subset_segEnds (C := C)) M n).hom :=
  bijective_cohomologyInConnecting M _ (subsingleton_cohomology_segTop M) n

theorem bijective_diskLowConnecting :
    Function.Bijective (cohomologyInConnecting PUnit.{1} .rel
      (diskLow_subset_diskCircle (C := C)) M n).hom :=
  bijective_cohomologyInConnecting M _ (subsingleton_cohomology_diskLow M) n

end Maps

section Classes

variable (R : Type v) [CommRing R]

/-- The class of `(PUnit × [-1, 1]; {±1}, {1})` restricting to `1` on the bottom. -/
def segClass : cohomologyIn PUnit.{1} (PUnit.{u + 1} × Seg) (segTop_subset_segEnds)
    (Smith.fieldCoeff.{v, u} R) 0 :=
  (LinearEquiv.ofBijective _ (bijective_segBotMap PUnit.{u + 1} (Smith.fieldCoeff.{v, u} R) 0)).symm
    ((cohomologyToIn PUnit.{1} .rel (subset_univ ∅) _ 0).hom (one PUnit.{1} PUnit.{u + 1} R))

/-- The class of `(PUnit × D²; S¹, S¹₋)` restricting on the upper half circle to the connecting
image of `Cech.segClass`. -/
def diskClassIn : cohomologyIn PUnit.{1} (PUnit.{u + 1} × Disk) (diskLow_subset_diskCircle)
    (Smith.fieldCoeff.{v, u} R) (0 + 1) :=
  (LinearEquiv.ofBijective _
    (bijective_segArcMap PUnit.{u + 1} (Smith.fieldCoeff.{v, u} R) (0 + 1))).symm
    ((cohomologyToIn PUnit.{1} .rel (subset_univ segEnds) _ (0 + 1)).hom
      ((cohomologyInConnecting PUnit.{1} .rel segTop_subset_segEnds _ 0).hom (segClass R)))

/-- **The Thom class of the disk** `V ∈ Ȟ²(PUnit × D², PUnit × S¹; R)`. -/
def diskClass :
    cohomology PUnit.{1} (PUnit.{u + 1} × Disk) diskCircle (Smith.fieldCoeff.{v, u} R) 2 :=
  (cohomologyInConnecting PUnit.{1} .rel diskLow_subset_diskCircle _ (0 + 1)).hom (diskClassIn R)

variable (C : Type u) [TopologicalSpace C]

/-- The projection `C × Y → PUnit × Y`. -/
abbrev pointMap (Y : Type*) : C × Y → PUnit.{u + 1} × Y :=
  Prod.map (fun _ => PUnit.unit) id

theorem continuous_pointMap (Y : Type*) [TopologicalSpace Y] : Continuous (pointMap C Y) :=
  continuous_const.prodMap continuous_id

omit [TopologicalSpace C] in
theorem diskCircle_subset_preimage {C' : Type u} (f : C' → C) :
    diskCircle ⊆ Prod.map f (id : Disk → Disk) ⁻¹' diskCircle := fun _ h => h

/-- **The Thom class of the product disk bundle**
`U_C = pr₂^* V ∈ Ȟ²(C × D², C × S¹; R)`. -/
def diskThomClass : cohomology PUnit.{1} (C × Disk) diskCircle (Smith.fieldCoeff.{v, u} R) 2 :=
  (cohomologyMap .rel _ 2 (continuous_pointMap C Disk) (punit_equivariant _)
    (diskCircle_subset_preimage PUnit.{u + 1} _)).hom (diskClass R)

/-- **Naturality of the Thom class**: `(f × id)^* U_C = U_{C'}`. -/
theorem cohomologyMap_diskThomClass {C' : Type u} [TopologicalSpace C'] {f : C' → C}
    (hf : Continuous f) :
    (cohomologyMap .rel _ 2 (hf.prodMap continuous_id) (punit_equivariant _)
      (diskCircle_subset_preimage C f)).hom (diskThomClass R C) =
      diskThomClass R C' := by
  have e := cohomologyMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := Smith.fieldCoeff.{v, u} R)
    (n := 2) (f := Prod.map f id) (g := pointMap C Disk) (h := pointMap C' Disk)
    (hf.prodMap continuous_id) (punit_equivariant _) (continuous_pointMap C Disk)
    (punit_equivariant _) (continuous_pointMap C' Disk) (punit_equivariant _) (fun _ => rfl)
    (diskCircle_subset_preimage C f) (diskCircle_subset_preimage PUnit.{u + 1} _)
    (diskCircle_subset_preimage PUnit.{u + 1} _)
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (diskClass R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this.symm

end Classes

section Local

variable (R : Type v) [CommRing R] (C : Type u) [TopologicalSpace C]

/-- The pullback of `Cech.segClass` to `(C × [-1, 1]; C × {±1}, C × {1})`. -/
def segClassC : cohomologyIn PUnit.{1} (C × Seg) (segTop_subset_segEnds (C := C))
    (Smith.fieldCoeff.{v, u} R) 0 :=
  (cohomologyInMap .rel _ 0 (continuous_pointMap C Seg) (punit_equivariant _)
    segTop_subset_segEnds segTop_subset_segEnds (fun _ h => h) (fun _ h => h)).hom (segClass R)

/-- The pullback of `Cech.diskClassIn` to `(C × D²; C × S¹, C × S¹₋)`. -/
def diskClassInC : cohomologyIn PUnit.{1} (C × Disk) (diskLow_subset_diskCircle (C := C))
    (Smith.fieldCoeff.{v, u} R) (0 + 1) :=
  (cohomologyInMap .rel _ (0 + 1) (continuous_pointMap C Disk) (punit_equivariant _)
    diskLow_subset_diskCircle diskLow_subset_diskCircle (diskCircle_subset_preimage _ _)
    (fun _ h => h)).hom (diskClassIn R)

theorem segBotMap_segClassC :
    (segBotMap C (Smith.fieldCoeff.{v, u} R) 0).hom (segClassC R C) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ ∅) _ 0).hom (one PUnit.{1} C R) := by
  have e₁ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := 0) (f := segBot (C := C)) (g := pointMap C Seg)
    (h := fun _ => segBot (C := PUnit.{u + 1}) PUnit.unit) continuous_segBot
    (punit_equivariant _) (continuous_pointMap C Seg) (punit_equivariant _) continuous_const
    (punit_equivariant (fun _ : C => segBot (C := PUnit.{u + 1}) PUnit.unit)) (fun _ => rfl)
    (subset_univ (∅ : Set C)) segTop_subset_segEnds
    segTop_subset_segEnds (fun c _ => range_segBot_subset ⟨c, rfl⟩) segBot_preimage_segTop.ge
    (fun _ h => h) (fun _ h => h) (fun _ _ => range_segBot_subset ⟨PUnit.unit, rfl⟩)
    (empty_subset _)
  have e₂ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := 0) (f := fun _ : C => PUnit.unit.{u + 1})
    (g := segBot (C := PUnit.{u + 1})) (h := fun _ => segBot (C := PUnit.{u + 1}) PUnit.unit)
    continuous_const (punit_equivariant (fun _ : C => PUnit.unit.{u + 1})) continuous_segBot
    (punit_equivariant _) continuous_const
    (punit_equivariant (fun _ : C => segBot (C := PUnit.{u + 1}) PUnit.unit))
    (fun _ => rfl) (subset_univ (∅ : Set C))
    (subset_univ (∅ : Set PUnit.{u + 1})) segTop_subset_segEnds (fun _ _ => trivial)
    (empty_subset _) (fun c _ => range_segBot_subset ⟨c, rfl⟩) segBot_preimage_segTop.ge
    (fun _ _ => range_segBot_subset ⟨PUnit.unit, rfl⟩) (empty_subset _)
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e₁.symm.trans e₂)) (segClass R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
  refine h₁.trans ?_
  have hs : (segBotMap PUnit.{u + 1} (Smith.fieldCoeff.{v, u} R) 0).hom (segClass R) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ ∅) _ 0).hom (one PUnit.{1} PUnit.{u + 1} R) :=
    (LinearEquiv.ofBijective _ _).apply_symm_apply _
  refine (congrArg _ hs).trans ?_
  exact (cohomologyInMap_cohomologyToIn' _ 0 (continuous_const (y := PUnit.unit.{u + 1}))
    (fun _ _ => trivial)
    (empty_subset _) _).trans (congrArg _ (cohomologyMap_one continuous_const))

theorem segArcMap_diskClassInC :
    (segArcMap C (Smith.fieldCoeff.{v, u} R) (0 + 1)).hom (diskClassInC R C) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ segEnds) _ (0 + 1)).hom
        ((cohomologyInConnecting PUnit.{1} .rel segTop_subset_segEnds _ 0).hom
          (segClassC R C)) := by
  have e₁ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := 0 + 1) (f := segArc (C := C))
    (g := pointMap C Disk) (h := fun p => segArc (pointMap C Seg p)) continuous_segArc
    (punit_equivariant _) (continuous_pointMap C Disk) (punit_equivariant _)
    (continuous_segArc.comp (continuous_pointMap C Seg))
    (punit_equivariant (fun p => segArc (pointMap C Seg p))) (fun _ => rfl)
    (subset_univ (segEnds (C := C))) diskLow_subset_diskCircle diskLow_subset_diskCircle
    (fun p _ => range_segArc_subset ⟨p, rfl⟩) segArc_preimage_diskLow.ge
    (diskCircle_subset_preimage _ _) (fun _ h => h)
    (fun p _ => range_segArc_subset ⟨pointMap C Seg p, rfl⟩)
    (fun p hp => segArc_preimage_diskLow.ge (show pointMap C Seg p ∈ segEnds from hp))
  have e₂ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := 0 + 1) (f := pointMap C Seg)
    (g := segArc (C := PUnit.{u + 1})) (h := fun p => segArc (pointMap C Seg p))
    (continuous_pointMap C Seg) (punit_equivariant _) continuous_segArc (punit_equivariant _)
    (continuous_segArc.comp (continuous_pointMap C Seg))
    (punit_equivariant (fun p => segArc (pointMap C Seg p))) (fun _ => rfl)
    (subset_univ (segEnds (C := C))) (subset_univ (segEnds (C := PUnit.{u + 1})))
    diskLow_subset_diskCircle (fun _ _ => trivial) (fun _ h => h)
    (fun p _ => range_segArc_subset ⟨p, rfl⟩) segArc_preimage_diskLow.ge
    (fun p _ => range_segArc_subset ⟨pointMap C Seg p, rfl⟩)
    (fun p hp => segArc_preimage_diskLow.ge (show pointMap C Seg p ∈ segEnds from hp))
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e₁.symm.trans e₂))
    (diskClassIn R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
  refine h₁.trans ?_
  have hs : (segArcMap PUnit.{u + 1} (Smith.fieldCoeff.{v, u} R) (0 + 1)).hom (diskClassIn R) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ segEnds) _ (0 + 1)).hom
        ((cohomologyInConnecting PUnit.{1} .rel segTop_subset_segEnds _ 0).hom (segClass R)) :=
    (LinearEquiv.ofBijective _ _).apply_symm_apply _
  refine (congrArg _ hs).trans ?_
  refine (cohomologyInMap_cohomologyToIn' _ (0 + 1) (continuous_pointMap C Seg)
    (fun _ _ => trivial) (fun _ h => h) _).trans (congrArg _ ?_)
  have e₃ := cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := 0) (continuous_pointMap C Seg) (punit_equivariant _)
    (hBA := segTop_subset_segEnds (C := C)) (hBA' := segTop_subset_segEnds (C := PUnit.{u + 1}))
    (fun _ h => h) (fun _ h => h)
  have h₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e₃) (segClass R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₃
  exact h₃.symm

theorem diskThomClass_eq :
    diskThomClass R C = (cohomologyInConnecting PUnit.{1} .rel diskLow_subset_diskCircle _
      (0 + 1)).hom (diskClassInC R C) := by
  have e := cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (k := .rel)
    (M := Smith.fieldCoeff.{v, u} R) (n := 0 + 1) (continuous_pointMap C Disk)
    (punit_equivariant _) (hBA := diskLow_subset_diskCircle (C := C))
    (hBA' := diskLow_subset_diskCircle (C := PUnit.{u + 1})) (diskCircle_subset_preimage _ _)
    (fun _ h => h)
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (diskClassIn R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

end Local

section Composites

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- `j^* : Ȟⁿ(X, A; M) → Ȟⁿ(X, B; M)` is bijective for `A = B`. -/
theorem bijective_cohomologyMapOfSubset_of_eq {X : Type u} [TopologicalSpace X] {A B : Set X}
    (hBA : B ⊆ A) (h : A = B) :
    Function.Bijective (cohomologyMapOfSubset PUnit.{1} .rel hBA M n).hom := by
  subst h
  rw [cohomologyMapOfSubset_refl, ModuleCat.hom_id]
  exact Function.bijective_id

/-- `f^* g^* = h^*` for `g ∘ f = h`, on elements. -/
theorem cohomologyMap_cohomologyMap_apply {X Y Z : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X} {A' : Set Y} {A'' : Set Z}
    {f : X → Y} {g : Y → Z} {h : X → Z} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hgf : ∀ x, g (f x) = h x) (hAB : A ⊆ f ⁻¹' A') (hBC : A' ⊆ g ⁻¹' A'')
    (hAC : A ⊆ h ⁻¹' A'') (a : cohomology PUnit.{1} Z A'' M n) :
    (cohomologyMap .rel M n hf (punit_equivariant f) hAB).hom
        ((cohomologyMap .rel M n hg (punit_equivariant g) hBC).hom a) =
      (cohomologyMap .rel M n hh (punit_equivariant h) hAC).hom a := by
  have e := cohomologyMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n) hf
    (punit_equivariant f) hg (punit_equivariant g) hh (punit_equivariant h) hgf hAB hBC hAC
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this.symm

end Composites

section Absolute

variable (R : Type v) [CommRing R] (C : Type u) [TopologicalSpace C] (M : ModuleCat.{max u v} R)
  (n : ℕ)

/-- The pullback `pr^* : Ȟⁿ(C; M) → Ȟⁿ(C × Y, pr⁻¹ ∅; M)`. -/
abbrev fstMap (Y : Type) [TopologicalSpace Y] :
    cohomology PUnit.{1} C ∅ M n ⟶ cohomology PUnit.{1} (C × Y) (Prod.fst ⁻¹' (∅ : Set C)) M n :=
  cohomologyMap .rel M n continuous_fst (punit_equivariant _) subset_rfl

/-- The product with `Cech.segClassC`,
`Ȟⁿ(C; M) → Ȟⁿ_{C × [-1, 1]}(C × {±1}, C × {1}; M)`, `a ↦ s_C ∪ pr^*a`. -/
def segThomIn : cohomology PUnit.{1} C ∅ M n →ₗ[R]
    cohomologyIn PUnit.{1} (C × Seg) (segTop_subset_segEnds (C := C)) M n :=
  (cupIn (Smith.smulPairing R M)
    (subset_union_left : segTop ⊆ segTop ∪ Prod.fst ⁻¹' (∅ : Set C)) segTop_subset_segEnds
    segTop_subset_segEnds subset_rfl (zero_add n) (segClassC R C)).comp (fstMap R C M n Seg).hom

/-- The product with `Cech.diskClassInC`,
`Ȟⁿ(C; M) → Ȟⁿ⁺¹_{C × D²}(C × S¹, C × S¹₋; M)`, `a ↦ d_C ∪ pr^*a`. -/
def diskThomIn : cohomology PUnit.{1} C ∅ M n →ₗ[R]
    cohomologyIn PUnit.{1} (C × Disk) (diskLow_subset_diskCircle (C := C)) M (n + 1) :=
  (cupIn (Smith.smulPairing R M)
    (subset_union_left : diskLow ⊆ diskLow ∪ Prod.fst ⁻¹' (∅ : Set C))
    diskLow_subset_diskCircle diskLow_subset_diskCircle subset_rfl (Nat.add_comm (0 + 1) n)
    (diskClassInC R C)).comp (fstMap R C M n Disk).hom

omit [TopologicalSpace C] in
theorem fst_preimage_subset_segArc :
    (Prod.fst ⁻¹' (∅ : Set C) : Set (C × Seg)) ⊆ segArc ⁻¹' (Prod.fst ⁻¹' ∅) := fun _ h => h

theorem segBotMap_segThomIn (a : cohomology PUnit.{1} C ∅ M n) :
    (segBotMap C M n).hom (segThomIn R C M n a) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ ∅) M n).hom a := by
  have h₁ := cohomologyInMap_cupIn (Smith.smulPairing R M) continuous_segBot
    (punit_equivariant _) (subset_union_left : segTop ⊆ segTop ∪ Prod.fst ⁻¹' (∅ : Set C))
    (subset_union_right : (∅ : Set C) ⊆ ∅ ∪ ∅) segTop_subset_segEnds segTop_subset_segEnds
    subset_rfl (subset_univ ∅) (subset_univ ∅) subset_rfl
    (fun c _ => range_segBot_subset ⟨c, rfl⟩) segBot_preimage_segTop.ge (empty_subset _)
    (fun c _ => range_segBot_subset ⟨c, rfl⟩) segBot_preimage_segTop.ge (zero_add n)
    (segClassC R C) ((fstMap R C M n Seg).hom a)
  refine h₁.trans ?_
  rw [segBotMap_segClassC]
  refine (cohomologyToIn_cup (Smith.smulPairing R M) (subset_union_right : (∅ : Set C) ⊆ ∅ ∪ ∅)
    (subset_univ ∅) (subset_univ ∅) subset_rfl (zero_add n) _ _).symm.trans (congrArg _ ?_)
  refine (one_cup _).trans ?_
  refine (cohomologyMap_cohomologyMap_apply M n continuous_segBot continuous_fst continuous_id
    (fun _ => rfl) _ _ (empty_subset _) a).trans ?_
  rw [cohomologyMap_id, ModuleCat.hom_id, LinearMap.id_apply]

theorem segArcMap_diskThomIn (a : cohomology PUnit.{1} C ∅ M n) :
    (segArcMap C M (n + 1)).hom (diskThomIn R C M n a) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ segEnds) M (n + 1)).hom
        ((cohomologyInConnecting PUnit.{1} .rel segTop_subset_segEnds M n).hom
          (segThomIn R C M n a)) := by
  have h₁ := cohomologyInMap_cupIn (Smith.smulPairing R M) continuous_segArc
    (punit_equivariant _) (subset_union_left : diskLow ⊆ diskLow ∪ Prod.fst ⁻¹' (∅ : Set C))
    (subset_union_left : segEnds ⊆ segEnds ∪ Prod.fst ⁻¹' (∅ : Set C))
    diskLow_subset_diskCircle diskLow_subset_diskCircle subset_rfl (subset_univ segEnds)
    (subset_univ segEnds) subset_rfl (fun p _ => range_segArc_subset ⟨p, rfl⟩)
    segArc_preimage_diskLow.ge (fst_preimage_subset_segArc C)
    (fun p _ => range_segArc_subset ⟨p, rfl⟩)
    segArc_preimage_diskLow.ge (Nat.add_comm (0 + 1) n) (diskClassInC R C)
    ((fstMap R C M n Disk).hom a)
  refine h₁.trans ?_
  rw [segArcMap_diskClassInC, cohomologyMap_cohomologyMap_apply M n continuous_segArc
    continuous_fst continuous_fst (fun _ => rfl) (fst_preimage_subset_segArc C) _ subset_rfl a]
  refine (cohomologyToIn_cup (Smith.smulPairing R M)
    (subset_union_left : segEnds ⊆ segEnds ∪ Prod.fst ⁻¹' (∅ : Set C)) (subset_univ segEnds)
    (subset_univ segEnds) subset_rfl (Nat.add_comm (0 + 1) n) _ _).symm.trans (congrArg _ ?_)
  exact (cohomologyInConnecting_cupIn (Smith.smulPairing R M) _ _ _ _ (zero_add n)
    (Nat.add_comm (0 + 1) n) _ _).symm

theorem cohomologyMapOfSubset_thomMap (a : cohomology PUnit.{1} C ∅ M n) :
    (cohomologyMapOfSubset PUnit.{1} .rel
      (subset_union_left : diskCircle ⊆ diskCircle ∪ Prod.fst ⁻¹' (∅ : Set C)) M (n + 2)).hom
        (thomMap continuous_fst (diskThomClass R C) M ∅ n a) =
      (cohomologyInConnecting PUnit.{1} .rel diskLow_subset_diskCircle M (n + 1)).hom
        (diskThomIn R C M n a) := by
  rw [thomMap_apply, cohomologyMapOfSubset_cup (G := PUnit.{1}) (Smith.smulPairing R M) _
    (subset_union_left : diskCircle ⊆ diskCircle ∪ Prod.fst ⁻¹' (∅ : Set C)) (subset_refl _)
    (subset_refl _), cohomologyMapOfSubset_refl, cohomologyMapOfSubset_refl, ModuleCat.hom_id,
    ModuleCat.hom_id, LinearMap.id_apply, LinearMap.id_apply, diskThomClass_eq]
  exact (cohomologyInConnecting_cupIn (Smith.smulPairing R M) _ _ _ _ _
    (Nat.add_comm (0 + 1 + 1) n) _ _).symm

omit [TopologicalSpace C] in
theorem diskCircle_union_empty :
    diskCircle ∪ Prod.fst ⁻¹' (∅ : Set C) = (diskCircle : Set (C × Disk)) := by
  rw [preimage_empty, union_empty]

variable [ParacompactSpace C] [T2Space C]

theorem bijective_segThomIn : Function.Bijective (segThomIn R C M n) := by
  refine ((Function.Bijective.of_comp_iff' (bijective_segBotMap C M n) _).1 ?_)
  have hc : (segBotMap C M n).hom ∘ segThomIn R C M n =
      (cohomologyToIn PUnit.{1} .rel (subset_univ ∅) M n).hom :=
    funext (segBotMap_segThomIn R C M n)
  rw [hc]
  exact (ConcreteCategory.isIso_iff_bijective _).1 (isIso_cohomologyToIn_univ PUnit.{1} .rel M n _)

theorem bijective_diskThomIn : Function.Bijective (diskThomIn R C M n) := by
  refine ((Function.Bijective.of_comp_iff' (bijective_segArcMap C M (n + 1)) _).1 ?_)
  have hc : (segArcMap C M (n + 1)).hom ∘ diskThomIn R C M n =
      (cohomologyToIn PUnit.{1} .rel (subset_univ segEnds) M (n + 1)).hom ∘
        (cohomologyInConnecting PUnit.{1} .rel segTop_subset_segEnds M n).hom ∘
          segThomIn R C M n :=
    funext (segArcMap_diskThomIn R C M n)
  rw [hc]
  exact ((ConcreteCategory.isIso_iff_bijective _).1
    (isIso_cohomologyToIn_univ PUnit.{1} .rel M (n + 1) _)).comp
    ((bijective_segTopConnecting C M n).comp (bijective_segThomIn R C M n))

theorem bijective_thomMap_diskThomClass :
    Function.Bijective (thomMap continuous_fst (diskThomClass R C) M ∅ n) := by
  refine ((Function.Bijective.of_comp_iff' (bijective_cohomologyMapOfSubset_of_eq M (n + 2)
    (subset_union_left : diskCircle ⊆ diskCircle ∪ Prod.fst ⁻¹' (∅ : Set C))
    (diskCircle_union_empty C)) _).1 ?_)
  have hc : (cohomologyMapOfSubset PUnit.{1} .rel
      (subset_union_left : diskCircle ⊆ diskCircle ∪ Prod.fst ⁻¹' (∅ : Set C)) M (n + 2)).hom ∘
        thomMap continuous_fst (diskThomClass R C) M ∅ n =
      (cohomologyInConnecting PUnit.{1} .rel diskLow_subset_diskCircle M (n + 1)).hom ∘
        diskThomIn R C M n :=
    funext (cohomologyMapOfSubset_thomMap R C M n)
  rw [hc]
  exact (bijective_diskLowConnecting C M (n + 1)).comp (bijective_diskThomIn R C M n)

end Absolute

section Relative

variable (R : Type v) [CommRing R] (C : Type u) [TopologicalSpace C] [ParacompactSpace C]
  [T2Space C]

/-- The Thom property of `U_C` relative to `∅`. -/
theorem isThom_diskThomClass_empty : IsThom continuous_fst (diskThomClass R C) (∅ : Set C) := by
  intro M
  have hj := fun n => bijective_cohomologyMapOfSubset_of_eq M n
    (subset_union_left : diskCircle ⊆ diskCircle ∪ Prod.fst ⁻¹' (∅ : Set C))
    (diskCircle_union_empty C)
  have := subsingleton_cohomology_disk_zero (C := C) isClosed_empty M
  have := subsingleton_cohomology_disk_one (C := C) isClosed_empty M
  exact ⟨fun i => bijective_thomMap_diskThomClass R C M i, (hj 0).1.subsingleton, (hj
    1).1.subsingleton⟩

/-- **The Thom isomorphism of the product disk bundle**: for every closed `K ⊆ C` and every
`R`-module `M` the maps `a ↦ U_C ∪ pr^*a`, `Ȟⁱ(C, K; M) → Ȟⁱ⁺²(C × D², C × S¹ ∪ K × D²; M)`,
are bijective, and `Ȟ⁰` and `Ȟ¹` of `(C × D², C × S¹ ∪ K × D²)` vanish (Bredon,
*Introduction to Compact Transformation Groups*, p. 161). -/
theorem isThom_diskThomClass {K : Set C} (hK : IsClosed K) :
    IsThom continuous_fst (diskThomClass R C) K := by
  have : ParacompactSpace K := hK.isClosedEmbedding_subtypeVal.paracompactSpace
  refine IsThom.of_isThomIn_right (hp := continuous_fst) (hS := isClosed_diskCircle)
    (u := diskThomClass R C) (hK₁ := hK) (hK₂ := isClosed_empty) (hK := empty_subset K)
    (isThom_diskThomClass_empty R C) ?_
  exact IsThomIn.of_isThom (hp := continuous_fst) (hS := isClosed_diskCircle)
    (u := diskThomClass R C) (hK₁ := hK) (hK₂ := isClosed_empty) (hK := empty_subset K)
    (isThom_diskThomClass_empty R K) hK.isClosedEmbedding_subtypeVal
    (hK.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id) (fun _ => rfl)
    Subtype.range_coe.subset (fun x hx => Or.inl ⟨⟨x, hx⟩, rfl⟩) (preimage_empty)
    (by rw [range_prodMap, range_id, prod_univ]) rfl
    (cohomologyMap_diskThomClass R C continuous_subtype_val)

end Relative

end TopComb.Cech
