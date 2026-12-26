module

public import TopComb.MomentAngleRing.Multigrading
public import TopComb.MomentAngleRing.OpenCover

/-!
# The cover of a real coordinate complement by half spaces

Let `K` be a simplicial complex on a finite set `ι` and let `l i` be continuous linear functionals
on real normed spaces `X i`, with points `a i` such that `l i (a i) = 1`. Let `P` be the polyhedral
product of the pairs `(X i, {l i ≠ 0})`: for `X i = ℝ` this is the complement of the real coordinate
subspaces that belong to the nonfaces of `K`. The open subsets `{x ∈ P | l i (x i) > 0}` are
retracts of `P` up to homotopy, by the maps that replace a coordinate by the base point. Hence:

* `TopComb.MomentAngleRing.surjective_and_ker_signCover`: the restriction from `P` to the union `F`
  of these subsets is surjective in cohomology, and its kernel consists of the classes that vanish
  if any coordinate is replaced by the base point.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PolyhedralProducts

namespace TopComb.MomentAngleRing

variable {ι : Type} [DecidableEq ι] {X : ι → Type}

section Retract

variable [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {a : ∀ i, X i}
  {B T : Set (∀ i, X i)}

/-- If `T` is closed under moving the coordinate `i` to the base point along a segment, then the map
that replaces the coordinate `i` is homotopic to the identity. -/
theorem homotopic_resetOn_id (hT : ResetClosed a T) {i : ι} (h : ∀ x ∈ T, ∀ t : unitInterval,
    Function.update x i ((1 - (t : ℝ)) • x i + (t : ℝ) • a i) ∈ T) :
    (ContinuousMap.id T).Homotopic (resetOn hT {i}) := by
  refine ⟨⟨⟨fun p => ⟨Function.update p.2.1 i ((1 - (p.1 : ℝ)) • p.2.1 i + (p.1 : ℝ) • a i),
    h _ p.2.2 p.1⟩, ?_⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
  · refine Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).update i ?_) _
    have h₁ : Continuous fun p : unitInterval × T => p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have h₂ : Continuous fun p : unitInterval × T => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h₂).smul h₁).add (h₂.smul continuous_const)
  · change Function.update x.1 i _ = x.1
    simp
  · change Function.update x.1 i _ = Finset.piecewise {i} a x.1
    rw [Finset.piecewise_singleton]
    simp

variable (R : Type) [CommRing R]

omit [∀ i, NormedSpace ℝ (X i)] in
/-- If replacing the coordinate `i` by the base point maps `B` to a subset `T`, and is homotopic to
the identity on `T`, then the restriction from `B` to `T` is surjective in cohomology, and its
kernel is the kernel of the endomorphism for the coordinate `i`. -/
theorem surjective_and_ker_of_retract (hB : ResetClosed a B) (hT : ResetClosed a T) (hTB : T ⊆ B)
    {i : ι} (hi : ∀ x ∈ B, Function.update x i (a i) ∈ T)
    (h : (ContinuousMap.id T).Homotopic (resetOn hT {i})) :
    Function.Surjective (ringPull R (ContinuousMap.inclusion hTB)) ∧
      ∀ z, ringPull R (ContinuousMap.inclusion hTB) z = 0 ↔
        ringPull R (resetOn hB {i}) z = 0 := by
  let r : C(B, T) := ⟨fun x => ⟨Function.update x.1 i (a i), hi x.1 x.2⟩,
    (continuous_subtype_val.update i continuous_const).subtype_mk _⟩
  have h₁ : (ContinuousMap.inclusion hTB).comp r = resetOn hB {i} :=
    ContinuousMap.ext fun x => Subtype.ext (Finset.piecewise_singleton a x.1 i).symm
  have h₂ : r.comp (ContinuousMap.inclusion hTB) = resetOn hT {i} :=
    ContinuousMap.ext fun x => Subtype.ext (Finset.piecewise_singleton a x.1 i).symm
  have h₃ (z : CohomologyRing R (TopCat.of T)) :
      ringPull R (ContinuousMap.inclusion hTB) (ringPull R r z) = z := by
    rw [← ringPull_comp, h₂, ← ringPull_homotopic R h, ringPull_id]
  refine ⟨fun z => ⟨_, h₃ z⟩, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rw [← h₁, ringPull_comp, hz, map_zero]
  · rw [← h₃ (ringPull R (ContinuousMap.inclusion hTB) z), ← ringPull_comp R _ r, h₁, hz, map_zero]

end Retract

variable [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

/-- The polyhedral product of the pairs `(X i, {l i ≠ 0})`. -/
def signProduct (K : PreAbstractSimplicialComplex ι) (l : ∀ i, X i →L[ℝ] ℝ) : Set (∀ i, X i) :=
  polyhedralProduct K fun i => {x | l i x ≠ 0}

/-- The points of `signProduct K l` with `l i (x i) > 0` for all `i ∈ I`. -/
def signPart (K : PreAbstractSimplicialComplex ι) (l : ∀ i, X i →L[ℝ] ℝ) (I : Finset ι) :
    Set (∀ i, X i) := {x | x ∈ signProduct K l ∧ ∀ i ∈ I, 0 < l i (x i)}

/-- The points of `signPart K l I` with `l j (x j) > 0` for some `j ∈ S`. -/
def signCover (K : PreAbstractSimplicialComplex ι) (l : ∀ i, X i →L[ℝ] ℝ) (I S : Finset ι) :
    Set (∀ i, X i) := {x | x ∈ signPart K l I ∧ ∃ j ∈ S, 0 < l j (x j)}

variable {K : PreAbstractSimplicialComplex ι} {l : ∀ i, X i →L[ℝ] ℝ} {a : ∀ i, X i}
  (ha : ∀ i, l i (a i) = 1) (I S : Finset ι)

section Sets

include ha

theorem resetClosed_signProduct : ResetClosed a (signProduct K l) :=
  resetClosed_polyhedralProduct K fun i => by simp [ha i]

theorem update_pos {x : ∀ i, X i} {i j : ι} (h : j = i ∨ 0 < l j (x j)) :
    0 < l j (Function.update x i (a i) j) := by
  rcases eq_or_ne j i with rfl | hne
  · rw [Function.update_self, ha]
    exact one_pos
  · rw [Function.update_of_ne hne]
    exact h.resolve_left hne

theorem resetClosed_signPart : ResetClosed a (signPart K l I) := fun x hx i =>
  ⟨resetClosed_signProduct ha x hx.1 i, fun j hj => update_pos ha (.inr (hx.2 j hj))⟩

theorem resetClosed_signCover : ResetClosed a (signCover K l I S) := fun x hx i => by
  obtain ⟨hx, j, hj, h⟩ := hx
  exact ⟨resetClosed_signPart ha I x hx i, j, hj, update_pos ha (.inr h)⟩

/-- On `signPart K l I` a coordinate `i ∈ I` can be moved to the base point along a segment. -/
theorem update_segment_mem_signPart {i : ι} (hi : i ∈ I) {x : ∀ i, X i}
    (hx : x ∈ signPart K l I) (t : unitInterval) :
    Function.update x i ((1 - (t : ℝ)) • x i + (t : ℝ) • a i) ∈ signPart K l I := by
  have h : 0 < l i ((1 - (t : ℝ)) • x i + (t : ℝ) • a i) := by
    rw [map_add, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul, mul_one]
    rcases t.2.1.eq_or_lt with h₀ | h₀
    · rw [← h₀]
      simpa using hx.2 i hi
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (hx.2 i hi).le) h₀
  have key (j : ι) (hj : 0 < l j (x j) ∨ l j (x j) ≠ 0) :
      (0 < l j (x j) → 0 < l j (Function.update x i
        ((1 - (t : ℝ)) • x i + (t : ℝ) • a i) j)) ∧ l j (Function.update x i
        ((1 - (t : ℝ)) • x i + (t : ℝ) • a i) j) ≠ 0 := by
    rcases eq_or_ne j i with rfl | hne
    · rw [Function.update_self]
      exact ⟨fun _ => h, h.ne'⟩
    · rw [Function.update_of_ne hne]
      exact ⟨id, hj.elim (fun h => h.ne') id⟩
  obtain ⟨⟨σ, hσ, h₁⟩, h₂⟩ := hx
  exact ⟨⟨σ, hσ, fun j hj => (key j (.inr (h₁ j hj))).2⟩,
    fun j hj => (key j (.inl (h₂ j hj))).1 (h₂ j hj)⟩

theorem homotopic_resetOn_signPart {i : ι} (hi : i ∈ I) :
    (ContinuousMap.id (signPart K l I)).Homotopic (resetOn (resetClosed_signPart ha I) {i}) :=
  homotopic_resetOn_id _ fun _ hx t => update_segment_mem_signPart ha I hi hx t

end Sets

omit [DecidableEq ι] in
theorem isOpen_signProduct [Finite ι] : IsOpen (signProduct K l) :=
  isOpen_polyhedralProduct fun i => isOpen_ne.preimage (l i).continuous

omit [DecidableEq ι] in
theorem isOpen_signPart [Finite ι] : IsOpen (signPart K l I) := by
  have : signPart K l I = signProduct K l ∩ ⋂ i ∈ I, {x | 0 < l i (x i)} := by
    ext x
    simp [signPart]
  rw [this]
  exact isOpen_signProduct.inter (isOpen_biInter_finset fun i _ =>
    isOpen_Ioi.preimage ((l i).continuous.comp (continuous_apply i)))

omit [DecidableEq ι] in
theorem isOpen_signCover [Finite ι] : IsOpen (signCover K l I S) := by
  have : signCover K l I S = signPart K l I ∩ ⋃ i ∈ S, {x | 0 < l i (x i)} := by
    ext x
    simp [signCover]
  rw [this]
  exact (isOpen_signPart I).inter (isOpen_biUnion fun i _ =>
    isOpen_Ioi.preimage ((l i).continuous.comp (continuous_apply i)))

omit [DecidableEq ι] in
theorem signCover_subset : signCover K l I S ⊆ signPart K l I := fun _ hx => hx.1

theorem signPart_insert_subset (i : ι) : signPart K l (insert i I) ⊆ signPart K l I :=
  fun _ hx => ⟨hx.1, fun j hj => hx.2 j (Finset.mem_insert_of_mem hj)⟩

variable (R : Type) [CommRing R]

omit [∀ i, NormedSpace ℝ (X i)] in
/-- The endomorphisms for the coordinates are compatible with restrictions. -/
theorem ringPull_inclusion_resetOn {B T : Set (∀ i, X i)} (hB : ResetClosed a B)
    (hT : ResetClosed a T) (hTB : T ⊆ B) (i : ι) (z : CohomologyRing R (TopCat.of B)) :
    ringPull R (ContinuousMap.inclusion hTB) (ringPull R (resetOn hB {i}) z) =
      ringPull R (resetOn hT {i}) (ringPull R (ContinuousMap.inclusion hTB) z) :=
  (ringPull_comp R (resetOn hB {i}) (ContinuousMap.inclusion hTB) z).symm.trans
    (ringPull_comp R (ContinuousMap.inclusion hTB) (resetOn hT {i}) z)

/-- **The restriction to the union of the subsets `{l j > 0}`**, `j ∈ S`, is surjective in
cohomology, and its kernel consists of the classes that are mapped to zero by all endomorphisms for
the coordinates in `S`. -/
theorem surjective_and_ker_signCover [Finite ι] :
    Function.Surjective (ringPull R (ContinuousMap.inclusion (signCover_subset (K := K) (l := l)
      I S))) ∧ ∀ z, ringPull R (ContinuousMap.inclusion (signCover_subset (K := K) (l := l)
        I S)) z = 0 ↔ ∀ j ∈ S, ringPull R (resetOn (resetClosed_signPart ha I) {j}) z = 0 := by
  induction S using Finset.induction_on generalizing I with
  | empty =>
    have : IsEmpty (signCover K l I ∅) := ⟨fun x => by
      obtain ⟨-, j, hj, -⟩ := x.2
      exact absurd hj (Finset.notMem_empty j)⟩
    have := subsingleton_cohomologyRing_of_isEmpty R (X := signCover K l I ∅)
    exact ⟨Function.surjective_to_subsingleton _, fun z => iff_of_true (Subsingleton.elim _ _)
      fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert i S _ ih =>
    -- the two open sets are the union for `S` and the set `{l i > 0}`
    have hUW : signCover K l I S ⊆ signCover K l I (insert i S) := fun x ⟨hx, j, hj, h⟩ =>
      ⟨hx, j, Finset.mem_insert_of_mem hj, h⟩
    have hVW : signPart K l (insert i I) ⊆ signCover K l I (insert i S) := fun x hx =>
      ⟨signPart_insert_subset I i hx, i, Finset.mem_insert_self i S,
        hx.2 i (Finset.mem_insert_self i I)⟩
    have hW : signCover K l I (insert i S) ⊆ signCover K l I S ∪ signPart K l (insert i I) := by
      rintro x ⟨hx, j, hj, h⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact .inr ⟨hx.1, fun k hk => (Finset.mem_insert.mp hk).elim (fun e => e ▸ h) (hx.2 k)⟩
      · exact .inl ⟨hx, j, hj, h⟩
    have hI (x : ∀ i, X i) : x ∈ signCover K l (insert i I) S ↔
        x ∈ signCover K l I S ∧ x ∈ signPart K l (insert i I) :=
      ⟨fun hx => ⟨⟨signPart_insert_subset I i hx.1, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩
    obtain ⟨hU₁, hU₂⟩ := ih I
    obtain ⟨hI₁, hI₂⟩ := ih (insert i I)
    obtain ⟨hV₁, hV₂⟩ := surjective_and_ker_of_retract R (resetClosed_signPart ha I)
      (resetClosed_signPart (K := K) ha (insert i I)) (signPart_insert_subset I i) (i := i)
      (fun x hx => ⟨resetClosed_signProduct ha x hx.1 i, fun j hj => update_pos ha
        ((Finset.mem_insert.mp hj).imp id (hx.2 j))⟩)
      (homotopic_resetOn_signPart ha _ (Finset.mem_insert_self i I))
    have hzero {y : CohomologyRing R (TopCat.of (signCover K l I (insert i S)))}
        (h₁ : ringPull R (ContinuousMap.inclusion hUW) y = 0)
        (h₂ : ringPull R (ContinuousMap.inclusion hVW) y = 0) : y = 0 :=
      eq_zero_of_ringPull_inclusion_eq_zero (isOpen_signCover I S) (isOpen_signPart (insert i I))
        hUW hVW hW (signCover_subset (insert i I) S) hI hI₁ h₁ h₂
    have rU (z : CohomologyRing R (TopCat.of (signPart K l I))) :
        ringPull R (ContinuousMap.inclusion hUW) (ringPull R (ContinuousMap.inclusion
          (signCover_subset I (insert i S))) z) =
            ringPull R (ContinuousMap.inclusion (signCover_subset I S)) z :=
      (ringPull_comp R _ _ z).symm
    have rV (z : CohomologyRing R (TopCat.of (signPart K l I))) :
        ringPull R (ContinuousMap.inclusion hVW) (ringPull R (ContinuousMap.inclusion
          (signCover_subset I (insert i S))) z) =
            ringPull R (ContinuousMap.inclusion (signPart_insert_subset I i)) z :=
      (ringPull_comp R _ _ z).symm
    constructor
    · intro y
      obtain ⟨b, hb⟩ := hU₁ (ringPull R (ContinuousMap.inclusion hUW) y)
      obtain ⟨c, hc⟩ := hV₁ (ringPull R (ContinuousMap.inclusion hVW) y)
      -- the difference of the two extensions vanishes on the intersection
      have h₁ : ringPull R (ContinuousMap.inclusion (signCover_subset (insert i I) S))
          (ringPull R (ContinuousMap.inclusion (signPart_insert_subset I i)) (b - c)) = 0 := by
        have hle : signCover K l (insert i I) S ⊆ signCover K l I S := fun x hx => ((hI x).mp hx).1
        have e₁ : ringPull R (ContinuousMap.inclusion (signCover_subset (insert i I) S))
            (ringPull R (ContinuousMap.inclusion (signPart_insert_subset I i)) b) =
              ringPull R (ContinuousMap.inclusion hle) (ringPull R (ContinuousMap.inclusion
                (signCover_subset I S)) b) :=
          (ringPull_comp R _ _ b).symm.trans (ringPull_comp R (ContinuousMap.inclusion
            (signCover_subset I S)) (ContinuousMap.inclusion hle) b)
        have e₂ : ringPull R (ContinuousMap.inclusion (signCover_subset (insert i I) S))
            (ringPull R (ContinuousMap.inclusion hVW) y) = ringPull R (ContinuousMap.inclusion hle)
              (ringPull R (ContinuousMap.inclusion hUW) y) :=
          (ringPull_comp R _ _ y).symm.trans (ringPull_comp R (ContinuousMap.inclusion hUW)
            (ContinuousMap.inclusion hle) y)
        rw [map_sub, map_sub, hc, e₁, hb, e₂, sub_self]
      let u := ringPull R (resetOn (resetClosed_signPart ha I) {i}) (b - c)
      have h₂ : ringPull R (ContinuousMap.inclusion (signCover_subset I S)) u = 0 := by
        refine (hU₂ u).mpr fun j hj => ?_
        have h₃ := (hI₂ _).mp h₁ j hj
        rw [← ringPull_inclusion_resetOn R (resetClosed_signPart ha I), hV₂] at h₃
        change ringPull R _ (ringPull R _ (b - c)) = 0
        rw [← ringPull_comp, resetOn_comp, Finset.union_comm, ← resetOn_comp, ringPull_comp]
        exact h₃
      have h₄ : ringPull R (ContinuousMap.inclusion (signPart_insert_subset I i)) (b - c - u) =
          0 := by
        rw [hV₂, map_sub]
        change _ - ringPull R _ (ringPull R _ (b - c)) = 0
        rw [← ringPull_comp, resetOn_comp, Finset.union_self, sub_self]
      refine ⟨b - u, sub_eq_zero.mp (hzero ?_ ?_)⟩
      · rw [map_sub, rU, map_sub, h₂, hb, sub_zero, sub_self]
      · rw [map_sub, rV, show b - u = b - c - u + c by abel, map_add, h₄, hc, zero_add, sub_self]
    · intro z
      constructor
      · intro hz j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [← hV₂, ← rV, hz, map_zero]
        · exact (hU₂ z).mp (by rw [← rU, hz, map_zero]) j hj
      · intro hz
        refine hzero ?_ ?_
        · rw [rU, hU₂]
          exact fun j hj => hz j (Finset.mem_insert_of_mem hj)
        · rw [rV, hV₂]
          exact hz i (Finset.mem_insert_self i S)

end TopComb.MomentAngleRing
