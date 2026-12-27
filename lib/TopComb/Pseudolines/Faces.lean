module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.CountableDenseLinearOrder
public import TopComb.Arrangement.FaceCounts.SetArrangements
public import TopComb.Pseudolines.Basic

/-!
# The faces of an arrangement of pseudolines

The sign vector of a point of the plane records for every pseudoline whether the point is above it,
on it or below it. For an arrangement of pseudolines the points with a given sign vector form a
connected set. Hence the faces of the arrangement, that is, the connected components of the classes
of points that lie on the same pseudolines, are exactly the nonempty sets of points with a given
sign vector. The cells are the faces without zeros in the sign vector, the edges are those with one
zero, and the vertices are the points on at least two pseudolines.

## Main definitions

* `Pseudolines.signVector f p`, `Pseudolines.signClass f σ`: the sign vector of a point and the set
  of the points with a given sign vector.
* `Pseudolines.vertices f`, `Pseudolines.edges f`, `Pseudolines.cells f`: **the vertices, edges and
  cells**.

## Main results

* `Pseudolines.isPreconnected_signClass`: the classes are connected.
* `Pseudolines.face_graph`: the faces are the classes.
* `Pseudolines.ncard_edges_eq`, `Pseudolines.ncard_cells_eq`: edges and cells are counted by sign
  vectors.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Set Function

namespace TopComb

/-- An open subset of a product is preconnected if its projection to the first factor and the
fibres of this projection are preconnected. -/
theorem isPreconnected_of_fibers {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set (A × B)} (hS : IsOpen S) (h1 : IsPreconnected (Prod.fst '' S))
    (h2 : ∀ a, IsPreconnected {b | (a, b) ∈ S}) : IsPreconnected S := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hd
  have hd' : ∀ p ∈ S, p ∈ u → p ∈ v → False := fun p hp hpu hpv =>
    (hd ▸ (⟨hp, hpu, hpv⟩ : p ∈ S ∩ (u ∩ v)) : p ∈ (∅ : Set (A × B)))
  have hfib : ∀ a, (∀ b, (a, b) ∈ S → (a, b) ∈ u) ∨ ∀ b, (a, b) ∈ S → (a, b) ∈ v := fun a =>
    isPreconnected_iff_subset_of_disjoint.1 (h2 a) (Prod.mk a ⁻¹' u) (Prod.mk a ⁻¹' v)
      (hu.preimage (by fun_prop)) (hv.preimage (by fun_prop)) (fun b hb => huv hb)
      (eq_empty_of_forall_notMem fun b hb => hd' _ hb.1 hb.2.1 hb.2.2)
  have key := isPreconnected_iff_subset_of_disjoint.1 h1 (Prod.fst '' (S ∩ u)) (Prod.fst '' (S ∩ v))
    (isOpenMap_fst _ (hS.inter hu)) (isOpenMap_fst _ (hS.inter hv))
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact (huv hp).imp (fun h => ⟨p, ⟨hp, h⟩, rfl⟩) fun h => ⟨p, ⟨hp, h⟩, rfl⟩)
    (by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨-, ⟨⟨a, b⟩, hp, rfl⟩, ⟨a', c⟩, hq, rfl⟩
      rcases hfib a' with h | h
      · exact hd' _ hq.1 (h c hq.1) hq.2
      · exact hd' _ hp.1 hp.2 (h b hp.1))
  refine key.imp (fun h p hp => ?_) fun h p hp => ?_
  · obtain ⟨⟨a, b⟩, hq, hab⟩ := h (mem_image_of_mem _ hp)
    rcases hfib p.1 with h3 | h3
    · exact h3 p.2 hp
    · obtain rfl : a = p.1 := hab
      exact (hd' _ hq.1 hq.2 (h3 b hq.1)).elim
  · obtain ⟨⟨a, b⟩, hq, hab⟩ := h (mem_image_of_mem _ hp)
    rcases hfib p.1 with h3 | h3
    · obtain rfl : a = p.1 := hab
      exact (hd' _ hq.1 (h3 b hq.1) hq.2).elim
    · exact h3 p.2 hp

namespace Pseudolines

variable {ι : Type*} {f : ι → ℝ → ℝ} {i j k : ι} {σ : ι → SignType} {p q : ℝ × ℝ}

/-! ### Definitions -/

/-- **The sign vector** of a point `p` of the plane: `1`, `0` or `-1` for a pseudoline below `p`,
through `p` or above `p`. -/
def signVector (f : ι → ℝ → ℝ) (p : ℝ × ℝ) (i : ι) : SignType := SignType.sign (p.2 - f i p.1)

/-- The points with the sign vector `σ`. -/
def signClass (f : ι → ℝ → ℝ) (σ : ι → SignType) : Set (ℝ × ℝ) := {p | signVector f p = σ}

/-- **The vertices** of the arrangement: the points on at least two pseudolines. -/
def vertices (f : ι → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ i j, i ≠ j ∧ p.2 = f i p.1 ∧ p.2 = f j p.1}

/-- **The edges** of the arrangement: the connected components of what remains of the pseudolines
when the vertices are removed. -/
def edges (f : ι → ℝ → ℝ) : Set (Set (ℝ × ℝ)) :=
  {E | ∃ i, ∃ p, p ∈ {q : ℝ × ℝ | q.2 = f i q.1 ∧ ∀ j, j ≠ i → q.2 ≠ f j q.1} ∧
    E = connectedComponentIn {q : ℝ × ℝ | q.2 = f i q.1 ∧ ∀ j, j ≠ i → q.2 ≠ f j q.1} p}

/-- **The cells** of the arrangement: the connected components of the complement of the union of the
pseudolines. -/
def cells (f : ι → ℝ → ℝ) : Set (Set (ℝ × ℝ)) :=
  {C | ∃ p, p ∈ {q : ℝ × ℝ | ∀ i, q.2 ≠ f i q.1} ∧
    C = connectedComponentIn {q : ℝ × ℝ | ∀ i, q.2 ≠ f i q.1} p}

theorem signVector_eq_zero_iff : signVector f p i = 0 ↔ p.2 = f i p.1 := by
  rw [signVector, sign_eq_zero_iff, sub_eq_zero]

theorem signVector_eq_one_iff : signVector f p i = 1 ↔ f i p.1 < p.2 := by
  rw [signVector, sign_eq_one_iff, sub_pos]

theorem signVector_eq_neg_one_iff : signVector f p i = -1 ↔ p.2 < f i p.1 := by
  rw [signVector, sign_eq_neg_one_iff, sub_neg]

/-! ### The classes are connected -/

private theorem ordConnected_sign [LinearOrder ι] (hf : IsPseudolineArrangement f) (i j : ι)
    (s : SignType) : OrdConnected {x | SignType.sign (f i x - f j x) = s} := by
  rcases lt_trichotomy i j with h | rfl | h
  · rcases s.trichotomy with rfl | rfl | rfl
    · simp only [sign_eq_neg_one_iff, sub_neg, hf.lt_iff h]
      exact ordConnected_Iio
    · simp only [sign_eq_zero_iff, sub_eq_zero, hf.eq_iff_of_lt h]
      exact ordConnected_singleton
    · simp only [sign_eq_one_iff, sub_pos, hf.gt_iff h]
      exact ordConnected_Ioi
  · simp only [sub_self]
    by_cases hs : SignType.sign (0 : ℝ) = s
    · simp only [hs, ofPred_true]
      exact ordConnected_univ
    · simp only [hs, ofPred_false]
      exact ordConnected_empty
  · rcases s.trichotomy with rfl | rfl | rfl
    · simp only [sign_eq_neg_one_iff, sub_neg, hf.gt_iff h]
      exact ordConnected_Ioi
    · simp only [sign_eq_zero_iff, sub_eq_zero, hf.eq_iff h.ne']
      exact ordConnected_singleton
    · simp only [sign_eq_one_iff, sub_pos, hf.lt_iff h]
      exact ordConnected_Iio

theorem isOpen_signClass [Finite ι] (hc : ∀ i, Continuous (f i)) (hσ : ∀ i, σ i ≠ 0) :
    IsOpen (signClass f σ) := by
  have h1 : signClass f σ = ⋂ i, {p : ℝ × ℝ | signVector f p i = σ i} := by
    ext p
    simp [signClass, funext_iff]
  rw [h1]
  refine isOpen_iInter_of_finite fun i => ?_
  rcases (σ i).trichotomy with h | h | h
  · simp only [h, signVector_eq_neg_one_iff]
    exact isOpen_lt continuous_snd ((hc i).comp continuous_fst)
  · exact absurd h (hσ i)
  · simp only [h, signVector_eq_one_iff]
    exact isOpen_lt ((hc i).comp continuous_fst) continuous_snd

/-- **The points with a given sign vector form a connected set.** -/
theorem isPreconnected_signClass [LinearOrder ι] [Finite ι] (hf : IsPseudolineArrangement f)
    (σ : ι → SignType) : IsPreconnected (signClass f σ) := by
  by_cases h0 : ∃ i, σ i = 0
  · obtain ⟨i, hi⟩ := h0
    have h1 : signClass f σ =
        (fun x => (x, f i x)) '' ⋂ j, {x | SignType.sign (f i x - f j x) = σ j} := by
      ext p
      simp only [mem_image, mem_iInter, mem_ofPred_eq]
      constructor
      · intro hp
        have h2 : p.2 = f i p.1 := signVector_eq_zero_iff.1 ((congrFun hp i).trans hi)
        exact ⟨p.1, fun j => h2 ▸ congrFun hp j, Prod.ext rfl h2.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact funext hx
    rw [h1]
    exact (ordConnected_iInter fun j => ordConnected_sign hf i j _).isPreconnected.image _
      (continuous_id.prodMk (hf.continuous i)).continuousOn
  · push Not at h0
    have := Fintype.ofFinite ι
    refine isPreconnected_of_fibers (isOpen_signClass hf.continuous h0) ?_ fun x => ?_
    · have h1 : Prod.fst '' signClass f σ =
          ⋂ i, ⋂ j, ⋂ (_ : σ i = 1 ∧ σ j = -1), {x | SignType.sign (f i x - f j x) = -1} := by
        ext x
        simp only [mem_image, mem_iInter, mem_ofPred_eq, sign_eq_neg_one_iff, sub_neg]
        constructor
        · rintro ⟨p, hp, rfl⟩ i j ⟨hi, hj⟩
          exact (signVector_eq_one_iff.1 ((congrFun hp i).trans hi)).trans
            (signVector_eq_neg_one_iff.1 ((congrFun hp j).trans hj))
        · intro h
          classical
          obtain ⟨y, h2, h3⟩ := Order.exists_between_finsets
            ((Finset.univ.filter fun i => σ i = 1).image fun i => f i x)
            ((Finset.univ.filter fun i => σ i = -1).image fun i => f i x) (by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
              exact h i j ⟨hi, hj⟩)
          refine ⟨(x, y), funext fun i => ?_, rfl⟩
          rcases (σ i).trichotomy with h4 | h4 | h4
          · rw [h4, signVector_eq_neg_one_iff]
            exact h3 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩))
          · exact absurd h4 (h0 i)
          · rw [h4, signVector_eq_one_iff]
            exact h2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩))
      rw [h1]
      exact (ordConnected_iInter fun i => ordConnected_iInter fun j => ordConnected_iInter fun _ =>
        ordConnected_sign hf i j _).isPreconnected
    · have h1 : {y | (x, y) ∈ signClass f σ} = ⋂ i, {y | SignType.sign (y - f i x) = σ i} := by
        ext y
        simp only [mem_iInter]
        exact funext_iff
      rw [h1]
      refine (ordConnected_iInter fun i => ?_).isPreconnected
      rcases (σ i).trichotomy with h | h | h
      · simp only [h, sign_eq_neg_one_iff, sub_neg]
        exact ordConnected_Iio
      · exact absurd h (h0 i)
      · simp only [h, sign_eq_one_iff, sub_pos]
        exact ordConnected_Ioi

/-! ### The faces -/

/-- **The faces of an arrangement of pseudolines**: the connected component of a point `p` in the
set of the points that lie on the same pseudolines as `p` consists of the points with the sign
vector of `p`. -/
theorem face_graph [LinearOrder ι] [Finite ι] (hf : IsPseudolineArrangement f) (p : ℝ × ℝ) :
    SetArrangement.face (fun i => {q : ℝ × ℝ | q.2 = f i q.1}) p =
      signClass f (signVector f p) := by
  have h1 : (fun i => {q : ℝ × ℝ | q.2 = f i q.1}) = fun i => {q | q.2 - f i q.1 = 0} := by
    simp only [sub_eq_zero]
  have h2 : {y : ℝ × ℝ | ∀ i, SignType.sign (y.2 - f i y.1) = SignType.sign (p.2 - f i p.1)} =
      signClass f (signVector f p) := by
    ext y
    exact funext_iff.symm
  rw [h1, SetArrangement.face_zeroSets (p := fun i (q : ℝ × ℝ) => q.2 - f i q.1)
    fun i => continuous_snd.sub ((hf.continuous i).comp continuous_fst), h2]
  exact (isPreconnected_signClass hf _).connectedComponentIn rfl

theorem injOn_signClass : InjOn (signClass f) (range (signVector f)) := by
  rintro _ ⟨p, rfl⟩ σ _ h
  have h1 : p ∈ signClass f (signVector f p) := rfl
  rw [h] at h1
  exact h1

section
variable [LinearOrder ι] [Finite ι]

/-- The edges correspond to the sign vectors with exactly one zero. -/
theorem edges_eq (hf : IsPseudolineArrangement f) :
    edges f = signClass f '' {σ ∈ range (signVector f) | ∃ i, ∀ j, σ j = 0 ↔ j = i} := by
  have h1 : ∀ i p, p ∈ {q : ℝ × ℝ | q.2 = f i q.1 ∧ ∀ j, j ≠ i → q.2 ≠ f j q.1} →
      connectedComponentIn {q : ℝ × ℝ | q.2 = f i q.1 ∧ ∀ j, j ≠ i → q.2 ≠ f j q.1} p =
        signClass f (signVector f p) := by
    intro i p hp
    rw [← face_graph hf, SetArrangement.face]
    congr 1
    ext q
    simp only [SetArrangement.membershipClass, mem_ofPred_eq]
    constructor
    · rintro ⟨h2, h3⟩ j
      rcases eq_or_ne j i with rfl | hj
      · exact iff_of_true h2 hp.1
      · exact iff_of_false (h3 j hj) (hp.2 j hj)
    · exact fun h2 => ⟨(h2 i).2 hp.1, fun j hj h3 => hp.2 j hj ((h2 j).1 h3)⟩
  have h2 : ∀ i p, p ∈ {q : ℝ × ℝ | q.2 = f i q.1 ∧ ∀ j, j ≠ i → q.2 ≠ f j q.1} ↔
      ∀ j, signVector f p j = 0 ↔ j = i := by
    intro i p
    simp only [signVector_eq_zero_iff]
    exact ⟨fun h j => ⟨fun h3 => by_contra fun h4 => h.2 j h4 h3, fun h3 => h3 ▸ h.1⟩,
      fun h => ⟨(h i).2 rfl, fun j hj h3 => hj ((h j).1 h3)⟩⟩
  ext E
  constructor
  · rintro ⟨i, p, hp, rfl⟩
    exact ⟨_, ⟨⟨p, rfl⟩, i, (h2 i p).1 hp⟩, (h1 i p hp).symm⟩
  · rintro ⟨_, ⟨⟨p, rfl⟩, i, hi⟩, rfl⟩
    exact ⟨i, p, (h2 i p).2 hi, (h1 i p ((h2 i p).2 hi)).symm⟩

/-- The cells correspond to the sign vectors without zeros. -/
theorem cells_eq (hf : IsPseudolineArrangement f) :
    cells f = signClass f '' {σ ∈ range (signVector f) | ∀ i, σ i ≠ 0} := by
  have h1 : ∀ p, p ∈ {q : ℝ × ℝ | ∀ i, q.2 ≠ f i q.1} →
      connectedComponentIn {q : ℝ × ℝ | ∀ i, q.2 ≠ f i q.1} p =
        signClass f (signVector f p) := by
    intro p hp
    rw [← face_graph hf, SetArrangement.face]
    congr 1
    ext q
    exact forall_congr' fun i => (iff_false_right (hp i)).symm
  have h2 : ∀ p, p ∈ {q : ℝ × ℝ | ∀ i, q.2 ≠ f i q.1} ↔ ∀ i, signVector f p i ≠ 0 := fun p =>
    forall_congr' fun i => not_congr signVector_eq_zero_iff.symm
  ext C
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨⟨p, rfl⟩, (h2 p).1 hp⟩, (h1 p hp).symm⟩
  · rintro ⟨_, ⟨⟨p, rfl⟩, hp⟩, rfl⟩
    exact ⟨p, (h2 p).2 hp, (h1 p ((h2 p).2 hp)).symm⟩

theorem ncard_edges_eq (hf : IsPseudolineArrangement f) :
    (edges f).ncard = {σ ∈ range (signVector f) | ∃ i, ∀ j, σ j = 0 ↔ j = i}.ncard := by
  rw [edges_eq hf]
  exact InjOn.ncard_image (injOn_signClass.mono (sep_subset _ _))

theorem ncard_cells_eq (hf : IsPseudolineArrangement f) :
    (cells f).ncard = {σ ∈ range (signVector f) | ∀ i, σ i ≠ 0}.ncard := by
  rw [cells_eq hf]
  exact InjOn.ncard_image (injOn_signClass.mono (sep_subset _ _))

end

/-- The vertices are the crossings of the pairs of pseudolines. -/
theorem vertices_eq [LinearOrder ι] (hf : IsPseudolineArrangement f) :
    vertices f = (fun p : ι × ι => (crossing f p.1 p.2, f p.1 (crossing f p.1 p.2))) ''
      {p | p.1 < p.2} := by
  ext p
  constructor
  · rintro ⟨i, j, hij, h1, h2⟩
    have key : ∀ i j, i < j → p.2 = f i p.1 → p.2 = f j p.1 →
        p ∈ (fun p : ι × ι => (crossing f p.1 p.2, f p.1 (crossing f p.1 p.2))) ''
          {p | p.1 < p.2} := by
      intro i j hij h1 h2
      have h3 := (hf.eq_iff_of_lt hij).1 (h1.symm.trans h2)
      exact ⟨(i, j), hij, Prod.ext h3.symm (by rw [h1, h3])⟩
    rcases hij.lt_or_gt with h | h
    · exact key i j h h1 h2
    · exact key j i h h2 h1
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    exact ⟨i, j, hij.ne, rfl, hf.apply_crossing hij⟩

end Pseudolines

end TopComb
