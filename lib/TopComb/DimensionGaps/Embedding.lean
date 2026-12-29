module

public import TopComb.DimensionGaps.SetNerve
public import TopComb.Basic.Defs

/-!
# Representing the nerve of the faces gives a linear embedding

For a finite complex, the coordinates of a point of the realization are nonnegative
and sum to one. The difference between two such points with equal images gives
convex combinations on disjoint faces, by the positive and negative parts.
This proves Proposition 1.2 of arXiv:0803.3520.
-/

@[expose] public section
noncomputable section
namespace TopComb.Leray.DimensionGaps

open Finset

variable {V ι : Type*} {d : ℕ}

/-- A nerve representation by convex sets in real Euclidean space. -/
def HasRepresentation (X : Set (Finset ι)) (d : ℕ) : Prop :=
  ∃ U : ι → Set (EuclideanSpace ℝ (Fin d)), (∀ i, Convex ℝ (U i)) ∧ nerveFaces U = X

/-- The nerve of the family of all faces, indexed by the faces. -/
def faceNerve (S : Set (Finset V)) : Set (Finset ↥S) :=
  nerveFaces fun s : ↥S => (s.val : Set V)

variable [Fintype V] {S : Set (Finset V)}

/-- The realization in barycentric coordinates. -/
def points (S : Set (Finset V)) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ TopComb.supp x ∈ S}

private theorem separate (h : HasRepresentation (faceNerve S) d) :
    ∃ p : V → EuclideanSpace ℝ (Fin d), ∀ s ∈ S, ∀ t ∈ S, Disjoint s t →
      Disjoint (convexHull ℝ (p '' (s : Set V))) (convexHull ℝ (p '' (t : Set V))) := by
  classical
  obtain ⟨U, hc, hn⟩ := h
  have star (v : V) : ∃ x, ∀ s : ↥S, v ∈ s.val → x ∈ U s := by
    let A := univ.filter fun s : ↥S => v ∈ s.val
    have hA : A ∈ nerveFaces U := by
      rw [hn, faceNerve, mem_nerve]
      exact ⟨v, fun _ hs => (mem_filter.mp hs).2⟩
    simpa [A] using mem_nerve.mp hA
  choose p hp using star
  have HH (s : ↥S) : convexHull ℝ (p '' (s.val : Set V)) ⊆ U s := by
    refine convexHull_min ?_ (hc s)
    rintro _ ⟨v, hv, rfl⟩
    exact hp v s hv
  refine ⟨p, fun s hs t ht hd => Set.disjoint_left.mpr fun x hx hy => ?_⟩
  have hm : {⟨s, hs⟩, ⟨t, ht⟩} ∈ nerveFaces U := by
    rw [mem_nerve]
    exact ⟨x, by simpa using And.intro (HH ⟨s, hs⟩ hx) (HH ⟨t, ht⟩ hy)⟩
  rw [hn, faceNerve, mem_nerve] at hm
  obtain ⟨v, hv⟩ := hm
  exact disjoint_left.mp hd (hv ⟨s, hs⟩ (by simp)) (hv ⟨t, ht⟩ (by simp))

/-- Proposition 1.2 of arXiv:0803.3520. The linear extension of the vertex map is
injective on the realization of the complex. -/
theorem exists_injOn_of_faceNerve (hs : IsLowerSet S)
    (h : HasRepresentation (faceNerve S) d) :
    ∃ p : V → EuclideanSpace ℝ (Fin d),
      Set.InjOn (fun x : V → ℝ => ∑ v, x v • p v) (points S) := by
  classical
  obtain ⟨p, hp⟩ := separate h
  refine ⟨p, ?_⟩
  rintro x ⟨hx, hx', hxS⟩ y ⟨hy, hy', hyS⟩ he
  by_contra hne
  let w (v : V) := x v - y v
  have hw : ∑ v, w v = 0 := by simp [w, sum_sub_distrib, hx', hy']
  have hw' : ∑ v, w v • p v = 0 := by
    simp only [w, sub_smul, sum_sub_distrib, sub_eq_zero]
    exact he
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hne
  obtain ⟨v, hv, hv'⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hw
    ⟨u, mem_univ _, sub_ne_zero.mpr hu⟩
  let I := univ.filter fun i => 0 < w i
  let J := univ.filter fun i => w i < 0
  have hm : ∀ i ∈ I, 0 < w i := fun i hi => (mem_filter.mp hi).2
  have hn : ∀ i ∈ J, w i < 0 := fun i hi => (mem_filter.mp hi).2
  have hI : I ⊆ TopComb.supp x := fun i hi => mem_filter.mpr
    ⟨mem_univ _, ((hy i).trans_lt (sub_pos.mp (hm i hi))).ne'⟩
  have hJ : J ⊆ TopComb.supp y := fun i hi => mem_filter.mpr
    ⟨mem_univ _, ((hx i).trans_lt (sub_neg.mp (hn i hi))).ne'⟩
  have hdis := hp _ (hs hI hxS) _ (hs hJ hyS)
    (disjoint_left.mpr fun i hi hj => (hn i hj).not_gt (hm i hi))
  have hh {E : Type} [AddCommMonoid E] (f : V → E) (hf : ∀ i, w i = 0 → f i = 0) :
      ∑ i ∈ I, f i + ∑ i ∈ J, f i = ∑ i, f i := by
    rw [← sum_union (disjoint_left.mpr fun i hi hj => (hn i hj).not_gt (hm i hi))]
    refine sum_subset (subset_univ _) fun i _ hi => hf i ?_
    simp [I, J] at hi
    exact hi.symm
  have hz := (hh w (fun _ he => he)).trans hw
  have hz' := (hh (fun i => w i • p i) (fun i hi => by simp [hi])).trans hw'
  have heq := centerMass_of_sum_add_sum_eq_zero hz hz'
  have pos : 0 < ∑ i ∈ I, w i :=
    sum_pos' (fun i hi => (hm i hi).le) ⟨v, mem_filter.mpr ⟨hv, hv'⟩, hv'⟩
  apply Set.disjoint_left.mp hdis (I.centerMass_mem_convexHull (fun i hi => (hm i hi).le)
    pos (fun i hi => Set.mem_image_of_mem p hi))
  rw [heq]
  exact J.centerMass_mem_convexHull_of_nonpos (fun i hi => (hn i hi).le)
    (by linarith) (fun i hi => Set.mem_image_of_mem p hi)

end TopComb.Leray.DimensionGaps
