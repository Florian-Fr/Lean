module

public import Mathlib.Algebra.BigOperators.Finprod
public import TopComb.PolytopeSections.OptimalFaceCounts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import all TopComb.TropicalConvexity.ColorfulProgramNPComplete

/-!
# Optimal sums of weights of the faces that a hyperplane meets, in polynomial time

Fix a dimension `d ≥ 1` and a number `k`. The input is a list `V` of rational points in dimension
`d`, and a list `W` of weights. Let `P` be the convex hull of the elements of `V`.

* `TopComb.PolytopeSections.exists_polyTime_max_faceWeight`: **a hyperplane `H` for which the sum of
  the weights of the `(k + 1)`-faces `F` of `P` with `F ∩ H ≠ ∅` is maximal can be computed in
  polynomial time.**
* `TopComb.PolytopeSections.exists_polyTime_min_faceWeight`: the same for the minimum.

The maximum and the minimum are over all real hyperplanes. The output has integer coordinates and
contains the optimal sum.

## The weights

The list `W` consists of pairs `(I, q)` of a list `I` of natural numbers and a rational number `q`.
The pair `(I, q)` gives the weight `q` to the set `conv {v_i : i ∈ I}`, where `v_0, v_1, …` are the
elements of `V`. The weight `faceWeight V W F` of a face `F` is the sum of the numbers `q` over all
pairs with this set equal to `F`. So a face without a pair has the weight `0`, and pairs that do not
describe a face have no influence. Indices larger than the last index are ignored.

By `TopComb.PolytopeSections.exists_faceWeight_eq`, every function from the faces of `P` to the
rational numbers is of this form, and one pair for each face is sufficient. All numbers are encoded
in binary, so that the size of the input is the total bit length, up to a constant factor.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 1.3 (iii) and Section 4.1.
-/

@[expose] public section

open Set Convex Matrix Turing.MultiTapeTM Cslib.Complexity TopComb.TropicalConvexity
  TopComb.Computability TopComb.Polytopes

namespace TopComb.PolytopeSections

variable {d : ℕ}

/-! ### The weights of the faces -/

/-- The elements of the list `V` with an index in `I`. -/
def pointsAt (V : List (Fin d → ℚ)) (I : List ℕ) : List (Fin d → ℚ) :=
  (V.zipIdx.filter fun p => decide (p.2 ∈ I)).map Prod.fst

theorem mem_pointsAt {V : List (Fin d → ℚ)} {I : List ℕ} {v : Fin d → ℚ} :
    v ∈ pointsAt V I ↔ ∃ i ∈ I, V[i]? = some v := by
  simp only [pointsAt, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨w, i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i, h2, h1⟩
  · rintro ⟨i, h2, h1⟩
    exact ⟨v, i, ⟨h1, h2⟩, rfl⟩

theorem pointsAt_subset (V : List (Fin d → ℚ)) (I : List ℕ) : pointsAt V I ⊆ V := fun v hv => by
  obtain ⟨i, -, hi⟩ := mem_pointsAt.1 hv
  exact List.mem_of_getElem? hi

open scoped Classical in
/-- The weight of the set `F` for the list `W` of weights: the sum of the numbers `q` over all pairs
`(I, q)` in `W` such that `F` is the convex hull of the points with an index in `I`. -/
noncomputable def faceWeight (V : List (Fin d → ℚ)) (W : List (List ℕ × ℚ))
    (F : Set (Fin d → ℝ)) : ℚ :=
  (W.map fun p => if rationalPolytope (pointsAt V p.1) = F then p.2 else 0).sum

/-- **Every weight function is given by a list of weights.** -/
theorem exists_faceWeight_eq (V : List (Fin d → ℚ)) (w : Set (Fin d → ℝ) → ℚ) :
    ∃ W : List (List ℕ × ℚ), (∀ F, IsFace (rationalPolytope V) F → faceWeight V W F = w F) ∧
      W.length = Nat.card {F // IsFace (rationalPolytope V) F} := by
  classical
  let I (S : List (Fin d → ℚ)) : List ℕ := (V.zipIdx.filter fun p => decide (p.1 ∈ S)).map Prod.snd
  have hI {S : List (Fin d → ℚ)} (hS : S ∈ faceLists V) :
      rationalPolytope (pointsAt V (I S)) = rationalPolytope S := by
    have h (v : Fin d → ℚ) : v ∈ pointsAt V (I S) ↔ v ∈ S := by
      simp only [mem_pointsAt, I, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists,
        List.mem_zipIdx_iff_getElem?, exists_eq_right]
      constructor
      · rintro ⟨i, ⟨w, h1, h2⟩, h3⟩
        rw [h1, Option.some.injEq] at h3
        exact h3 ▸ h2
      · intro hv
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_of_mem_faceLists hS hv)
        exact ⟨i, ⟨v, hi, hv⟩, hi⟩
    exact (hull_mono fun v hv => (h v).1 hv).antisymm (hull_mono fun v hv => (h v).2 hv)
  refine ⟨(faceLists V).map fun S => (I S, w (rationalPolytope S)), fun F hF => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := exists_mem_faceLists_hull_eq hF
    have h1 : (faceLists V).map ((fun p : List ℕ × ℚ =>
        if rationalPolytope (pointsAt V p.1) = rationalPolytope S then p.2 else 0) ∘
          fun S => (I S, w (rationalPolytope S))) =
        (faceLists V).map fun T => if S = T then w (rationalPolytope S) else 0 := by
      refine List.map_congr_left fun T hT => ?_
      by_cases h : S = T
      · subst h
        simp [hI hS]
      · simp only [Function.comp_apply, hI hT, h, ite_false]
        exact ite_eq_right fun h1 => h (eq_of_hull_eq hT hS h1).symm
    rw [faceWeight, List.map_map, h1, ← List.sum_toFinset _ (nodup_faceLists V),
      Finset.sum_ite_eq, ite_eq_left (List.mem_toFinset.2 hS)]
  · have h := countP_faceLists (V := V) (p := fun _ => true)
      (q := IsFace (rationalPolytope V)) (fun _ h => h)
      fun S hS => iff_of_true rfl (isFace_hull_of_mem_faceLists hS)
    rw [List.countP_true] at h
    rw [List.length_map, h, ← Nat.card_coe_set_eq]
    rfl

/-- The sum of the weights over a finite family of sets, as a sum over the list of weights. -/
theorem finsum_faceWeight {q : Set (Fin d → ℝ) → Prop} [DecidablePred q] (hq : {F | q F}.Finite)
    (V : List (Fin d → ℚ)) (W : List (List ℕ × ℚ)) :
    ∑ᶠ (F : Set (Fin d → ℝ)) (_ : q F), faceWeight V W F =
      (W.map fun p => if q (rationalPolytope (pointsAt V p.1)) then p.2 else 0).sum := by
  classical
  have h1 (f : Set (Fin d → ℝ) → ℚ) :
      ∑ᶠ (F : Set (Fin d → ℝ)) (_ : q F), f F = ∑ F ∈ hq.toFinset, f F :=
    finsum_mem_eq_finite_toFinset_sum f hq
  rw [h1]
  induction W with
  | nil => simp [faceWeight]
  | cons p W ih =>
    simp only [faceWeight, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [ih, Finset.sum_ite_eq]
    simp

/-! ### The evaluation -/

/-- The candidate meets the convex hull of `S`. -/
def meets (y : Fin (d + 1) → ℤ) (S : List (Fin d → ℚ)) : Bool :=
  (S.any fun v => decide (value y v = 0)) || (someAbove y S && someBelow y S)

theorem meets_iff {V S : List (Fin d → ℚ)} {y : Fin (d + 1) → ℤ} {u : Fin d → ℝ} {β : ℝ}
    (h : SameSigns V y u β) (hS : S ∈ faceLists V) :
    meets y S = true ↔ (rationalPolytope S ∩ {x | u ⬝ᵥ x = β}).Nonempty := by
  have h1 := nonempty_inter_iff' (A := {x | ∃ v ∈ S, realPoint v = x}) (c := β)
    (l := dotProductEquiv ℝ (Fin d) u)
  refine Iff.trans ?_ h1.symm
  rw [← exists_gt_iff, ← exists_lt_iff, meets, Bool.or_eq_true, Bool.and_eq_true,
    someAbove_iff h hS, someBelow_iff h hS]
  refine or_congr ?_ Iff.rfl
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, h2⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (h.value_eq_zero_iff (mem_of_mem_faceLists hS hv)).1 h2⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, h2⟩
    exact ⟨v, hv, (h.value_eq_zero_iff (mem_of_mem_faceLists hS hv)).2 h2⟩

/-- The test whether the points in `T` span the face of the element `S` of the list `L` of faces:
`T` is contained in `S` and contains a point of each vertex in `S`. -/
def spansFace (L : List (List (Fin d → ℚ))) (T S : List (Fin d → ℚ)) : Bool :=
  (T.all fun v => decide (v ∈ S)) && L.all fun R =>
    !(hasDim L 0 R && R.all fun v => decide (v ∈ S)) || R.any fun v => decide (v ∈ T)

theorem spansFace_iff {V S T : List (Fin d → ℚ)} (hS : S ∈ faceLists V) (hT : T ⊆ V) :
    spansFace (faceLists V) T S = true ↔ rationalPolytope T = rationalPolytope S := by
  have hV := isPolytope_rationalPolytope V
  have hSf := isFace_hull_of_mem_faceLists hS
  simp only [spansFace, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine (hull_mono h1).antisymm ?_
    rw [(isPolytope_rationalPolytope S).convexHull_extremePoints]
    refine convexHull_min (fun x hx => ?_) (convex_convexHull ℝ _)
    have hxf : IsFace (rationalPolytope V) {x} :=
      IsFace.trans hV hSf (isFace_vertex (isPolytope_rationalPolytope S) ⟨x, hx⟩)
    obtain ⟨R, hR, hRx⟩ := exists_mem_faceLists_hull_eq hxf
    have h3 : hasDim (faceLists V) 0 R = true := by
      rw [hasDim_iff hR, hRx]
      exact ⟨hxf, singleton_nonempty x, affineDim_singleton x⟩
    have h4 : R ⊆ S := subset_of_hull_subset hR hS (by
      rw [hRx, singleton_subset_iff]
      exact hx.1)
    rcases h2 R hR with h5 | ⟨v, hv, hvT⟩
    · rw [← Bool.not_eq_true, Bool.and_eq_true, h3, List.all_eq_true] at h5
      exact absurd ⟨rfl, fun v hv => decide_eq_true (h4 hv)⟩ h5
    · have h6 := realPoint_mem hv
      rw [hRx, mem_singleton_iff] at h6
      exact h6 ▸ realPoint_mem hvT
  · intro h
    refine ⟨fun v hv => (mem_iff_of_mem_faceLists hS).2 ⟨hT hv, h ▸ realPoint_mem hv⟩,
      fun R hR => ?_⟩
    rw [← Bool.not_eq_true, Bool.and_eq_true, hasDim_iff hR, List.all_eq_true, or_iff_not_imp_left,
      not_not]
    rintro ⟨⟨hRf, hne, h0⟩, h1⟩
    have hRS : rationalPolytope R ⊆ rationalPolytope S :=
      hull_mono fun v hv => of_decide_eq_true (h1 v hv)
    obtain ⟨x, hx⟩ := hne
    have hRx : rationalPolytope R = {x} :=
      (affineDim_eq_zero_iff_subsingleton.1 h0).eq_singleton_of_mem hx
    have hxS : x ∈ (rationalPolytope T).extremePoints ℝ := by
      rw [h, ← isFace_singleton_iff (isPolytope_rationalPolytope S), ← hRx]
      exact isFace_of_subset hRf hSf hRS
    obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hxS
    exact ⟨v, (mem_iff_of_mem_faceLists hR).2 ⟨hT hv, hx⟩, hv⟩

/-- The test whether the points in `T` span a `k`-face that meets the candidate. -/
def spansMeetingFace (L : List (List (Fin d → ℚ))) (k : ℕ) (y : Fin (d + 1) → ℤ)
    (T : List (Fin d → ℚ)) : Bool :=
  L.any fun S => hasDim L k S && (meets y S && spansFace L T S)

theorem spansMeetingFace_iff {V T : List (Fin d → ℚ)} {y : Fin (d + 1) → ℤ} {u : Fin d → ℝ} {β : ℝ}
    (h : SameSigns V y u β) (hT : T ⊆ V) {k : ℕ} :
    spansMeetingFace (faceLists V) k y T = true ↔
      IsKFace (rationalPolytope V) k (rationalPolytope T) ∧
        (rationalPolytope T ∩ {x | u ⬝ᵥ x = β}).Nonempty := by
  simp only [spansMeetingFace, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨S, hS, h1, h2, h3⟩
    rw [(spansFace_iff hS hT).1 h3]
    exact ⟨(hasDim_iff hS).1 h1, (meets_iff h hS).1 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨S, hS, hST⟩ := exists_mem_faceLists_hull_eq h1.1
    rw [← hST] at h1 h2
    exact ⟨S, hS, (hasDim_iff hS).2 h1, (meets_iff h hS).2 h2, (spansFace_iff hS hT).2 hST.symm⟩

/-- The product of the denominators of the weights. -/
def commonDen (W : List (List ℕ × ℚ)) : ℕ := (W.map fun p => p.2.den).prod

theorem commonDen_ne_zero (W : List (List ℕ × ℚ)) : commonDen W ≠ 0 := by
  refine List.prod_ne_zero fun h => ?_
  obtain ⟨p, -, hp⟩ := List.mem_map.1 h
  exact p.2.den_ne_zero hp

/-- The sum of the weights of the `k`-faces that meet the candidate, multiplied by the product of
the denominators. -/
def scaledWeight (k : ℕ) (V : List (Fin d → ℚ)) (W : List (List ℕ × ℚ)) (y : Fin (d + 1) → ℤ) :
    ℤ :=
  (W.map fun p => if spansMeetingFace (faceLists V) k y (pointsAt V p.1) then
    p.2.num * ((commonDen W / p.2.den : ℕ) : ℤ) else 0).sum

/-- The sum of the weights of the `k`-faces of `P = conv V` that meet the hyperplane
`{x | ⟨u, x⟩ = β}`. -/
noncomputable def meetingWeight (k : ℕ) (V : List (Fin d → ℚ)) (W : List (List ℕ × ℚ))
    (u : Fin d → ℝ) (β : ℝ) : ℚ :=
  ∑ᶠ (F : Set (Fin d → ℝ))
    (_ : IsKFace (rationalPolytope V) k F ∧ (F ∩ {x | u ⬝ᵥ x = β}).Nonempty), faceWeight V W F

/-- The value `scaledWeight` gives the sum of the weights. -/
theorem mkRat_scaledWeight {V : List (Fin d → ℚ)} {y : Fin (d + 1) → ℤ} {u : Fin d → ℝ} {β : ℝ}
    (h : SameSigns V y u β) (k : ℕ) (W : List (List ℕ × ℚ)) :
    mkRat (scaledWeight k V W y) (commonDen W) = meetingWeight k V W u β := by
  classical
  have hD : (commonDen W : ℚ) ≠ 0 := by exact_mod_cast commonDen_ne_zero W
  have hfin : {F | IsKFace (rationalPolytope V) k F ∧
      (F ∩ {x | u ⬝ᵥ x = β}).Nonempty}.Finite :=
    (isPolytope_rationalPolytope V).finite_faces.subset fun F hF => hF.1.1
  rw [meetingWeight, finsum_faceWeight hfin, Rat.mkRat_eq_div, div_eq_iff (by exact_mod_cast hD),
    scaledWeight, ← List.sum_map_mul_right, Int.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, spansMeetingFace_iff h (pointsAt_subset V p.1)]
  split_ifs
  · have h1 : p.2.den ∣ commonDen W := List.dvd_prod (List.mem_map_of_mem hp)
    have h2 : (p.2.den : ℚ) ≠ 0 := by exact_mod_cast p.2.den_ne_zero
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h1 h2]
    conv_rhs => rw [← Rat.num_div_den p.2]
    ring
  · simp

/-! ### Polynomial time -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- The encoding of the input, in binary. -/
abbrev encWeighted (d : ℕ) : List (Fin d → ℚ) × List (List ℕ × ℚ) ↪ List Bool :=
  encPair (encList (encVec d encRat)) (encList (encPair (encList encNat) encRat))

@[fun_prop]
theorem computableInPolyTime_pointsAt {f : α → List (Fin d → ℚ)} {g : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList (encPoint d)))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun a => pointsAt (f a) (g a)) enc (encList (encPoint d)) := by
  have h1 : ComputableInPolyTime (fun p : α × ((Fin d → ℚ) × ℕ) => p.2.2)
      (encPair enc (encPair (encPoint d) encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  unfold pointsAt
  fun_prop

@[fun_prop]
theorem computableInPolyTime_meets {f : α → Fin (d + 1) → ℤ} {g : α → List (Fin d → ℚ)}
    (hf : ComputableInPolyTime f enc (encCandidate d))
    (hg : ComputableInPolyTime g enc (encList (encPoint d))) :
    ComputableInPolyTime (fun a => meets (f a) (g a)) enc encBool := by
  unfold meets
  fun_prop

@[fun_prop]
theorem computableInPolyTime_spansFace {f : α → List (List (Fin d → ℚ))}
    {g h : α → List (Fin d → ℚ)}
    (hf : ComputableInPolyTime f enc (encList (encList (encPoint d))))
    (hg : ComputableInPolyTime g enc (encList (encPoint d)))
    (hh : ComputableInPolyTime h enc (encList (encPoint d))) :
    ComputableInPolyTime (fun a => spansFace (f a) (g a) (h a)) enc encBool := by
  unfold spansFace
  fun_prop

@[fun_prop]
theorem computableInPolyTime_spansMeetingFace (k : ℕ) {f : α → List (List (Fin d → ℚ))}
    {g : α → Fin (d + 1) → ℤ} {h : α → List (Fin d → ℚ)}
    (hf : ComputableInPolyTime f enc (encList (encList (encPoint d))))
    (hg : ComputableInPolyTime g enc (encCandidate d))
    (hh : ComputableInPolyTime h enc (encList (encPoint d))) :
    ComputableInPolyTime (fun a => spansMeetingFace (f a) k (g a) (h a)) enc encBool := by
  unfold spansMeetingFace
  fun_prop

@[fun_prop]
theorem computableInPolyTime_commonDen {f : α → List (List ℕ × ℚ)}
    (hf : ComputableInPolyTime f enc (encList (encPair (encList encNat) encRat))) :
    ComputableInPolyTime (fun a => commonDen (f a)) enc encNat :=
  computableInPolyTime_list_prod (ComputableInPolyTime.mapWithInput
    (f := fun _ (p : List ℕ × ℚ) => p.2.den) hf
    (computableInPolyTime_rat_den ((ComputableInPolyTime.snd _ _).comp (.snd _ _))))

theorem computableInPolyTime_scaledWeight (k : ℕ) :
    ComputableInPolyTime (fun p : (List (Fin d → ℚ) × List (List ℕ × ℚ)) × (Fin (d + 1) → ℤ) =>
      scaledWeight k p.1.1 p.1.2 p.2) (encPair (encWeighted d) (encCandidate d)) encInt := by
  have hW : ComputableInPolyTime
      (fun p : (List (Fin d → ℚ) × List (List ℕ × ℚ)) × (Fin (d + 1) → ℤ) => p.1.2)
      (encPair (encWeighted d) (encCandidate d)) (encList (encPair (encList encNat) encRat)) :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hV : ComputableInPolyTime
      (fun p : (List (Fin d → ℚ) × List (List ℕ × ℚ)) × (Fin (d + 1) → ℤ) => p.1.1)
      (encPair (encWeighted d) (encCandidate d)) (encList (encPoint d)) :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  refine computableInPolyTime_list_sum (ComputableInPolyTime.mapWithInput
    (f := fun (p : (List (Fin d → ℚ) × List (List ℕ × ℚ)) × (Fin (d + 1) → ℤ))
      (q : List ℕ × ℚ) =>
        if spansMeetingFace (faceLists p.1.1) k p.2 (pointsAt p.1.1 q.1) then
          q.2.num * ((commonDen p.1.2 / q.2.den : ℕ) : ℤ) else 0) hW ?_)
  have hq : ComputableInPolyTime
      (fun p : ((List (Fin d → ℚ) × List (List ℕ × ℚ)) × (Fin (d + 1) → ℤ)) × (List ℕ × ℚ) =>
        p.2.2)
      (encPair (encPair (encWeighted d) (encCandidate d)) (encPair (encList encNat) encRat))
      encRat :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  refine ComputableInPolyTime.ite (encC := encBool) ?_
    (computableInPolyTime_int_mul (computableInPolyTime_rat_num hq)
    (computableInPolyTime_int_natCast (computableInPolyTime_nat_div
      ((computableInPolyTime_commonDen hW).comp (.fst _ _)) (computableInPolyTime_rat_den hq))))
    (.const _)
  exact computableInPolyTime_spansMeetingFace k
    ((computableInPolyTime_faceLists hV).comp (.fst _ _))
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
    (computableInPolyTime_pointsAt (hV.comp (.fst _ _)) ((ComputableInPolyTime.fst _ _).comp
      (.snd _ _)))

end PolyTime

/-! ### The algorithms -/

/-- The algorithm for the largest sum of weights (`max = true`) and the smallest sum of weights
(`max = false`) of `k`-faces. The output is `((u, β), s)` for the hyperplane `{x | ⟨u, x⟩ = β}`. -/
def optimalWeight (max : Bool) (d k : ℕ) (x : List (Fin d → ℚ) × List (List ℕ × ℚ)) :
    ((Fin d → ℤ) × ℤ) × ℚ :=
  let b := bestCandidate false
    (fun m n => (max && decide (m ≤ n)) || (!max && decide (n ≤ m))) 0 (scaledWeight k x.1 x.2) x.1
  (b.1, mkRat b.2 (commonDen x.2))

theorem computableInPolyTime_optimalWeight (max : Bool) (d k : ℕ) :
    ComputableInPolyTime (optimalWeight max d k) (encWeighted d)
      (encPair (encPair (encVec d encInt) encInt) encRat) := by
  have hr : ComputableInPolyTime
      (fun p : ℤ × ℤ => (max && decide (p.1 ≤ p.2)) || (!max && decide (p.2 ≤ p.1)))
      (encPair encInt encInt) encBool := by fun_prop
  have h : ComputableInPolyTime
      (fun x : List (Fin d → ℚ) × List (List ℕ × ℚ) => bestCandidate false
        (fun m n => (max && decide (m ≤ n)) || (!max && decide (n ≤ m))) 0
          (scaledWeight k x.1 x.2) x.1) (encWeighted d) (encPair (encHyperplane d) encInt) :=
    computableInPolyTime_bestCandidate false
      (r := fun m n : ℤ => (max && decide (m ≤ n)) || (!max && decide (n ≤ m))) 0
      (val := fun x : List (Fin d → ℚ) × List (List ℕ × ℚ) => scaledWeight k x.1 x.2)
      (ComputableInPolyTime.fst _ _) hr (computableInPolyTime_scaledWeight k)
  have h1 := (ComputableInPolyTime.fst (encHyperplane d) encInt).comp h
  have h2 := (ComputableInPolyTime.snd (encHyperplane d) encInt).comp h
  have h3 : ComputableInPolyTime
      (fun x : List (Fin d → ℚ) × List (List ℕ × ℚ) => commonDen x.2) (encWeighted d) encNat :=
    computableInPolyTime_commonDen (.snd _ _)
  have h4 := computableInPolyTime_mkRat (fun x => commonDen_ne_zero x.2) h2 h3
  unfold optimalWeight
  exact h1.prod h4

private theorem mkRat_le_mkRat {D : ℕ} (hD : D ≠ 0) {m n : ℤ} : mkRat m D ≤ mkRat n D ↔ m ≤ n := by
  have h : (0 : ℚ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  exact_mod_cast div_le_div_iff_of_pos_right (c := (D : ℚ)) (a := (m : ℚ)) (b := n) h

theorem optimalWeight_true_spec [NeZero d] (k : ℕ) (V : List (Fin d → ℚ))
    (W : List (List ℕ × ℚ)) :
    (optimalWeight true d k (V, W)).1.1 ≠ 0 ∧
      meetingWeight k V W (fun i => ((optimalWeight true d k (V, W)).1.1 i : ℝ))
        (optimalWeight true d k (V, W)).1.2 = (optimalWeight true d k (V, W)).2 ∧
      ∀ (u : Fin d → ℝ) (β : ℝ), u ≠ 0 →
        meetingWeight k V W u β ≤ (optimalWeight true d k (V, W)).2 := by
  obtain ⟨h1, -, h2, h3⟩ := bestCandidate_spec false
    (r := fun m n => (true && decide (m ≤ n)) || (!true && decide (n ≤ m))) 0 (V := V)
    (v := fun n : ℤ => mkRat n (commonDen W)) (F := meetingWeight k V W)
    (fun _ _ => by simp [mkRat_le_mkRat (commonDen_ne_zero W)])
    fun _ _ _ h => mkRat_scaledWeight h k W
  exact ⟨h1, h2.symm, fun u β hu => h3 u β hu (by simp)⟩

theorem optimalWeight_false_spec [NeZero d] (k : ℕ) (V : List (Fin d → ℚ))
    (W : List (List ℕ × ℚ)) :
    (optimalWeight false d k (V, W)).1.1 ≠ 0 ∧
      meetingWeight k V W (fun i => ((optimalWeight false d k (V, W)).1.1 i : ℝ))
        (optimalWeight false d k (V, W)).1.2 = (optimalWeight false d k (V, W)).2 ∧
      ∀ (u : Fin d → ℝ) (β : ℝ), u ≠ 0 →
        (optimalWeight false d k (V, W)).2 ≤ meetingWeight k V W u β := by
  obtain ⟨h1, -, h2, h3⟩ := bestCandidate_spec false
    (r := fun m n => (false && decide (m ≤ n)) || (!false && decide (n ≤ m))) 0 (V := V)
    (v := fun n : ℤ => OrderDual.toDual (mkRat n (commonDen W)))
    (F := fun u β => OrderDual.toDual (meetingWeight k V W u β))
    (fun _ _ => by simp [mkRat_le_mkRat (commonDen_ne_zero W)])
    fun _ _ _ h => congrArg OrderDual.toDual (mkRat_scaledWeight h k W)
  exact ⟨h1, h2.symm, fun u β hu => h3 u β hu (by simp)⟩

/-- **The largest sum of weights of faces that a hyperplane meets.** Let `d ≥ 1` and `k` be fixed.
There is a function, computable in polynomial time, with the following property. For every finite
list `V` of rational points in dimension `d` and every list `W` of rational weights it returns an
integer vector `u ≠ 0`, an integer `β` and a rational number `s` such that the sum of the weights of
the `(k + 1)`-faces of `P = conv V` that meet the hyperplane `{x | ⟨u, x⟩ = β}` is `s`, and for an
arbitrary real hyperplane this sum is at most `s`. -/
theorem exists_polyTime_max_faceWeight (d k : ℕ) [NeZero d] :
    ∃ f : List (Fin d → ℚ) × List (List ℕ × ℚ) → ((Fin d → ℤ) × ℤ) × ℚ,
      ComputableInPolyTime f
        (encPair (encList (encVec d encRat)) (encList (encPair (encList encNat) encRat)))
        (encPair (encPair (encVec d encInt) encInt) encRat) ∧
      ∀ (V : List (Fin d → ℚ)) (W : List (List ℕ × ℚ)), ∃ (u : Fin d → ℤ) (β : ℤ) (s : ℚ),
        f (V, W) = ((u, β), s) ∧ u ≠ 0 ∧
        ∑ᶠ (F : Set (Fin d → ℝ)) (_ : IsKFace (rationalPolytope V) (k + 1) F ∧
          (F ∩ {x | (fun i => (u i : ℝ)) ⬝ᵥ x = β}).Nonempty), faceWeight V W F = s ∧
        ∀ (u' : Fin d → ℝ) (β' : ℝ), u' ≠ 0 →
          ∑ᶠ (F : Set (Fin d → ℝ)) (_ : IsKFace (rationalPolytope V) (k + 1) F ∧
            (F ∩ {x | u' ⬝ᵥ x = β'}).Nonempty), faceWeight V W F ≤ s :=
  ⟨optimalWeight true d (k + 1), computableInPolyTime_optimalWeight true d (k + 1),
    fun V W => ⟨_, _, _, rfl, optimalWeight_true_spec (k + 1) V W⟩⟩

/-- **The smallest sum of weights of faces that a hyperplane meets.** Let `d ≥ 1` and `k` be fixed.
There is a function, computable in polynomial time, with the following property. For every finite
list `V` of rational points in dimension `d` and every list `W` of rational weights it returns an
integer vector `u ≠ 0`, an integer `β` and a rational number `s` such that the sum of the weights of
the `(k + 1)`-faces of `P = conv V` that meet the hyperplane `{x | ⟨u, x⟩ = β}` is `s`, and for an
arbitrary real hyperplane this sum is at least `s`. -/
theorem exists_polyTime_min_faceWeight (d k : ℕ) [NeZero d] :
    ∃ f : List (Fin d → ℚ) × List (List ℕ × ℚ) → ((Fin d → ℤ) × ℤ) × ℚ,
      ComputableInPolyTime f
        (encPair (encList (encVec d encRat)) (encList (encPair (encList encNat) encRat)))
        (encPair (encPair (encVec d encInt) encInt) encRat) ∧
      ∀ (V : List (Fin d → ℚ)) (W : List (List ℕ × ℚ)), ∃ (u : Fin d → ℤ) (β : ℤ) (s : ℚ),
        f (V, W) = ((u, β), s) ∧ u ≠ 0 ∧
        ∑ᶠ (F : Set (Fin d → ℝ)) (_ : IsKFace (rationalPolytope V) (k + 1) F ∧
          (F ∩ {x | (fun i => (u i : ℝ)) ⬝ᵥ x = β}).Nonempty), faceWeight V W F = s ∧
        ∀ (u' : Fin d → ℝ) (β' : ℝ), u' ≠ 0 →
          s ≤ ∑ᶠ (F : Set (Fin d → ℝ)) (_ : IsKFace (rationalPolytope V) (k + 1) F ∧
            (F ∩ {x | u' ⬝ᵥ x = β'}).Nonempty), faceWeight V W F :=
  ⟨optimalWeight false d (k + 1), computableInPolyTime_optimalWeight false d (k + 1),
    fun V W => ⟨_, _, _, rfl, optimalWeight_false_spec (k + 1) V W⟩⟩

end TopComb.PolytopeSections
