module

public import CslibFrontier.Foundations.Data.List.SelectDistinct
public import TopComb.PolytopeSections.SectionFaceCounts
public import TopComb.PolytopeSections.SignRepresentatives
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.LinearAlgebra.Matrix.Dual
import all TopComb.TropicalConvexity.ColorfulProgramNPComplete

/-!
# Candidate hyperplanes and the faces of a rational polytope

Let `V` be a list of rational points in dimension `d` and `P` the convex hull of its elements. The
points need not be vertices of `P`, and `V` can have repetitions or be empty.

* `TopComb.PolytopeSections.rationalPolytope V`: the polytope `P`.
* `TopComb.PolytopeSections.candidates V`: a list of integer vectors `y` of length `d + 1`, which
  stand for the hyperplanes `{x | ⟨u, x⟩ = β}` with `β = y 0` and `u = (y 1, …, y d)`.
* `TopComb.PolytopeSections.exists_mem_candidates`: **for every real hyperplane there is a candidate
  that has the same signs at all points of `V`.** The signs of `β` and of the coordinates of `u` are
  also the same.
* `TopComb.PolytopeSections.faceLists V`: the lists of the points of `V` on the supporting
  candidates, without repetitions. By `isFace_hull_of_mem_faceLists`,
  `exists_mem_faceLists_hull_eq` and `eq_of_hull_eq` they correspond to the faces of `P`.
* `TopComb.PolytopeSections.hasDim`: the test for the dimension of a face, by inclusions of faces;
  see `hasDim_iff`.

For fixed `d` and a fixed dimension these lists and tests are computable in polynomial time.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Section 4.1.
-/

@[expose] public section

open Set Convex Matrix Turing.MultiTapeTM Cslib.Complexity TopComb.TropicalConvexity
  TopComb.Computability

namespace TopComb.PolytopeSections

variable {d : ℕ}

/-! ### Rational points -/

/-- A rational point as a real point. -/
def realPoint (v : Fin d → ℚ) : Fin d → ℝ := fun i => (v i : ℝ)

theorem realPoint_injective : Function.Injective (realPoint (d := d)) := fun _ _ h =>
  funext fun i => Rat.cast_injective (congrFun h i)

/-- The convex hull of the elements of a list of rational points. -/
def rationalPolytope (V : List (Fin d → ℚ)) : Set (Fin d → ℝ) :=
  convexHull ℝ {x | ∃ v ∈ V, realPoint v = x}

theorem isPolytope_rationalPolytope (V : List (Fin d → ℚ)) : IsPolytope (rationalPolytope V) := by
  classical
  refine ⟨V.toFinset.image realPoint, ?_⟩
  rw [rationalPolytope]
  congr 1
  ext x
  simp

theorem realPoint_mem {V : List (Fin d → ℚ)} {v : Fin d → ℚ} (hv : v ∈ V) :
    realPoint v ∈ rationalPolytope V := subset_convexHull ℝ _ ⟨v, hv, rfl⟩

theorem rationalPolytope_nonempty_iff {V : List (Fin d → ℚ)} :
    (rationalPolytope V).Nonempty ↔ V ≠ [] := by
  rw [rationalPolytope, convexHull_nonempty_iff]
  constructor
  · rintro ⟨_, v, hv, -⟩ rfl
    simp at hv
  · exact fun h => let ⟨v, hv⟩ := List.exists_mem_of_ne_nil V h; ⟨_, v, hv, rfl⟩

/-- The integer vector `(-D, D v)` for a rational point `v`, where `D` is the product of the
denominators of the coordinates. -/
def homVec (v : Fin d → ℚ) : Fin (d + 1) → ℤ :=
  Fin.cons (-∏ j, ((v j).den : ℤ)) fun i => (v i).num * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℤ)

/-- The scalar product of `y = (β, u)` and `homVec v`. It has the sign of `⟨u, v⟩ - β`. -/
def value (y : Fin (d + 1) → ℤ) (v : Fin d → ℚ) : ℤ := homVec v ⬝ᵥ y

theorem homVec_dotProduct_cons (v : Fin d → ℚ) (u : Fin d → ℝ) (β : ℝ) :
    (fun i => (homVec v i : ℝ)) ⬝ᵥ (Fin.cons β u : Fin (d + 1) → ℝ) =
      (∏ j, ((v j).den : ℝ)) * (u ⬝ᵥ realPoint v - β) := by
  have h (i : Fin d) : ((v i).num : ℝ) * ∏ j ∈ Finset.univ.erase i, ((v j).den : ℝ) =
      (v i : ℝ) * ∏ j, ((v j).den : ℝ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
    congr 1
    exact_mod_cast (Rat.mul_den_eq_num (v i)).symm
  simp only [dotProduct, Fin.sum_univ_succ, homVec, Fin.cons_zero, Fin.cons_succ, realPoint]
  push_cast
  simp only [h]
  rw [mul_sub, Finset.mul_sum, sub_eq_neg_add]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The normal vector `u` of the candidate `y = (β, u)`. -/
def normal (y : Fin (d + 1) → ℤ) : Fin d → ℤ := fun i => y i.succ

theorem value_cast (y : Fin (d + 1) → ℤ) (v : Fin d → ℚ) : ((value y v : ℤ) : ℝ) =
    (∏ j, ((v j).den : ℝ)) * ((fun i => (normal y i : ℝ)) ⬝ᵥ realPoint v - y 0) := by
  rw [← homVec_dotProduct_cons, value]
  have h : (fun i => (y i : ℝ)) = (Fin.cons (y 0 : ℝ) fun i => (normal y i : ℝ)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [normal]
  rw [← h]
  simp [dotProduct]

private theorem den_pos (v : Fin d → ℚ) : 0 < ∏ j, ((v j).den : ℝ) :=
  Finset.prod_pos fun j _ => by exact_mod_cast (v j).den_pos

/-! ### Candidates -/

/-- The candidate `y = (β', u')` has the same signs as the real hyperplane `{x | ⟨u, x⟩ = β}` at all
points of the list `V`. -/
def SameSigns (V : List (Fin d → ℚ)) (y : Fin (d + 1) → ℤ) (u : Fin d → ℝ) (β : ℝ) : Prop :=
  ∀ v ∈ V, SignType.sign (value y v) = SignType.sign (u ⬝ᵥ realPoint v - β)

theorem sameSigns_self (V : List (Fin d → ℚ)) (y : Fin (d + 1) → ℤ) :
    SameSigns V y (fun i => (normal y i : ℝ)) (y 0) := fun v _ => by
  rw [← sign_intCast (α := ℝ), value_cast, sign_mul, sign_pos (den_pos v), one_mul]

/-- The candidates for the hyperplanes: the integer representatives of the sign patterns for the
points of `V` and the coordinates. -/
def candidates (V : List (Fin d → ℚ)) : List (Fin (d + 1) → ℤ) :=
  signCandidates (d + 1) (V.map homVec ++ List.ofFn fun i => Pi.single i 1)

/-- **Every hyperplane has the signs of a candidate.** For every real vector `u` and every real
number `β` there is a candidate `(β', u')` such that `⟨u', v⟩ - β'` and `⟨u, v⟩ - β` have the same
sign for all `v` in `V`. Moreover `u' = 0` if and only if `u = 0`, and `β' = 0` if and only if
`β = 0`. -/
theorem exists_mem_candidates (V : List (Fin d → ℚ)) (u : Fin d → ℝ) (β : ℝ) :
    ∃ y ∈ candidates V, SameSigns V y u β ∧ (normal y = 0 ↔ u = 0) ∧ (y 0 = 0 ↔ β = 0) := by
  obtain ⟨y, hy, hsign⟩ := exists_mem_signCandidates
    (l := V.map homVec ++ List.ofFn fun i => Pi.single i 1)
    (fun i => List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)) (Fin.cons β u)
  have h1 (i : Fin (d + 1)) : SignType.sign (y i) =
      SignType.sign ((Fin.cons β u : Fin (d + 1) → ℝ) i) := by
    have h := hsign (Pi.single i 1) (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
    have h2 : (fun j => ((Pi.single i 1 : Fin (d + 1) → ℤ) j : ℝ)) = Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rwa [h2, single_one_dotProduct, single_one_dotProduct] at h
  have h2 (i : Fin (d + 1)) : y i = 0 ↔ (Fin.cons β u : Fin (d + 1) → ℝ) i = 0 := by
    rw [← sign_eq_zero_iff, h1, sign_eq_zero_iff]
  refine ⟨y, hy, fun v hv => ?_, ?_, by simpa using h2 0⟩
  · have h := hsign (homVec v) (List.mem_append_left _ (List.mem_map_of_mem hv))
    rwa [homVec_dotProduct_cons, sign_mul, sign_pos (den_pos v), one_mul] at h
  · simp only [funext_iff, normal, Pi.zero_apply]
    exact forall_congr' fun i => by simpa using h2 i.succ

namespace SameSigns

variable {V : List (Fin d → ℚ)} {y : Fin (d + 1) → ℤ} {u : Fin d → ℝ} {β : ℝ} {v : Fin d → ℚ}

theorem value_eq_zero_iff (h : SameSigns V y u β) (hv : v ∈ V) :
    value y v = 0 ↔ u ⬝ᵥ realPoint v = β := by
  rw [← sign_eq_zero_iff, h v hv, sign_eq_zero_iff, sub_eq_zero]

theorem value_pos_iff (h : SameSigns V y u β) (hv : v ∈ V) :
    0 < value y v ↔ β < u ⬝ᵥ realPoint v := by
  rw [← sign_eq_one_iff, h v hv, sign_eq_one_iff, sub_pos]

theorem value_neg_iff (h : SameSigns V y u β) (hv : v ∈ V) :
    value y v < 0 ↔ u ⬝ᵥ realPoint v < β := by
  rw [← sign_eq_neg_one_iff, h v hv, sign_eq_neg_one_iff, sub_neg]

end SameSigns

/-! ### Faces -/

/-- The points of `V` on the candidate `y`. -/
def onHyperplane (V : List (Fin d → ℚ)) (y : Fin (d + 1) → ℤ) : List (Fin d → ℚ) :=
  V.filter fun v => decide (value y v = 0)

/-- The lists of the points of `V` on the supporting candidates, that is, the candidates `(β, u)`
with `⟨u, v⟩ ≤ β` for all `v` in `V`. Each list occurs once. -/
def faceLists (V : List (Fin d → ℚ)) : List (List (Fin d → ℚ)) :=
  let L := ((candidates V).filter fun y => V.all fun v => decide (value y v ≤ 0)).map
    (onHyperplane V)
  selectDistinct L (List.replicate L.length true)

theorem nodup_faceLists (V : List (Fin d → ℚ)) : (faceLists V).Nodup := nodup_selectDistinct _ _

theorem mem_faceLists {V S : List (Fin d → ℚ)} : S ∈ faceLists V ↔
    ∃ y ∈ candidates V, (∀ v ∈ V, value y v ≤ 0) ∧ onHyperplane V y = S := by
  rw [faceLists, mem_selectDistinct_replicate]
  simp [and_assoc]

/-- The points of `V` on a supporting hyperplane span the face of the hyperplane. -/
private theorem hull_onHyperplane {V : List (Fin d → ℚ)} {y : Fin (d + 1) → ℤ} {u : Fin d → ℝ}
    {β : ℝ} (h : SameSigns V y u β) (hy : ∀ v ∈ V, value y v ≤ 0) :
    IsFace (rationalPolytope V) (rationalPolytope (onHyperplane V y)) ∧
      rationalPolytope (onHyperplane V y) = {x ∈ rationalPolytope V | u ⬝ᵥ x = β} := by
  have h1 : ∀ x ∈ {x | ∃ v ∈ V, realPoint v = x}, dotProductEquiv ℝ (Fin d) u x ≤ β := by
    rintro _ ⟨v, hv, rfl⟩
    exact not_lt.1 fun h2 => absurd ((h.value_pos_iff hv).2 h2) (not_lt.2 (hy v hv))
  have h2 : rationalPolytope (onHyperplane V y) =
      {x ∈ rationalPolytope V | dotProductEquiv ℝ (Fin d) u x = β} := by
    rw [rationalPolytope, rationalPolytope, ← convexHull_sep_eq h1]
    congr 1
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp only [onHyperplane, List.mem_filter, decide_eq_true_eq] at hv
      exact ⟨⟨v, hv.1, rfl⟩, (h.value_eq_zero_iff hv.1).1 hv.2⟩
    · rintro ⟨⟨v, hv, rfl⟩, hvβ⟩
      refine ⟨v, ?_, rfl⟩
      simp only [onHyperplane, List.mem_filter, decide_eq_true_eq]
      exact ⟨hv, (h.value_eq_zero_iff hv).2 hvβ⟩
  exact ⟨by rw [h2]; exact isFace_convexHull_of_forall_le h1, h2⟩

/-- The elements of `faceLists V` give faces. -/
theorem isFace_hull_of_mem_faceLists {V S : List (Fin d → ℚ)} (hS : S ∈ faceLists V) :
    IsFace (rationalPolytope V) (rationalPolytope S) := by
  obtain ⟨y, -, hy, rfl⟩ := mem_faceLists.1 hS
  exact (hull_onHyperplane (sameSigns_self V y) hy).1

/-- An element of `faceLists V` contains all points of `V` in the face. -/
theorem mem_iff_of_mem_faceLists {V S : List (Fin d → ℚ)} (hS : S ∈ faceLists V) {v : Fin d → ℚ} :
    v ∈ S ↔ v ∈ V ∧ realPoint v ∈ rationalPolytope S := by
  obtain ⟨y, -, hy, rfl⟩ := mem_faceLists.1 hS
  refine ⟨fun h => ⟨List.mem_of_mem_filter h, realPoint_mem h⟩, fun ⟨h1, h2⟩ => ?_⟩
  rw [(hull_onHyperplane (sameSigns_self V y) hy).2] at h2
  simp only [onHyperplane, List.mem_filter, decide_eq_true_eq]
  exact ⟨h1, ((sameSigns_self V y).value_eq_zero_iff h1).2 h2.2⟩

/-- Every face is given by an element of `faceLists V`. -/
theorem exists_mem_faceLists_hull_eq {V : List (Fin d → ℚ)} {G : Set (Fin d → ℝ)}
    (hG : IsFace (rationalPolytope V) G) : ∃ S ∈ faceLists V, rationalPolytope S = G := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨y, hy, hsign, -⟩ := exists_mem_candidates V 0 1
    have h (v) (hv : v ∈ V) : value y v < 0 := (hsign.value_neg_iff hv).2 (by simp)
    refine ⟨_, mem_faceLists.2 ⟨y, hy, fun v hv => (h v hv).le, rfl⟩, ?_⟩
    rw [← not_nonempty_iff_eq_empty, rationalPolytope_nonempty_iff, not_not, onHyperplane,
      List.filter_eq_nil_iff]
    exact fun v hv => by simpa using (h v hv).ne
  · obtain ⟨l, β, hl, rfl⟩ := exists_supporting hG hne
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ (Fin d)).surjective l
    obtain ⟨y, hy, hsign, -⟩ := exists_mem_candidates V u β
    have h (v) (hv : v ∈ V) : value y v ≤ 0 := by
      by_contra! h1
      exact absurd (hl _ ⟨v, hv, rfl⟩) (not_le.2 ((hsign.value_pos_iff hv).1 h1))
    exact ⟨_, mem_faceLists.2 ⟨y, hy, h, rfl⟩, (hull_onHyperplane hsign h).2⟩

theorem subset_of_hull_subset {V S T : List (Fin d → ℚ)} (hS : S ∈ faceLists V)
    (hT : T ∈ faceLists V) (h : rationalPolytope S ⊆ rationalPolytope T) : S ⊆ T := fun v hv => by
  rw [mem_iff_of_mem_faceLists hS] at hv
  exact (mem_iff_of_mem_faceLists hT).2 ⟨hv.1, h hv.2⟩

theorem hull_mono {S T : List (Fin d → ℚ)} (h : S ⊆ T) :
    rationalPolytope S ⊆ rationalPolytope T :=
  convexHull_mono fun _ ⟨v, hv, hx⟩ => ⟨v, h hv, hx⟩

/-- Different elements of `faceLists V` give different faces. -/
theorem eq_of_hull_eq {V S T : List (Fin d → ℚ)} (hS : S ∈ faceLists V) (hT : T ∈ faceLists V)
    (h : rationalPolytope S = rationalPolytope T) : S = T := by
  have h1 (v : Fin d → ℚ) : v ∈ S ↔ v ∈ T := by
    rw [mem_iff_of_mem_faceLists hS, mem_iff_of_mem_faceLists hT, h]
  obtain ⟨y, -, -, rfl⟩ := mem_faceLists.1 hS
  obtain ⟨z, -, -, rfl⟩ := mem_faceLists.1 hT
  refine List.filter_congr fun v hv => ?_
  rw [Bool.eq_iff_iff]
  simpa [onHyperplane, hv] using h1 v

/-- The number of the faces with a property, as a number of elements of `faceLists V`. -/
theorem countP_faceLists {V : List (Fin d → ℚ)} {p : List (Fin d → ℚ) → Bool}
    {q : Set (Fin d → ℝ) → Prop} (hq : ∀ G, q G → IsFace (rationalPolytope V) G)
    (h : ∀ S ∈ faceLists V, p S = true ↔ q (rationalPolytope S)) :
    (faceLists V).countP p = {G | q G}.ncard := by
  classical
  have h1 : {G | q G} = rationalPolytope '' ((faceLists V).filter p).toFinset := by
    ext G
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
    constructor
    · intro hG
      obtain ⟨S, hS, rfl⟩ := exists_mem_faceLists_hull_eq (hq G hG)
      exact ⟨S, ⟨hS, (h S hS).2 hG⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hp⟩, rfl⟩
      exact (h S hS).1 hp
  rw [h1, InjOn.ncard_image, ncard_coe_finset,
    List.toFinset_card_of_nodup ((nodup_faceLists V).filter p), List.countP_eq_length_filter]
  intro S hS T hT hST
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hS hT
  exact eq_of_hull_eq hS.1 hT.1 hST

/-! ### Dimensions -/

section Dimension

variable {X : Type} [DecidableEq X]

/-- The test for a proper inclusion of the sets of elements. -/
def isProperSublist (S T : List X) : Bool :=
  (S.all fun x => decide (x ∈ T)) && T.any fun x => decide (x ∉ S)

/-- The elements of `L` with a chain of `k` properly smaller nonempty elements. -/
def hasDimGE (L : List (List X)) : ℕ → List X → Bool
  | 0, S => !S.isEmpty
  | k + 1, S => L.any fun T => isProperSublist T S && hasDimGE L k T

/-- The test for faces of dimension `k`. -/
def hasDim (L : List (List X)) (k : ℕ) (S : List X) : Bool :=
  hasDimGE L k S && !hasDimGE L (k + 1) S

end Dimension

private theorem isProperSublist_iff {V S T : List (Fin d → ℚ)} (hS : S ∈ faceLists V)
    (hT : T ∈ faceLists V) :
    isProperSublist S T = true ↔ rationalPolytope S ⊂ rationalPolytope T := by
  simp only [isProperSublist, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  rw [ssubset_iff_subset_not_subset]
  refine and_congr ⟨fun h => hull_mono h, fun h => subset_of_hull_subset hS hT h⟩
    ⟨fun ⟨v, hv, hvS⟩ h => hvS (subset_of_hull_subset hT hS h hv), fun h => ?_⟩
  by_contra! h1
  exact h (hull_mono h1)

theorem hasDimGE_iff {V S : List (Fin d → ℚ)} (hS : S ∈ faceLists V) {k : ℕ} :
    hasDimGE (faceLists V) k S = true ↔
      (rationalPolytope S).Nonempty ∧ k ≤ affineDim (rationalPolytope S) := by
  induction k generalizing S with
  | zero => simp [hasDimGE, rationalPolytope_nonempty_iff]
  | succ k ih =>
    rw [succ_le_affineDim_iff (isPolytope_rationalPolytope V) (isFace_hull_of_mem_faceLists hS)]
    simp only [hasDimGE, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨T, hT, h1, h2⟩
      exact ⟨_, isFace_hull_of_mem_faceLists hT, (isProperSublist_iff hT hS).1 h1, (ih hT).1 h2⟩
    · rintro ⟨F, hF, h1, h2⟩
      obtain ⟨T, hT, rfl⟩ := exists_mem_faceLists_hull_eq hF
      exact ⟨T, hT, (isProperSublist_iff hT hS).2 h1, (ih hT).2 h2⟩

/-- The test `hasDim` finds the faces of dimension `k`. -/
theorem hasDim_iff {V S : List (Fin d → ℚ)} (hS : S ∈ faceLists V) {k : ℕ} :
    hasDim (faceLists V) k S = true ↔ IsKFace (rationalPolytope V) k (rationalPolytope S) := by
  rw [hasDim, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hasDimGE_iff hS,
    hasDimGE_iff hS, isKFace_iff]
  have := isFace_hull_of_mem_faceLists hS
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨this, h1, by by_contra h4; exact h3 ⟨h1, by omega⟩⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨h1, h2.ge⟩, fun h3 => by omega⟩

/-! ### Polynomial time -/

/-- The encoding of rational points in dimension `d`, in binary. -/
abbrev encPoint (d : ℕ) : (Fin d → ℚ) ↪ List Bool := encVec d encRat

/-- The encoding of candidates, in binary. -/
abbrev encCandidate (d : ℕ) : (Fin (d + 1) → ℤ) ↪ List Bool := encVec (d + 1) encInt

variable {α : Type} {enc : α ↪ List Bool}

theorem computableInPolyTime_homVec {f : α → Fin d → ℚ}
    (hf : ComputableInPolyTime f enc (encPoint d)) :
    ComputableInPolyTime (fun a => homVec (f a)) enc (encCandidate d) := by
  have hden (j : Fin d) : ComputableInPolyTime (fun a => ((f a j).den : ℤ)) enc encInt :=
    computableInPolyTime_int_natCast
      (computableInPolyTime_rat_den (computableInPolyTime_vec_apply hf j))
  refine computableInPolyTime_vec_cons
    (computableInPolyTime_int_neg (computableInPolyTime_finset_prod _ fun j _ => hden j))
    (computableInPolyTime_vec fun i => computableInPolyTime_int_mul
      (computableInPolyTime_rat_num (computableInPolyTime_vec_apply hf i))
      (computableInPolyTime_finset_prod _ fun j _ => hden j))

@[fun_prop]
theorem computableInPolyTime_value {f : α → Fin (d + 1) → ℤ} {g : α → Fin d → ℚ}
    (hf : ComputableInPolyTime f enc (encCandidate d))
    (hg : ComputableInPolyTime g enc (encPoint d)) :
    ComputableInPolyTime (fun a => value (f a) (g a)) enc encInt :=
  computableInPolyTime_dotProduct (computableInPolyTime_homVec hg) hf

@[fun_prop]
theorem computableInPolyTime_candidates {f : α → List (Fin d → ℚ)}
    (hf : ComputableInPolyTime f enc (encList (encPoint d))) :
    ComputableInPolyTime (fun a => candidates (f a)) enc (encList (encCandidate d)) := by
  refine computableInPolyTime_signCandidates
    ((ComputableInPolyTime.listAppend _).comp (ComputableInPolyTime.prod ?_ (.const _)))
  exact ComputableInPolyTime.mapWithInput (f := fun _ => homVec) hf
    (computableInPolyTime_homVec (.snd _ _))

@[fun_prop]
theorem computableInPolyTime_faceLists {f : α → List (Fin d → ℚ)}
    (hf : ComputableInPolyTime f enc (encList (encPoint d))) :
    ComputableInPolyTime (fun a => faceLists (f a)) enc (encList (encList (encPoint d))) := by
  have h1 : ComputableInPolyTime (fun p : α × (Fin (d + 1) → ℤ) =>
      (f p.1).all fun v => decide (value p.2 v ≤ 0)) (encPair enc (encCandidate d)) encBool :=
    ComputableInPolyTime.allWithInput (hf.comp (.fst _ _))
      (test := fun (p : α × (Fin (d + 1) → ℤ)) v => decide (value p.2 v ≤ 0)) (by fun_prop)
  have h2 : ComputableInPolyTime (fun p : α × (Fin (d + 1) → ℤ) => onHyperplane (f p.1) p.2)
      (encPair enc (encCandidate d)) (encList (encPoint d)) :=
    ComputableInPolyTime.filterWithInput (hf.comp (.fst _ _))
      (test := fun (p : α × (Fin (d + 1) → ℤ)) v => decide (value p.2 v = 0)) (by fun_prop)
  have h3 : ComputableInPolyTime (fun a => ((candidates (f a)).filter fun y =>
      (f a).all fun v => decide (value y v ≤ 0)).map (onHyperplane (f a))) enc
      (encList (encList (encPoint d))) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput
      (computableInPolyTime_candidates hf) h1) h2
  have h4 : ComputableInPolyTime (fun L : List (List (Fin d → ℚ)) =>
      selectDistinct L (List.replicate L.length true)) (encList (encList (encPoint d)))
      (encList (encList (encPoint d))) :=
    (computableInPolyTime_selectDistinct _).comp
      (ComputableInPolyTime.id'.prod ((ComputableInPolyTime.bitsReplicate true).comp
        (.length_list _)))
  exact h4.comp h3

section Dimension

variable {X : Type} [DecidableEq X] {encX : X ↪ List Bool}

@[fun_prop]
theorem computableInPolyTime_isProperSublist {f g : α → List X}
    (hf : ComputableInPolyTime f enc (encList encX))
    (hg : ComputableInPolyTime g enc (encList encX)) :
    ComputableInPolyTime (fun a => isProperSublist (f a) (g a)) enc encBool := by
  unfold isProperSublist
  fun_prop

theorem computableInPolyTime_hasDimGE (k : ℕ) {f : α → List (List X)} {g : α → List X}
    (hf : ComputableInPolyTime f enc (encList (encList encX)))
    (hg : ComputableInPolyTime g enc (encList encX)) :
    ComputableInPolyTime (fun a => hasDimGE (f a) k (g a)) enc encBool := by
  have h : ComputableInPolyTime (fun p : List (List X) × List X => hasDimGE p.1 k p.2)
      (encPair (encList (encList encX)) (encList encX)) encBool := by
    induction k with
    | zero =>
      simp only [hasDimGE]
      fun_prop
    | succ k ih =>
      refine ComputableInPolyTime.anyWithInput
        (test := fun (p : List (List X) × List X) T => isProperSublist T p.2 && hasDimGE p.1 k T)
        (.fst _ _) ?_
      have h1 : ComputableInPolyTime (fun p : (List (List X) × List X) × List X =>
          hasDimGE p.1.1 k p.2) (encPair (encPair (encList (encList encX)) (encList encX))
            (encList encX)) encBool :=
        ih.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))
      fun_prop
  exact h.comp (hf.prod hg)

@[fun_prop]
theorem computableInPolyTime_hasDim (k : ℕ) {f : α → List (List X)} {g : α → List X}
    (hf : ComputableInPolyTime f enc (encList (encList encX)))
    (hg : ComputableInPolyTime g enc (encList encX)) :
    ComputableInPolyTime (fun a => hasDim (f a) k (g a)) enc encBool := by
  have h1 := computableInPolyTime_hasDimGE k hf hg
  have h2 := computableInPolyTime_hasDimGE (k + 1) hf hg
  unfold hasDim
  fun_prop

end Dimension

end TopComb.PolytopeSections
