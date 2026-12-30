module

public import TopComb.PolytopeSections.CandidateHyperplanes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import all TopComb.TropicalConvexity.ColorfulProgramNPComplete

/-!
# Hyperplane sections with the largest number of faces, in polynomial time

Fix a dimension `d ≥ 1` and a number `k`. The input is a list `V` of rational points in dimension
`d`, and `P` is the convex hull of its elements.

* `TopComb.PolytopeSections.exists_polyTime_max_faceCount_section`: **a hyperplane section of `P`
  with the largest number of `k`-faces can be computed in polynomial time.**
* `TopComb.PolytopeSections.exists_polyTime_max_faceCount_halfspace`: **a closed halfspace with the
  origin on its boundary such that its intersection with `P` has the largest number of `k`-faces
  can be computed in polynomial time.**

The algorithms are the functions `maxSection` and `maxHalfspace`. The maximum is over all real
hyperplanes and halfspaces. The output has integer coordinates and contains the maximal number.

A rational number is encoded by its numerator and its denominator in lowest terms, in binary, and
lists and vectors are encoded entry by entry. The size of the input is thus the total bit length of
the coordinates, up to a constant factor. The points need not be vertices of `P`, and repetitions
are allowed. The empty list is allowed: then `P` is empty, all numbers of faces are `0`, and the
output is a hyperplane with the number `0`. In general, hyperplanes that do not meet `P` are allowed
in the maximum, and the empty set has no `k`-faces for all `k ≥ 0`.

The method is an evaluation of the finitely many sign patterns of hyperplanes on `V`, with the
candidates of `TopComb.PolytopeSections.candidates`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 1.3 (ii) and Section 4.1.
-/

@[expose] public section

open Set Convex Matrix Turing.MultiTapeTM Cslib.Complexity TopComb.TropicalConvexity
  TopComb.Computability

namespace TopComb.PolytopeSections

variable {d : ℕ}

/-! ### Optimization over the candidates -/

/-- The candidates `(β, u)` with `u ≠ 0`, and with `β = 0` if `central` is true. -/
def admissible (central : Bool) (y : Fin (d + 1) → ℤ) : Bool :=
  decide (normal y ≠ 0) && (!central || decide (y 0 = 0))

/-- The candidate with the best value, as a pair `((u, β), value)`. The relation `r` compares the
values, and `b₀` is the output if there is no candidate. -/
def bestCandidate {β : Type} (central : Bool) (r : β → β → Bool) (b₀ : β)
    (val : (Fin (d + 1) → ℤ) → β) (V : List (Fin d → ℚ)) : ((Fin d → ℤ) × ℤ) × β :=
  optimum (fun b b' => r b.2 b'.2) ((0, 0), b₀)
    (((candidates V).filter (admissible central)).map fun y => ((normal y, y 0), val y))

/-- If the value of a candidate is a function of the hyperplane that has the same value at
hyperplanes with the same signs, then `bestCandidate` finds an optimal hyperplane among all real
hyperplanes. -/
theorem bestCandidate_spec [NeZero d] {β : Type} {ι : Type*} [LinearOrder ι] (central : Bool)
    {r : β → β → Bool} (b₀ : β) {val : (Fin (d + 1) → ℤ) → β} {V : List (Fin d → ℚ)} {v : β → ι}
    {F : (Fin d → ℝ) → ℝ → ι} (hr : ∀ b b', r b b' = true ↔ v b ≤ v b')
    (hval : ∀ y u β, SameSigns V y u β → v (val y) = F u β) :
    let b := bestCandidate central r b₀ val V
    b.1.1 ≠ 0 ∧ (central = true → b.1.2 = 0) ∧ v b.2 = F (fun i => (b.1.1 i : ℝ)) b.1.2 ∧
      ∀ u β, u ≠ 0 → (central = true → β = 0) → F u β ≤ v b.2 := by
  intro b
  set l := ((candidates V).filter (admissible central)).map fun y => ((normal y, y 0), val y)
    with hl
  have h1 (u : Fin d → ℝ) (β : ℝ) (hu : u ≠ 0) (hβ : central = true → β = 0) :
      ∃ x ∈ l, v x.2 = F u β := by
    obtain ⟨y, hy, hs, h2, h3⟩ := exists_mem_candidates V u β
    refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hy, ?_⟩), hval y u β hs⟩
    cases central
    · simpa [admissible, h2] using hu
    · simpa [admissible, h2, h3, hβ rfl] using hu
  have hne : l ≠ [] := by
    obtain ⟨x, hx, -⟩ := h1 1 0 one_ne_zero fun _ => rfl
    exact List.ne_nil_of_mem hx
  obtain ⟨hb, hmax⟩ := optimum_spec (r := fun b b' : ((Fin d → ℤ) × ℤ) × β => r b.2 b'.2)
    (v := fun b => v b.2) (l := l) (fun b _ b' _ => hr b'.2 b.2) ((0, 0), b₀) hne
  change b ∈ l at hb
  refine ⟨?_, ?_, ?_, fun u β hu hβ => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hb
    rw [← hyb]
    have := (List.mem_filter.1 hy).2
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  · rintro rfl
    obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hb
    rw [← hyb]
    have := (List.mem_filter.1 hy).2
    simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa using this.2
  · obtain ⟨y, hy, hyb⟩ := List.mem_map.1 hb
    rw [← hyb]
    exact hval y _ _ (sameSigns_self V y)
  · obtain ⟨x, hx, hxF⟩ := h1 u β hu hβ
    rw [← hxF]
    exact hmax x hx

/-- The encoding of hyperplanes with integer coordinates, in binary. -/
abbrev encHyperplane (d : ℕ) : (Fin d → ℤ) × ℤ ↪ List Bool := encPair (encVec d encInt) encInt

theorem computableInPolyTime_bestCandidate {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} (central : Bool) {r : β → β → Bool} (b₀ : β)
    {val : α → (Fin (d + 1) → ℤ) → β} {f : α → List (Fin d → ℚ)}
    (hf : ComputableInPolyTime f enc (encList (encPoint d)))
    (hr : ComputableInPolyTime (fun p : β × β => r p.1 p.2) (encPair encB encB) encBool)
    (hval : ComputableInPolyTime (fun p : α × (Fin (d + 1) → ℤ) => val p.1 p.2)
      (encPair enc (encCandidate d)) encB) :
    ComputableInPolyTime (fun a => bestCandidate central r b₀ (val a) (f a)) enc
      (encPair (encHyperplane d) encB) := by
  have hn {γ : Type} {encC : γ ↪ List Bool} {g : γ → Fin (d + 1) → ℤ}
      (hg : ComputableInPolyTime g encC (encCandidate d)) :
      ComputableInPolyTime (fun c => normal (g c)) encC (encVec d encInt) :=
    computableInPolyTime_vec fun i => computableInPolyTime_vec_apply hg i.succ
  have h0 {γ : Type} {encC : γ ↪ List Bool} {g : γ → Fin (d + 1) → ℤ}
      (hg : ComputableInPolyTime g encC (encCandidate d)) :
      ComputableInPolyTime (fun c => g c 0) encC encInt := computableInPolyTime_vec_apply hg 0
  have h1 : ComputableInPolyTime (fun p : α × (Fin (d + 1) → ℤ) => admissible central p.2)
      (encPair enc (encCandidate d)) encBool := by
    have h2 := hn (ComputableInPolyTime.snd enc (encCandidate d))
    have h3 := h0 (ComputableInPolyTime.snd enc (encCandidate d))
    unfold admissible
    fun_prop
  refine computableInPolyTime_optimum
    (r := fun _ (b b' : ((Fin d → ℤ) × ℤ) × β) => r b.2 b'.2) ((0, 0), b₀) ?_ ?_
  · exact ComputableInPolyTime.mapWithInput
      (f := fun a y => ((normal y, y 0), val a y))
      (ComputableInPolyTime.filterWithInput (test := fun _ => admissible central)
        (computableInPolyTime_candidates hf) h1)
      (((hn (.snd _ _)).prod (h0 (.snd _ _))).prod hval)
  · exact hr.comp (((ComputableInPolyTime.snd _ _).comp (.snd _ _)).prod
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))))

/-! ### The numbers of faces -/

/-- The candidate contains all points of `S`. -/
def allOn (y : Fin (d + 1) → ℤ) (S : List (Fin d → ℚ)) : Bool :=
  S.all fun v => decide (value y v = 0)

/-- A point of `S` is strictly above the candidate. -/
def someAbove (y : Fin (d + 1) → ℤ) (S : List (Fin d → ℚ)) : Bool :=
  S.any fun v => decide (0 < value y v)

/-- A point of `S` is strictly below the candidate. -/
def someBelow (y : Fin (d + 1) → ℤ) (S : List (Fin d → ℚ)) : Bool :=
  S.any fun v => decide (value y v < 0)

section Signs

variable {V S : List (Fin d → ℚ)} {y : Fin (d + 1) → ℤ} {u : Fin d → ℝ} {β : ℝ}

theorem mem_of_mem_faceLists (hS : S ∈ faceLists V) {v : Fin d → ℚ} (hv : v ∈ S) : v ∈ V :=
  ((mem_iff_of_mem_faceLists hS).1 hv).1

theorem allOn_iff (h : SameSigns V y u β) (hS : S ∈ faceLists V) :
    allOn y S = true ↔ ∀ x ∈ rationalPolytope S, u ⬝ᵥ x = β := by
  have h1 := forall_eq_iff (A := {x | ∃ v ∈ S, realPoint v = x}) (c := β)
    (l := dotProductEquiv ℝ (Fin d) u)
  refine Iff.trans ?_ h1.symm
  simp only [allOn, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro h2 _ ⟨v, hv, rfl⟩
    exact (h.value_eq_zero_iff (mem_of_mem_faceLists hS hv)).1 (h2 v hv)
  · exact fun h2 v hv => (h.value_eq_zero_iff (mem_of_mem_faceLists hS hv)).2 (h2 _ ⟨v, hv, rfl⟩)

theorem someAbove_iff (h : SameSigns V y u β) (hS : S ∈ faceLists V) :
    someAbove y S = true ↔ ∃ x ∈ rationalPolytope S, β < u ⬝ᵥ x := by
  have h1 := exists_gt_iff (A := {x | ∃ v ∈ S, realPoint v = x}) (c := β)
    (l := dotProductEquiv ℝ (Fin d) u)
  refine Iff.trans ?_ h1.symm
  simp only [someAbove, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, h2⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (h.value_pos_iff (mem_of_mem_faceLists hS hv)).1 h2⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, h2⟩
    exact ⟨v, hv, (h.value_pos_iff (mem_of_mem_faceLists hS hv)).2 h2⟩

theorem someBelow_iff (h : SameSigns V y u β) (hS : S ∈ faceLists V) :
    someBelow y S = true ↔ ∃ x ∈ rationalPolytope S, u ⬝ᵥ x < β := by
  have h1 := exists_lt_iff (A := {x | ∃ v ∈ S, realPoint v = x}) (c := β)
    (l := dotProductEquiv ℝ (Fin d) u)
  refine Iff.trans ?_ h1.symm
  simp only [someBelow, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, h2⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (h.value_neg_iff (mem_of_mem_faceLists hS hv)).1 h2⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, h2⟩
    exact ⟨v, hv, (h.value_neg_iff (mem_of_mem_faceLists hS hv)).2 h2⟩

end Signs

/-- The number of the `k`-faces in the candidate and the `(k + 1)`-faces that cross it. -/
def sectionCount (k : ℕ) (V : List (Fin d → ℚ)) (y : Fin (d + 1) → ℤ) : ℕ :=
  (faceLists V).countP fun S => (hasDim (faceLists V) k S && allOn y S) ||
    (hasDim (faceLists V) (k + 1) S && (someAbove y S && someBelow y S))

/-- The number of the `k`-faces in the candidate or with a point above it, and the `(k + 1)`-faces
that cross the candidate. -/
def halfspaceCount (k : ℕ) (V : List (Fin d → ℚ)) (y : Fin (d + 1) → ℤ) : ℕ :=
  (faceLists V).countP fun S => (hasDim (faceLists V) k S && (someAbove y S || allOn y S)) ||
    (hasDim (faceLists V) (k + 1) S && (someAbove y S && someBelow y S))

/-- The value `sectionCount` is the number of the `k`-faces of the section. -/
theorem sectionCount_eq {V : List (Fin d → ℚ)} {y : Fin (d + 1) → ℤ} {u : Fin d → ℝ} {β : ℝ}
    (h : SameSigns V y u β) (k : ℕ) :
    sectionCount k V y = faceCount (rationalPolytope V ∩ {x | u ⬝ᵥ x = β}) k := by
  refine (countP_faceLists ?_ fun S hS => ?_).trans
    (faceCount_section (isPolytope_rationalPolytope V) (dotProductEquiv ℝ (Fin d) u) β k).symm
  · exact fun G hG => hG.elim (fun h => h.1.1) fun h => h.1.1
  · simp only [Bool.or_eq_true, Bool.and_eq_true, hasDim_iff hS, allOn_iff h hS,
      someAbove_iff h hS, someBelow_iff h hS]
    rfl

/-- The value `halfspaceCount` is the number of the `k`-faces of the halfspace section. -/
theorem halfspaceCount_eq {V : List (Fin d → ℚ)} {y : Fin (d + 1) → ℤ} {u : Fin d → ℝ} {β : ℝ}
    (h : SameSigns V y u β) (k : ℕ) :
    halfspaceCount k V y = faceCount (rationalPolytope V ∩ {x | β ≤ u ⬝ᵥ x}) k := by
  refine (countP_faceLists ?_ fun S hS => ?_).trans
    (faceCount_halfspace (isPolytope_rationalPolytope V) (dotProductEquiv ℝ (Fin d) u) β k).symm
  · exact fun G hG => hG.elim (fun h => h.1.1) fun h => h.1.1
  · simp only [Bool.or_eq_true, Bool.and_eq_true, hasDim_iff hS, allOn_iff h hS,
      someAbove_iff h hS, someBelow_iff h hS]
    rfl

section PolyTime

variable {α : Type} {enc : α ↪ List Bool} {f : α → Fin (d + 1) → ℤ} {g : α → List (Fin d → ℚ)}

@[fun_prop]
theorem computableInPolyTime_allOn (hf : ComputableInPolyTime f enc (encCandidate d))
    (hg : ComputableInPolyTime g enc (encList (encPoint d))) :
    ComputableInPolyTime (fun a => allOn (f a) (g a)) enc encBool := by
  unfold allOn
  fun_prop

@[fun_prop]
theorem computableInPolyTime_someAbove (hf : ComputableInPolyTime f enc (encCandidate d))
    (hg : ComputableInPolyTime g enc (encList (encPoint d))) :
    ComputableInPolyTime (fun a => someAbove (f a) (g a)) enc encBool := by
  unfold someAbove
  fun_prop

@[fun_prop]
theorem computableInPolyTime_someBelow (hf : ComputableInPolyTime f enc (encCandidate d))
    (hg : ComputableInPolyTime g enc (encList (encPoint d))) :
    ComputableInPolyTime (fun a => someBelow (f a) (g a)) enc encBool := by
  unfold someBelow
  fun_prop

theorem computableInPolyTime_sectionCount (k : ℕ) :
    ComputableInPolyTime (fun p : List (Fin d → ℚ) × (Fin (d + 1) → ℤ) => sectionCount k p.1 p.2)
      (encPair (encList (encPoint d)) (encCandidate d)) encNat := by
  refine ComputableInPolyTime.unary_to_binary.comp ?_
  fun_prop

theorem computableInPolyTime_halfspaceCount (k : ℕ) :
    ComputableInPolyTime
      (fun p : List (Fin d → ℚ) × (Fin (d + 1) → ℤ) => halfspaceCount k p.1 p.2)
      (encPair (encList (encPoint d)) (encCandidate d)) encNat := by
  refine ComputableInPolyTime.unary_to_binary.comp ?_
  fun_prop

end PolyTime

/-! ### The algorithms -/

/-- The algorithm for hyperplane sections. The output is `((u, β), N)` for the hyperplane
`{x | ⟨u, x⟩ = β}`. -/
def maxSection (d k : ℕ) (V : List (Fin d → ℚ)) : ((Fin d → ℤ) × ℤ) × ℕ :=
  bestCandidate false (fun m n => decide (m ≤ n)) 0 (sectionCount k V) V

/-- The algorithm for halfspaces with the origin on the boundary. The output is `(u, N)` for the
halfspace `{x | 0 ≤ ⟨u, x⟩}`. -/
def maxHalfspace (d k : ℕ) (V : List (Fin d → ℚ)) : (Fin d → ℤ) × ℕ :=
  let b := bestCandidate true (fun m n => decide (m ≤ n)) 0 (halfspaceCount k V) V
  (b.1.1, b.2)

theorem computableInPolyTime_maxSection (d k : ℕ) :
    ComputableInPolyTime (maxSection d k) (encList (encVec d encRat))
      (encPair (encPair (encVec d encInt) encInt) encNat) :=
  computableInPolyTime_bestCandidate false (r := fun m n => decide (m ≤ n)) 0 .id' (by fun_prop)
    (computableInPolyTime_sectionCount k)

theorem computableInPolyTime_maxHalfspace (d k : ℕ) :
    ComputableInPolyTime (maxHalfspace d k) (encList (encVec d encRat))
      (encPair (encVec d encInt) encNat) := by
  have h := computableInPolyTime_bestCandidate (d := d) true (r := fun m n => decide (m ≤ n)) 0
    .id' (by fun_prop) (computableInPolyTime_halfspaceCount k)
  exact (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)).comp h

theorem maxSection_spec [NeZero d] (k : ℕ) (V : List (Fin d → ℚ)) :
    (maxSection d k V).1.1 ≠ 0 ∧
      faceCount (rationalPolytope V ∩
        {x | (fun i => ((maxSection d k V).1.1 i : ℝ)) ⬝ᵥ x = (maxSection d k V).1.2}) k =
          (maxSection d k V).2 ∧
      ∀ (u : Fin d → ℝ) (β : ℝ), u ≠ 0 →
        faceCount (rationalPolytope V ∩ {x | u ⬝ᵥ x = β}) k ≤ (maxSection d k V).2 := by
  obtain ⟨h1, -, h2, h3⟩ := bestCandidate_spec false (r := fun m n => decide (m ≤ n)) 0
    (v := fun n : ℕ => n) (V := V)
    (F := fun u β => faceCount (rationalPolytope V ∩ {x | u ⬝ᵥ x = β}) k)
    (fun _ _ => decide_eq_true_iff) fun _ _ _ h => sectionCount_eq h k
  exact ⟨h1, h2.symm, fun u β hu => h3 u β hu (by simp)⟩

theorem maxHalfspace_spec [NeZero d] (k : ℕ) (V : List (Fin d → ℚ)) :
    (maxHalfspace d k V).1 ≠ 0 ∧
      faceCount (rationalPolytope V ∩
        {x | 0 ≤ (fun i => ((maxHalfspace d k V).1 i : ℝ)) ⬝ᵥ x}) k = (maxHalfspace d k V).2 ∧
      ∀ u : Fin d → ℝ, u ≠ 0 →
        faceCount (rationalPolytope V ∩ {x | 0 ≤ u ⬝ᵥ x}) k ≤ (maxHalfspace d k V).2 := by
  obtain ⟨h1, h0, h2, h3⟩ := bestCandidate_spec true (r := fun m n => decide (m ≤ n)) 0
    (v := fun n : ℕ => n) (V := V)
    (F := fun u β => faceCount (rationalPolytope V ∩ {x | β ≤ u ⬝ᵥ x}) k)
    (fun _ _ => decide_eq_true_iff) fun _ _ _ h => halfspaceCount_eq h k
  rw [h0 rfl, Int.cast_zero] at h2
  exact ⟨h1, h2.symm, fun u hu => h3 u 0 hu fun _ => rfl⟩

/-- **Sections with the largest number of `k`-faces.** Let `d ≥ 1` and `k` be fixed. There is a
function, computable in polynomial time, with the following property. For every finite list `V` of
rational points in dimension `d` it returns an integer vector `u ≠ 0`, an integer `β` and a number
`N` such that the section of the polytope `P = conv V` by the hyperplane `{x | ⟨u, x⟩ = β}` has
exactly `N` faces of dimension `k`, and the section of `P` by an arbitrary real hyperplane has at
most `N` faces of dimension `k`. -/
theorem exists_polyTime_max_faceCount_section (d k : ℕ) [NeZero d] :
    ∃ f : List (Fin d → ℚ) → ((Fin d → ℤ) × ℤ) × ℕ,
      ComputableInPolyTime f (encList (encVec d encRat))
        (encPair (encPair (encVec d encInt) encInt) encNat) ∧
      ∀ V : List (Fin d → ℚ), ∃ (u : Fin d → ℤ) (β : ℤ) (N : ℕ), f V = ((u, β), N) ∧ u ≠ 0 ∧
        faceCount (rationalPolytope V ∩ {x | (fun i => (u i : ℝ)) ⬝ᵥ x = β}) k = N ∧
        ∀ (u' : Fin d → ℝ) (β' : ℝ), u' ≠ 0 →
          faceCount (rationalPolytope V ∩ {x | u' ⬝ᵥ x = β'}) k ≤ N :=
  ⟨maxSection d k, computableInPolyTime_maxSection d k,
    fun V => ⟨_, _, _, rfl, maxSection_spec k V⟩⟩

/-- **Central halfspaces with the largest number of `k`-faces.** Let `d ≥ 1` and `k` be fixed.
There is a function, computable in polynomial time, with the following property. For every finite
list `V` of rational points in dimension `d` it returns an integer vector `u ≠ 0` and a number `N`
such that the intersection of the polytope `P = conv V` and the halfspace `{x | 0 ≤ ⟨u, x⟩}` has
exactly `N` faces of dimension `k`, and the intersection of `P` with an arbitrary closed halfspace
with the origin on its boundary has at most `N` faces of dimension `k`. -/
theorem exists_polyTime_max_faceCount_halfspace (d k : ℕ) [NeZero d] :
    ∃ f : List (Fin d → ℚ) → (Fin d → ℤ) × ℕ,
      ComputableInPolyTime f (encList (encVec d encRat)) (encPair (encVec d encInt) encNat) ∧
      ∀ V : List (Fin d → ℚ), ∃ (u : Fin d → ℤ) (N : ℕ), f V = (u, N) ∧ u ≠ 0 ∧
        faceCount (rationalPolytope V ∩ {x | 0 ≤ (fun i => (u i : ℝ)) ⬝ᵥ x}) k = N ∧
        ∀ u' : Fin d → ℝ, u' ≠ 0 →
          faceCount (rationalPolytope V ∩ {x | 0 ≤ u' ⬝ᵥ x}) k ≤ N :=
  ⟨maxHalfspace d k, computableInPolyTime_maxHalfspace d k,
    fun V => ⟨_, _, rfl, maxHalfspace_spec k V⟩⟩

end TopComb.PolytopeSections
