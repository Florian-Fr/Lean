module

public import TopComb.LogPath.Dyadic

/-!
# Column supports and the two incidence maps

Free coordinates carry the ambient mod-two boundary maps of diagram (8).
The top incidence map is injective by considering a longest edge.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution TopComb.BigradedReduction
open scoped Classical

namespace TopComb.LogPath

variable {I J : Type}

/-- Number of occupied entries in a sparse column. -/
def size (x : Vec I) := x.support.card

theorem size_unit (i : I) : size (unit i) = 1 := by
  simp [size,unit]

theorem size_add (x y : Vec I) : size (x+y) ≤ size x + size y :=
  (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

theorem coeff_one {x : Vec I} {i : I} (hi : i ∈ x.support) : x i = 1 := by
  have hn := Finsupp.mem_support_iff.mp hi
  have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact h _ hn

theorem expand (x : Vec I) : x = ∑ i ∈ x.support, unit i := by
  conv => lhs; rw [← x.sum_single]
  exact Finset.sum_congr rfl fun i hi => by rw [coeff_one hi]; rfl

theorem size_sum (s : Finset I) (f : I → Vec J) :
    size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [size]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (size_add _ _).trans (Nat.add_le_add_left ih _)

/-- A uniform bound on the support sizes of the columns. -/
def Sparse (f : Vec I →ₗ[K] Vec J) (n : ℕ) : Prop := ∀ i, size (f (unit i)) ≤ n

theorem Sparse.apply {f : Vec I →ₗ[K] Vec J} {n : ℕ} (h : Sparse f n) (x : Vec I) :
    size (f x) ≤ size x * n := by
  calc
    _ = size (∑ i ∈ x.support, f (unit i)) := by rw [← map_sum,← expand]
    _ ≤ ∑ _ ∈ x.support, n := (size_sum _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = _ := by simp [size]

theorem Sparse.comp {L : Type} {f : Vec I →ₗ[K] Vec J} {g : Vec J →ₗ[K] Vec L} {n m : ℕ}
    (hg : Sparse g m) (hf : Sparse f n) : Sparse (g.comp f) (n*m) :=
  fun i => (hg.apply _).trans (Nat.mul_le_mul_right _ (hf i))

theorem Sparse.add {f g : Vec I →ₗ[K] Vec J} {n m : ℕ} (hf : Sparse f n) (hg : Sparse g m) :
    Sparse (f+g) (n+m) :=
  fun i => (size_add _ _).trans (Nat.add_le_add (hf i) (hg i))

theorem size_toggle (x : Vec I) {i : I} (hi : i ∈ x.support) :
    (x + unit i).support = x.support.erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [unit,coeff_one hi,twice]
  simp [unit,h]

variable (A : Staircase I)

/-- Relation coordinates. -/
def edges := piece (Edge.degree (A := A)) Edge.birth

/-- Syzygy coordinates. -/
def triangles := piece (Tri.degree (A := A)) Tri.birth

/-- Endpoint incidence `p¹`. -/
def p₁ : Vec (Edge A) →ₗ[K] Vec A.Gen :=
  columns fun e => unit e.left + unit e.right

/-- Triangle incidence `p²`. -/
def p₂ : Vec (Tri A) →ₗ[K] Vec (Edge A) :=
  columns fun t => unit t.first + unit t.second + unit t.parent

@[simp] theorem p₁_unit (e : Edge A) :
    p₁ A (unit e) = unit e.left + unit e.right := columns_unit _ _

@[simp] theorem p₂_unit (t : Tri A) :
    p₂ A (unit t) = unit t.first + unit t.second + unit t.parent := columns_unit _ _

theorem sparse_p₁ : Sparse (p₁ A) 2 := by
  intro e
  rw [p₁_unit]
  simpa only [size_unit] using size_add (unit e.left) (unit e.right)

theorem sparse_p₂ : Sparse (p₂ A) 3 := by
  intro t
  rw [p₂_unit]
  exact (size_add _ _).trans (Nat.add_le_add (size_add _ _) le_rfl) |>.trans
    (by simp [size_unit])

theorem p₁_mem {i : ℤ} {s : Grade} {r : Vec (Edge A)} (h : r ∈ edges A i s) :
    p₁ A r ∈ A.generators i s := by
  refine map_supported _ (fun e he => ?_) h
  rw [p₁_unit]
  exact Submodule.add_mem _ (unit_mem_piece he.1 (le_sup_left.trans he.2))
    (unit_mem_piece he.1 (le_sup_right.trans he.2))

theorem p₂_mem {i : ℤ} {s : Grade} {z : Vec (Tri A)} (h : z ∈ triangles A i s) :
    p₂ A z ∈ edges A i s := by
  refine map_supported _ (fun t ht => ?_) h
  rw [p₂_unit]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (unit_mem_piece ht.1 (t.grade_le.1.trans ht.2))
    (unit_mem_piece ht.1 (t.grade_le.2.trans ht.2))) (unit_mem_piece ht.1 ht.2)

@[simp] theorem aug_p₁ (r : Vec (Edge A)) : A.aug (p₁ A r) = 0 := by
  rw [expand r,map_sum,map_sum]
  exact Finset.sum_eq_zero fun e _ => by
    rw [p₁_unit,map_add,Staircase.aug_unit,Staircase.aug_unit]
    exact twice _

@[simp] theorem p₁_p₂ (z : Vec (Tri A)) : p₁ A (p₂ A z) = 0 := by
  rw [expand z,map_sum,map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [p₂_unit,map_add,p₁_unit,Tri.first_left,Tri.second_right,Tri.common]
  rw [← add_assoc _ (unit t.second.left) (unit t.parent.right),twice_right,twice]

/-- The coefficient on a longest edge detects a triangle of maximal scale. -/
theorem p₂_injective : Function.Injective (p₂ A) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  by_contra hn
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image x.support Tri.q
    (Finsupp.support_nonempty_iff.mpr hn)
  rw [expand x,map_sum] at hx
  have h := DFunLike.congr_fun hx t.parent
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem t ht] at h
  · have h₁ : t.first ≠ t.parent := fun e => Nat.ne_of_lt (Nat.lt_succ_self _)
      (congrArg Edge.q e)
    have h₂ : t.second ≠ t.parent := fun e => Nat.ne_of_lt (Nat.lt_succ_self _)
      (congrArg Edge.q e)
    rw [p₂_unit] at h
    simp [unit,h₁,h₂] at h
  · intro u hu hne
    have h₁ : u.first ≠ t.parent := fun e =>
      (Nat.ne_of_lt (Nat.lt_succ_of_le (hm u hu))) (congrArg Edge.q e)
    have h₂ : u.second ≠ t.parent := fun e =>
      (Nat.ne_of_lt (Nat.lt_succ_of_le (hm u hu))) (congrArg Edge.q e)
    have h₃ : u.parent ≠ t.parent := fun e => hne (Tri.parent_injective e)
    rw [p₂_unit]
    simp [unit,h₁,h₂,h₃]

end TopComb.LogPath
