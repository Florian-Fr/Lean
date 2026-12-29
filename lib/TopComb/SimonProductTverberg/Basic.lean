module

public import TopComb.Index.Crosspolytope
public import TopComb.Index.Products.Regular

@[expose] public section

/-!
# Rectangular Tverberg families in Cartesian products of simplices
S. Simon, *Topological Tverberg Theorems for Products of Polytopes*,
arXiv:2608.02979v2, Sections 1–3.
-/

noncomputable section

open Set Finset MvPolynomial
open TopComb.Products TopComb.Examples

namespace TopComb.SimonProductTverberg

/-- The ambient Cartesian product of coordinate spaces. -/
abbrev Ambient {k : ℕ} (n : Fin k → ℕ) := ∀ i, Fin (n i + 1) → ℝ

/-- The Cartesian product of the simplices. -/
def simplexProduct {k : ℕ} (n : Fin k → ℕ) : Set (Ambient n) :=
  {x | ∀ i, x i ∈ Simplex (n i)}

/-- Coincident grid points with pairwise disjoint supports in each factor. -/
def HasPoints {k d : ℕ} {n : Fin k → ℕ} {A : Fin k → Type}
    (f : Ambient n → Fin d → ℝ) : Prop :=
  ∃ x : ∀ i, A i → Fin (n i + 1) → ℝ,
    (∀ i a, x i a ∈ Simplex (n i)) ∧
    (∀ i a b, a ≠ b → Disjoint (supp (x i a)) (supp (x i b))) ∧
    ∃ y, ∀ a : (∀ i, A i), f (fun i => x i (a i)) = y

/-- The actual rectangular face-product formulation, not a simplex on grid vertices. -/
def HasFamily {k d : ℕ} {n : Fin k → ℕ} {A : Fin k → Type}
    (f : Ambient n → Fin d → ℝ) : Prop :=
  ∃ σ : ∀ i, A i → Finset (Fin (n i + 1)),
    (∀ i a, (σ i a).Nonempty) ∧
    (∀ i a b, a ≠ b → Disjoint (σ i a) (σ i b)) ∧
    ∃ y, ∀ a : (∀ i, A i), y ∈ f '' {x | ∀ i, x i ∈ face (σ i (a i))}

/-- Coincident grid points furnish a rectangular family, by taking their supports. -/
theorem HasPoints.hasFamily {k d : ℕ} {n : Fin k → ℕ} {A : Fin k → Type}
    {f : Ambient n → Fin d → ℝ}
    (h : HasPoints (A := A) f) : HasFamily (A := A) f := by
  obtain ⟨x, hx, hd, y, hy⟩ := h
  exact ⟨fun i a => supp (x i a),
    fun i a => supp_nonempty_of_mem_Simplex (hx i a), hd, y,
    fun a => ⟨fun i => x i (a i), fun i => mem_face_supp (hx i (a i)), hy a⟩⟩

/-- The dimensions permit a rectangular family for every continuous map. -/
def Admissible {k : ℕ} (A : Fin k → Type) (d : ℕ) (n : Fin k → ℕ) : Prop :=
  ∀ f : Ambient n → Fin d → ℝ, ContinuousOn f (simplexProduct n) →
    HasFamily (A := A) f

section Binary

variable {k d : ℕ} {m : Fin k → ℕ}

private theorem zmod_two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- The two disjoint points of the simplex parametrized by a sphere. -/
def binaryPoint {q : ℕ} (x : Sphere q) (b : ZMod 2) : Fin (q + 2) → ℝ :=
  boundaryCoords (if b = 0 then x else -x)

theorem binaryPoint_mem {q : ℕ} (x : Sphere q) (b : ZMod 2) :
    binaryPoint x b ∈ Simplex (q + 1) := boundaryCoords_simplex _

theorem continuous_binaryPoint (q : ℕ) (b : ZMod 2) :
    Continuous (fun x : Sphere q => binaryPoint x b) := by
  rcases zmod_two_cases b with rfl | rfl
  · simpa [binaryPoint] using continuous_boundaryCoords q
  · simpa [binaryPoint, Function.comp_def] using (continuous_boundaryCoords q).comp continuous_neg

theorem binaryPoint_neg {q : ℕ} (x : Sphere q) (b : ZMod 2) :
    binaryPoint (-x) b = binaryPoint x (b + 1) := by
  rcases zmod_two_cases b with rfl | rfl <;>
    simp [binaryPoint, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem binaryPoint_disjoint {q : ℕ} (x : Sphere q) {a b : ZMod 2} (hab : a ≠ b) :
    Disjoint (supp (binaryPoint x a)) (supp (binaryPoint x b)) := by
  have h := boundarySphereMap_disjoint q x
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · exact (hab rfl).elim
  · simpa [binaryPoint, boundarySphereMap] using h
  · simpa [binaryPoint, boundarySphereMap] using h.symm
  · exact (hab rfl).elim

/-- The point in a rectangle indexed by b of a binary configuration. -/
def gridPoint (x : ∀ i, Sphere (m i)) (b : Fin k → ZMod 2) :
    Ambient (fun i => m i + 1) := fun i => binaryPoint (x i) (b i)

theorem gridPoint_mem (x : ∀ i, Sphere (m i)) (b : Fin k → ZMod 2) :
    gridPoint x b ∈ simplexProduct (fun i => m i + 1) :=
  fun _ => binaryPoint_mem _ _

theorem continuous_gridPoint (b : Fin k → ZMod 2) :
    Continuous (fun x : (∀ i, Sphere (m i)) => gridPoint x b) :=
  continuous_pi fun i => (continuous_binaryPoint _ _).comp (continuous_apply i)

theorem gridPoint_update_neg (x : ∀ i, Sphere (m i)) (i : Fin k) (b : Fin k → ZMod 2) :
    gridPoint (Function.update x i (-x i)) b = gridPoint x (b + Pi.single i 1) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [gridPoint, binaryPoint_neg]
  · simp [gridPoint, Function.update_of_ne hj, Pi.single_eq_of_ne hj]

/-- The centered grid of values is the test map into copies of the reduced regular
representation of the elementary abelian 2-group. -/
def testMap (f : Ambient (fun i => m i + 1) → Fin d → ℝ)
    (x : ∀ i, Sphere (m i)) (l : Fin d) (b : Fin k → ZMod 2) : ℝ :=
  f (gridPoint x b) l - (2 ^ k : ℝ)⁻¹ * ∑ c, f (gridPoint x c) l

theorem continuous_testMap {f : Ambient (fun i => m i + 1) → Fin d → ℝ}
    (hf : ContinuousOn f (simplexProduct (fun i => m i + 1))) :
    Continuous (testMap f) := by
  have hc (b : Fin k → ZMod 2) (l : Fin d) :
      Continuous (fun x : (∀ i, Sphere (m i)) => f (gridPoint x b) l) :=
    (continuous_apply l).comp
      (hf.comp_continuous (continuous_gridPoint b) (fun x => gridPoint_mem x b))
  exact continuous_pi fun l => continuous_pi fun b =>
    (hc b l).sub (continuous_const.mul (continuous_finsetSum _ fun c _ => hc c l))

theorem sum_testMap (f : Ambient (fun i => m i + 1) → Fin d → ℝ)
    (x : ∀ i, Sphere (m i)) (l : Fin d) : ∑ b, testMap f x l b = 0 := by
  have hcard : (Fintype.card (Fin k → ZMod 2) : ℝ) = 2 ^ k := by simp [ZMod.card]
  simp only [testMap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard]
  field_simp
  ring

theorem testMap_update_neg (f : Ambient (fun i => m i + 1) → Fin d → ℝ)
    (x : ∀ i, Sphere (m i)) (i : Fin k) (l : Fin d) (b : Fin k → ZMod 2) :
    testMap f (Function.update x i (-x i)) l b = testMap f x l (b + Pi.single i 1) := by
  simp only [testMap, gridPoint_update_neg]
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl

theorem points_of_testMap_zero {f : Ambient (fun i => m i + 1) → Fin d → ℝ}
    {x : ∀ i, Sphere (m i)} (hx : testMap f x = 0) :
    HasPoints (A := fun _ => ZMod 2) f := by
  refine ⟨fun i b => binaryPoint (x i) b,
    fun _ _ => binaryPoint_mem _ _, fun _ _ _ h => binaryPoint_disjoint _ h,
    fun l => (2 ^ k : ℝ)⁻¹ * ∑ c, f (gridPoint x c) l, fun b => ?_⟩
  funext l
  exact sub_eq_zero.mp (congrFun (congrFun hx l) b)

/-- Simon's polynomial criterion (Propositions 2.1 and 3.1) for binary singleton factors.
A Dickson coefficient with exponent bounded by m forces a rectangular Tverberg family for
the product of simplices of dimensions m i + 1. -/
theorem exists_points_binary_of_not_mem {m : Fin k → ℕ}
    (h : Dickson.nonzeroForms k ^ d ∉ Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m i + 1))) :
    ∀ f : Ambient (fun i => m i + 1) → Fin d → ℝ,
      ContinuousOn f (simplexProduct (fun i => m i + 1)) →
      HasPoints (A := fun _ => ZMod 2) f := by
  intro f hf
  have hFH : (Dickson.nonzeroForms k ^ d * ∏ j : Fin 0, ∑ i ∈ Fin.elim0 j, MvPolynomial.X i) ∉
      Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m i + 1)) := by simpa using h
  obtain ⟨x, hFx, -⟩ := exists_zero_regular m Fin.elim0 hFH (testMap f)
    (fun _ => Fin.elim0) (continuous_testMap hf) continuous_const (sum_testMap f)
    (testMap_update_neg f) (fun _ _ j => j.elim0)
  exact points_of_testMap_zero hFx

/-- The corresponding face-product theorem. -/
theorem admissible_binary_of_not_mem {m : Fin k → ℕ}
    (h : Dickson.nonzeroForms k ^ d ∉ Ideal.span (Set.range fun i => MvPolynomial.X i ^ (m i + 1))) :
    Admissible (fun _ => ZMod 2) d (fun i => m i + 1) :=
  fun f hf => (exists_points_binary_of_not_mem h f hf).hasFamily

end Binary

end TopComb.SimonProductTverberg
