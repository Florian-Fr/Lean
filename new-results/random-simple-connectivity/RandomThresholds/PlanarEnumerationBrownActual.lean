import RandomThresholds.PlanarEnumerationBrownSeries
namespace RandomThresholds.PlanarEnumeration
open Finset
variable {V : Type} [LinearOrder V] [Finite V]

theorem diskConv_cast_eq {l r n : ℕ}
    (hl : ∀ i≤n,(rootedDiskCount V l i:ℚ)=brownCoeff l i)
    (hr : ∀ i≤n,(rootedDiskCount V r i:ℚ)=brownCoeff r i) :
    (diskConv V l r n:ℚ)=brownConv l r n := by
  unfold diskConv brownConv
  simp only [Nat.cast_sum,Nat.cast_mul]
  apply sum_congr rfl
  intro i _
  have hi := i.isLt
  rw [hl i.val (by omega),hr (n-i.val) (by omega)]

theorem boundaryRootCount_cast_eq {m n : ℕ} (hsize : n+m+5≤Nat.card V)
    (h : ∀ l<m,∀ i≤n,(rootedDiskCount V l i:ℚ)=brownCoeff l i) :
    (boundaryRootCount V m n:ℚ)=brownBoundary m n := by
  cases m with
  | zero =>
    rw [boundaryRootCount_triangle (by omega),brownBoundary_triangle]
    split_ifs <;> simp
  | succ m =>
    cases m with
    | zero =>
      rw [boundaryRootCount_quad (by omega),brownBoundary_quad,Nat.cast_mul,h 0 (by omega) n (by omega)]
      norm_num
    | succ k =>
      rw [boundaryRootCount_large (by omega),brownBoundary_large]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
      rw [h (k+1) (by omega) n (by omega)]
      congr 1
      apply sum_congr rfl
      intro i _
      have hi := i.isLt
      exact diskConv_cast_eq (h (k-i.val) (by omega)) (h i.val (by omega))

/-- Exact classical ordinary triangulation coefficients for the actual
finite quotient catalogue, uniformly over every ambient label universe
with at least one spare label. -/
theorem rootedDisk_count_brown (m n : ℕ) (hsize : n+m+5≤Nat.card V) :
    (rootedDiskCount V m n:ℚ)=brownCoeff m n := by
  suffices h : ∀ N : ℕ, ∀ m n : ℕ, 2*n+m=N → n+m+5≤Nat.card V →
      (rootedDiskCount V m n:ℚ)=brownCoeff m n by
    exact h _ m n rfl hsize
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m n hN hsize
    have hB : (boundaryRootCount V m n:ℚ)=brownBoundary m n := by
      apply boundaryRootCount_cast_eq hsize
      intro l hl i hi
      exact ih (2*i+l) (by omega) l i rfl (by omega)
    cases n with
    | zero =>
      rw [rootedDisk_zero_interior,hB,brownCoeff_zero]
    | succ n =>
      have hnext := ih (2*n+(m+1)) (by omega) (m+1) n rfl (by omega)
      have hConv : (diskConv V 0 m n:ℚ)=brownConv 0 m n := by
        apply diskConv_cast_eq
        · intro i hi
          exact ih (2*i+0) (by omega) 0 i rfl (by omega)
        · intro i hi
          exact ih (2*i+m) (by omega) m i rfl (by omega)
      have hrec := rootedDisk_tutte_recursion (V:=V) (m:=m) (n:=n) (by omega)
      have hrec' := congrArg (fun x : ℕ => (x:ℚ)) hrec
      simp only [Nat.cast_add] at hrec'
      rw [hnext,hB,hConv] at hrec'
      have hbr := brownCoeff_recursion m n
      linarith

/-- In particular the genuine disk count does not depend on redundant
ambient labels, and is exactly the coefficient of the formal Brown–Tutte
solution. -/
theorem rootedDisk_count_stable {W : Type} [LinearOrder W] [Finite W] (m n : ℕ)
    (hV : n+m+5≤Nat.card V) (hW : n+m+5≤Nat.card W) :
    rootedDiskCount V m n=rootedDiskCount W m n := by
  exact_mod_cast (rootedDisk_count_brown (V:=V) m n hV).trans (rootedDisk_count_brown (V:=W) m n hW).symm

#print axioms rootedDisk_count_brown
#print axioms rootedDisk_count_stable
end RandomThresholds.PlanarEnumeration
