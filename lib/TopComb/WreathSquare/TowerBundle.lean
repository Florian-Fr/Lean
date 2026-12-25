module

public import TopComb.StiefelWhitney.Multiples
public import TopComb.WreathSquare.Bundle
public import TopComb.WreathSquare.Tower

/-!
# The bundles over the iterated spaces `(X × X × S^k)/±`

Over the spaces `WreathTower k m` there are the vector bundles

* `WreathTower.bundle k m` of rank `2^m`: the trivial line bundle for `m = 0`, and the wreath square
  of `bundle k m` for `m + 1` (`bundle_succ`, true by definition);
* `WreathTower.lineBundle k m j` of rank `2^j`, for `j < m`: the line bundle `σ` of the last double
  cover for `j = 0`, and the wreath square of `lineBundle k (m - 1) (j - 1)` for `j > 0`.

They lie in the inner product spaces `WreathTower.Ambient k m` and `WreathTower.LineAmbient k m j`,
which are defined by the same recursions; maps out of `bundle k (m + 1)` are given by
`ProjectionBundle.wreathDesc`.

In Sections 2 and 6 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, with `d = k + 1`,
the bundle `bundle k m` is the restriction of `ξ_{ℝ^d, 2^m}`, the sum of the bundle `λ_{d,m}` and a
trivial line bundle, and `lineBundle k m j` is the bundle `μ_{d,m}[m - j]`.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height

namespace TopComb

/-! ### Total classes and ranks -/

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r s : ℕ}

/-- The classes of a bundle do not depend on the number that is given as its rank. (Two such numbers
differ only if the base is empty.) -/
theorem HasRank.sw_congr (hr : E.HasRank r) (hs : E.HasRank s) (i : ℕ) : hr.sw i = hs.sw i := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
  · have := subsingleton_hRing (X := X)
    exact cls_injective i (Subsingleton.elim _ _)
  · obtain rfl : r = s := (hr x).symm.trans (hs x)
    rfl

theorem HasRank.totalSW_congr (hr : E.HasRank r) (hs : E.HasRank s) : hr.totalSW = hs.totalSW :=
  DFinsupp.ext fun i => by rw [totalSW_apply, totalSW_apply, hr.sw_congr hs]

/-- The components of the total class of degree greater than the rank vanish. -/
theorem HasRank.totalSW_apply_eq_zero (hr : E.HasRank r) {i : ℕ} (hi : r < i) :
    hr.totalSW i = 0 := by rw [totalSW_apply, hr.sw_eq_zero hi]

/-- **The wreath square of a multiple**: `w(S²(n E)) = w(S²E)^n`. -/
theorem HasRank.totalSW_wreath_copies (hr : E.HasRank r) (k n : ℕ) :
    ((hr.copies n).wreath k).totalSW = (hr.wreath k).totalSW ^ n := by
  induction n with
  | zero =>
    refine DFinsupp.ext fun i => ?_
    rw [pow_zero, totalSW_apply, ← cls_one]
    cases i with
    | zero => exact (cls_apply_same _ _).symm
    | succ i => rw [sw_eq_zero _ (by omega), cls_apply_ne (by omega)]
  | succ n ih =>
    have h : (E.copies (n + 1)).HasRank (n * r + r) := by
      rw [← Nat.succ_mul]
      exact hr.copies (n + 1)
    rw [pow_succ, ← ih, ← (hr.copies n).totalSW_wreath_sum hr,
      ← h.totalSW_wreath_eq ((hr.copies n).sum hr) (.copiesSucc E n)]
    exact totalSW_congr _ _

end ProjectionBundle

/-! ### The bundles -/

/-- A finite dimensional real inner product space, as a bundled type. -/
structure FiniteInnerSpace where
  /-- The underlying type. -/
  carrier : Type
  /-- The norm. -/
  [normed : NormedAddCommGroup carrier]
  /-- The inner product. -/
  [inner : InnerProductSpace ℝ carrier]
  /-- The dimension is finite. -/
  [finite : FiniteDimensional ℝ carrier]

/-- The space `V ⊕ V ⊗ ℝ^{k+1}` that contains the wreath squares of the bundles in `V`. -/
def FiniteInnerSpace.wreath (V : FiniteInnerSpace) (k : ℕ) : FiniteInnerSpace :=
  letI := V.normed
  letI := V.inner
  letI := V.finite
  ⟨WithLp 2 (V.carrier × PiLp 2 (fun _ : Fin (k + 1) => V.carrier))⟩

namespace WreathTower

open ProjectionBundle

/-- The bundled inner product spaces that contain the bundles `WreathTower.bundle k m`. -/
def ambientSpace (k : ℕ) : ℕ → FiniteInnerSpace
  | 0 => ⟨ℝ⟩
  | m + 1 => (ambientSpace k m).wreath k

/-- The inner product space that contains the fibres of `WreathTower.bundle k m`: it is `ℝ` for
`m = 0`, and `V ⊕ V ⊗ ℝ^{k+1}` with `V = Ambient k m` for `m + 1`. -/
def Ambient (k m : ℕ) : Type := (ambientSpace k m).carrier

instance (k m : ℕ) : NormedAddCommGroup (Ambient k m) := (ambientSpace k m).normed

instance (k m : ℕ) : InnerProductSpace ℝ (Ambient k m) := (ambientSpace k m).inner

instance (k m : ℕ) : FiniteDimensional ℝ (Ambient k m) := (ambientSpace k m).finite

/-- **The bundle of rank `2^m` over `WreathTower k m`**: the trivial line bundle over the point, and
`bundle k (m + 1)` is the wreath square of `bundle k m`. -/
def bundle (k : ℕ) : ∀ m, ProjectionBundle (WreathTower k m) (Ambient k m)
  | 0 => trivial (WreathTower k 0) ℝ
  | m + 1 => (bundle k m).wreath k

theorem bundle_zero (k : ℕ) : bundle k 0 = trivial (WreathTower k 0) ℝ := rfl

theorem bundle_succ (k m : ℕ) : bundle k (m + 1) = (bundle k m).wreath k := rfl

theorem hasRank_bundle (k m : ℕ) : (bundle k m).HasRank (2 ^ m) := by
  induction m with
  | zero => exact hasRank_trivial_real _
  | succ m ih =>
    rw [pow_succ, mul_two]
    exact ih.wreath k

/-- The bundled inner product spaces that contain the bundles `WreathTower.lineBundle k m j`. -/
def lineAmbientSpace (k : ℕ) : ℕ → ℕ → FiniteInnerSpace
  | 0, _ => ⟨ℝ⟩
  | _ + 1, 0 => ⟨EuclideanSpace ℝ (Fin (k + 1))⟩
  | m + 1, j + 1 => (lineAmbientSpace k m j).wreath k

/-- The inner product space that contains the fibres of `WreathTower.lineBundle k m j`. -/
def LineAmbient (k m j : ℕ) : Type := (lineAmbientSpace k m j).carrier

instance (k m j : ℕ) : NormedAddCommGroup (LineAmbient k m j) := (lineAmbientSpace k m j).normed

instance (k m j : ℕ) : InnerProductSpace ℝ (LineAmbient k m j) := (lineAmbientSpace k m j).inner

instance (k m j : ℕ) : FiniteDimensional ℝ (LineAmbient k m j) :=
  (lineAmbientSpace k m j).finite

/-- **The iterated wreath squares of the line bundles.** For `j < m` the bundle
`lineBundle k m j` over `WreathTower k m` is the `j`-fold wreath square of the line bundle `σ` of
the double cover over `WreathTower k (m - j)`. (For `m = 0` the value is the
trivial line bundle.) -/
def lineBundle (k : ℕ) : ∀ m j, ProjectionBundle (WreathTower k m) (LineAmbient k m j)
  | 0, _ => trivial (WreathTower k 0) ℝ
  | m + 1, 0 => wreathLine (WreathTower k m) k
  | m + 1, j + 1 => (lineBundle k m j).wreath k

theorem lineBundle_succ_zero (k m : ℕ) :
    lineBundle k (m + 1) 0 = wreathLine (WreathTower k m) k := rfl

theorem lineBundle_succ_succ (k m j : ℕ) :
    lineBundle k (m + 1) (j + 1) = (lineBundle k m j).wreath k := rfl

theorem hasRank_lineBundle (k : ℕ) {m j : ℕ} (hj : j < m) :
    (lineBundle k m j).HasRank (2 ^ j) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => exact hasRank_wreathLine _ k
    | succ j =>
      rw [pow_succ, mul_two]
      exact (ih (by omega)).wreath k

/-! ### Total classes -/

/-- The class `f ∈ H¹(WreathTower k (m + 1); 𝔽₂)` of the last double cover. -/
abbrev lastClass (k m : ℕ) : H (WreathTower k (m + 1)) 1 :=
  WreathSquare.firstClass (WreathTower k m) k

theorem totalSW_bundle_zero (k : ℕ) : (hasRank_bundle k 0).totalSW = 1 :=
  (hasRank_trivial_real (WreathTower k 0)).totalSW_trivial

theorem totalSW_bundle_succ (k m : ℕ) :
    (hasRank_bundle k (m + 1)).totalSW = ((hasRank_bundle k m).wreath k).totalSW :=
  HasRank.totalSW_congr (E := (bundle k m).wreath k) _ _

/-- The bundle `lineBundle k (m + 1) 0 = σ` has the total class `1 + f`. -/
theorem totalSW_lineBundle_zero (k m : ℕ) (h : 0 < m + 1) :
    (hasRank_lineBundle k h).totalSW = 1 + cls 1 (lastClass k m) :=
  totalSW_wreathLine (WreathTower k m) k

theorem totalSW_lineBundle_succ (k : ℕ) {m j : ℕ} (hj : j < m) (h : j + 1 < m + 1) :
    (hasRank_lineBundle k h).totalSW = ((hasRank_lineBundle k hj).wreath k).totalSW :=
  HasRank.totalSW_congr (E := (lineBundle k m j).wreath k) _ _

end WreathTower

end TopComb
