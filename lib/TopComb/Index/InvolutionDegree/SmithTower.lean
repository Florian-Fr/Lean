module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-!
# The Smith tower of an involution on a chain complex modulo two

Let `C` be a chain complex of vector spaces over `ℤ/2` with an involution `t`, let `s = 1 + t`, and
let `F` be a subcomplex on which `t` is the identity, such that `ker s = im s ⊕ F`. The example is
the singular chain complex of a space with an involution, with `F` the chains of the fixed set.

An invariant cycle `ζ` of degree `n` has a *tower*: `ζ = s cₙ + zₙ` with `zₙ ∈ F`, then
`∂ cₙ = s cₙ₋₁ + zₙ₋₁`, and so on down to degree `0`. The chains `zⱼ` are cycles of `F`, and

* `SmithComplex.exists_tower`: every invariant cycle has a tower;
* `SmithComplex.Tower.map`: equivariant chain maps carry towers to towers;
* `SmithComplex.Tower.exists_eq_d`: if every cycle of `s Cₙ₊₁` is the boundary of an element of
  `s Cₙ₊₂`, then the chains `zⱼ` of a tower of a boundary `ζ` are boundaries in `F`. So the classes
  of the `zⱼ` in the homology of `F` depend only on the class of `ζ`.

This is the connecting map of the Smith sequences (P. A. Smith; G. E. Bredon, *Introduction to
Compact Transformation Groups*, Chapter III), iterated and written for chains.
-/

@[expose] public section

namespace TopComb.InvolutionDegree

/-- A chain complex over `ℤ/2` with an endomorphism `s` (the sum of the identity and an
involution) and a subcomplex `F`, such that `ker s = im s ⊕ F`. -/
structure SmithComplex (C : ℕ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, Module (ZMod 2) (C n)] where
  /-- The boundary. -/
  d : ∀ n, C (n + 1) →ₗ[ZMod 2] C n
  /-- The sum of the identity and the involution. -/
  s : ∀ n, C n →ₗ[ZMod 2] C n
  /-- The fixed subcomplex. -/
  F : ∀ n, Submodule (ZMod 2) (C n)
  d_d : ∀ n x, d n (d (n + 1) x) = 0
  d_s : ∀ n x, d n (s (n + 1) x) = s n (d n x)
  d_mem : ∀ n, ∀ x ∈ F (n + 1), d n x ∈ F n
  s_mem : ∀ n, ∀ x ∈ F n, s n x = 0
  s_s : ∀ n x, s n (s n x) = 0
  exists_of_s : ∀ n x, s n x = 0 → ∃ y, ∃ z ∈ F n, x = s n y + z
  s_eq_zero : ∀ n x, s n x ∈ F n → s n x = 0

namespace SmithComplex

variable {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module (ZMod 2) (C n)]
  (K : SmithComplex C)

/-- In a vector space over `ℤ/2` every element is its own negative. -/
theorem add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- In a vector space over `ℤ/2`, `x + y = 0` means `x = y`. -/
theorem eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {x y : V}
    (h : x + y = 0) : x = y := by
  rw [← add_zero x, ← add_self y, ← add_assoc, h, zero_add]

/-- Cycles of degree `n`; in degree `0` every chain is a cycle. -/
def IsCycle : ∀ n, C n → Prop
  | 0, _ => True
  | n + 1, x => K.d n x = 0

theorem isCycle_d (n : ℕ) (x : C (n + 1)) : K.IsCycle n (K.d n x) := by
  cases n with
  | zero => trivial
  | succ n => exact K.d_d n x

variable {K} in
theorem IsCycle.add {n : ℕ} {x y : C n} (hx : K.IsCycle n x) (hy : K.IsCycle n y) :
    K.IsCycle n (x + y) := by
  cases n with
  | zero => trivial
  | succ n => exact (map_add _ x y).trans (by rw [hx, hy, add_zero])

variable {K} in
theorem IsCycle.s {n : ℕ} {x : C n} (hx : K.IsCycle n x) : K.IsCycle n (K.s n x) := by
  cases n with
  | zero => trivial
  | succ n => exact (K.d_s n x).trans (by rw [hx, map_zero])

theorem isCycle_zero (n : ℕ) : K.IsCycle n 0 := by
  cases n with
  | zero => trivial
  | succ n => exact map_zero _

/-- Two summands, one in the image of `s` and one in `F`, are determined by their sum. -/
theorem eq_of_s_add_eq {n : ℕ} {x x' z z' : C n} (hz : z ∈ K.F n) (hz' : z' ∈ K.F n)
    (h : K.s n x + z = K.s n x' + z') : K.s n (x + x') = 0 ∧ z = z' := by
  have h1 : K.s n (x + x') = z + z' := by
    refine eq_of_add_eq_zero ?_
    rw [map_add]
    calc K.s n x + K.s n x' + (z + z') = (K.s n x + z) + (K.s n x' + z') := by abel
      _ = 0 := by rw [h, add_self]
  have h2 := K.s_eq_zero n _ (h1 ▸ add_mem hz hz')
  exact ⟨h2, eq_of_add_eq_zero (h1.symm.trans h2)⟩

/-- A tower over the chain `ζ` of degree `n`, with the fixed chains `z`. -/
def Tower : ∀ n, C n → (∀ j, C j) → Prop
  | 0, ζ, z => z 0 ∈ K.F 0 ∧ ∃ c, ζ = K.s 0 c + z 0
  | n + 1, ζ, z => z (n + 1) ∈ K.F (n + 1) ∧ ∃ c, ζ = K.s (n + 1) c + z (n + 1) ∧
      Tower n (K.d n c) z

variable {K}

theorem Tower.mem {n : ℕ} {ζ : C n} {z : ∀ j, C j} (h : K.Tower n ζ z) :
    ∀ j ≤ n, z j ∈ K.F j := by
  induction n with
  | zero => rintro j hj; obtain rfl := Nat.le_zero.1 hj; exact h.1
  | succ n ih =>
    intro j hj
    obtain ⟨h1, c, -, h2⟩ := h
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact ih h2 j hj
    · exact h1

theorem Tower.congr {n : ℕ} {ζ : C n} {z z' : ∀ j, C j} (h : K.Tower n ζ z)
    (hz : ∀ j ≤ n, z j = z' j) : K.Tower n ζ z' := by
  induction n with
  | zero =>
    obtain ⟨h1, c, hc⟩ := h
    have h0 := hz 0 le_rfl
    exact ⟨h0 ▸ h1, c, h0 ▸ hc⟩
  | succ n ih =>
    obtain ⟨h1, c, hc, h2⟩ := h
    have h0 := hz (n + 1) le_rfl
    exact ⟨h0 ▸ h1, c, h0 ▸ hc, ih h2 fun j hj => hz j (hj.trans n.le_succ)⟩

/-- The bottom chain of a tower is invariant. -/
theorem Tower.s_eq_zero {n : ℕ} {ζ : C n} {z : ∀ j, C j} (h : K.Tower n ζ z) :
    K.s n ζ = 0 := by
  cases n with
  | zero =>
    obtain ⟨h1, c, rfl⟩ := h
    rw [map_add, K.s_s, K.s_mem _ _ h1, add_zero]
  | succ n =>
    obtain ⟨h1, c, rfl, -⟩ := h
    rw [map_add, K.s_s, K.s_mem _ _ h1, add_zero]

theorem Tower.add {n : ℕ} {ζ ζ' : C n} {z z' : ∀ j, C j} (h : K.Tower n ζ z)
    (h' : K.Tower n ζ' z') : K.Tower n (ζ + ζ') fun j => z j + z' j := by
  induction n with
  | zero =>
    obtain ⟨h1, c, rfl⟩ := h
    obtain ⟨h1', c', rfl⟩ := h'
    exact ⟨add_mem h1 h1', c + c', by rw [map_add, add_add_add_comm]⟩
  | succ n ih =>
    obtain ⟨h1, c, rfl, h2⟩ := h
    obtain ⟨h1', c', rfl, h2'⟩ := h'
    exact ⟨add_mem h1 h1', c + c', by rw [map_add, add_add_add_comm],
      by rw [map_add]; exact ih h2 h2'⟩

/-- The fixed chains of a tower over a cycle are cycles. -/
theorem Tower.isCycle {n : ℕ} {ζ : C n} {z : ∀ j, C j} (h : K.Tower n ζ z) (hζ : K.IsCycle n ζ) :
    ∀ j ≤ n, K.IsCycle j (z j) := by
  induction n with
  | zero => rintro j hj; obtain rfl := Nat.le_zero.1 hj; trivial
  | succ n ih =>
    intro j hj
    obtain ⟨h1, c, rfl, h2⟩ := h
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact ih h2 (K.isCycle_d n c) j hj
    · have h3 : K.s n (K.d n c) + K.d n (z (n + 1)) = K.s n 0 + 0 := by
        rw [← K.d_s, ← map_add, map_zero, add_zero]
        exact hζ
      exact (K.eq_of_s_add_eq (K.d_mem n _ h1) (zero_mem _) h3).2

variable (K) in
/-- Every invariant cycle has a tower. -/
theorem exists_tower {n : ℕ} {ζ : C n} (hζ : K.IsCycle n ζ) (hs : K.s n ζ = 0) :
    ∃ z, K.Tower n ζ z := by
  induction n with
  | zero =>
    obtain ⟨c, w, hw, h⟩ := K.exists_of_s 0 ζ hs
    refine ⟨fun j => if h : j = 0 then h ▸ w else 0, ?_, c, ?_⟩
    · simpa using hw
    · simpa using h
  | succ n ih =>
    obtain ⟨c, w, hw, rfl⟩ := K.exists_of_s (n + 1) ζ hs
    have h3 : K.s n (K.d n c) + K.d n w = K.s n 0 + 0 := by
      rw [← K.d_s, ← map_add, map_zero, add_zero]
      exact hζ
    have h4 := (K.eq_of_s_add_eq (K.d_mem n _ hw) (zero_mem _) h3).1
    rw [add_zero] at h4
    obtain ⟨z, hz⟩ := ih (K.isCycle_d n c) h4
    refine ⟨fun j => if h : j = n + 1 then h ▸ w else z j, ?_, c, ?_, hz.congr fun j hj => ?_⟩
    · simpa using hw
    · simp
    · rw [dite_eq_right (Nat.lt_succ_of_le hj).ne]

/-- Chain maps that commute with `s` and preserve the fixed subcomplexes carry towers to towers. -/
theorem Tower.map {D : ℕ → Type*} [∀ n, AddCommGroup (D n)] [∀ n, Module (ZMod 2) (D n)]
    {L : SmithComplex D} (φ : ∀ n, C n →ₗ[ZMod 2] D n) (hd : ∀ n x, φ n (K.d n x) = L.d n (φ _ x))
    (hs : ∀ n x, φ n (K.s n x) = L.s n (φ n x)) (hF : ∀ n, ∀ x ∈ K.F n, φ n x ∈ L.F n)
    {n : ℕ} {ζ : C n} {z : ∀ j, C j} (h : K.Tower n ζ z) :
    L.Tower n (φ n ζ) fun j => φ j (z j) := by
  induction n with
  | zero =>
    obtain ⟨h1, c, rfl⟩ := h
    exact ⟨hF _ _ h1, φ _ c, by rw [map_add, hs]⟩
  | succ n ih =>
    obtain ⟨h1, c, rfl, h2⟩ := h
    exact ⟨hF _ _ h1, φ _ c, by rw [map_add, hs], hd n c ▸ ih h2⟩

/-- The uniqueness of the tower, for chains `ζ` of the form `s ∂b + ∂x` with `x` fixed. -/
theorem Tower.exists_eq_d_of_eq {n : ℕ} {ζ : C n} {z : ∀ j, C j} (h : K.Tower n ζ z)
    {b x : C (n + 1)} (hx : x ∈ K.F (n + 1)) (hζ : ζ = K.s n (K.d n b) + K.d n x) :
    ∀ j ≤ n, ∃ y ∈ K.F (j + 1), z j = K.d j y := by
  induction n with
  | zero =>
    rintro j hj
    obtain rfl := Nat.le_zero.1 hj
    obtain ⟨h1, c, hc⟩ := h
    exact ⟨x, hx, (K.eq_of_s_add_eq h1 (K.d_mem 0 x hx) (hc.symm.trans hζ)).2⟩
  | succ n ih =>
    intro j hj
    obtain ⟨h1, c, hc, h2⟩ := h
    obtain ⟨h3, h4⟩ := K.eq_of_s_add_eq h1 (K.d_mem _ x hx) (hc.symm.trans hζ)
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · obtain ⟨b', x', hx', h5⟩ := K.exists_of_s _ _ h3
      refine ih h2 (b := b') hx' ?_ j hj
      have h6 := congrArg (K.d n) h5
      rwa [map_add, K.d_d, add_zero, map_add, K.d_s] at h6
    · exact ⟨x, hx, h4⟩

variable (K) in
/-- Every cycle of `s Cₙ` is the boundary of an element of `s Cₙ₊₁`. -/
def Vanishes (n : ℕ) : Prop :=
  ∀ a : C n, K.IsCycle n (K.s n a) → ∃ b, K.s n a = K.d n (K.s (n + 1) b)

/-- If `s a` is a cycle and `s C` has no homology in this degree, then `a` is a boundary up to an
element of `im s` and a fixed chain. -/
theorem Vanishes.exists_eq {n : ℕ} (h : K.Vanishes n) {a : C n} (ha : K.IsCycle n (K.s n a)) :
    ∃ b y, ∃ x ∈ K.F n, a = K.d n b + (K.s n y + x) := by
  obtain ⟨b, hb⟩ := h a ha
  obtain ⟨y, x, hx, h1⟩ := K.exists_of_s n (a + K.d n b) (by rw [map_add, hb, K.d_s, add_self])
  refine ⟨b, y, x, hx, ?_⟩
  rw [← h1, add_comm a, ← add_assoc, add_self, zero_add]

/-- **Uniqueness of the tower.** If `s C` has no homology in degree `n + 1`, then the fixed chains
of a tower over a boundary are boundaries of fixed chains. -/
theorem Tower.exists_eq_d {n : ℕ} (hV : K.Vanishes (n + 1)) {ζ : C n} {z : ∀ j, C j}
    (h : K.Tower n ζ z) {e : C (n + 1)} (he : ζ = K.d n e) :
    ∀ j ≤ n, ∃ y ∈ K.F (j + 1), z j = K.d j y := by
  have h1 : K.IsCycle (n + 1) (K.s (n + 1) e) := by
    change K.d n (K.s (n + 1) e) = 0
    rw [K.d_s, ← he, h.s_eq_zero]
  obtain ⟨b, y, x, hx, h2⟩ := hV.exists_eq h1
  refine h.exists_eq_d_of_eq (b := y) hx ?_
  rw [he, h2, map_add, K.d_d, zero_add, map_add, K.d_s]

/-- If `s C` has no homology in degree `n + 1`, then a cycle of degree `n` whose class is invariant
is homologous to an invariant cycle. -/
theorem Vanishes.exists_invariant {n : ℕ} (hV : K.Vanishes (n + 1)) {ζ : C n}
    (hζ : K.IsCycle n ζ) {e : C (n + 1)} (he : K.s n ζ = K.d n e) :
    ∃ b, K.IsCycle n (ζ + K.d n b) ∧ K.s n (ζ + K.d n b) = 0 := by
  have h1 : K.IsCycle (n + 1) (K.s (n + 1) e) := by
    change K.d n (K.s (n + 1) e) = 0
    rw [K.d_s, ← he, K.s_s]
  obtain ⟨b, y, x, hx, h2⟩ := hV.exists_eq h1
  refine ⟨y, hζ.add (K.isCycle_d n y), ?_⟩
  have h3 : K.s n ζ + 0 = K.s n (K.d n y) + K.d n x := by
    rw [add_zero, he, h2, map_add, K.d_d, zero_add, map_add, K.d_s]
  rw [map_add, ← map_add]
  exact (K.eq_of_s_add_eq (zero_mem _) (K.d_mem n x hx) h3).1

/-- If `C` has no homology in degree `n` and `s C` has none in degree `n + 1`, then `s C` has none
in degree `n`. -/
theorem Vanishes.of_succ {n : ℕ} (hV : K.Vanishes (n + 1))
    (hC : ∀ x, K.IsCycle n x → ∃ y, x = K.d n y) : K.Vanishes n := by
  intro a ha
  obtain ⟨e, he⟩ := hC _ ha
  have h1 : K.IsCycle (n + 1) (K.s (n + 1) e) := by
    change K.d n (K.s (n + 1) e) = 0
    rw [K.d_s, ← he, K.s_s]
  obtain ⟨b, y, x, hx, h2⟩ := hV.exists_eq h1
  have h3 : K.s n a + 0 = K.s n (K.d n y) + K.d n x := by
    rw [add_zero, he, h2, map_add, K.d_d, zero_add, map_add, K.d_s]
  refine ⟨y, ?_⟩
  have h4 := (K.eq_of_s_add_eq (zero_mem _) (K.d_mem n x hx) h3).1
  rw [K.d_s]
  rw [map_add] at h4
  exact eq_of_add_eq_zero h4

end SmithComplex

end TopComb.InvolutionDegree
