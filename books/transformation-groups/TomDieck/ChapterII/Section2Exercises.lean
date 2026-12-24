module

public import TopComb.EquivariantHomotopy.RelativeHomotopySets.InverseExtension
public import TopComb.EquivariantHomotopy.RelativeHomotopySets.PointedSquares

/-!
# Chapter II, Section 2: relative homotopy sets and two exercises

T. tom Dieck, *Transformation Groups*, Section II.2:

* the sets `π_q(h, b)` of a map, whose elements are represented by the diagrams (2.2) (p. 105);
* (2.11), Exercises 4 and 5 (p. 110).

`G`-homotopies are parametrized as `I × X`. A `G`-map or a `G`-homotopy which is given on a subspace
`A ⊆ X` is a function on `X` or `I × X`, of which only the continuity and the equivariance on `A` or
`I × A` are used. The statement that `X ∖ A` is a numerable free `G`-space is
`MilnorJoin.IsNumerablePrincipal`, for the space `complementSub A` with the points of `X ∖ A`.
-/

public section

noncomputable section

open Set Topology unitInterval TopComb

namespace TomDieck

/-- **Display II(2.2)** (p. 105): two diagrams of pointed maps `a : S^{q-1} → B`, `c : Dᵠ → Y` with
`c = h a` on `S^{q-1}` represent the same element of `π_q(h, b)` if and only if they are joined by
a homotopy of such diagrams. -/
theorem display_II_2_2 {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] {h : C(B, Y)} {b : B}
    {q : ℕ} [NeZero q] (s s' : PointedSquare h b q) :
    (Quotient.mk _ s : SquareHomotopySet h b q) = Quotient.mk _ s' ↔
      ∃ (a : C(I × CubeDisk.boundary q, B)) (c : C(I × CubeDisk q, Y)),
        (∀ t (x : CubeDisk.boundary q), c (t, x) = h (a (t, x))) ∧
        (∀ t, a (t, CubeDisk.corner q) = b) ∧ (∀ x, a (0, x) = s.1.1 x) ∧
        (∀ x, a (1, x) = s'.1.1 x) ∧ (∀ x, c (0, x) = s.1.2 x) ∧ ∀ x, c (1, x) = s'.1.2 x :=
  Quotient.eq.trans (PointedSquare.joined_iff s s')

/-- **II §2, p. 105**: a `0`-connected map `h : B → Y` is `n`-connected, `n ≥ 1`, if and only if
`π_q(h, b) = 0` for `1 ≤ q ≤ n` and any `b`. -/
theorem unnumbered_II_2_p105 {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] {h : C(B, Y)}
    (h0 : h.IsNConnected 0) {n : ℕ} : h.IsNConnected n ↔
      ∀ (q : ℕ) [NeZero q], q ≤ n → ∀ b, Subsingleton (SquareHomotopySet h b q) :=
  isNConnected_iff_subsingleton_squareHomotopySet h0

universe u w

section Exercise4

variable {G : Type w} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {A : Set X} {Y Z : Type*} [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] [ContinuousSMul G Z]

/-- **Exercise II(2.11), 4 (i)** (p. 110). Let `A ⊆ X` be a `G`-cofibration and `p : Y → Z` an
equivariant homotopy equivalence. Given `G`-maps `f_A : A → Y`, `h : X → Z` and a `G`-homotopy
`H_A : h | A ≃ p f_A`, there are a `G`-map `f : X → Y` extending `f_A` and a `G`-homotopy
`H : h ≃ p f` extending `H_A`. -/
theorem exercise_II_2_11_4_i (hcof : IsGCofibration G A) (p : GMap G Y Z)
    (hp : ∃ q : GMap G Z Y, IsGHomotopic G (q.1.comp p.1) (ContinuousMap.id Y) ∧
      IsGHomotopic G (p.1.comp q.1) (ContinuousMap.id Z)) (h : GMap G X Z) (fA : X → Y)
    (hfc : ContinuousOn fA A) (hfG : ∀ (g : G), ∀ a ∈ A, fA (g • a) = g • fA a) (HA : I × X → Z)
    (hHc : ContinuousOn HA (univ ×ˢ A))
    (hHG : ∀ (g : G) t, ∀ a ∈ A, HA (t, g • a) = g • HA (t, a)) (hH0 : ∀ a ∈ A, HA (0, a) = h.1 a)
    (hH1 : ∀ a ∈ A, HA (1, a) = p.1 (fA a)) :
    ∃ (f : GMap G X Y) (H : C(I × X, Z)), (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧
      (∀ x, H (0, x) = h.1 x) ∧ (∀ x, H (1, x) = p.1 (f.1 x)) ∧ (∀ a ∈ A, f.1 a = fA a) ∧
      ∀ t, ∀ a ∈ A, H (t, a) = HA (t, a) :=
  exists_gMap_extension_of_equiv hcof p hp h fA hfc hfG HA hHc hHG hH0 hH1

/-- **Exercise II(2.11), 4 (ii)** (p. 110). The statement of (i) for a `G`-map `p : Y → Z` which is
an ordinary homotopy equivalence, if `X ∖ A` is a numerable free `G`-space. -/
theorem exercise_II_2_11_4_ii [IsTopologicalGroup G] [ContinuousSMul G Y]
    (hcof : IsGCofibration G A)
    (hfree : MilnorJoin.IsNumerablePrincipal G (complementSub A hcof.2.1)) (p : GMap G Y Z)
    (hp : ∃ e : ContinuousMap.HomotopyEquiv Y Z, e.toFun = p.1) (h : GMap G X Z) (fA : X → Y)
    (hfc : ContinuousOn fA A) (hfG : ∀ (g : G), ∀ a ∈ A, fA (g • a) = g • fA a) (HA : I × X → Z)
    (hHc : ContinuousOn HA (univ ×ˢ A))
    (hHG : ∀ (g : G) t, ∀ a ∈ A, HA (t, g • a) = g • HA (t, a)) (hH0 : ∀ a ∈ A, HA (0, a) = h.1 a)
    (hH1 : ∀ a ∈ A, HA (1, a) = p.1 (fA a)) :
    ∃ (f : GMap G X Y) (H : C(I × X, Z)), (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧
      (∀ x, H (0, x) = h.1 x) ∧ (∀ x, H (1, x) = p.1 (f.1 x)) ∧ (∀ a ∈ A, f.1 a = fA a) ∧
      ∀ t, ∀ a ∈ A, H (t, a) = HA (t, a) :=
  exists_gMap_extension_of_numerable hcof hfree p hp h fA hfc hfG HA hHc hHG hH0 hH1

end Exercise4

/-- **Exercise II(2.11), 5** (p. 110). Let `p : (X, A) → (Y, B)` be a `G`-map such that
`p_A : A → B` is a `G`-homotopy equivalence and `p` is an ordinary homotopy equivalence. Suppose
that `X ∖ A` and `Y ∖ B` are numerable free `G`-spaces and that `A ⊆ X` and `B ⊆ Y` are
`G`-cofibrations.
Then any `G`-homotopy inverse `q_B` of `p_A` extends to a `G`-homotopy inverse `q` of `p`, and any
`G`-homotopy `H_B : id ≃ p_A q_B` extends to a `G`-homotopy `H : id ≃ p q`. -/
theorem exercise_II_2_11_5 {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A : Set X}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {B : Set Y}
    (hA : IsGCofibration G A) (hB : IsGCofibration G B)
    (hXA : MilnorJoin.IsNumerablePrincipal G (complementSub A hA.2.1))
    (hYB : MilnorJoin.IsNumerablePrincipal G (complementSub B hB.2.1)) (p : GMap G X Y)
    (hpAB : MapsTo p.1 A B) (hp : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = p.1)
    (qB : Y → X) (hqc : ContinuousOn qB B) (hqG : ∀ (g : G), ∀ b ∈ B, qB (g • b) = g • qB b)
    (hqp : ∃ KA : I × X → X, ContinuousOn KA (univ ×ˢ A) ∧ MapsTo KA (univ ×ˢ A) A ∧
      (∀ (g : G) t, ∀ a ∈ A, KA (t, g • a) = g • KA (t, a)) ∧ (∀ a ∈ A, KA (0, a) = a) ∧
      ∀ a ∈ A, KA (1, a) = qB (p.1 a))
    (HB : I × Y → Y) (hHc : ContinuousOn HB (univ ×ˢ B))
    (hHG : ∀ (g : G) t, ∀ b ∈ B, HB (t, g • b) = g • HB (t, b)) (hH0 : ∀ b ∈ B, HB (0, b) = b)
    (hH1 : ∀ b ∈ B, HB (1, b) = p.1 (qB b)) :
    ∃ (q : GMap G Y X) (H : C(I × Y, Y)), (∀ b ∈ B, q.1 b = qB b) ∧
      (∀ t, ∀ b ∈ B, H (t, b) = HB (t, b)) ∧ (∀ (g : G) t y, H (t, g • y) = g • H (t, y)) ∧
      (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) = p.1 (q.1 y)) ∧
      IsGHomotopic G (q.1.comp p.1) (ContinuousMap.id X) := by
  obtain ⟨KA, hKc, -, hKG, hK0, hK1⟩ := hqp
  exact exists_extension_gHomotopyInverse hA hB hXA hYB p hpAB hp qB hqc hqG KA hKc hKG hK0 hK1 HB
    hHc hHG hH0 hH1

end TomDieck
