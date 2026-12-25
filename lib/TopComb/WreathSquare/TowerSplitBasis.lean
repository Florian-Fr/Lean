module

public import TopComb.WreathSquare.AdditiveDegrees
public import TopComb.WreathSquare.PowerDiagonal
public import TopComb.WreathSquare.PowerProducts

/-!
# Products of the elements of the additive basis of `H*((X × X × S^k)/±)`

Let `B` be a homogeneous basis of `H*(X; 𝔽₂)`, with two subsets: the *monomials* `B_a ⊆ B` and the
*stable* elements `B_s ⊆ B` with `B_a ⊆ B_s`. A `SplitBasis X` consists of these data. The basis
`P(v) f^j`, `T(u × v)`, `T'(u × v)`, `u ≠ v`, of `H*((X × X × S^k)/±; 𝔽₂)` carries the same
structure (`SplitBasis.wreath`): the monomials are the elements `P(v) f^j` with `v ∈ B_a`, and the
stable elements are the elements `P(v) f^j` and `T(u × v)` with `u, v ∈ B_s`. The set `B_a` and its
complement `B_i = B \ B_a` are the partition in Section 3.4 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350.

`SplitBasis.IsMultiplicative` collects the following properties of the products.

* The set `B_a` contains `1`, the product of two elements of `B_a` is zero or an element of `B_a`,
  and a factor can be cancelled in nonzero products of elements of `B_a`.
* The span of `B_i` is a module over the span of `B_a`.
* The span of `B_s \ B_a` is a module over the span of `B_s`.

They pass from `X` to `(X × X × S^k)/±` (`SplitBasis.IsMultiplicative.wreath`).
-/

@[expose] public section

noncomputable section

namespace TopComb.WreathSquare

open Topology Examples Module Height Height.DoubleCover IsSwapSequence
open TopComb.Postnikov (pull)

/-- A homogeneous basis of `H*(X; 𝔽₂)` with a linear order on the index set and two sets of indices,
the monomials and the stable elements. -/
structure SplitBasis (X : Type) [TopologicalSpace X] where
  /-- The index set. -/
  Index : Type
  /-- A linear order, which selects one of the pairs `(i, j)` and `(j, i)`. -/
  [order : LinearOrder Index]
  /-- The degree of an element of the basis. -/
  deg : Index → ℕ
  /-- The elements of the basis, as classes of their degree. -/
  elt : ∀ i, H X (deg i)
  /-- The basis. -/
  basis : Basis Index F (HRing X)
  basis_eq : ∀ i, basis i = cls (deg i) (elt i)
  /-- The indices of the monomials. -/
  monomial : Set Index
  /-- The indices of the stable elements. -/
  stable : Set Index

namespace SplitBasis

attribute [instance] SplitBasis.order

variable {X : Type} [TopologicalSpace X] (s : SplitBasis X) {k : ℕ}

/-- The span of the elements of the basis with indices in `Z`. -/
def spanOf (Z : Set s.Index) : Submodule F (HRing X) := Submodule.span F (s.basis '' Z)

theorem basis_mem_spanOf {Z : Set s.Index} {i : s.Index} (hi : i ∈ Z) : s.basis i ∈ s.spanOf Z :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem spanOf_mono {Z Z' : Set s.Index} (h : Z ⊆ Z') : s.spanOf Z ≤ s.spanOf Z' :=
  Submodule.span_mono (Set.image_mono h)

theorem spanOf_univ : s.spanOf Set.univ = ⊤ := by rw [spanOf, Set.image_univ, s.basis.span_eq]

/-- Two complementary sets of indices give complementary subspaces. -/
theorem isCompl_spanOf {Z Z' : Set s.Index} (h : IsCompl Z Z') :
    IsCompl (s.spanOf Z) (s.spanOf Z') :=
  s.basis.linearIndependent.isCompl_span_image s.basis.span_eq h

/-- An element of the basis lies in the span of `Z` only if its index lies in `Z`. -/
theorem basis_mem_spanOf_iff {Z : Set s.Index} {i : s.Index} :
    s.basis i ∈ s.spanOf Z ↔ i ∈ Z := by
  refine ⟨fun h ↦ ?_, s.basis_mem_spanOf⟩
  by_contra hi
  have h1 := s.basis.linearIndependent.notMem_span_image hi
  exact h1 h

/-- A product of spans lies in a span if the products of the elements do. -/
theorem mul_mem_spanOf {Z Z' W : Set s.Index}
    (h : ∀ i ∈ Z, ∀ j ∈ Z', s.basis i * s.basis j ∈ s.spanOf W) {x y : HRing X}
    (hx : x ∈ s.spanOf Z) (hy : y ∈ s.spanOf Z') : x * y ∈ s.spanOf W := by
  have h1 := Submodule.mul_mem_mul hx hy
  rw [spanOf, spanOf, Submodule.span_mul_span] at h1
  refine Submodule.span_le.mpr ?_ h1
  rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  exact h i hi j hj

/-- The homogeneous components of an element of the span of `Z` lie in the span. -/
theorem component_mem_spanOf {Z : Set s.Index} {x : HRing X} (hx : x ∈ s.spanOf Z) (n : ℕ) :
    cls (X := X) n (x n) ∈ s.spanOf Z := by
  induction hx using Submodule.span_induction with
  | zero =>
    change cls n (0 : H X n) ∈ _
    exact (map_zero (cls (X := X) n)).symm ▸ Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (cls n ((x + y : HRing X) n) : HRing X) = cls n (x n) + cls n (y n) :=
      map_add (cls n) _ _
    exact this ▸ Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : (cls n ((r • x : HRing X) n) : HRing X) = r • cls n (x n) := map_smul (cls n) r _
    exact this ▸ Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    by_cases hn : s.deg i = n
    · subst hn
      rw [s.basis_eq, cls_apply_same, ← s.basis_eq]
      exact s.basis_mem_spanOf hi
    · rw [s.basis_eq, cls_apply_ne (Ne.symm hn), map_zero]
      exact Submodule.zero_mem _

/-! ### The structure on `(X × X × S^k)/±` -/

/-- **The basis of `H*((X × X × S^k)/±; 𝔽₂)` with its partition.** The monomials are the elements
`P(v) f^j`, `0 ≤ j ≤ k`, for the monomials `v`; the stable elements are `P(v) f^j` and `T(u × v)`
for stable elements `u ≠ v`. This is the partition `B = B_a ∪ B_i` in Section 3.4 of
arXiv:2004.12350, for `B_a = monomial` and `d = k + 1`. -/
def wreath (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) : SplitBasis (WreathSquare X k) where
  Index := (s.Index × Fin (k + 1)) ⊕ (Pairs s.Index × Fin 2)
  order := IsWellOrder.linearOrder WellOrderingRel
  deg := basisDegree s.deg k
  elt i := (exists_powerBasis_eq_cls hk hX s.basis s.basis_eq i).choose
  basis := powerBasis hk hX s.basis s.basis_eq
  basis_eq i := (exists_powerBasis_eq_cls hk hX s.basis s.basis_eq i).choose_spec
  monomial := {x | ∃ i ∈ s.monomial, ∃ j, x = .inl (i, j)}
  stable := {x | (∃ i ∈ s.stable, ∃ j, x = .inl (i, j)) ∨
    ∃ q : Pairs s.Index, q.1.1 ∈ s.stable ∧ q.1.2 ∈ s.stable ∧ x = .inr (q, 0)}

section Wreath

variable (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p))

theorem wreath_basis_inl (i : s.Index) (j : Fin (k + 1)) :
    (s.wreath hk hX).basis (.inl (i, j)) =
      cls (2 * s.deg i) (powerOp k (s.elt i)) * cls 1 (firstClass X k) ^ (j : ℕ) :=
  powerBasis_inl hk hX s.basis s.basis_eq i j

theorem wreath_basis_inr (q : Pairs s.Index) (e : Fin 2) :
    (s.wreath hk hX).basis (.inr (q, e)) =
      transferClass X k e (crossRing (s.basis q.1.1) (s.basis q.1.2)) := by
  rw [s.basis_eq, s.basis_eq]
  exact powerBasis_inr hk hX s.basis s.basis_eq q e

/-- The multiple `P(v_i) f^c` is zero or an element of the basis with the index `(i, c)`. -/
theorem powerOp_mul_pow_mem {Z : Set (s.wreath hk hX).Index} (i : s.Index) (c : ℕ)
    (h : ∀ j, Sum.inl (i, j) ∈ Z) : cls (2 * s.deg i) (powerOp k (s.elt i)) *
      cls 1 (firstClass X k) ^ c ∈ (s.wreath hk hX).spanOf Z := by
  by_cases hc : c < k + 1
  · rw [← s.wreath_basis_inl hk hX i ⟨c, hc⟩]
    exact basis_mem_spanOf _ (h _)
  · rw [firstClass_pow_eq_zero (by omega), mul_zero]
    exact Submodule.zero_mem _

/-- The classes `T(u × v)` and `T'(u × v)` of two different elements of the basis are elements of
the basis. -/
theorem transferClass_mem {Z : Set (s.wreath hk hX).Index} (e : Fin 2) {i j : s.Index}
    (hij : i ≠ j) (h : ∀ q : Pairs s.Index, (q.1.1 = i ∧ q.1.2 = j) ∨ (q.1.1 = j ∧ q.1.2 = i) →
      Sum.inr (q, e) ∈ Z) :
    transferClass X k e (crossRing (s.basis i) (s.basis j)) ∈ (s.wreath hk hX).spanOf Z := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · have h2 := s.wreath_basis_inr hk hX ⟨(i, j), h1⟩ e
    rw [← h2]
    exact basis_mem_spanOf _ (h _ (.inl ⟨rfl, rfl⟩))
  · have h2 := s.wreath_basis_inr hk hX ⟨(j, i), h1⟩ e
    rw [← transferClass_swap hk, pullRing_swap_crossRing, ← h2]
    exact basis_mem_spanOf _ (h _ (.inr ⟨rfl, rfl⟩))

/-- `T(v × v) = 0`. -/
theorem transferProd_self (i : s.Index) :
    transferClass X k 0 (crossRing (s.basis i) (s.basis i)) = 0 := by
  change transferRing isQuotientCoveringMap_mk (coverClass X k 0 _) = 0
  rw [coverClass_zero, s.basis_eq, ← pullRing_mk_powerOp, transferRing_pullRing]

/-- `T'(v × v) = P(v) f^k`. -/
theorem transferSphere_self (i : s.Index) :
    transferClass X k 1 (crossRing (s.basis i) (s.basis i)) =
      cls (2 * s.deg i) (powerOp k (s.elt i)) * cls 1 (firstClass X k) ^ k := by
  rw [s.basis_eq]
  exact transferSphere_eq (pullRing_mk_powerOp (s.elt i))

/-- The classes `T(x × y)` and `T'(x × y)` lie in a subspace if this holds for the elements of the
basis that occur in `x` and `y`. -/
theorem transferClass_crossRing_mem {e : Fin 2} {Z Z' : Set s.Index}
    {M : Submodule F (HRing (WreathSquare X k))}
    (h : ∀ i ∈ Z, ∀ j ∈ Z', transferClass X k e (crossRing (s.basis i) (s.basis j)) ∈ M)
    {x y : HRing X} (hx : x ∈ s.spanOf Z) (hy : y ∈ s.spanOf Z') :
    transferClass X k e (crossRing x y) ∈ M := by
  induction hx using Submodule.span_induction with
  | zero => simp only [crossRing, map_zero, zero_mul, Submodule.zero_mem]
  | add x x' _ _ hx hx' =>
    simp only [crossRing, map_add, add_mul] at hx hx' ⊢
    exact Submodule.add_mem _ hx hx'
  | smul r x _ hx =>
    rcases bit r with rfl | rfl
    · simp only [crossRing, zero_smul, map_zero, zero_mul, Submodule.zero_mem]
    · rwa [one_smul]
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp only [crossRing, map_zero, mul_zero, Submodule.zero_mem]
    | add y y' _ _ hy hy' =>
      simp only [crossRing, map_add, mul_add] at hy hy' ⊢
      exact Submodule.add_mem _ hy hy'
    | smul r y _ hy =>
      rcases bit r with rfl | rfl
      · simp only [crossRing, zero_smul, map_zero, mul_zero, Submodule.zero_mem]
      · rwa [one_smul]
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact h i hi j hj

/-- The class `P(x) f^c` of a homogeneous element `x` of the span of `Z` lies in a subspace that
contains the classes `P(v_i) f^c` and `T(v_i × v_j)` for `i, j ∈ Z`. -/
theorem powerOp_mem {Z : Set s.Index} {M : Submodule F (HRing (WreathSquare X k))} (c : ℕ)
    (h : ∀ i ∈ Z, cls (2 * s.deg i) (powerOp k (s.elt i)) * cls 1 (firstClass X k) ^ c ∈ M)
    (h' : ∀ i ∈ Z, ∀ j ∈ Z, transferClass X k 0 (crossRing (s.basis i) (s.basis j)) ∈ M)
    {n : ℕ} {x : H X n} (hx : cls n x ∈ s.spanOf Z) :
    cls (2 * n) (powerOp k x) * cls 1 (firstClass X k) ^ c ∈ M := by
  suffices H : ∀ z ∈ s.spanOf Z,
      (cls (2 * n) (powerOp k ((z : HRing X) n)) : HRing (WreathSquare X k)) *
        cls 1 (firstClass X k) ^ c ∈ M by
    have := H _ hx
    rwa [cls_apply_same] at this
  intro z hz
  have hz' := hz
  induction hz using Submodule.span_induction with
  | zero =>
    change cls (2 * n) (powerOp k (0 : H X n)) * _ ∈ M
    rw [powerOp_zero, map_zero, zero_mul]
    exact Submodule.zero_mem _
  | add y z hy hz h1 h2 =>
    change cls (2 * n) (powerOp k ((y n : H X n) + z n)) * _ ∈ M
    rw [cls_powerOp_add, add_mul, add_mul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (h1 hy) (h2 hz)) ?_
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [pow_zero, mul_one]
      exact s.transferClass_crossRing_mem h' (s.component_mem_spanOf hy n)
        (s.component_mem_spanOf hz n)
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
      rw [pow_succ', ← mul_assoc, mul_comm _ (cls 1 _), firstClass_mul_transferClass, zero_mul]
      exact Submodule.zero_mem _
  | smul r y hy h1 =>
    rcases bit r with rfl | rfl
    · change cls (2 * n) (powerOp k ((0 : F) • (y n : H X n))) * _ ∈ M
      rw [zero_smul, powerOp_zero, map_zero, zero_mul]
      exact Submodule.zero_mem _
    · rw [one_smul]
      exact h1 hy
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    by_cases hn : s.deg i = n
    · subst hn
      rw [s.basis_eq, cls_apply_same]
      exact h i hi
    · rw [s.basis_eq, cls_apply_ne (Ne.symm hn), powerOp_zero, map_zero, zero_mul]
      exact Submodule.zero_mem _

/-- If the product `v_i v_j` is an element `v_l` of the basis, then `P(v_i v_j) = P(v_l)`. -/
theorem powerOp_eq_of_eq_basis {n : ℕ} {x : H X n} {l : s.Index} (h : cls n x = s.basis l) :
    (cls (2 * n) (powerOp k x) : HRing (WreathSquare X k)) =
      cls (2 * s.deg l) (powerOp k (s.elt l)) := by
  rw [s.basis_eq] at h
  by_cases hn : n = s.deg l
  · subst hn
    rw [cls_injective _ h]
  · refine absurd ?_ (s.basis.ne_zero l)
    have h1 := congrArg (fun z : HRing X ↦ z (s.deg l)) h
    change (cls n x : HRing X) _ = (cls _ _ : HRing X) _ at h1
    rw [cls_apply_same, cls_apply_ne (Ne.symm hn)] at h1
    rw [s.basis_eq, ← h1, map_zero]

include hX in
/-- The product of `P(v_i) f^a` and `P(v_j) f^b` is `P(v_i v_j) f^{a+b}`. -/
theorem powerOp_mul_powerOp (i j : s.Index) (a b : ℕ) :
    (cls (2 * s.deg i) (powerOp k (s.elt i)) * cls 1 (firstClass X k) ^ a) *
        (cls (2 * s.deg j) (powerOp k (s.elt j)) * cls 1 (firstClass X k) ^ b) =
      cls (2 * (s.deg i + s.deg j)) (powerOp k (cup rfl (s.elt i) (s.elt j))) *
        cls 1 (firstClass X k) ^ (a + b) :=
  powerOp_mul_pow_mul hX rfl _ _ a b

theorem cls_cup_elt (i j : s.Index) :
    cls (s.deg i + s.deg j) (cup rfl (s.elt i) (s.elt j)) = s.basis i * s.basis j := by
  rw [s.basis_eq, s.basis_eq, cls_mul rfl]

/-- `T(u × w) P(v) f^c` is `T(uv × wv)` for `c = 0`, and zero for `c > 0`; the same holds for
`T'`. -/
theorem transferClass_mul_powerOp_mem {M : Submodule F (HRing (WreathSquare X k))} (e : Fin 2)
    (i j l : s.Index) (c : ℕ) (h : transferClass X k e
      (crossRing (s.basis i * s.basis l) (s.basis j * s.basis l)) ∈ M) :
    transferClass X k e (crossRing (s.basis i) (s.basis j)) *
      (cls (2 * s.deg l) (powerOp k (s.elt l)) * cls 1 (firstClass X k) ^ c) ∈ M := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rwa [pow_zero, mul_one, transferClass_crossRing_mul_powerOp, ← s.basis_eq]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [mul_comm (cls (2 * s.deg l) _), pow_succ', mul_assoc, ← mul_assoc, mul_comm _ (cls 1 _),
      firstClass_mul_transferClass, zero_mul]
    exact Submodule.zero_mem _

end Wreath

/-- If the elements of the basis that are not stable have degree at least `k`, then this holds for
the basis of `H*((X × X × S^k)/±; 𝔽₂)`. -/
theorem le_deg_wreath (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p))
    (h : ∀ i ∉ s.stable, k ≤ s.deg i) (i : (s.wreath hk hX).Index)
    (hi : i ∉ (s.wreath hk hX).stable) : k ≤ (s.wreath hk hX).deg i := by
  obtain ⟨i, a⟩ | ⟨q, e⟩ := i
  · have h1 := h i fun h1 ↦ hi (.inl ⟨i, h1, a, rfl⟩)
    change k ≤ 2 * s.deg i + a
    omega
  · change k ≤ s.deg q.1.1 + s.deg q.1.2 + e * k
    fin_cases e
    · by_cases h1 : q.1.1 ∈ s.stable
      · by_cases h2 : q.1.2 ∈ s.stable
        · exact absurd (.inr ⟨q, h1, h2, rfl⟩) hi
        · have := h _ h2
          omega
      · have := h _ h1
        omega
    · change k ≤ s.deg q.1.1 + s.deg q.1.2 + 1 * k
      omega

/-- If the elements of the basis that are not stable have degree at least `k`, then the classes of
degree less than `k` lie in the span of the stable elements. -/
theorem cls_mem_stable (h : ∀ i ∉ s.stable, k ≤ s.deg i) {n : ℕ} (hn : n < k) (x : H X n) :
    cls n x ∈ s.spanOf s.stable := by
  have h1 : cls n x ∈ s.spanOf Set.univ := s.spanOf_univ ▸ Submodule.mem_top
  rw [← cls_apply_same (X := X) n x]
  generalize cls n x = z at h1
  induction h1 using Submodule.span_induction with
  | zero =>
    change cls n (0 : H X n) ∈ _
    exact (map_zero (cls (X := X) n)).symm ▸ Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (cls n ((x + y : HRing X) n) : HRing X) = cls n (x n) + cls n (y n) :=
      map_add (cls n) _ _
    exact this ▸ Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : (cls n ((r • x : HRing X) n) : HRing X) = r • cls n (x n) := map_smul (cls n) r _
    exact this ▸ Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨i, -, rfl⟩ := hx
    by_cases hd : s.deg i = n
    · subst hd
      rw [s.basis_eq, cls_apply_same, ← s.basis_eq]
      exact s.basis_mem_spanOf (by_contra fun h1 ↦ absurd (h i h1) (not_le.mpr hn))
    · rw [s.basis_eq, cls_apply_ne (Ne.symm hd), map_zero]
      exact Submodule.zero_mem _

/-! ### Multiplicative properties -/

/-- **The multiplicative properties of a basis with monomials and stable elements.** The monomials
contain `1` and are, together with `0`, closed under products, with cancellation in nonzero
products. The other elements of the basis span a module over the span of the monomials, and the
other stable elements span a module over the span of the stable elements. -/
structure IsMultiplicative : Prop where
  exists_one : ∃ i ∈ s.monomial, s.basis i = 1
  monomial_subset : s.monomial ⊆ s.stable
  mul_monomial {i j : s.Index} (hi : i ∈ s.monomial) (hj : j ∈ s.monomial) :
    s.basis i * s.basis j = 0 ∨ ∃ l ∈ s.monomial, s.basis i * s.basis j = s.basis l
  mul_cancel {i j l : s.Index} (hi : i ∈ s.monomial) (hj : j ∈ s.monomial) (hl : l ∈ s.monomial)
    (h : s.basis i * s.basis l = s.basis j * s.basis l) (h0 : s.basis i * s.basis l ≠ 0) : i = j
  compl_mul_monomial {i j : s.Index} (hi : i ∉ s.monomial) (hj : j ∈ s.monomial) :
    s.basis i * s.basis j ∈ s.spanOf s.monomialᶜ
  compl_mul_stable {i j : s.Index} (hi : i ∈ s.stable \ s.monomial) (hj : j ∈ s.stable) :
    s.basis i * s.basis j ∈ s.spanOf (s.stable \ s.monomial)

namespace IsMultiplicative

variable {s} (h : s.IsMultiplicative)
include h

theorem mul_stable {i j : s.Index} (hi : i ∈ s.stable) (hj : j ∈ s.stable) :
    s.basis i * s.basis j ∈ s.spanOf s.stable := by
  by_cases h1 : i ∈ s.monomial
  · by_cases h2 : j ∈ s.monomial
    · rcases h.mul_monomial h1 h2 with h3 | ⟨l, hl, h3⟩ <;> rw [h3]
      · exact Submodule.zero_mem _
      · exact s.basis_mem_spanOf (h.monomial_subset hl)
    · rw [mul_comm]
      exact s.spanOf_mono Set.sdiff_subset (h.compl_mul_stable ⟨hj, h2⟩ hi)
  · exact s.spanOf_mono Set.sdiff_subset (h.compl_mul_stable ⟨hi, h1⟩ hj)

variable (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p))

omit h in
theorem transferProd_mem_compl (x y : HRing X) :
    transferClass X k 0 (crossRing x y) ∈
      (s.wreath hk hX).spanOf (s.wreath hk hX).monomialᶜ := by
  refine s.transferClass_crossRing_mem (Z := Set.univ) (Z' := Set.univ) (fun i _ j _ ↦ ?_)
    (s.spanOf_univ ▸ Submodule.mem_top) (s.spanOf_univ ▸ Submodule.mem_top)
  rcases eq_or_ne i j with rfl | hij
  · rw [transferProd_self]
    exact Submodule.zero_mem _
  · refine s.transferClass_mem hk hX 0 hij fun q _ ↦ ?_
    rintro ⟨_, _, _, h⟩
    cases h

omit h in
theorem transferSphere_mem_compl {x : HRing X} (hx : x ∈ s.spanOf s.monomialᶜ) (y : HRing X) :
    transferClass X k 1 (crossRing x y) ∈
      (s.wreath hk hX).spanOf (s.wreath hk hX).monomialᶜ := by
  refine s.transferClass_crossRing_mem (Z' := Set.univ) (fun i hi j _ ↦ ?_) hx
    (s.spanOf_univ ▸ Submodule.mem_top)
  rcases eq_or_ne i j with rfl | hij
  · rw [transferSphere_self]
    refine s.powerOp_mul_pow_mem hk hX i k fun j ↦ ?_
    rintro ⟨i', hi', _, h⟩
    cases h
    exact hi hi'
  · refine s.transferClass_mem hk hX 1 hij fun q _ ↦ ?_
    rintro ⟨_, _, _, h⟩
    cases h

omit h in
theorem transferProd_mem_stable {x y : HRing X} (hx : x ∈ s.spanOf s.stable)
    (hy : y ∈ s.spanOf s.stable) : transferClass X k 0 (crossRing x y) ∈
      (s.wreath hk hX).spanOf ((s.wreath hk hX).stable \ (s.wreath hk hX).monomial) := by
  refine s.transferClass_crossRing_mem (fun i hi j hj ↦ ?_) hx hy
  rcases eq_or_ne i j with rfl | hij
  · rw [transferProd_self]
    exact Submodule.zero_mem _
  · refine s.transferClass_mem hk hX 0 hij fun q hq ↦ ⟨.inr ⟨q, ?_, ?_, rfl⟩, ?_⟩
    · rcases hq with hq | hq <;> rwa [hq.1]
    · rcases hq with hq | hq <;> rwa [hq.2]
    · rintro ⟨_, _, _, h⟩
      cases h

omit h in
/-- The class `P(x) f^c` of a homogeneous element `x` of the span of the stable elements lies in the
span of the stable elements. -/
theorem powerOp_mem_stable (c : ℕ) {n : ℕ} {x : H X n} (hx : cls n x ∈ s.spanOf s.stable) :
    cls (2 * n) (powerOp k x) * cls 1 (firstClass X k) ^ c ∈
      (s.wreath hk hX).spanOf (s.wreath hk hX).stable :=
  s.powerOp_mem c (fun i hi ↦ s.powerOp_mul_pow_mem hk hX (Z := (s.wreath hk hX).stable) i c
      fun j ↦ .inl ⟨i, hi, j, rfl⟩)
    (fun _ hi _ hj ↦ spanOf_mono _ Set.sdiff_subset (transferProd_mem_stable hk hX
      (s.basis_mem_spanOf hi) (s.basis_mem_spanOf hj))) hx

theorem wreath_mul_monomial {i j : (s.wreath hk hX).Index}
    (hi : i ∈ (s.wreath hk hX).monomial) (hj : j ∈ (s.wreath hk hX).monomial) :
    (s.wreath hk hX).basis i * (s.wreath hk hX).basis j = 0 ∨ ∃ l ∈ (s.wreath hk hX).monomial,
      (s.wreath hk hX).basis i * (s.wreath hk hX).basis j = (s.wreath hk hX).basis l := by
  obtain ⟨i, hi, a, rfl⟩ := hi
  obtain ⟨j, hj, b, rfl⟩ := hj
  rw [wreath_basis_inl, wreath_basis_inl, s.powerOp_mul_powerOp hX]
  by_cases hc : (a : ℕ) + b < k + 1
  · rcases h.mul_monomial hi hj with h0 | ⟨l, hl, h1⟩
    · left
      rw [← cls_cup_elt] at h0
      rw [cls_injective _ (h0.trans (map_zero _).symm), powerOp_zero, map_zero, zero_mul]
    · right
      rw [← cls_cup_elt] at h1
      refine ⟨.inl (l, ⟨a + b, hc⟩), ⟨l, hl, _, rfl⟩, ?_⟩
      rw [wreath_basis_inl, s.powerOp_eq_of_eq_basis h1]
  · left
    rw [firstClass_pow_eq_zero (by omega), mul_zero]

theorem wreath_mul_cancel {i j l : (s.wreath hk hX).Index}
    (hi : i ∈ (s.wreath hk hX).monomial) (hj : j ∈ (s.wreath hk hX).monomial)
    (hl : l ∈ (s.wreath hk hX).monomial)
    (h2 : (s.wreath hk hX).basis i * (s.wreath hk hX).basis l =
      (s.wreath hk hX).basis j * (s.wreath hk hX).basis l)
    (h0 : (s.wreath hk hX).basis i * (s.wreath hk hX).basis l ≠ 0) : i = j := by
  obtain ⟨i, hi, a, rfl⟩ := hi
  obtain ⟨j, hj, b, rfl⟩ := hj
  obtain ⟨l, hl, c, rfl⟩ := hl
  have h3 := h0
  rw [h2] at h3
  -- a nonzero product `P(v_i) f^a P(v_l) f^c` is `P(v_i v_l) f^{a+c}` with `v_i v_l` in the basis
  have key : ∀ i ∈ s.monomial, ∀ a : Fin (k + 1),
      (s.wreath hk hX).basis (.inl (i, a)) * (s.wreath hk hX).basis (.inl (l, c)) ≠ 0 →
      ∃ (p : s.Index) (hc : (a : ℕ) + c < k + 1), s.basis i * s.basis l = s.basis p ∧
        (s.wreath hk hX).basis (.inl (i, a)) * (s.wreath hk hX).basis (.inl (l, c)) =
          (s.wreath hk hX).basis (.inl (p, ⟨a + c, hc⟩)) := by
    intro i hi a h0
    rw [wreath_basis_inl, wreath_basis_inl, s.powerOp_mul_powerOp hX] at h0 ⊢
    have hc : (a : ℕ) + c < k + 1 := by
      by_contra hc
      exact h0 (by rw [firstClass_pow_eq_zero (by omega), mul_zero])
    rcases h.mul_monomial hi hl with h4 | ⟨p, -, h4⟩
    · refine absurd ?_ h0
      rw [← cls_cup_elt] at h4
      rw [cls_injective _ (h4.trans (map_zero _).symm), powerOp_zero, map_zero, zero_mul]
    · refine ⟨p, hc, h4, ?_⟩
      rw [← cls_cup_elt] at h4
      rw [wreath_basis_inl, s.powerOp_eq_of_eq_basis h4]
  obtain ⟨p, hc, h4, h5⟩ := key i hi a h0
  obtain ⟨q, hc', h4', h5'⟩ := key j hj b h3
  rw [h5, h5'] at h2
  have h6 := (s.wreath hk hX).basis.injective h2
  obtain ⟨rfl, h7⟩ := Prod.mk.inj (Sum.inl.inj h6)
  have h7 : (a : ℕ) + c = b + c := congrArg Fin.val h7
  have h8 : i = j := h.mul_cancel hi hj hl (h4.trans h4'.symm) (h4 ▸ s.basis.ne_zero p)
  have h9 : a = b := Fin.ext (by omega)
  rw [h8, h9]

theorem wreath_compl_mul_monomial {i j : (s.wreath hk hX).Index}
    (hi : i ∉ (s.wreath hk hX).monomial) (hj : j ∈ (s.wreath hk hX).monomial) :
    (s.wreath hk hX).basis i * (s.wreath hk hX).basis j ∈
      (s.wreath hk hX).spanOf (s.wreath hk hX).monomialᶜ := by
  obtain ⟨l, hl, c, rfl⟩ := hj
  obtain ⟨i, a⟩ | ⟨⟨⟨i, j⟩, hij⟩, e⟩ := i
  · have hi : i ∉ s.monomial := fun h1 ↦ hi ⟨i, h1, a, rfl⟩
    rw [wreath_basis_inl, wreath_basis_inl, s.powerOp_mul_powerOp hX]
    refine s.powerOp_mem (Z := s.monomialᶜ) _ (fun i hi ↦ ?_)
      (fun i _ j _ ↦ transferProd_mem_compl hk hX _ _) ?_
    · refine s.powerOp_mul_pow_mem hk hX i _ fun j ↦ ?_
      rintro ⟨i', hi', _, h⟩
      cases h
      exact hi hi'
    · rw [cls_cup_elt]
      exact h.compl_mul_monomial hi hl
  · rw [wreath_basis_inr, wreath_basis_inl]
    refine s.transferClass_mul_powerOp_mem e i j l c ?_
    fin_cases e
    · exact transferProd_mem_compl hk hX _ _
    · change transferClass X k 1 _ ∈ _
      by_cases hi : i ∈ s.monomial
      · by_cases hj : j ∈ s.monomial
        · rcases h.mul_monomial hi hl with h1 | ⟨p, hp, h1⟩
          · simp only [h1, crossRing, map_zero, zero_mul, Submodule.zero_mem]
          · rcases h.mul_monomial hj hl with h2 | ⟨q, hq, h2⟩
            · simp only [h2, crossRing, map_zero, mul_zero, Submodule.zero_mem]
            · rw [h1, h2]
              refine s.transferClass_mem hk hX 1 (fun h3 ↦ ?_) fun q _ ↦ ?_
              · subst h3
                exact hij.ne (h.mul_cancel hi hj hl (h1.trans h2.symm) (h1 ▸ s.basis.ne_zero p))
              · rintro ⟨_, _, _, h⟩
                cases h
        · rw [← transferClass_swap hk, pullRing_swap_crossRing]
          exact transferSphere_mem_compl hk hX (h.compl_mul_monomial hj hl) _
      · exact transferSphere_mem_compl hk hX (h.compl_mul_monomial hi hl) _

theorem wreath_compl_mul_stable {i j : (s.wreath hk hX).Index}
    (hi : i ∈ (s.wreath hk hX).stable \ (s.wreath hk hX).monomial)
    (hj : j ∈ (s.wreath hk hX).stable) : (s.wreath hk hX).basis i * (s.wreath hk hX).basis j ∈
      (s.wreath hk hX).spanOf ((s.wreath hk hX).stable \ (s.wreath hk hX).monomial) := by
  obtain ⟨⟨i, hi, a, rfl⟩ | ⟨q, hq1, hq2, rfl⟩, hi'⟩ := hi
  · have hi' : i ∉ s.monomial := fun h1 ↦ hi' ⟨i, h1, a, rfl⟩
    obtain ⟨l, hl, c, rfl⟩ | ⟨q, hq1, hq2, rfl⟩ := hj
    · rw [wreath_basis_inl, wreath_basis_inl, s.powerOp_mul_powerOp hX]
      refine s.powerOp_mem (Z := s.stable \ s.monomial) _ (fun i hi ↦ ?_)
        (fun i hi j hj ↦ transferProd_mem_stable hk hX (s.basis_mem_spanOf hi.1)
          (s.basis_mem_spanOf hj.1)) ?_
      · refine s.powerOp_mul_pow_mem hk hX i _ fun j ↦ ⟨.inl ⟨i, hi.1, j, rfl⟩, ?_⟩
        rintro ⟨i', hi', _, h⟩
        cases h
        exact hi.2 hi'
      · rw [cls_cup_elt]
        exact h.compl_mul_stable ⟨hi, hi'⟩ hl
    · rw [mul_comm, wreath_basis_inr, wreath_basis_inl]
      exact s.transferClass_mul_powerOp_mem 0 _ _ _ _
        (transferProd_mem_stable hk hX (h.mul_stable hq1 hi) (h.mul_stable hq2 hi))
  · obtain ⟨l, hl, c, rfl⟩ | ⟨q', hq1', hq2', rfl⟩ := hj
    · rw [wreath_basis_inr, wreath_basis_inl]
      exact s.transferClass_mul_powerOp_mem 0 _ _ _ _
        (transferProd_mem_stable hk hX (h.mul_stable hq1 hl) (h.mul_stable hq2 hl))
    · rw [wreath_basis_inr, wreath_basis_inr]
      have h1 := transferClass_mul_transferProd (X := X) hk 0
        (crossRing (s.basis q.1.1) (s.basis q.1.2)) (crossRing (s.basis q'.1.1) (s.basis q'.1.2))
      refine h1.symm ▸ ?_
      rw [pullRing_swap_crossRing, mul_add, crossRing_mul, crossRing_mul, map_add]
      exact Submodule.add_mem _
        (transferProd_mem_stable hk hX (h.mul_stable hq1 hq1') (h.mul_stable hq2 hq2'))
        (transferProd_mem_stable hk hX (h.mul_stable hq1 hq2') (h.mul_stable hq2 hq1'))

/-- **The multiplicative properties pass from `X` to `(X × X × S^k)/±`**, for `k ≥ 1` and a space
`X` with finite dimensional cohomology groups. -/
theorem wreath : (s.wreath hk hX).IsMultiplicative where
  exists_one := by
    obtain ⟨i, hi, h1⟩ := h.exists_one
    refine ⟨.inl (i, 0), ⟨i, hi, 0, rfl⟩, ?_⟩
    rw [wreath_basis_inl, ← s.powerOp_eq_of_eq_basis (n := 0) (x := one X) (cls_one.trans h1.symm),
      powerOp_one]
    exact mul_one _
  monomial_subset := by
    rintro _ ⟨i, hi, j, rfl⟩
    exact .inl ⟨i, h.monomial_subset hi, j, rfl⟩
  mul_monomial := h.wreath_mul_monomial hk hX
  mul_cancel := h.wreath_mul_cancel hk hX
  compl_mul_monomial := h.wreath_compl_mul_monomial hk hX
  compl_mul_stable := h.wreath_compl_mul_stable hk hX

end IsMultiplicative

end SplitBasis

end TopComb.WreathSquare
