module

public import TopComb.SerreGeneralGroups.BaseProducts
public import TopComb.Cohomology.LerayHirschCover
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Simplicial fibrations with classes that restrict to a basis of the cohomology of the fibre

Let `π : E → B` be a map of simplicial sets with a chart system `S` and fibre pair `Q`, let `z q i`
be cocycles of the pair `P` over `B`, finitely many in every degree `q`, whose restrictions to the
fibre are bases `β q` of `H^q(Q; k)`.

* `TopComb.ChartSystem.exists_eq_sum_baseProduct`: a cochain `x ∈ F^p` with `d x ∈ F^{p + 2}` is, up
  to an element of `F^{p + 1}` and the coboundary of an element of `F^p`, a sum of products of
  cocycles of the base with the cocycles `z q i`;
* `TopComb.ChartSystem.degenerates_of_basis`: the spectral sequence degenerates;
* `TopComb.ChartSystem.mem_of_baseProduct_mem`: the products of the cocycles of the base with the
  cocycles `z q i` generate the cohomology of `P`;
* `TopComb.ChartSystem.isRelCobd_of_productSum`: if a sum of such products is a coboundary, the
  cocycles of the base are coboundaries.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Module

namespace TopComb

variable {k : Type} [CommRing k] {P Q : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B}

theorem IsRelCobd.simplexCobd_eq_zero {K : SSet.{0}} {T : K.Subcomplex} {n : ℕ} {φ : K _⦋n⦌ → k}
    (h : IsRelCobd T φ) : simplexCobd K n φ = 0 := by
  cases n with
  | zero => rw [show φ = 0 from h, map_zero]
  | succ n =>
    obtain ⟨w, -, rfl⟩ := h
    exact simplexCobd_simplexCobd w

theorem IsRelCobd.mono {K : SSet.{0}} {T T' : K.Subcomplex} {n : ℕ} {φ : K _⦋n⦌ → k}
    (h : IsRelCobd T φ) (hT : T' ≤ T) : IsRelCobd T' φ := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨w, hw, h⟩ := h
    exact ⟨w, hw.mono hT, h⟩

theorem pairSub_le_stageSub (p : ℕ) : pairSub P ≤ stageSub π p := le_sup_right

namespace ChartSystem

variable {G : Type} {act : G → (Q ⟶ Q)} (S : ChartSystem k π act) {ι : ℕ → Type}
  (β : ∀ q, Basis (ι q) k ((relCochains k Q).homology q))

/-! ### Coordinates of the classes -/

section Coordinates

variable {p q n : ℕ} (hn : p + q = n)

/-- The coordinate with the index `i` of the classes in `H^q(Q; k)` of a cochain `x ∈ F^p` with
`d x ∈ F^{p + 1}`, a function on the `p`-simplices of the base. -/
def coordinate (x : filteredCochains k π 1 p n) (i : ι q) : B _⦋p⦌ → k := fun σ ↦
  (β q).repr ((S.chart (S.lift σ)).valueClass hn x) i

theorem isNormalizedCochain_coordinate (x : filteredCochains k π 1 p n) (i : ι q) :
    IsNormalizedCochain (S.coordinate β hn x i) := fun σ hσ ↦ by
  rw [coordinate, SimplexChart.valueClass_eq_zero_of_degenerate _ (by rwa [S.proj_lift]), map_zero]
  rfl

variable (hact : ∀ q, invariants act k q = ⊤)
include hact

theorem repr_valueClass (x : filteredCochains k π 1 p n) (i : ι q) (e : S.total _⦋p⦌) :
    (β q).repr ((S.chart e).valueClass hn x) i = S.coordinate β hn x i (S.proj.app _ e) := by
  rw [coordinate, ← S.valueClass_eq_of_invariant hn (S.proj_lift (S.proj.app _ e)) x
    (by rw [hact]; trivial)]

/-- The coordinates of the coboundary are the coboundaries of the coordinates. -/
theorem simplexCobd_coordinate (x : filteredCochains k π 1 p n) (i : ι q) :
    simplexCobd B p (S.coordinate β hn x i) =
      S.coordinate β (by omega : p + 1 + q = n + 1) (SimplexChart.cobdElt x) i := by
  funext σ
  obtain ⟨e, rfl⟩ := S.surjective σ
  rw [← S.repr_valueClass β _ hact, S.valueClass_cobd e hn, map_sum, Finsupp.finsetSum_apply,
    simplexCobd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, Finsupp.smul_apply, S.repr_valueClass β hn hact, SSet.δ_naturality_apply]

/-- The coordinates of a cochain with coboundary in `F^{p + 2}` are cocycles. -/
theorem simplexCobd_coordinate_eq_zero (x : filteredCochains k π 2 p n) (i : ι q) :
    simplexCobd B p (S.coordinate β hn (toOne one_le_two x) i) = 0 := by
  rw [S.simplexCobd_coordinate β hn hact]
  funext σ
  rw [coordinate, SimplexChart.valueClass_eq_zero_of_vanishesOn _ _ _ x.2.2, map_zero]
  rfl

end Coordinates

/-! ### Sums of products -/

variable {e₀ : S.total _⦋0⦌} {j : Q ⟶ P} (hj : S.IsFibre e₀ j)
  (z : ∀ q, ι q → relCocycles k P q)
  (hβ : ∀ q i, β q i = relPullback k j q (relClass k P q (z q i)))
include hj hβ

/-- The structure group acts trivially on the cohomology of the fibre. -/
theorem invariants_eq_top_of_basis (q : ℕ) : invariants act k q = ⊤ := by
  rw [eq_top_iff, ← (β q).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [hβ]
  exact S.relPullback_mem_invariants hj _

variable [∀ q, Fintype (ι q)]

theorem valueClass_sum_productElt {p q n : ℕ} (hn : p + q = n) {a : ι q → B _⦋p⦌ → k}
    (ha : ∀ i, IsNormalizedCochain (a i)) (ha' : ∀ i, IsNormalizedCochain (simplexCobd B p (a i)))
    (e : S.total _⦋p⦌) :
    (S.chart e).valueClass hn (∑ i, productElt hn (ha i) (ha' i) (z q i)) =
      ∑ i, a i (S.proj.app _ e) • β q i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [S.valueClass_baseProduct hn hj, hβ]

/-- A cochain `x ∈ F^p` with `d x ∈ F^{p + 1}` is determined by its coordinates `a`, if these are
functions with normalized coboundaries: up to `F^{p + 1}` and the coboundaries of the elements of
`F^p` it is `∑ π^* a_i ⌣ z_i`. -/
theorem exists_sub_sum_baseProduct {p q n : ℕ} (hn : p + q = n) (x : filteredCochains k π 1 p n)
    (ha' : ∀ i, IsNormalizedCochain (simplexCobd B p (S.coordinate β hn x i))) :
    ∃ y : P.right _⦋n⦌ → k, VanishesOn (stageSub π (p + 1)) y ∧ IsRelCobd (stageSub π p)
      (x.1 - ∑ i, baseProduct π p q n hn (S.coordinate β hn x i) (z q i).1 - y) := by
  have hact := S.invariants_eq_top_of_basis β hj z hβ
  have ha (i : ι q) := S.isNormalizedCochain_coordinate β hn x i
  obtain ⟨y, hy, h⟩ := S.trivialSystem.exists_of_valueClass_eq_zero hn
    (x - ∑ i, productElt hn (ha i) (ha' i) (z q i)) fun σ ↦ by
      rw [trivialSystem_valueClass, map_sub, S.valueClass_sum_productElt β hj z hβ hn ha ha',
        sub_eq_zero]
      refine ((β q).sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [S.repr_valueClass β hn hact]
  refine ⟨y, hy, ?_⟩
  have h₁ : (x - ∑ i, productElt hn (ha i) (ha' i) (z q i)).1 =
      x.1 - ∑ i, baseProduct π p q n hn (S.coordinate β hn x i) (z q i).1 := by
    rw [Submodule.coe_sub, Submodule.coe_sum]
    rfl
  rwa [h₁] at h

/-- **Cochains in the second page.** A cochain `x ∈ F^p` with `d x ∈ F^{p + 2}` is, up to an element
of `F^{p + 1}` and the coboundary of an element of `F^p`, a sum of products of normalized cocycles
of the base with the cocycles `z q i`. -/
theorem exists_eq_sum_baseProduct {p q n : ℕ} (hn : p + q = n) (x : filteredCochains k π 2 p n) :
    ∃ (a : ι q → B _⦋p⦌ → k) (y : P.right _⦋n⦌ → k), (∀ i, IsNormalizedCochain (a i)) ∧
      (∀ i, simplexCobd B p (a i) = 0) ∧ VanishesOn (stageSub π (p + 1)) y ∧
        IsRelCobd (stageSub π p) (x.1 - ∑ i, baseProduct π p q n hn (a i) (z q i).1 - y) := by
  have hact := S.invariants_eq_top_of_basis β hj z hβ
  have h₀ (i : ι q) := S.simplexCobd_coordinate_eq_zero β hn hact x i
  obtain ⟨y, hy, h⟩ := S.exists_sub_sum_baseProduct β hj z hβ hn (toOne one_le_two x)
    fun i ↦ by rw [h₀ i]; exact fun _ _ ↦ rfl
  exact ⟨_, y, S.isNormalizedCochain_coordinate β hn _, h₀, hy, h⟩

omit S hj hβ in
theorem simplexCobd_sum_baseProduct_eq_zero {p q n : ℕ} (hn : p + q = n) {a : ι q → B _⦋p⦌ → k}
    (ha : ∀ i, simplexCobd B p (a i) = 0) :
    simplexCobd _ n (∑ i, baseProduct π p q n hn (a i) (z q i).1) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ (baseProduct_mem_relCocycles hn (ha i) (z q i).2).2

/-- Every cochain `x ∈ F^p` with `d x ∈ F^{p + 2}` is congruent to a cocycle modulo `F^{p + 1}`. -/
theorem exists_simplexCobd_sub_eq_zero {p n : ℕ} {x : P.right _⦋n⦌ → k}
    (hx : x ∈ filteredCochains k π 2 p n) :
    ∃ y, VanishesOn (stageSub π (p + 1)) y ∧ simplexCobd _ n (x - y) = 0 := by
  rcases lt_or_ge n p with hp | hp
  · refine ⟨0, fun _ _ ↦ rfl, ?_⟩
    rw [eq_zero_of_vanishesOn_stageSub hp hx.1, sub_zero, map_zero]
  obtain ⟨q, hn⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨a, y, -, ha, hy, h⟩ := S.exists_eq_sum_baseProduct β hj z hβ hn.symm ⟨x, hx⟩
  refine ⟨y, hy, ?_⟩
  have h₁ := h.simplexCobd_eq_zero
  rwa [sub_right_comm, map_sub, simplexCobd_sum_baseProduct_eq_zero z hn.symm ha, sub_zero] at h₁

/-- **The spectral sequence degenerates** if there are cocycles, finitely many in every degree,
whose restrictions to the fibre form bases of the cohomology of the fibre. -/
theorem degenerates_of_basis : (skeletalTower k π).Degenerates := by
  refine degenerates_iff_columnDegenerates.2 fun p ↦
    (columnDegenerates_iff_filteredCochains p).2 fun r n hr x hx ↦ ?_
  obtain ⟨y, hy, h⟩ := S.exists_simplexCobd_sub_eq_zero β hj z hβ (filteredCochains_anti hr hx)
  exact ⟨y, hy, by rw [h]; exact fun _ _ ↦ rfl⟩

/-! ### The Leray–Hirsch theorem -/

/-- **Generation.** A submodule of the cohomology of `P` that contains the classes of all products
of normalized cocycles of the base with the cocycles `z q i` is the whole cohomology. -/
theorem mem_of_baseProduct_mem {n : ℕ} (N : Submodule k ((relCochains k P).homology n))
    (hN : ∀ (p q : ℕ) (h : p + q = n) (i : ι q) (a : B _⦋p⦌ → k) (_ : IsNormalizedCochain a)
      (ha : simplexCobd B p a = 0),
        relClass k P n ⟨_, baseProduct_mem_relCocycles (π := π) h ha (z q i).2⟩ ∈ N)
    (w : (relCochains k P).homology n) : w ∈ N := by
  have key : ∀ (d p : ℕ), p + d = n + 1 → ∀ x : relCocycles k P n,
      VanishesOn (stageSub π p) x.1 → relClass k P n x ∈ N := by
    intro d
    induction d with
    | zero =>
      intro p hp x hx
      have h : x = 0 := Subtype.ext (eq_zero_of_vanishesOn_stageSub (by omega) hx)
      rw [h, map_zero]
      exact N.zero_mem
    | succ d ih =>
      intro p hp x hx
      obtain ⟨q, hn⟩ : ∃ q, p + q = n := ⟨n - p, by omega⟩
      obtain ⟨a, y, ha, ha', hy, h⟩ := S.exists_eq_sum_baseProduct β hj z hβ hn
        ⟨x.1, hx, by rw [x.2.2]; exact fun _ _ ↦ rfl⟩
      have hy' : y ∈ relCocycles k P n := by
        refine ⟨vanishesOn_pairSub hy, ?_⟩
        have h₁ := h.simplexCobd_eq_zero
        rw [map_sub, map_sub, simplexCobd_sum_baseProduct_eq_zero z hn ha', x.2.2, sub_zero,
          zero_sub, neg_eq_zero] at h₁
        exact h₁
      have h₂ : relClass k P n x = relClass k P n (∑ i,
          ⟨_, baseProduct_mem_relCocycles (π := π) hn (ha' i) (z q i).2⟩ + ⟨y, hy'⟩) := by
        refine (relClass_eq_iff _ _).2 ?_
        rw [Submodule.coe_add, Submodule.coe_sum, ← sub_sub]
        exact h.mono (pairSub_le_stageSub p)
      rw [h₂, map_add, map_sum]
      exact N.add_mem (N.sum_mem fun i _ ↦ hN p q hn i (a i) (ha i) (ha' i))
        (ih (p + 1) (by omega) ⟨y, hy'⟩ hy)
  obtain ⟨x, rfl⟩ := surjective_relClass w
  exact key (n + 1) 0 (zero_add _) x (vanishesOn_stageSub_zero x.2.1)

omit [∀ q, Fintype (ι q)] in
/-- If the coboundary of a relative cochain lies in `F^p`, it is the coboundary of an element of
`F^s` for all `s < p`. -/
theorem isRelCobd_stageSub [∀ q, Finite (ι q)] {p n : ℕ} {φ : P.right _⦋n⦌ → k}
    (hφ : VanishesOn (stageSub π p) φ) (h : IsRelCobd (pairSub P) φ) :
    ∀ s < p, IsRelCobd (stageSub π s) φ := by
  have _ (q : ℕ) : Fintype (ι q) := Fintype.ofFinite _
  cases n with
  | zero => exact fun _ _ ↦ h
  | succ n =>
    intro s
    induction s with
    | zero =>
      intro _
      obtain ⟨w, hw, h⟩ := h
      exact ⟨w, vanishesOn_stageSub_zero hw, h⟩
    | succ s ih =>
      intro hs
      obtain ⟨w, hw, rfl⟩ := ih (by omega)
      obtain ⟨y, hy, h⟩ := S.exists_simplexCobd_sub_eq_zero β hj z hβ (p := s) (x := w)
        ⟨hw, hφ.mono (stageSub_mono (by omega))⟩
      refine ⟨y, hy, ?_⟩
      rw [map_sub, sub_eq_zero] at h
      exact h.symm

omit S hj hβ in
/-- The sum of the products of cochains `a j` of the base with the cocycles `z`, over all indices in
the degree `n`. -/
def _root_.TopComb.productSum (π : P.right ⟶ B) {n : ℕ}
    (a : ∀ j : LHIndex ι n, B _⦋j.1.1.2⦌ → k) : P.right _⦋n⦌ → k :=
  ∑ j : LHIndex ι n, baseProduct π j.1.1.2 j.1.1.1 n j.add_eq (a j) (z j.1.1.1 j.2).1

omit S hj hβ in
/-- The part of the sum with cochains of a fixed degree `p` of the base. -/
theorem productSum_eq_add {p q n : ℕ} (hn : p + q = n) (a : ∀ j : LHIndex ι n, B _⦋j.1.1.2⦌ → k) :
    productSum z π a = ∑ i, baseProduct π p q n hn
        (a ⟨⟨(q, p), (add_comm q p).trans hn⟩, i⟩) (z q i).1 +
      ∑ x ∈ Finset.univ.erase
          (⟨(q, p), (add_comm q p).trans hn⟩ : {pq : ℕ × ℕ // pq.1 + pq.2 = n}),
        ∑ i, baseProduct π x.1.2 x.1.1 n (LHIndex.add_eq (⟨x, i⟩ : LHIndex ι n)) (a ⟨x, i⟩)
          (z x.1.1 i).1 := by
  rw [productSum, Fintype.sum_sigma]
  exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm

/-- **Independence.** If a sum of products of normalized cocycles of the base with the cocycles
`z q i` is the coboundary of a relative cochain, the cocycles of the base are coboundaries. -/
theorem isRelCobd_of_productSum {n : ℕ} (a : ∀ j : LHIndex ι n, B _⦋j.1.1.2⦌ → k)
    (ha : ∀ j, IsNormalizedCochain (a j)) (ha' : ∀ j, simplexCobd B _ (a j) = 0)
    (h : IsRelCobd (pairSub P) (productSum z π a)) (j : LHIndex ι n) :
    IsRelCobd (⊥ : B.Subcomplex) (a j) := by
  have hact := S.invariants_eq_top_of_basis β hj z hβ
  have key : ∀ (d p : ℕ), p + d = n + 1 → ∀ a : ∀ j : LHIndex ι n, B _⦋j.1.1.2⦌ → k,
      (∀ j, IsNormalizedCochain (a j)) → (∀ j, simplexCobd B _ (a j) = 0) →
        (∀ j, j.1.1.2 < p → a j = 0) → IsRelCobd (pairSub P) (productSum z π a) →
          ∀ j, IsRelCobd (⊥ : B.Subcomplex) (a j) := by
    intro d
    induction d with
    | zero =>
      intro p hp a _ _ h₀ _ j
      rw [h₀ j (by have := j.add_eq; omega)]
      exact isRelCobd_zero _
    | succ d ih =>
      intro p hp a ha ha' h₀ h
      obtain ⟨q, hn⟩ : ∃ q, p + q = n := ⟨n - p, by omega⟩
      let x₀ : {pq : ℕ × ℕ // pq.1 + pq.2 = n} := ⟨(q, p), (add_comm q p).trans hn⟩
      let b (i : ι q) : B _⦋p⦌ → k := a ⟨x₀, i⟩
      have hb (i : ι q) : IsNormalizedCochain (b i) := ha ⟨x₀, i⟩
      have hb' (i : ι q) : simplexCobd B p (b i) = 0 := ha' ⟨x₀, i⟩
      have hx₀ (x : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) (hx : x.1.2 = p) : x = x₀ := by
        refine Subtype.ext (Prod.ext ?_ hx)
        have := x.2
        change x.1.1 = q
        omega
      let y := ∑ x ∈ Finset.univ.erase x₀, ∑ i, baseProduct π x.1.2 x.1.1 n
        (LHIndex.add_eq (⟨x, i⟩ : LHIndex ι n)) (a ⟨x, i⟩) (z x.1.1 i).1
      have hs : productSum z π a = ∑ i, baseProduct π p q n hn (b i) (z q i).1 + y :=
        productSum_eq_add z hn a
      have hy : VanishesOn (stageSub π (p + 1)) y := by
        refine Finset.sum_induction _ (VanishesOn (stageSub π (p + 1))) (fun _ _ ↦ .add)
          (fun _ _ ↦ rfl) fun x hx ↦ ?_
        refine Finset.sum_induction _ (VanishesOn (stageSub π (p + 1))) (fun _ _ ↦ .add)
          (fun _ _ ↦ rfl) fun i _ ↦ ?_
        rcases lt_or_ge x.1.2 p with hp' | hp'
        · rw [h₀ ⟨x, i⟩ hp', baseProduct_zero_left]
          exact fun _ _ ↦ rfl
        · have hne : x.1.2 ≠ p := fun h' ↦ Finset.ne_of_mem_erase hx (hx₀ x h')
          have hlt : p + 1 ≤ x.1.2 := Nat.lt_of_le_of_ne hp' (Ne.symm hne)
          exact (vanishesOn_baseProduct _ (ha _) (z x.1.1 i).2.1).mono
            (stageSub_mono hlt)
      let X : filteredCochains k π 1 p n := ∑ i, productElt hn (hb i)
        (fun σ _ ↦ congrFun (hb' i) σ) (z q i) + ⟨y, mem_filteredCochains_of_vanishesOn hy⟩
      have hX : X.1 = productSum z π a := by
        rw [hs, Submodule.coe_add, Submodule.coe_sum]
        rfl
      have hXv (i : ι q) : S.coordinate β hn X i = b i := by
        funext σ
        obtain ⟨e, rfl⟩ := S.surjective σ
        rw [← S.repr_valueClass β hn hact, map_add,
          S.valueClass_sum_productElt β hj z hβ hn hb fun i σ _ ↦ congrFun (hb' i) σ,
          SimplexChart.valueClass_eq_zero_of_vanishesOn _ hn _ hy, add_zero,
          (β q).repr_sum_self]
      cases p with
      | zero =>
        have hc : IsRelCobd (stageSub π 0) (productSum z π a) :=
          h.mono fun m ρ hρ ↦ (mem_stageSub.1 hρ).resolve_left fun h' ↦ by
            rw [skeleton_zero] at h'
            exact h'.elim
        have hb₀ (i : ι q) : b i = 0 := by
          rw [← hXv]
          funext σ
          rw [coordinate, SimplexChart.valueClass_eq_zero_of_isRelCobd _ hn X (hX ▸ hc), map_zero]
          rfl
        refine ih 1 (by omega) a ha ha' (fun j hj' ↦ ?_) h
        obtain ⟨x, i⟩ := j
        obtain rfl := hx₀ x (Nat.lt_one_iff.1 hj')
        exact hb₀ i
      | succ p =>
        cases n with
        | zero => omega
        | succ m =>
          obtain ⟨w, hw, hdw⟩ := S.isRelCobd_stageSub β hj z hβ (hX ▸ X.2.1) h p
            (Nat.lt_succ_self p)
          have hm : p + q = m := by omega
          let W : filteredCochains k π 1 p m := ⟨w, hw, hdw ▸ hX ▸ X.2.1⟩
          have hW : SimplexChart.cobdElt W = X := Subtype.ext (hdw.trans hX.symm)
          let c := S.coordinate β hm W
          have hc (i : ι q) : simplexCobd B p (c i) = b i := by
            rw [S.simplexCobd_coordinate β hm hact, hW]
            exact hXv i
          classical
          let a' (j : LHIndex ι (m + 1)) : B _⦋j.1.1.2⦌ → k := if j.1.1.2 = p + 1 then 0 else a j
          have ha'₀ (j : LHIndex ι (m + 1)) (hp' : j.1.1.2 = p + 1) : a' j = 0 := ite_eq_left hp'
          have ha'₁ (j : LHIndex ι (m + 1)) (hp' : j.1.1.2 ≠ p + 1) : a' j = a j := ite_eq_right hp'
          have hs' : productSum z π a' = y := by
            rw [productSum_eq_add z hn a']
            have h₁ : ∑ i, baseProduct π (p + 1) q (m + 1) hn (a' ⟨x₀, i⟩) (z q i).1 = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by rw [ha'₀ ⟨x₀, i⟩ rfl, baseProduct_zero_left]
            refine (congrArg (· + _) h₁).trans ((zero_add _).trans ?_)
            refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [ha'₁ ⟨x, i⟩ fun h' ↦ Finset.ne_of_mem_erase hx (hx₀ x h')]
          have hy' : IsRelCobd (pairSub P) (productSum z π a') := by
            refine ⟨w - ∑ i, baseProduct π p q m hm (c i) (z q i).1, ?_, ?_⟩
            · refine (vanishesOn_pairSub hw).sub (Finset.sum_induction _ (VanishesOn (pairSub P))
                (fun _ _ ↦ .add) (fun _ _ ↦ rfl) fun i _ ↦ ?_)
              exact vanishesOn_pairSub (vanishesOn_baseProduct (π := π) hm
                (S.isNormalizedCochain_coordinate β hm W i) (z q i).2.1)
            · rw [hs', map_sub, hdw, hs, map_sum, sub_eq_iff_eq_add']
              refine congrArg (· + y) (Finset.sum_congr rfl fun i _ ↦ ?_)
              rw [simplexCobd_baseProduct_cocycle hm _ (z q i).2.2, hc]
          have hfin := ih (p + 2) (by omega) a'
            (fun j ↦ by
              by_cases hp' : j.1.1.2 = p + 1
              · rw [ha'₀ j hp']
                exact fun _ _ ↦ rfl
              · rw [ha'₁ j hp']
                exact ha j)
            (fun j ↦ by
              by_cases hp' : j.1.1.2 = p + 1
              · rw [ha'₀ j hp', map_zero]
              · rw [ha'₁ j hp', ha' j])
            (fun j hj' ↦ by
              by_cases hp' : j.1.1.2 = p + 1
              · exact ha'₀ j hp'
              · rw [ha'₁ j hp', h₀ j (by omega)]) hy'
          intro j
          by_cases hp' : j.1.1.2 = p + 1
          · obtain ⟨x, i⟩ := j
            obtain rfl := hx₀ x hp'
            exact ⟨c i, fun _ h' ↦ h'.elim, hc i⟩
          · rw [← ha'₁ j hp']
            exact hfin j
  exact key (n + 1) 0 (zero_add _) a ha ha' (fun _ h ↦ (Nat.not_lt_zero _ h).elim) h j

end ChartSystem

end TopComb
