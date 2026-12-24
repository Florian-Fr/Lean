module

public import TopComb.SerreGeneralGroups.BaseProducts
import all TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

/-!
# Shuffle products and products by front and back faces

Let `a` and `b` be functions on the simplices of `Δ[P] × Y` of degrees `n` and `n'`, `P = p + p'`,
and let `a ⌣ b` be their product by front and back faces. Suppose that `a` vanishes on the simplices
whose first component has at most `p` vertices, and `b` on those whose first component has at most
`p'` vertices. The value of `a ⌣ b` on the shuffle product of the simplex of `Δ[P]` with a simplex
`f` of `Y` of dimension `q + q'` is

`(-1)^{q p'}` · (value of `a` on (front `p`-face) × (front `q`-face of `f`)) ·
(value of `b` on (back `p'`-face) × (back `q'`-face of `f`)),

for `p + q = n` and `p' + q' = n'` (`TopComb.shuffleSum_faceProduct`). The equality holds for the
functions, not only up to coboundaries: a shuffle, regarded as a lattice path from `(0, 0)` to
`(P, q + q')`, contributes only if it passes through the point `(p, q)`, and it is then a pair of
shuffles.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-! ### Values on the shuffle chains by recursion -/

/-- The value of a function on the simplices of `Δ[p] × Δ[q]` on the shuffle chain. -/
def shuffleSum (p q n : ℕ) (h : p + q = n) (φ : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌ → k) : k :=
  chainEval φ (shuffleChain kk p q n h)

/-- The simplex of `Δ[p + 1] × Δ[q]` which begins with the vertex `(0, 0)` and continues with a
simplex of the face of `Δ[p + 1]` opposite to the vertex `0`. -/
def stepLeft {p q n : ℕ} (x : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌) :
    (Δ[p + 1] ⊗ Δ[q] : SSet.{0}) _⦋n + 1⦌ :=
  stdSimplex.prodCone ((stdSimplex.δ 0 ▷ (Δ[q] : SSet.{0})).app _ x)

/-- The simplex of `Δ[p] × Δ[q + 1]` which begins with the vertex `(0, 0)` and continues with a
simplex of the face of `Δ[q + 1]` opposite to the vertex `0`. -/
def stepRight {p q n : ℕ} (x : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌) :
    (Δ[p] ⊗ Δ[q + 1] : SSet.{0}) _⦋n + 1⦌ :=
  stdSimplex.prodCone (((Δ[p] : SSet.{0}) ◁ stdSimplex.δ 0).app _ x)

theorem chainEval_stepLeft {p q n : ℕ} (φ : (Δ[p + 1] ⊗ Δ[q] : SSet.{0}) _⦋n + 1⦌ → k)
    (c : kk ⟶ ((Δ[p] ⊗ Δ[q] : SSet.{0}).chainComplex kk).X n) :
    chainEval φ (c ≫ (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{0})) kk).f n ≫
      stdSimplex.prodConeChain (p + 1) q kk n) = chainEval (φ ∘ stepLeft) c := by
  rw [← Category.assoc, chainEval_prodConeChain, chainEval_map]
  rfl

theorem chainEval_stepRight {p q n : ℕ} (φ : (Δ[p] ⊗ Δ[q + 1] : SSet.{0}) _⦋n + 1⦌ → k)
    (c : kk ⟶ ((Δ[p] ⊗ Δ[q] : SSet.{0}).chainComplex kk).X n) :
    chainEval φ (c ≫ (chainComplexMap ((Δ[p] : SSet.{0}) ◁ stdSimplex.δ 0) kk).f n ≫
      stdSimplex.prodConeChain p (q + 1) kk n) = chainEval (φ ∘ stepRight) c := by
  rw [← Category.assoc, chainEval_prodConeChain, chainEval_map]
  rfl

/-- The part of the value on the shuffle chain that belongs to the shuffles beginning with a step in
the first direction. -/
def leftSum (p q n : ℕ) (h : p + q = n + 1) (φ : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n + 1⦌ → k) : k :=
  match p, h, φ with
  | 0, _, _ => 0
  | p + 1, h, φ => shuffleSum p q n (by omega) (φ ∘ stepLeft)

/-- The part of the value on the shuffle chain that belongs to the shuffles beginning with a step in
the second direction, without the sign. -/
def rightSum (p q n : ℕ) (h : p + q = n + 1) (φ : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n + 1⦌ → k) : k :=
  match q, h, φ with
  | 0, _, _ => 0
  | q + 1, h, φ => shuffleSum p q n (by omega) (φ ∘ stepRight)

/-- **Recursion for the values on the shuffle chains.** -/
theorem shuffleSum_succ (p q n : ℕ) (h : p + q = n + 1)
    (φ : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n + 1⦌ → k) :
    shuffleSum p q (n + 1) h φ = leftSum p q n h φ + (-1 : ℤ) ^ p • rightSum p q n h φ := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [shuffleSum, shuffleChain_zero_succ, chainEval_stepRight, leftSum, rightSum, pow_zero,
        one_smul, zero_add]
      rfl
  | succ p =>
    cases q with
    | zero =>
      rw [shuffleSum, shuffleChain_succ_zero, chainEval_stepLeft, leftSum, rightSum, smul_zero,
        add_zero]
      rfl
    | succ q =>
      rw [shuffleSum, shuffleChain_succ_succ, chainEval_add, chainEval_zsmul, chainEval_stepLeft,
        chainEval_stepRight]
      rfl

theorem shuffleSum_eq_of_zero (p q n : ℕ) (h : p + q = n) (h₀ : n = 0)
    (φ : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌ → k) (x : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌) :
    shuffleSum p q n h φ = φ x := by
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 0 := by omega
  subst h₀
  rw [shuffleSum, shuffleChain_zero_zero kk h x, chainEval_ι]

/-- The simplices of the shuffle chain begin with the vertex `(0, 0)`. -/
theorem shuffleSum_eq_zero {p q n : ℕ} (h : p + q = n) {φ : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌ → k}
    (hφ : ∀ x : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌, x.1 0 = 0 → x.2 0 = 0 → φ x = 0) :
    shuffleSum p q n h φ = 0 := by
  cases n with
  | zero =>
    rw [shuffleSum_eq_of_zero p q 0 h rfl φ (stdSimplex.const p 0 _, stdSimplex.const q 0 _)]
    exact hφ _ rfl rfl
  | succ n =>
    have h₁ : leftSum p q n h φ = 0 := by
      cases p with
      | zero => rfl
      | succ p => exact chainEval_eq_zero (fun x ↦ hφ _ rfl rfl) _
    have h₂ : rightSum p q n h φ = 0 := by
      cases q with
      | zero => rfl
      | succ q => exact chainEval_eq_zero (fun x ↦ hφ _ rfl rfl) _
    rw [shuffleSum_succ, h₁, h₂, smul_zero, add_zero]

theorem shuffleSum_congr {p q n : ℕ} (h : p + q = n) {φ ψ : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌ → k}
    (hφ : ∀ x : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌, x.1 0 = 0 → x.2 0 = 0 → φ x = ψ x) :
    shuffleSum p q n h φ = shuffleSum p q n h ψ := by
  have h₁ : shuffleSum p q n h (φ - ψ) = 0 := shuffleSum_eq_zero h fun x hx hx' ↦
    sub_eq_zero.2 (hφ x hx hx')
  have h₂ := chainEval_fun_add (φ - ψ) ψ (shuffleChain kk p q n h)
  rw [sub_add_cancel] at h₂
  exact h₂.trans ((congrArg (· + _) h₁).trans (zero_add _))

theorem shuffleSum_smul {p q n : ℕ} (h : p + q = n) (a : k)
    (φ : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌ → k) :
    shuffleSum p q n h (fun x ↦ a * φ x) = a * shuffleSum p q n h φ :=
  chainEval_fun_smul a φ _

/-! ### Front and back faces of products of simplices -/

/-- The inclusion of the front `p`-face into `Δ[P]`. -/
abbrev frontMap (p P : ℕ) (h : p ≤ P) : (Δ[p] : SSet.{0}) ⟶ Δ[P] :=
  SSet.stdSimplex.map (SimplexCategory.subinterval 0 p (by omega))

/-- The inclusion of the back `p'`-face, whose first vertex is `p`, into `Δ[P]`. -/
abbrev backMap (p p' P : ℕ) (h : p + p' ≤ P) : (Δ[p'] : SSet.{0}) ⟶ Δ[P] :=
  SSet.stdSimplex.map (SimplexCategory.subinterval p p' h)

/-- The number of vertices of a simplex of `Δ[p]`. -/
def vertexCount {p n : ℕ} (x : (Δ[p] : SSet.{0}) _⦋n⦌) : ℕ :=
  (Finset.univ.image fun i ↦ x i).card

theorem vertexCount_le {p n : ℕ} (x : (Δ[p] : SSet.{0}) _⦋n⦌) : vertexCount x ≤ n + 1 :=
  Finset.card_image_le.trans (by simp)

theorem vertexCount_cone_le {p n : ℕ} (x : (Δ[p] : SSet.{0}) _⦋n⦌) :
    vertexCount (stdSimplex.cone x) ≤ vertexCount x + 1 := by
  refine (Finset.card_le_card (t := insert (0 : Fin (p + 1)) (Finset.univ.image fun i ↦ x i))
    ?_).trans (Finset.card_insert_le _ _)
  intro j hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
  cases i using Fin.cases with
  | zero => exact Finset.mem_insert_self _ _
  | succ i => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem vertexCount_cone_of_zero {p n : ℕ} {x : (Δ[p] : SSet.{0}) _⦋n⦌} (hx : x 0 = 0) :
    vertexCount (stdSimplex.cone x) ≤ vertexCount x := by
  refine Finset.card_le_card ?_
  intro j hj
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
  cases i using Fin.cases with
  | zero => exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, hx⟩
  | succ i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem vertexCount_δ_zero {p n : ℕ} (x : (Δ[p] : SSet.{0}) _⦋n⦌) :
    vertexCount ((stdSimplex.δ 0).app _ x : (Δ[p + 1] : SSet.{0}) _⦋n⦌) = vertexCount x := by
  have h : (Finset.univ.image fun i ↦
      ((stdSimplex.δ 0).app _ x : (Δ[p + 1] : SSet.{0}) _⦋n⦌) i) =
      (Finset.univ.image fun i ↦ x i).image Fin.succ := by
    rw [Finset.image_image]
    rfl
  exact (congrArg Finset.card h).trans (Finset.card_image_of_injective _ (Fin.succ_injective _))

theorem vertexCount_δ_zero_le {p n : ℕ} (x : (Δ[p] : SSet.{0}) _⦋n⦌) :
    vertexCount ((stdSimplex.δ 0).app _ x : (Δ[p + 1] : SSet.{0}) _⦋n⦌) ≤ p + 1 := by
  rw [vertexCount_δ_zero]
  exact (Finset.card_le_univ _).trans (by simp)

section Faces

variable {P Q n n' N : ℕ}

theorem simplexFront_stepLeft (h : n ≤ N) (h' : n + 1 ≤ N + 1)
    (x : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋N⦌) :
    simplexFront (n + 1) h' (stepLeft x) = stepLeft (simplexFront n h x) := by
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_) (SSet.stdSimplex.ext _ _ fun i ↦ ?_) <;>
  · cases i using Fin.cases <;> rfl

theorem simplexFront_stepRight (h : n ≤ N) (h' : n + 1 ≤ N + 1)
    (x : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋N⦌) :
    simplexFront (n + 1) h' (stepRight x) = stepRight (simplexFront n h x) := by
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_) (SSet.stdSimplex.ext _ _ fun i ↦ ?_) <;>
  · cases i using Fin.cases <;> rfl

theorem simplexBack_cone {R : ℕ} (h : n + n' ≤ N) (h' : n + 1 + n' ≤ N + 1)
    (x : (Δ[R] : SSet.{0}) _⦋N⦌) :
    simplexBack (n + 1) n' h' (stdSimplex.cone x) = simplexBack n n' h x := by
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  exact congrArg (stdSimplex.cone x) (Fin.ext (Nat.add_assoc _ n 1).symm :
    (SimplexCategory.subinterval (n + 1) n' h').toOrderHom i =
      ((SimplexCategory.subinterval n n' h).toOrderHom i).succ)

theorem simplexBack_stepLeft (h : n + n' ≤ N) (h' : n + 1 + n' ≤ N + 1)
    (x : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋N⦌) :
    simplexBack (n + 1) n' h' (stepLeft x) =
      (stdSimplex.δ 0 ▷ (Δ[Q] : SSet.{0})).app _ (simplexBack n n' h x) :=
  Prod.ext (simplexBack_cone h h' _) (simplexBack_cone h h' _)

theorem simplexBack_stepRight (h : n + n' ≤ N) (h' : n + 1 + n' ≤ N + 1)
    (x : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋N⦌) :
    simplexBack (n + 1) n' h' (stepRight x) =
      ((Δ[P] : SSet.{0}) ◁ stdSimplex.δ 0).app _ (simplexBack n n' h x) :=
  Prod.ext (simplexBack_cone h h' _) (simplexBack_cone h h' _)

theorem frontMap_cone_δ {p : ℕ} (h : p ≤ P) (h' : p + 1 ≤ P + 1) (x : (Δ[p] : SSet.{0}) _⦋n⦌) :
    (frontMap (p + 1) (P + 1) h').app _ (stdSimplex.cone ((stdSimplex.δ 0).app _ x)) =
      stdSimplex.cone ((stdSimplex.δ 0).app _ ((frontMap p P h).app _ x)) := by
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  cases i using Fin.cases <;> rfl

theorem frontMap_cone {p : ℕ} (h : p ≤ P) (x : (Δ[p] : SSet.{0}) _⦋n⦌) :
    (frontMap p P h).app _ (stdSimplex.cone x) = stdSimplex.cone ((frontMap p P h).app _ x) := by
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  cases i using Fin.cases <;> rfl

theorem δ_zero_backMap {p p' : ℕ} (h : p + p' ≤ P) (h' : p + 1 + p' ≤ P + 1)
    (x : (Δ[p'] : SSet.{0}) _⦋n⦌) :
    (stdSimplex.δ 0).app _ ((backMap p p' P h).app _ x) =
      (backMap (p + 1) p' (P + 1) h').app _ x := by
  refine SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
  exact Nat.add_assoc _ p 1

end Faces

/-! ### The product formula -/

/-- The restriction of a function on the simplices of `Δ[P] × Δ[Q]` along maps to the factors. -/
abbrev prodRestrict {p q P Q n : ℕ} (u : (Δ[p] : SSet.{0}) ⟶ Δ[P]) (v : (Δ[q] : SSet.{0}) ⟶ Δ[Q])
    (a : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋n⦌ → k) : (Δ[p] ⊗ Δ[q] : SSet.{0}) _⦋n⦌ → k :=
  fun x ↦ a (u.app _ x.1, v.app _ x.2)

/-- **The value of a product on the shuffle chain.** -/
theorem shuffleSum_faceProduct (n : ℕ) : ∀ {p q p' q' n' P Q N : ℕ} (h : p + q = n)
    (h' : p' + q' = n') (hP : p + p' = P) (hQ : q + q' = Q) (hN : n + n' = N) (hPQ : P + Q = N)
    (a : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋n⦌ → k) (b : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋n'⦌ → k)
    (_ : ∀ x : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋n⦌, x.1 0 = 0 → vertexCount x.1 ≤ p → a x = 0)
    (_ : ∀ x : (Δ[P] ⊗ Δ[Q] : SSet.{0}) _⦋n'⦌, vertexCount x.1 ≤ p' → b x = 0),
    shuffleSum P Q N hPQ (faceProduct n n' N hN a b) = (-1 : ℤ) ^ (q * p') •
      (shuffleSum p q n h (prodRestrict (frontMap p P (by omega)) (frontMap q Q (by omega)) a) *
        shuffleSum p' q' n' h' (prodRestrict (backMap p p' P hP.le) (backMap q q' Q hQ.le) b)) := by
  induction n with
  | zero =>
    intro p q p' q' n' P Q N h h' hP hQ hN hPQ a b _ _
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    obtain rfl : p' = P := by omega
    obtain rfl : q' = Q := by omega
    obtain rfl : n' = N := by omega
    rw [zero_mul, pow_zero, one_smul, shuffleSum_eq_of_zero 0 0 0 h rfl _
      (stdSimplex.const 0 0 _, stdSimplex.const 0 0 _), ← shuffleSum_smul]
    refine shuffleSum_congr _ fun x hx hx' ↦ ?_
    refine congrArg₂ (fun y z ↦ a y * b z) ?_ ?_
    · refine Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_) (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact hx
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact hx'
    · refine Prod.ext (SSet.stdSimplex.ext _ _ fun i ↦ ?_) (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
      · rfl
      · rfl
  | succ n ih =>
    intro p q p' q' n' P Q N h h' hP hQ hN hPQ a b ha hb
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨n + n', by omega⟩
    have h₁ : leftSum P Q N hPQ (faceProduct (n + 1) n' (N + 1) hN a b) =
        (-1 : ℤ) ^ (q * p') • (leftSum p q n h
          (prodRestrict (frontMap p P (by omega)) (frontMap q Q (by omega)) a) *
            shuffleSum p' q' n' h'
              (prodRestrict (backMap p p' P hP.le) (backMap q q' Q hQ.le) b)) := by
      cases p with
      | zero =>
        rw [show leftSum 0 q n h _ = (0 : k) from rfl, zero_mul, smul_zero]
        cases P with
        | zero => rfl
        | succ P =>
          refine shuffleSum_eq_zero _ fun x _ _ ↦ ?_
          have h₂ : b (simplexBack (n + 1) n' (by omega) (stepLeft x)) = 0 := by
            rw [simplexBack_stepLeft (by omega)]
            exact hb _ ((vertexCount_δ_zero_le _).trans (by omega))
          exact (congrArg (_ * ·) h₂).trans (mul_zero _)
      | succ p =>
        obtain ⟨P, rfl⟩ : ∃ R, P = R + 1 := ⟨p + p', by omega⟩
        have h₂ := ih (p := p) (q := q) (p' := p') (q' := q') (n' := n') (P := P) (Q := Q)
          (N := N) (by omega) h' (by omega) hQ (by omega) (by omega) (a ∘ stepLeft)
          (b ∘ (stdSimplex.δ 0 ▷ (Δ[Q] : SSet.{0})).app _)
          (fun x hx hx' ↦ ha _ rfl ((vertexCount_cone_le _).trans (by
            rw [show vertexCount ((stdSimplex.δ 0 ▷ (Δ[Q] : SSet.{0})).app _ x).1 = _ from
              vertexCount_δ_zero x.1]
            omega)))
          (fun x hx ↦ hb _ ((vertexCount_δ_zero x.1).le.trans hx))
        refine Eq.trans ?_ (h₂.trans ?_)
        · refine congrArg (shuffleSum P Q N _) (funext fun x ↦ ?_)
          refine congrArg₂ (fun y z ↦ a y * b z) ?_ ?_
          · exact simplexFront_stepLeft (by omega) (by omega) x
          · exact simplexBack_stepLeft (by omega) (by omega) x
        · refine congrArg ((-1 : ℤ) ^ (q * p') • ·) (congrArg₂ (· * ·) ?_ ?_)
          · refine congrArg (shuffleSum p q n _) (funext fun x ↦ congrArg a ?_)
            exact Prod.ext (frontMap_cone_δ (by omega) (by omega) x.1).symm
              (frontMap_cone (by omega) x.2).symm
          · refine congrArg (shuffleSum p' q' n' _) (funext fun x ↦ congrArg b ?_)
            exact Prod.ext (δ_zero_backMap (by omega) (by omega) x.1) rfl
    have h₂ : (-1 : ℤ) ^ P • rightSum P Q N hPQ (faceProduct (n + 1) n' (N + 1) hN a b) =
        (-1 : ℤ) ^ (q * p') • ((-1 : ℤ) ^ p • rightSum p q n h
          (prodRestrict (frontMap p P (by omega)) (frontMap q Q (by omega)) a) *
            shuffleSum p' q' n' h'
              (prodRestrict (backMap p p' P hP.le) (backMap q q' Q hQ.le) b)) := by
      cases q with
      | zero =>
        rw [show rightSum p 0 n h _ = (0 : k) from rfl, smul_zero, zero_mul, zero_mul, smul_zero]
        cases Q with
        | zero => exact smul_zero _
        | succ Q =>
          refine (congrArg _ (shuffleSum_eq_zero _ fun x hx _ ↦ ?_)).trans (smul_zero _)
          have h₃ : a (simplexFront (n + 1) (by omega) (stepRight x)) = 0 := by
            rw [simplexFront_stepRight (by omega)]
            have hx' : simplexFront n (by omega : n ≤ N) x.1 0 = 0 := hx
            exact ha _ rfl ((vertexCount_cone_of_zero hx').trans
              ((vertexCount_le (simplexFront n (by omega : n ≤ N) x.1)).trans (by omega)))
          exact (congrArg (· * _) h₃).trans (zero_mul _)
      | succ q =>
        obtain ⟨Q, rfl⟩ : ∃ R, Q = R + 1 := ⟨q + q', by omega⟩
        have h₃ := ih (p := p) (q := q) (p' := p') (q' := q') (n' := n') (P := P) (Q := Q)
          (N := N) (by omega) h' hP (by omega) (by omega) (by omega) (a ∘ stepRight)
          (b ∘ ((Δ[P] : SSet.{0}) ◁ stdSimplex.δ 0).app _)
          (fun x hx hx' ↦ ha _ rfl ((vertexCount_cone_of_zero hx).trans hx'))
          (fun x hx ↦ hb _ hx)
        have h₄ : rightSum P (Q + 1) N hPQ (faceProduct (n + 1) n' (N + 1) hN a b) =
            (-1 : ℤ) ^ (q * p') • (rightSum p (q + 1) n h
              (prodRestrict (frontMap p P (by omega)) (frontMap (q + 1) (Q + 1) (by omega)) a) *
                shuffleSum p' q' n' h' (prodRestrict (backMap p p' P hP.le)
                  (backMap (q + 1) q' (Q + 1) hQ.le) b)) := by
          refine Eq.trans ?_ (h₃.trans ?_)
          · refine congrArg (shuffleSum P Q N _) (funext fun x ↦ ?_)
            refine congrArg₂ (fun y z ↦ a y * b z) ?_ ?_
            · exact simplexFront_stepRight (by omega) (by omega) x
            · exact simplexBack_stepRight (by omega) (by omega) x
          · refine congrArg ((-1 : ℤ) ^ (q * p') • ·) (congrArg₂ (· * ·) ?_ ?_)
            · refine congrArg (shuffleSum p q n _) (funext fun x ↦ congrArg a ?_)
              exact Prod.ext (frontMap_cone (by omega) x.1).symm
                (frontMap_cone_δ (by omega) (by omega) x.2).symm
            · refine congrArg (shuffleSum p' q' n' _) (funext fun x ↦ congrArg b ?_)
              exact Prod.ext rfl (δ_zero_backMap (by omega) (by omega) x.2)
        rw [h₄, smul_smul, smul_mul_assoc, smul_smul, ← pow_add, ← pow_add]
        congr 1
        rw [← hP, show p + p' + q * p' = (q + 1) * p' + p by ring]
    rw [shuffleSum_succ, h₁, h₂, shuffleSum_succ p q n h, ← smul_add, ← add_mul]

end TopComb
