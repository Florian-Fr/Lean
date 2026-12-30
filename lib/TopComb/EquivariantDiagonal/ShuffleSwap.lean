module

public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

/-!
# The shuffle chain and the exchange of the factors

If the coefficients have characteristic two, then the shuffle chain of `Δ[p] ⊗ Δ[q]` is mapped to
the shuffle chain of `Δ[q] ⊗ Δ[p]` by the exchange of the two factors
(`TopComb.EquivariantDiagonal.shuffleChain_swap`). With general coefficients this holds up to the
sign `(-1)^{pq}`.

The cone from the vertex `(0, 0)` on a simplex of `Δ[a] ⊗ Δ[b]` is the pair of the cones on the two
components (`TopComb.EquivariantDiagonal.prodCone_eq`); this is derived from the face relations of
the cone, so that the exchange of the factors commutes with the cone.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial HomologicalComplex SSet

universe w v u

namespace TopComb.EquivariantDiagonal

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] {T : C}

/-- The vertices of the cone on a simplex of a product of standard simplices, other than the
first one, are the vertices of that simplex. -/
theorem prodCone_apply_succ {a b m : ℕ} (x : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌) (j : Fin (m + 1)) :
    (stdSimplex.prodCone x).1 j.succ = x.1 j ∧ (stdSimplex.prodCone x).2 j.succ = x.2 j := by
  have h := stdSimplex.δ_zero_prodCone x
  constructor
  · have := congrArg (fun y : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌ ↦ y.1 j) h
    exact this
  · have := congrArg (fun y : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌ ↦ y.2 j) h
    exact this

/-- The first vertex of the cone on a simplex of a product of standard simplices is `(0, 0)`. -/
theorem prodCone_apply_zero {a b : ℕ} :
    ∀ {m : ℕ} (x : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌),
      (stdSimplex.prodCone x).1 0 = 0 ∧ (stdSimplex.prodCone x).2 0 = 0
  | 0, x => by
    -- the cone on the edge from `(0, 0)` to `x`
    let e : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋1⦌ := (stdSimplex.cone x.1, stdSimplex.cone x.2)
    have h1 := stdSimplex.δ_succ_prodCone e 0
    have h2 := stdSimplex.δ_succ_prodCone e 1
    let o : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋0⦌ :=
      (stdSimplex.const a 0 _, stdSimplex.const b 0 _)
    have he0 : ((Δ[a] : SSet.{w}) ⊗ Δ[b]).δ 0 e = x :=
      Prod.ext (stdSimplex.δ_zero_cone _) (stdSimplex.δ_zero_cone _)
    have he1 : ((Δ[a] : SSet.{w}) ⊗ Δ[b]).δ 1 e = o :=
      Prod.ext (stdSimplex.δ_one_cone _) (stdSimplex.δ_one_cone _)
    rw [he0] at h1
    rw [he1] at h2
    -- both faces contain the first vertex of the triangle
    have k1 : (stdSimplex.prodCone x).1 0 = (stdSimplex.prodCone o).1 0 := by
      have a1 := congrArg (fun y : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋1⦌ ↦ y.1 0) h1
      have a2 := congrArg (fun y : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋1⦌ ↦ y.1 0) h2
      exact a1.symm.trans a2
    have k2 : (stdSimplex.prodCone x).2 0 = (stdSimplex.prodCone o).2 0 := by
      have a1 := congrArg (fun y : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋1⦌ ↦ y.2 0) h1
      have a2 := congrArg (fun y : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋1⦌ ↦ y.2 0) h2
      exact a1.symm.trans a2
    -- the edge from the first vertex of the cone on `o` to `o` is monotone
    have m1 := stdSimplex.monotone_apply (stdSimplex.prodCone o).1 (Fin.zero_le (1 : Fin 2))
    have m2 := stdSimplex.monotone_apply (stdSimplex.prodCone o).2 (Fin.zero_le (1 : Fin 2))
    have s := prodCone_apply_succ o 0
    rw [k1, k2]
    constructor
    · exact le_antisymm (m1.trans s.1.le) (Fin.zero_le _)
    · exact le_antisymm (m2.trans s.2.le) (Fin.zero_le _)
  | m + 1, x => by
    have h := stdSimplex.δ_succ_prodCone x 0
    have ih := prodCone_apply_zero (((Δ[a] : SSet.{w}) ⊗ Δ[b]).δ 0 x)
    have a1 := congrArg (fun y : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m + 1⦌ ↦ y.1 0) h
    have a2 := congrArg (fun y : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m + 1⦌ ↦ y.2 0) h
    exact ⟨a1.trans ih.1, a2.trans ih.2⟩

/-- The cone on a simplex of a product of standard simplices is the pair of the cones on its
components. -/
theorem prodCone_eq {a b m : ℕ} (x : ((Δ[a] : SSet.{w}) ⊗ Δ[b]) _⦋m⦌) :
    stdSimplex.prodCone x = (stdSimplex.cone x.1, stdSimplex.cone x.2) := by
  refine Prod.ext (stdSimplex.ext _ _ fun j ↦ ?_) (stdSimplex.ext _ _ fun j ↦ ?_)
  · cases j using Fin.cases with
    | zero => exact (prodCone_apply_zero x).1.trans (stdSimplex.cone_apply_zero _).symm
    | succ j => exact (prodCone_apply_succ x j).1.trans (stdSimplex.cone_apply_succ _ _).symm
  · cases j using Fin.cases with
    | zero => exact (prodCone_apply_zero x).2.trans (stdSimplex.cone_apply_zero _).symm
    | succ j => exact (prodCone_apply_succ x j).2.trans (stdSimplex.cone_apply_succ _ _).symm

/-- The exchange of the factors of a product of simplicial sets. -/
abbrev exch (K L : SSet.{w}) : K ⊗ L ⟶ L ⊗ K :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd K L)
    (CartesianMonoidalCategory.fst K L)

theorem whiskerRight_exch {K K' : SSet.{w}} (f : K ⟶ K') (L : SSet.{w}) :
    f ▷ L ≫ exch K' L = exch K L ≫ L ◁ f := by
  ext n x <;> rfl

theorem whiskerLeft_exch {L L' : SSet.{w}} (f : L ⟶ L') (K : SSet.{w}) :
    K ◁ f ≫ exch K L' = exch K L ≫ f ▷ K := by
  ext n x <;> rfl

theorem prodConeChain_exch (a b m : ℕ) :
    stdSimplex.prodConeChain a b T m ≫ (chainComplexMap (exch (Δ[a] : SSet.{w}) Δ[b]) T).f (m + 1) =
      (chainComplexMap (exch (Δ[a] : SSet.{w}) Δ[b]) T).f m ≫ stdSimplex.prodConeChain b a T m :=
  (stdSimplex.chainComplexMap_f_prodConeChain T _
    (fun _ x ↦ by rw [prodCone_eq, prodCone_eq]; rfl) m).symm

/-- The step with a first edge in the first factor, followed by the exchange of the factors. -/
theorem hStep_exch (p q n : ℕ) :
    ((chainComplexMap (stdSimplex.δ 0 ▷ (Δ[q] : SSet.{w})) T).f n ≫
        stdSimplex.prodConeChain (p + 1) q T n) ≫
          (chainComplexMap (exch (Δ[p + 1] : SSet.{w}) Δ[q]) T).f (n + 1) =
      (chainComplexMap (exch (Δ[p] : SSet.{w}) Δ[q]) T).f n ≫
        (chainComplexMap ((Δ[q] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫
          stdSimplex.prodConeChain q (p + 1) T n := by
  rw [Category.assoc, prodConeChain_exch, chainComplexMap_f_comp_assoc,
    chainComplexMap_f_comp_assoc, whiskerRight_exch]

/-- The step with a first edge in the second factor, followed by the exchange of the factors. -/
theorem vStep_exch (p q n : ℕ) :
    ((chainComplexMap ((Δ[p] : SSet.{w}) ◁ stdSimplex.δ 0) T).f n ≫
        stdSimplex.prodConeChain p (q + 1) T n) ≫
          (chainComplexMap (exch (Δ[p] : SSet.{w}) Δ[q + 1]) T).f (n + 1) =
      (chainComplexMap (exch (Δ[p] : SSet.{w}) Δ[q]) T).f n ≫
        (chainComplexMap (stdSimplex.δ 0 ▷ (Δ[p] : SSet.{w})) T).f n ≫
          stdSimplex.prodConeChain (q + 1) p T n := by
  rw [Category.assoc, prodConeChain_exch, chainComplexMap_f_comp_assoc,
    chainComplexMap_f_comp_assoc, whiskerLeft_exch]

omit [HasCoproducts.{w} C] in
theorem neg_one_pow_zsmul_of_char_two (hT : -𝟙 T = 𝟙 T) {Z : C} (f : T ⟶ Z) (k : ℕ) :
    (-1 : ℤ) ^ k • f = f := by
  have h : -f = f := by
    rw [← Category.id_comp f, ← Preadditive.neg_comp, hT]
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1, one_smul]
  · rw [h1, neg_one_smul, h]

/-- **The shuffle chain is symmetric modulo two**: if `-1 = 1` on the coefficient object, then the
exchange of the two factors maps the shuffle chain of `Δ[p] ⊗ Δ[q]` to the shuffle chain of
`Δ[q] ⊗ Δ[p]`. -/
theorem shuffleChain_swap (hT : -𝟙 T = 𝟙 T) : ∀ (n p q : ℕ) (h : p + q = n) (h' : q + p = n),
    shuffleChain T p q n h ≫ (chainComplexMap (exch (Δ[p] : SSet.{w}) Δ[q]) T).f n =
      shuffleChain T q p n h' := by
  intro n
  induction n with
  | zero =>
    intro p q h h'
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    let x : ((Δ[0] : SSet.{w}) ⊗ Δ[0]) _⦋0⦌ :=
      yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _))
    rw [shuffleChain_zero_zero T h x, ι_chainComplexMap_f]
    exact (shuffleChain_zero_zero T h _).symm.trans (shuffleChain_zero_zero T h _)
  | succ n ih =>
    rintro (_ | p) (_ | q) h h'
    · omega
    · rw [shuffleChain_zero_succ, shuffleChain_succ_zero, Category.assoc, vStep_exch,
        ← Category.assoc, ih]
    · rw [shuffleChain_zero_succ, shuffleChain_succ_zero, Category.assoc, hStep_exch,
        ← Category.assoc, ih]
    · rw [shuffleChain_succ_succ, shuffleChain_succ_succ, Preadditive.add_comp,
        neg_one_pow_zsmul_of_char_two hT, neg_one_pow_zsmul_of_char_two hT,
        Category.assoc (shuffleChain T p (q + 1) n _),
        Category.assoc (shuffleChain T (p + 1) q n _), hStep_exch, vStep_exch,
        reassoc_of% (ih p (q + 1) (by omega) (by omega)),
        reassoc_of% (ih (p + 1) q (by omega) (by omega))]
      exact add_comm _ _

end TopComb.EquivariantDiagonal
