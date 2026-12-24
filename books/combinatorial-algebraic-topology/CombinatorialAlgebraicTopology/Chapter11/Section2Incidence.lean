module

public import TopComb.Morse.IncidenceSimplicial

/-!
# Chapter 11, Section 2: the incidence numbers in the main theorem

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 11.2, pp. 189–192: Theorem 11.13(c) with
displays (11.4) and (11.5). Parts (a) and (b) are in
`CombinatorialAlgebraicTopology.Chapter11.Section2`, whose conventions are used here.

The incidence number `[a : b]` of two cells of a CW complex is `CellPoset.incidence R a b`, the
coefficient of `a` in the cellular boundary of `b` with coefficients in the commutative ring `R`. It
refers to the orientations of the cells by their characteristic maps (see
`display_11_4_incidence`), and it is zero unless `dim b = dim a + 1`.

* An alternating path is a sequence `(σ, a₁, u(a₁), …, aₜ, u(aₜ), τ)`, here given by `t` and the
  elements `a₁, …, aₜ`. As in (11.6) and (11.7) on p. 202, `t = 0` is allowed, and `a₁, …, aₜ` are
  distinct. The path `σ ≻ τ` with `t = 0` has the weight `[τ : σ]`.
* The theorem has a single CW complex `Δc` with a single homotopy equivalence and a single
  bijection of cells, for all pairs of cells and all rings.
* The theorem holds for finite regular CW complexes, and for finite CW complexes with an acyclic
  matching whose matched pairs are regular.
* Over a ring whose units all have square one, for instance `ℤ`, the weights are those of (11.5).
  Over an arbitrary commutative ring, the product of the incidence numbers of the matched pairs is
  replaced by its inverse, as in (11.7).
-/

@[expose] public section

noncomputable section

open TopComb TopComb.CellPoset TauCeti CategoryTheory Set Topology Metric
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

universe u

section Paths

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- The incidence number `[a : b]` of an `n`-cell `a` and an `(n + 1)`-cell `b` (p. 189) is the
coefficient of `a` in the cellular boundary of `b`. -/
theorem display_11_4_incidence (R : Type u) [CommRing R] {n : ℕ} (a : RelCWComplex.cell C n)
    (b : RelCWComplex.cell C (n + 1)) :
    incidence R (⟨n, a⟩ : CellPoset C) ⟨n + 1, b⟩ = cellularIncidence C R n a b :=
  incidence_mk R a b

/-- The incidence number of two cells is zero unless their dimensions differ by one. -/
theorem display_11_4_incidence_eq_zero (R : Type u) [CommRing R] {a b : CellPoset C}
    (h : b.dim ≠ a.dim + 1) : incidence R a b = 0 :=
  incidence_eq_zero_of_dim R h

/-- **Theorem 11.13(c)**, the alternating paths (p. 190). An alternating path from `σ` to `τ` is a
sequence `(σ, a₁, u(a₁), …, aₜ, u(aₜ), τ)` such that `σ ≻ a₁`, `u(aᵢ) ≻ aᵢ₊₁` and `u(aₜ) ≻ τ`. It is
given by `t` and the distinct elements `a₁, …, aₜ`. The condition says that the `i`-th term of the
sequence `(a₁, …, aₜ, τ)` is covered by the `i`-th term of `(σ, u(a₁), …, u(aₜ))`. -/
def alternatingPaths (M : PosetMatching (CellPoset C)) (σ τ : CellPoset C) :
    Set (Σ t, Fin t → CellPoset C) :=
  {c | (∀ i, c.2 i ∈ M.lower) ∧ Function.Injective c.2 ∧ ∀ i : Fin (c.1 + 1),
    (Fin.snoc c.2 τ : Fin (c.1 + 1) → CellPoset C) i ⋖
      (Fin.cons σ fun k => M.up (c.2 k) : Fin (c.1 + 1) → CellPoset C) i}

variable {M : PosetMatching (CellPoset C)} {σ τ : CellPoset C}

omit [T2Space X] in
/-- The path with `t = 0` is an alternating path if and only if `σ ≻ τ`. -/
theorem mem_alternatingPaths_zero {a : Fin 0 → CellPoset C} :
    (⟨0, a⟩ : Σ t, Fin t → CellPoset C) ∈ alternatingPaths M σ τ ↔ τ ⋖ σ := by
  simp [alternatingPaths, Function.injective_of_subsingleton, Fin.snoc]

omit [T2Space X] in
private theorem snoc_zero {n : ℕ} (a : Fin (n + 1) → CellPoset C) (τ : CellPoset C) :
    (Fin.snoc a τ : Fin (n + 2) → CellPoset C) 0 = a 0 :=
  Fin.snoc_castSucc (α := fun _ => CellPoset C) τ a 0

omit [T2Space X] in
private theorem snoc_succ_castSucc {n : ℕ} (a : Fin (n + 1) → CellPoset C) (τ : CellPoset C)
    (i : Fin n) : (Fin.snoc a τ : Fin (n + 2) → CellPoset C) i.castSucc.succ = a i.succ :=
  Fin.snoc_castSucc (α := fun _ => CellPoset C) τ a i.succ

omit [T2Space X] in
/-- The conditions for an alternating path in the form of p. 190, for `t = n + 1`: `σ ≻ a₁`,
`u(aₜ) ≻ τ` and `u(aᵢ) ≻ aᵢ₊₁` for `i = 1, …, t - 1`. -/
theorem mem_alternatingPaths_succ {n : ℕ} {a : Fin (n + 1) → CellPoset C} :
    (⟨n + 1, a⟩ : Σ t, Fin t → CellPoset C) ∈ alternatingPaths M σ τ ↔
      (∀ i, a i ∈ M.lower) ∧ Function.Injective a ∧ a 0 ⋖ σ ∧ τ ⋖ M.up (a (Fin.last n)) ∧
        ∀ i : Fin n, a i.succ ⋖ M.up (a i.castSucc) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ']
  simp only [Fin.succ_last, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, snoc_zero,
    snoc_succ_castSucc]
  exact and_congr_right fun _ => and_comm

omit [T2Space X] in
/-- The elements `a₁, …, aₜ` of a sequence as on p. 190 for an acyclic matching are distinct if and
only if consecutive elements are different. That the elements are distinct is part of the definition
of an alternating path in (11.6), p. 202. -/
theorem alternatingPaths_injective_iff (hM : M.IsAcyclic) {n : ℕ} {a : Fin (n + 1) → CellPoset C}
    (ha : ∀ i, a i ∈ M.lower) (h : ∀ i : Fin n, a i.succ ⋖ M.up (a i.castSucc)) :
    Function.Injective a ↔ ∀ i : Fin n, a i.succ ≠ a i.castSucc := by
  refine ⟨fun hi i hne => (Fin.castSucc_lt_succ (i := i)).ne' (hi hne), fun hne => ?_⟩
  have key : ∀ i j, i < j → Relation.TransGen (Function.swap M.Step) (a i) (a j) :=
    fun i j hij => (Fin.liftFun_iff_succ (Relation.TransGen (Function.swap M.Step))).mpr
      (fun i => .single ⟨ha _, ha _, hne i, (h i).lt⟩) hij
  have hlt : ∀ i j, i < j → a i ≠ a j := fun i j hij he => hM (a i) (by
    have h' := key i j hij
    rwa [← he, Relation.transGen_swap] at h')
  intro i j he
  by_contra hij
  exact (lt_or_gt_of_ne hij).elim (fun hij => hlt i j hij he) fun hij => hlt j i hij he.symm

variable (R : Type u) [CommRing R]

/-- **Display (11.5)** (p. 190), the weight `w(c)` of an alternating path `c`: the product of
`(-1)ᵗ`, the incidence numbers of all descending edges, and the incidence numbers `[aᵢ : u(aᵢ)]` of
the matched pairs. See `display_11_5_succ` for the order of the factors in the book. -/
def display_11_5 (M : PosetMatching (CellPoset C)) (σ τ : CellPoset C)
    (c : Σ t, Fin t → CellPoset C) : R :=
  (-1) ^ c.1 * (∏ i : Fin (c.1 + 1),
    incidence R ((Fin.snoc c.2 τ : Fin (c.1 + 1) → CellPoset C) i)
      ((Fin.cons σ fun k => M.up (c.2 k) : Fin (c.1 + 1) → CellPoset C) i)) *
    ∏ i, incidence R (c.2 i) (M.up (c.2 i))

/-- **Display (11.5)** for the path `σ ≻ τ`, where `t = 0`. -/
theorem display_11_5_zero (a : Fin 0 → CellPoset C) :
    display_11_5 R M σ τ ⟨0, a⟩ = incidence R τ σ := by
  simp [display_11_5, Fin.snoc]

/-- **Display (11.5)** (p. 190) for `t = n + 1`:
`w(c) = (-1)ᵗ [a₁ : σ] [τ : u(aₜ)] ∏ᵢ₌₁ᵗ [aᵢ : u(aᵢ)] ∏ᵢ₌₁ᵗ⁻¹ [aᵢ₊₁ : u(aᵢ)]`. -/
theorem display_11_5_succ {n : ℕ} (a : Fin (n + 1) → CellPoset C) :
    display_11_5 R M σ τ ⟨n + 1, a⟩ =
      (-1) ^ (n + 1) * incidence R (a 0) σ * incidence R τ (M.up (a (Fin.last n))) *
        (∏ i, incidence R (a i) (M.up (a i))) *
          ∏ i : Fin n, incidence R (a i.succ) (M.up (a i.castSucc)) := by
  have h : (Fin.snoc a τ : Fin (n + 2) → CellPoset C) (Fin.last n).succ = τ :=
    Fin.snoc_last (α := fun _ => CellPoset C) τ a
  rw [display_11_5, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [h, Fin.cons_zero, Fin.cons_succ, snoc_zero, snoc_succ_castSucc]
  ring

/-- The units of the integers have square one, also for the copy of `ℤ` in a higher universe. So
`theorem_11_13_c` applies to integral incidence numbers for spaces in every universe. -/
theorem display_11_5_int (r : (ULift.{u} ℤ)ˣ) : r * r = 1 := by
  have h := Int.units_mul_self (Units.map (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toMonoidHom r)
  exact Units.ext (ULift.down_injective (congrArg Units.val h))

/-- The weight of an alternating path over an arbitrary commutative ring: the product of the
incidence numbers of the matched pairs in (11.5) is replaced by its inverse, as in (11.7), p. 202.
-/
def display_11_5_inverse (M : PosetMatching (CellPoset C)) (σ τ : CellPoset C)
    (c : Σ t, Fin t → CellPoset C) : R :=
  (-1) ^ c.1 * (∏ i : Fin (c.1 + 1),
    incidence R ((Fin.snoc c.2 τ : Fin (c.1 + 1) → CellPoset C) i)
      ((Fin.cons σ fun k => M.up (c.2 k) : Fin (c.1 + 1) → CellPoset C) i)) *
    Ring.inverse (∏ i, incidence R (c.2 i) (M.up (c.2 i)))

end Paths

section Main

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  [RelCWComplex.Finite C] {M : PosetMatching (CellPoset C)}

/-- **Theorem 11.13(c)** with **display (11.4)** (pp. 189–190), for finite CW complexes that need
not be regular. Let `M` be an acyclic matching on the nonempty cells of `C` whose matched pairs are
regular. There are a finite CW complex `Δc`, a homotopy equivalence `h` from `C` to `Δc` and a
bijection `κ` of the critical cells with the cells of `Δc`, such that the following hold.

* The cell `κ σ` has the dimension of `σ`, and `h` carries the characteristic map of `σ` to that of
  `κ σ`. This fixes the orientations of the cells of `Δc`.
* For all critical cells `σ` and `τ`, the incidence number `[τ : σ]` in `Δc` is the sum of the
  weights (11.5) of the alternating paths from `σ` to `τ` in `C`, over every commutative ring whose
  units all have square one, for instance over `ℤ`.
* The same holds over every commutative ring, if the product of the incidence numbers of the matched
  pairs in (11.5) is replaced by its inverse.
* Over every commutative ring, the cellular chain complex of `Δc` is isomorphic to the Morse complex
  of the cellular chain complex of `C`, as in Definition 11.23. -/
theorem theorem_11_13_c_regular (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a))
    (hM : M.IsAcyclic) :
    ∃ (Δc : Type u) (_ : TopologicalSpace Δc) (_ : T2Space Δc) (_ : CWComplex (univ : Set Δc))
      (h : C ≃ₕ Δc) (κ : M.critical ≃ CellPoset (univ : Set Δc)),
      RelCWComplex.Finite (univ : Set Δc) ∧
      (∀ σ : M.critical, ∃ i : RelCWComplex.cell (univ : Set Δc) (σ : CellPoset C).dim,
        κ σ = ⟨(σ : CellPoset C).dim, i⟩ ∧
          ∀ x ∈ closedBall (0 : Fin (σ : CellPoset C).dim → ℝ) 1,
            ∀ hx : RelCWComplex.map _ (σ : CellPoset C).cell x ∈ C,
              h ⟨RelCWComplex.map _ (σ : CellPoset C).cell x, hx⟩ = RelCWComplex.map _ i x) ∧
      (∀ (R : Type u) [CommRing R], (∀ r : Rˣ, r * r = 1) → ∀ σ τ : M.critical,
        incidence R (κ τ) (κ σ) =
          ∑ᶠ c ∈ alternatingPaths M (σ : CellPoset C) τ, display_11_5 R M σ τ c) ∧
      (∀ (R : Type u) [CommRing R] (σ τ : M.critical),
        incidence R (κ τ) (κ σ) =
          ∑ᶠ c ∈ alternatingPaths M (σ : CellPoset C) τ, display_11_5_inverse R M σ τ c) ∧
      ∀ (R : Type u) [CommRing R],
        Nonempty (cellularChainComplex (univ : Set Δc) (ModuleCat.of R R) ≅
          (hM.isMorse_boundary hreg R).morseComplex (isDifferential_boundary R)) := by
  obtain ⟨W, _, _, _, h, j, hW, hh⟩ := hM.exists_isMorseMap hreg
  refine ⟨W, inferInstance, inferInstance, inferInstance, h, hh.cellPosetEquiv, hW,
    fun σ => ⟨j σ σ.2, rfl, hh.map_eq σ σ.2⟩, fun R _ hR σ τ => ?_, fun R _ σ τ => ?_,
    fun R _ => ⟨hh.isoMorseComplex (hM.isMorse_boundary hreg R)⟩⟩
  · exact hh.incidence_eq_finsum_of_mul_self (hM.isMorse_boundary hreg R)
      (fun a ha => (hreg a ha).incidence_mul_self hR (M.covBy_up ha)) σ τ
  · exact hh.incidence_eq_finsum_sigma (hM.isMorse_boundary hreg R) σ τ

/-- **Theorem 11.13(c)** with **displays (11.4), (11.5)** (pp. 189–190). Let `C` be a finite
polyhedral complex, or more generally a finite regular CW complex, and let `M` be an acyclic
matching on its nonempty cells. There are a finite CW complex `Δc`, a homotopy equivalence `h` from
`C` to `Δc` and a bijection `κ` of the critical cells with the cells of `Δc` that preserves the
dimension, such that for all critical cells `σ` and `τ` the incidence number `[τ : σ]` in `Δc` is
`∑ w(c)`, the sum over the alternating paths `c` from `σ` to `τ` in `C`. The ring of coefficients is
any commutative ring whose units have square one, for instance `ℤ`. The cells of `Δc` have the
orientations for which `h` carries the characteristic map of `σ` to that of `κ σ`. -/
theorem theorem_11_13_c [CW.IsRegularCW C] (hM : M.IsAcyclic) :
    ∃ (Δc : Type u) (_ : TopologicalSpace Δc) (_ : T2Space Δc) (_ : CWComplex (univ : Set Δc))
      (h : C ≃ₕ Δc) (κ : M.critical ≃ CellPoset (univ : Set Δc)),
      RelCWComplex.Finite (univ : Set Δc) ∧
      (∀ σ : M.critical, ∃ i : RelCWComplex.cell (univ : Set Δc) (σ : CellPoset C).dim,
        κ σ = ⟨(σ : CellPoset C).dim, i⟩ ∧
          ∀ x ∈ closedBall (0 : Fin (σ : CellPoset C).dim → ℝ) 1,
            ∀ hx : RelCWComplex.map _ (σ : CellPoset C).cell x ∈ C,
              h ⟨RelCWComplex.map _ (σ : CellPoset C).cell x, hx⟩ = RelCWComplex.map _ i x) ∧
      ∀ (R : Type u) [CommRing R], (∀ r : Rˣ, r * r = 1) → ∀ σ τ : M.critical,
        incidence R (κ τ) (κ σ) =
          ∑ᶠ c ∈ alternatingPaths M (σ : CellPoset C) τ, display_11_5 R M σ τ c := by
  obtain ⟨W, _, _, _, h, κ, hW, hκ, hR, -⟩ := theorem_11_13_c_regular
    (fun _ ha => isRegularPair_of_isRegularCW (M.covBy_up ha)) hM
  exact ⟨W, inferInstance, inferInstance, inferInstance, h, κ, hW, hκ, hR⟩

/-- **Theorem 11.13(c)** with integral incidence numbers, for spaces in the lowest universe. -/
theorem theorem_11_13_c_int {X : Type} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    [RelCWComplex.Finite C] {M : PosetMatching (CellPoset C)} [CW.IsRegularCW C]
    (hM : M.IsAcyclic) :
    ∃ (Δc : Type) (_ : TopologicalSpace Δc) (_ : T2Space Δc) (_ : CWComplex (univ : Set Δc))
      (_ : C ≃ₕ Δc) (κ : M.critical ≃ CellPoset (univ : Set Δc)),
      RelCWComplex.Finite (univ : Set Δc) ∧ (∀ σ, (κ σ).dim = (σ : CellPoset C).dim) ∧
        ∀ σ τ : M.critical, incidence ℤ (κ τ) (κ σ) =
          ∑ᶠ c ∈ alternatingPaths M (σ : CellPoset C) τ, display_11_5 ℤ M σ τ c := by
  obtain ⟨W, _, _, _, h, κ, hW, hκ, hR⟩ := theorem_11_13_c hM
  refine ⟨W, inferInstance, inferInstance, inferInstance, h, κ, hW, fun σ => ?_,
    hR ℤ fun r => Int.units_mul_self r⟩
  obtain ⟨i, hi, -⟩ := hκ σ
  rw [hi]

omit [T2Space X] [RelCWComplex.Finite C] in
/-- **Theorem 11.13(c)** contains **Theorem 11.13(b)**: a bijection of the critical cells with the
cells of `Δc` that preserves the dimension gives, for every `i`, a bijection of the cells of `Δc` of
dimension `i` with the critical cells of dimension `i`. -/
theorem theorem_11_13_c_cells {Δc : Type u} [TopologicalSpace Δc] [T2Space Δc]
    [CWComplex (univ : Set Δc)] (κ : M.critical ≃ CellPoset (univ : Set Δc))
    (hκ : ∀ σ, (κ σ).dim = (σ : CellPoset C).dim) (i : ℕ) :
    Nonempty (RelCWComplex.cell (univ : Set Δc) i ≃
      {x : CellPoset C // x ∈ M.critical ∧ x.dim = i}) :=
  ⟨(cellEquiv (univ : Set Δc) i).trans <|
    (κ.subtypeEquiv (p := fun σ : M.critical => (σ : CellPoset C).dim = i)
      (q := fun x => x.dim = i) fun σ => by rw [hκ σ]).symm.trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ M.critical) fun x => x.dim = i)⟩

/-- **Theorem 11.13(c)** and **Theorem 11.24** (p. 203). The singular homology of `C` over every
commutative ring is the homology of the Morse complex of the cellular chain complex of `C`: the free
modules on the critical cells, with the sums over alternating paths as boundary coefficients. By
`theorem_11_13_c_regular` this Morse complex is the cellular chain complex of `Δc`. -/
theorem theorem_11_13_c_homology
    (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a)) (hM : M.IsAcyclic) (R : Type u) [CommRing R]
    (n : ℕ) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).obj (TopCat.of C) ≅
        ((hM.isMorse_boundary hreg R).morseComplex (isDifferential_boundary R)).homology n) :=
  ⟨singularHomologyIsoMorseComplex (hM.isMorse_boundary hreg R) n⟩

end Main

section Simplicial

open TauCeti.SetLike AbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι]

/-- **Theorem 11.13(c)** for simplicial complexes. Let `M` be an acyclic matching on the nonempty
faces of a finite simplicial complex `K` with ordered vertices. The incidence numbers on the right
are the simplicial ones: `[σ \ {v} : σ] = (-1)ⁱ`, where `i` is the number of vertices of `σ` before
`v` (`display_11_5_simplicial`). The incidence number of two cells of `Δc` over a commutative ring
is the sum of the weights of the alternating paths, an integer, multiplied by a unit that depends
only on the dimension. The unit compares the orientations of the simplices by the order of their
vertices with those by the characteristic maps. -/
theorem theorem_11_13_c_simplicial {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {M : PosetMatching (Face K.toPreAbstractSimplicialComplex)} (hM : M.IsAcyclic) :
    ∃ (Δc : Type u) (_ : TopologicalSpace Δc) (_ : T2Space Δc) (_ : CWComplex (univ : Set Δc))
      (_ : K.Realization ≃ₕ Δc) (κ : M.critical ≃ CellPoset (univ : Set Δc)),
      RelCWComplex.Finite (univ : Set Δc) ∧ (∀ σ, (κ σ).dim = σ.1.1.card - 1) ∧
        ∀ (R : Type u) [CommRing R], ∃ ε : ℕ → Rˣ, ∀ σ τ : M.critical,
          incidence R (κ τ) (κ σ) = ε (τ.1.1.card - 1) *
            ((∑ᶠ l ∈ {l | M.IsAlternatingPath (fun x y => simplexIncidence y.1 x.1) σ.1 l τ.1},
              M.pathWeight (fun x y => simplexIncidence y.1 x.1) σ.1 l τ.1 : ℤ) : R) := by
  obtain ⟨W, _, _, _, h, κ, hW, hκ, hR⟩ := hM.exists_cwComplex_incidence_realization hK
  exact ⟨W, inferInstance, inferInstance, inferInstance, h, κ, hW, hκ, fun R _ =>
    ⟨fun n => (isUnit_realizationFaceIncidence R n).unit, hR R⟩⟩

/-- The simplicial incidence numbers in `theorem_11_13_c_simplicial`: `[σ \ {v} : σ] = (-1)ⁱ`, where
`i` is the number of vertices of `σ` before `v`. -/
theorem display_11_5_simplicial {σ : Finset ι} {v : ι} (hv : v ∈ σ) :
    simplexIncidence (σ.erase v) σ = (-1) ^ (σ.filter (· < v)).card :=
  simplexIncidence_erase hv

end Simplicial

end CombinatorialAlgebraicTopology
