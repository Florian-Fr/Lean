module

public import TopComb.EquivariantGoreskyMacPherson.InducedFormula

/-!
# The homology of the complement of an arbitrary arrangement with a group action

Let `A` be a system of subspaces of `V` that is indexed by a finite lattice, with the complement
`M`, and let `F` be an abelian group. There is no condition on the codimensions. The homology
`H_q(M; F)` has a natural filtration: `A.codimFiltration F q p` consists of the classes that are
mapped to zero in the homology of `A.upperOpen y` for all `y` with `codim (W y) < p`. The quotient
of the terms with the indices `p` and `p + 1` is the product of the groups `A.localPart F q x` over
the elements `x` with `codim (W x) = p`, by the homomorphisms of the inclusions, and linear
automorphisms that permute the subspaces permute the factors.

* `TopComb.FlatSystem.exists_gradedPiece`: the graded pieces of the filtration.
* `TopComb.FlatSystem.Symmetry.map_codimFiltration_le`: the filtration is preserved by linear
  automorphisms.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 2.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology TopologicalSpace SSet Module TauCeti

namespace TopComb

namespace FlatSystem

open EquivariantGM AlexanderDuality

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V) (F : ModuleCat.{0} ℤ) (q : ℕ)

/-! ### The filtration -/

omit [Fintype L] in
/-- **The filtration of the homology of the complement**: the classes that are mapped to zero in the
homology of `A.upperOpen y` for all `y` with `codim (W y) < p`. -/
def codimFiltration [Finite L] (p : ℕ) :
    Submodule ℤ (singularHomology F q (TopCat.of (A.upperOpen (⊥ : L)))) :=
  ⨅ y : {y : L // A.codim y < p}, LinearMap.ker (A.restrictHomology F q (bot_le (a := y.1)))

variable {F q}

omit [Fintype L] in
theorem mem_codimFiltration [Finite L] {p : ℕ}
    {z : singularHomology F q (TopCat.of (A.upperOpen (⊥ : L)))} : z ∈ A.codimFiltration F q p ↔
      ∀ y, A.codim y < p → A.restrictHomology F q (bot_le (a := y)) z = 0 := by
  simp only [codimFiltration, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

omit [Fintype L] in
theorem restrict_mem_localPart [Finite L] {z : singularHomology F q (TopCat.of (A.upperOpen ⊥))}
    {x : L} (hz : ∀ y, x < y → A.restrictHomology F q (bot_le (a := y)) z = 0) :
    A.restrictHomology F q (bot_le (a := x)) z ∈ A.localPart F q x :=
  A.mem_localPart.2 fun y hy =>
    (A.restrictHomology_restrictHomology bot_le hy.le z).trans (hz y hy)

variable (F q)

/-- **The graded pieces of the filtration**: the inclusions into the spaces `A.upperOpen x` with
`codim (W x) = p` give a surjective homomorphism from the term with the index `p` to the product of
the groups `A.localPart F q x`, and its kernel is the term with the index `p + 1`. -/
theorem exists_gradedPiece (htop : A.space ⊤ = ⊤) (p : ℕ) :
    ∃ φ : A.codimFiltration F q p →+ ∀ x : {x : L // A.codim x = p}, A.localPart F q x.1,
      (∀ z x, (φ z x).1 = A.restrictHomology F q (bot_le (a := x.1)) z.1) ∧
      Function.Surjective φ ∧ ∀ z, φ z = 0 ↔ z.1 ∈ A.codimFiltration F q (p + 1) := by
  classical
  have h₁ : ∀ (z : A.codimFiltration F q p) (x : {x : L // A.codim x = p}),
      A.restrictHomology F q (bot_le (a := x.1)) z.1 ∈ A.localPart F q x.1 := fun z x =>
    A.restrict_mem_localPart fun y hy =>
      A.mem_codimFiltration.1 z.2 y (x.2 ▸ codim_lt hy)
  let φ : A.codimFiltration F q p →+ ∀ x : {x : L // A.codim x = p}, A.localPart F q x.1 :=
    { toFun := fun z x => ⟨_, h₁ z x⟩
      map_zero' := funext fun x => Subtype.ext (map_zero _)
      map_add' := fun z z' => funext fun x => Subtype.ext (map_add _ z.1 z'.1) }
  refine ⟨φ, fun _ _ => rfl, fun f => ?_, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨e, he₁, he₂⟩ := A.exists_equiv_pi_localPart F q htop
    let f' : ∀ x, A.localPart F q x := fun x => if hx : A.codim x = p then f ⟨x, hx⟩ else 0
    have h₂ : ∀ y, A.codim y < p →
        A.restrictHomology F q (bot_le (a := y)) (e.symm f') = 0 := fun y hy =>
      (he₁ _ y).2 fun w hw => by
        rw [e.apply_symm_apply]
        refine dite_eq_right fun h' => ?_
        rcases hw.eq_or_lt with rfl | hw
        · exact hy.ne h'
        · exact ((codim_lt (A := A) hw).trans hy).ne h'
    refine ⟨⟨e.symm f', A.mem_codimFiltration.2 h₂⟩, funext fun x => Subtype.ext ?_⟩
    refine (he₂ (e.symm f') x.1 fun y hy => h₂ y (x.2 ▸ codim_lt hy)).symm.trans ?_
    rw [e.apply_symm_apply]
    exact congrArg Subtype.val (dite_eq_left x.2)
  · refine A.mem_codimFiltration.2 fun y hy => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | hy
    · exact A.mem_codimFiltration.1 z.2 y hy
    · exact congrArg Subtype.val (congrFun hz ⟨y, hy⟩)
  · exact funext fun x => Subtype.ext
      (A.mem_codimFiltration.1 hz x.1 (x.2.trans_lt (Nat.lt_succ_self p)))

variable {A} {G : Type} [Group G] (σ : A.Symmetry G)

/-- The homomorphism `g_*` of the homology of `A.upperOpen x` to the homology of
`A.upperOpen y`, for `y = g x`. -/
abbrev Symmetry.homologyMap (g : G) {x y : L} (h : σ.order g x = y) :
    singularHomology F q (TopCat.of (A.upperOpen x)) →ₗ[ℤ]
      singularHomology F q (TopCat.of (A.upperOpen y)) :=
  A.linearHomology F q (σ.mem_iff g) h

/-- **The group preserves the filtration.** With the formula for the homomorphisms to the graded
pieces and `restrictHomology_linearHomology` it follows that it permutes the factors of the graded
pieces. -/
theorem Symmetry.map_codimFiltration_le (g : G) (p : ℕ) :
    (A.codimFiltration F q p).map (σ.homologyMap F q g (σ.order g).map_bot) ≤
      A.codimFiltration F q p := by
  rintro _ ⟨z, hz, rfl⟩
  refine A.mem_codimFiltration.2 fun y hy => ?_
  have h₁ : σ.order g (σ.order g⁻¹ y) = y := by
    rw [← σ.order_mul_apply, mul_inv_cancel, map_one]
    rfl
  rw [A.restrictHomology_linearHomology (σ.mem_iff g) (σ.order g).map_bot h₁ bot_le bot_le,
    A.mem_codimFiltration.1 hz _ ((σ.codim_order g⁻¹ y).trans_lt hy), map_zero]

end FlatSystem

end TopComb
