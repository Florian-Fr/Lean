module

public import TopComb.StiefelWhitney.Classes
public import TopComb.StiefelWhitney.FamilyDescent
public import TopComb.Cohomology.Grassmann.SplitCover
public import TopComb.Covering.Pullback
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# The tensor product of a vector bundle with a line bundle

Let `E` be a vector bundle over `X`, given as a family of projections of `V`, and let `L` be the
line bundle of a double cover `p : A → X` with an odd map `g : A → S^{m-1}`. The tensor product
`E ⊗ L` is the bundle `ProjectionBundle.twist` in `V ⊗ ℝ^m = V^m` whose fibre over `p a` consists
of the vectors `v ⊗ g(a) = (g₁(a) v, …, g_m(a) v)` with `v` in the fibre of `E`.

* `ProjectionBundle.HasRank.swPoly_twist`: the polynomial `∑ w_i T^{r-i}` of `E ⊗ L` is that of `E`
  with `T` replaced by `T + w₁(L)`;
* `ProjectionBundle.HasRank.totalSW_twist`: `w(E ⊗ L) = ∑ w_i(E) (1 + w₁(L))^{r-i}`.

The proof uses the map `P(E ⊗ L) → P(E)` that takes the line of `v ⊗ g(a)` to the line of `v`. It
pulls the class `x` of `E` back to `x + w₁(L)`, by the sum formula for classes of double covers.
-/

@[expose] public section

noncomputable section

open Topology Module
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb.ProjectionBundle

/-! ### The vectors `v ⊗ u` -/

section Tensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}

/-- The map `v ↦ v ⊗ u = (u₁ v, …, u_m v)`. -/
def tensorVec (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : EuclideanSpace ℝ (Fin m)) : V →L[ℝ] PiLp 2 (fun _ : Fin m => V) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 fun i => u i • v
      map_add' v w := by ext i; exact smul_add (u i) v w
      map_smul' c v := by ext i; exact smul_comm (u i) c v }

@[simp] theorem tensorVec_apply (u : EuclideanSpace ℝ (Fin m)) (v : V) (i : Fin m) :
    tensorVec V u v i = u i • v := rfl

theorem tensorVec_neg (u : EuclideanSpace ℝ (Fin m)) (v : V) :
    tensorVec V (-u) v = -tensorVec V u v := by
  ext i
  exact neg_smul (u i) v

theorem norm_tensorVec (u : EuclideanSpace ℝ (Fin m)) (v : V) :
    ‖tensorVec V u v‖ = ‖u‖ * ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg v),
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by
    rw [tensorVec_apply, norm_smul, mul_pow])

theorem continuous_tensorVec {A : Type*} [TopologicalSpace A]
    (g : C(A, EuclideanSpace ℝ (Fin m))) : Continuous fun a => tensorVec V (g a) :=
  continuous_clm_apply.2 fun _ => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ((PiLp.continuous_apply 2 _ i).comp g.continuous).smul continuous_const)

/-- The contraction `(v₁, …, v_m) ↦ ∑ uᵢ vᵢ`. -/
def contract (u : EuclideanSpace ℝ (Fin m)) (w : PiLp 2 (fun _ : Fin m => V)) : V :=
  ∑ i, u i • w i

theorem contract_tensorVec {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (v : V) :
    contract u (tensorVec V u v) = v := by
  simp only [contract, tensorVec_apply, smul_smul]
  rw [← Finset.sum_smul]
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [hu, one_pow] at h
  simp only [← sq]
  rw [← h, one_smul]

omit [FiniteDimensional ℝ V] in
theorem contract_neg_left (u : EuclideanSpace ℝ (Fin m)) (w : PiLp 2 (fun _ : Fin m => V)) :
    contract (-u) w = -contract u w := by
  rw [contract, contract, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => neg_smul (u i) (w i)

omit [FiniteDimensional ℝ V] in
theorem contract_neg_right (u : EuclideanSpace ℝ (Fin m)) (w : PiLp 2 (fun _ : Fin m => V)) :
    contract u (-w) = -contract u w := by
  rw [contract, contract, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => smul_neg (u i) (w i)

end Tensor

/-! ### The bundle -/

section Twist

variable {A X V : Type} [TopologicalSpace A] [TopologicalSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ} [MulAction ℤˣ A]
  (E : ProjectionBundle X V) {p : C(A, X)} (hp : IsQuotientCoveringMap p ℤˣ)
  (g : C(A, EuclideanSpace ℝ (Fin m))) (hg : ∀ a, ‖g a‖ = 1)
  (hodd : ∀ a, g ((-1 : ℤˣ) • a) = -g a)

/-- The pullback of `E ⊗ L` to the double cover. -/
def twistCover : ProjectionBundle A (PiLp 2 (fun _ : Fin m => V)) :=
  (E.pullback p).isomImage ⟨_, continuous_tensorVec g⟩ fun a v _ => by
    change ‖tensorVec V (g a) v‖ = _
    rw [norm_tensorVec, hg, one_mul]

omit [MulAction ℤˣ A] in
theorem mem_fiber_twistCover {a : A} {w : PiLp 2 (fun _ : Fin m => V)} :
    w ∈ (E.twistCover (p := p) g hg).fiber a ↔ ∃ v ∈ E.fiber (p a), tensorVec V (g a) v = w := by
  rw [twistCover, fiber_isomImage]
  rfl

include hp hodd in
theorem fiber_twistCover_eq (a b : A) (h : p a = p b) :
    (E.twistCover (p := p) g hg).fiber a = (E.twistCover (p := p) g hg).fiber b := by
  rcases (apply_eq_iff hp).1 h with rfl | rfl
  · rfl
  · ext w
    rw [mem_fiber_twistCover, mem_fiber_twistCover, h, hodd]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨-v, neg_mem hv, by rw [tensorVec_neg, map_neg]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨-v, neg_mem hv, by rw [tensorVec_neg, map_neg, neg_neg]⟩

/-- **The tensor product `E ⊗ L`** of `E` with the line bundle `L` of the double cover `p : A → X`
and the odd map `g : A → S^{m-1}`. The fibre over `p a` is the image of the fibre of `E` under
`v ↦ v ⊗ g(a)`. -/
def twist : ProjectionBundle X (PiLp 2 (fun _ : Fin m => V)) :=
  (E.twistCover (p := p) g hg).descend hp.toIsQuotientMap (E.fiber_twistCover_eq hp g hg hodd)

theorem mem_fiber_twist {a : A} {w : PiLp 2 (fun _ : Fin m => V)} :
    w ∈ (E.twist hp g hg hodd).fiber (p a) ↔ ∃ v ∈ E.fiber (p a), tensorVec V (g a) v = w := by
  rw [twist, fiber_descend, mem_fiber_twistCover]

variable {E} in
theorem HasRank.twist {r : ℕ} (hr : E.HasRank r) : (E.twist hp g hg hodd).HasRank r :=
  ((hr.pullback p).isomImage _ _).descend _ _

/-- The map `v ↦ v ⊗ g(a)` from the pullback of `E` to `E ⊗ L`. -/
def twistUnit : FiberMap p (E.pullback p) (E.twist hp g hg hodd) :=
  (FiberMap.toDescend (E.twistCover (p := p) g hg) hp.toIsQuotientMap
    (E.fiber_twistCover_eq hp g hg hodd)).comp (.toIsomImage _ _ _)

@[simp] theorem twistUnit_op_apply (a : A) (v : V) :
    (E.twistUnit hp g hg hodd).op a v = tensorVec V (g a) v := rfl

theorem isFiberIsom_twistUnit : (E.twistUnit hp g hg hodd).IsFiberIsom :=
  FiberMap.isFiberIsom_isomImage_descend _ _ _ _

/-! ### The map of the projective bundles -/

/-- The unit vectors of `E ⊗ L` together with a point of the double cover over the same point. -/
abbrev TwistPairs : Type :=
  ConnectedCover.Pull hp (⟨Sph.pt, Sph.continuous_pt⟩ : C((E.twist hp g hg hodd).Sph, X))

variable {E hp g hg hodd}

namespace TwistPairs

/-- The unit vector `v ⊗ g(a)`. -/
def unit (z : E.TwistPairs hp g hg hodd) : (E.twist hp g hg hodd).Sph :=
  ConnectedCover.Pull.fst hp _ z

/-- The point `a` of the double cover. -/
def sheet (z : E.TwistPairs hp g hg hodd) : A := ConnectedCover.Pull.snd hp _ z

theorem pt_unit (z : E.TwistPairs hp g hg hodd) : z.unit.pt = p z.sheet := z.2

theorem exists_eq (z : E.TwistPairs hp g hg hodd) :
    ∃ v ∈ E.fiber (p z.sheet), tensorVec V (g z.sheet) v = z.unit.vec := by
  have h := z.unit.vec_mem
  rw [z.pt_unit] at h
  exact (mem_fiber_twist _ _ _ _ _).1 h

theorem contract_mem (z : E.TwistPairs hp g hg hodd) :
    contract (g z.sheet) z.unit.vec ∈ E.fiber z.unit.pt := by
  obtain ⟨v, hv, h⟩ := z.exists_eq
  rw [← h, contract_tensorVec (hg _), z.pt_unit]
  exact hv

theorem norm_contract (z : E.TwistPairs hp g hg hodd) :
    ‖contract (g z.sheet) z.unit.vec‖ = 1 := by
  obtain ⟨v, hv, h⟩ := z.exists_eq
  have h1 := z.unit.norm_vec
  rw [← h, norm_tensorVec, hg, one_mul] at h1
  rw [← h, contract_tensorVec (hg _), h1]

theorem continuous_unit : Continuous (unit : E.TwistPairs hp g hg hodd → _) :=
  (ConnectedCover.Pull.fst hp _).continuous

theorem continuous_sheet : Continuous (sheet : E.TwistPairs hp g hg hodd → _) :=
  (ConnectedCover.Pull.snd hp _).continuous

end TwistPairs

variable (E hp g hg hodd)

/-- The map `(v ⊗ g(a), a) ↦ v`. -/
def untwist : C(E.TwistPairs hp g hg hodd, E.Sph) where
  toFun z := .of z.unit.pt (contract (g z.sheet) z.unit.vec) z.contract_mem z.norm_contract
  continuous_toFun := by
    have h1 : Continuous fun z : E.TwistPairs hp g hg hodd => z.unit.pt :=
      Sph.continuous_pt.comp TwistPairs.continuous_unit
    have h2 : Continuous fun z : E.TwistPairs hp g hg hodd => z.unit.vec :=
      Sph.continuous_vec.comp TwistPairs.continuous_unit
    have h3 : Continuous fun z : E.TwistPairs hp g hg hodd => g z.sheet :=
      g.continuous.comp TwistPairs.continuous_sheet
    have h4 : Continuous fun z : E.TwistPairs hp g hg hodd =>
        contract (g z.sheet) z.unit.vec := continuous_finsetSum _ fun i _ =>
      ((PiLp.continuous_apply 2 _ i).comp h3).smul ((PiLp.continuous_apply 2 _ i).comp h2)
    exact Sph.continuous_iff.2 ⟨h1, h4⟩

theorem vec_untwist (z : E.TwistPairs hp g hg hodd) :
    (E.untwist hp g hg hodd z).vec = contract (g z.sheet) z.unit.vec := rfl

/-- The projection `(v ⊗ g(a), a) ↦ [v ⊗ g(a)]`. -/
def twistLine : C(E.TwistPairs hp g hg hodd, (E.twist hp g hg hodd).Projective) :=
  (E.twist hp g hg hodd).line.comp (ConnectedCover.Pull.fst hp _)

theorem isQuotientMap_twistLine : IsQuotientMap (E.twistLine hp g hg hodd) :=
  (E.twist hp g hg hodd).isCover.toIsQuotientMap.comp
    (ConnectedCover.Pull.quotient hp _).toIsQuotientMap

theorem untwist_factorsThrough :
    Function.FactorsThrough (E.line.comp (E.untwist hp g hg hodd)) (E.twistLine hp g hg hodd) := by
  intro z z' h
  obtain ⟨h1, h2⟩ := (line_eq_line_iff _).1 h
  refine (line_eq_line_iff _).2 ⟨h1, ?_⟩
  change z.unit.pt = z'.unit.pt at h1
  change z.unit.vec = z'.unit.vec ∨ z.unit.vec = -z'.unit.vec at h2
  have h3 : p z.sheet = p z'.sheet := z.pt_unit.symm.trans (h1.trans z'.pt_unit)
  rw [vec_untwist, vec_untwist]
  have ha : g z.sheet = g z'.sheet ∨ g z.sheet = -g z'.sheet := by
    rcases (apply_eq_iff hp).1 h3 with h | h
    · exact .inl (congrArg g h)
    · exact .inr ((congrArg g h).trans (hodd _))
  rcases ha with ha | ha <;> rcases h2 with h2 | h2
  · exact .inl (by rw [ha, h2])
  · exact .inr (by rw [ha, h2, contract_neg_right])
  · exact .inr (by rw [ha, h2, contract_neg_left])
  · exact .inl (by rw [ha, h2, contract_neg_left, contract_neg_right, neg_neg])

/-- The map `P(E ⊗ L) → P(E)` that takes the line of `v ⊗ g(a)` to the line of `v`. -/
def untwistProj : C((E.twist hp g hg hodd).Projective, E.Projective) :=
  (E.isQuotientMap_twistLine hp g hg hodd).lift (E.line.comp (E.untwist hp g hg hodd))
    (E.untwist_factorsThrough hp g hg hodd)

theorem untwistProj_twistLine (z : E.TwistPairs hp g hg hodd) :
    E.untwistProj hp g hg hodd (E.twistLine hp g hg hodd z) = E.line (E.untwist hp g hg hodd z) :=
  DFunLike.congr_fun ((E.isQuotientMap_twistLine hp g hg hodd).lift_comp
    (E.line.comp (E.untwist hp g hg hodd)) (E.untwist_factorsThrough hp g hg hodd)) z

theorem toBase_untwistProj :
    E.toBase.comp (E.untwistProj hp g hg hodd) = (E.twist hp g hg hodd).toBase := by
  ext y
  obtain ⟨z, rfl⟩ := (E.isQuotientMap_twistLine hp g hg hodd).surjective y
  rw [ContinuousMap.comp_apply, untwistProj_twistLine, toBase_line]
  exact ((E.twist hp g hg hodd).toBase_line _).symm

/-- The map `P(E ⊗ L) → P(E)` pulls the class `x` of `E` back to `x + w₁(L)`. -/
theorem pull_untwistProj : pull (E.untwistProj hp g hg hodd) R 1 E.taut =
    (E.twist hp g hg hodd).taut + pull (E.twist hp g hg hodd).toBase R 1 (w₁ hp) := by
  let S := E.twist hp g hg hodd
  let P := liftPairs S.line p (.id S.Projective) S.toBase
  have h1 : ∀ z : P, z.1.2.1.pt = p z.1.2.2 := fun z => by
    rw [z.2.2, ← show S.line z.1.2.1 = z.1.1 from z.2.1, toBase_line]
  let j : C(P, E.TwistPairs hp g hg hodd) :=
    ⟨fun z => ⟨(z.1.2.1, z.1.2.2), h1 z⟩, by fun_prop⟩
  have h := w₁_split_pullback S.isCover hp E.isCover (.id S.Projective) S.toBase
    (E.untwistProj hp g hg hodd) ((E.untwist hp g hg hodd).comp j)
    (fun z => by
      rw [ContinuousMap.comp_apply, ← untwistProj_twistLine]
      exact congrArg _ z.2.1)
    (fun z z' hz => by
      have h2 : z'.1.2.1 = (-1 : ℤˣ) • z.1.2.1 := by rw [hz]
      have h3 : z'.1.2.2 = z.1.2.2 := by rw [hz]
      refine Sph.ext (show z'.1.2.1.pt = z.1.2.1.pt by rw [h2]; rfl) ?_
      rw [Sph.vec_neg_one_smul]
      change contract (g z'.1.2.2) z'.1.2.1.vec = -contract (g z.1.2.2) z.1.2.1.vec
      rw [h2, h3, Sph.vec_neg_one_smul, contract_neg_right])
    fun z z' hz => by
      have h2 : z'.1.2.1 = z.1.2.1 := by rw [hz]
      have h3 : z'.1.2.2 = (-1 : ℤˣ) • z.1.2.2 := by rw [hz]
      refine Sph.ext (show z'.1.2.1.pt = z.1.2.1.pt by rw [h2]) ?_
      rw [Sph.vec_neg_one_smul]
      change contract (g z'.1.2.2) z'.1.2.1.vec = -contract (g z.1.2.2) z.1.2.1.vec
      rw [h2, h3, hodd, contract_neg_left]
  exact h.trans (congrArg (· + _) (pull_id _))

/-! ### The Stiefel–Whitney classes -/

variable {E} {r : ℕ} (hr : E.HasRank r)

/-- **The polynomial of the Stiefel–Whitney classes of `E ⊗ L`** is that of `E` with the variable
`T` replaced by `T + w₁(L)`. -/
theorem HasRank.swPoly_twist : (hr.twist hp g hg hodd).swPoly =
    hr.swPoly.comp (Polynomial.X + Polynomial.C (cls 1 (w₁ hp))) := by
  symm
  rcases subsingleton_or_nontrivial (HRing X) with h | h
  · exact Subsingleton.elim _ _
  have hd : hr.swPoly.natDegree = r := le_antisymm hr.natDegree_swPoly_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [hr.coeff_swPoly_rank]; exact one_ne_zero))
  have hd' := Polynomial.natDegree_taylor hr.swPoly (cls 1 (w₁ hp))
  rw [Polynomial.taylor_apply, hd] at hd'
  have hm := hr.monic_swPoly.comp_X_add_C (cls 1 (w₁ hp))
  refine (hr.twist hp g hg hodd).eq_swPoly hd'.le ?_ ?_
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hd'] at hm
    exact hm
  have h1 : (E.twist hp g hg hodd).tautRing +
      pullRing (E.twist hp g hg hodd).toBase (cls 1 (w₁ hp)) =
        pullRing (E.untwistProj hp g hg hodd) E.tautRing := by
    rw [tautRing, tautRing, pullRing_cls, pullRing_cls, pull_untwistProj, map_add]
  have h2 : pullRing (E.twist hp g hg hodd).toBase =
      (pullRing (E.untwistProj hp g hg hodd)).comp (pullRing E.toBase) := RingHom.ext fun z => by
    rw [RingHom.comp_apply, ← pullRing_comp, toBase_untwistProj]
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, h1, h2,
    ← Polynomial.hom_eval₂, hr.eval₂_swPoly, map_zero]

/-- **The total Stiefel–Whitney class of `E ⊗ L`** is `∑ w_i(E) (1 + w₁(L))^{r-i}`. -/
theorem HasRank.totalSW_twist : (hr.twist hp g hg hodd).totalSW =
    ∑ i ∈ Finset.range (r + 1), cls i (hr.sw i) * (1 + cls 1 (w₁ hp)) ^ (r - i) := by
  rw [← eval_one_swPoly, swPoly_twist, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, swPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

end Twist

end TopComb.ProjectionBundle
