module

public import TopComb.ChernClasses.LineBundles
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# The Chern classes of the tensor product with a line bundle

Let `E`, `L` and `F` be complex vector bundles over `X`, given as families of projections, with `L`
of rank one and `E`, `F` of the same rank `r`. A *twisting* `Twisting E L F` is a continuous family
of bilinear maps `E_x × L_x → F_x` with `β(v, l) ≠ 0` for `v ≠ 0`, `l ≠ 0`. It identifies `F` with
`E ⊗ L`.

* `Twisting.chernPoly_eq`: `C_{E ⊗ L}(T) = C_E(T + c_1(L))`;
* `Twisting.totalChern_eq`: `c(E ⊗ L) = ∑ c_i(E) (1 + c_1(L))^{r-i}`;
* `Twisting.chernClass_one_eq`: `c_1(L' ⊗ L) = c_1(L') + c_1(L)` for line bundles;
* `tensor`: the bundle `E ⊗ E'` in the tensor product of the surrounding spaces, of rank `r s`, and
  `tensorTwisting`, the twisting `(v, l) ↦ v ⊗ l` onto `E ⊗ L`.

The map `P(E) → P(E ⊗ L)`, `[v] ↦ [v ⊗ l]`, pulls the class `x` back to `x - c_1(L)`, by the
additivity of the classes of circle spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Polynomial MulAction Topology
open scoped TensorProduct InnerProductSpace

namespace TopComb

/-- The polynomials `T^r + (terms of degree < r)` are preserved by translations of the variable. -/
theorem IsMonicOfRank.comp_X_add_C {R : Type*} [CommRing R] {r : ℕ} {p : R[X]}
    (hp : IsMonicOfRank r p) (a : R) : IsMonicOfRank r (p.comp (Polynomial.X + C a)) := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (p.comp _) p]
    exact hp
  have hd : p.natDegree = r := le_antisymm (natDegree_le_of_degree_le hp.degree_le)
    (le_natDegree_of_ne_zero (by rw [hp.coeff_self]; exact one_ne_zero))
  have hm : p.Monic := by rw [Monic, leadingCoeff, hd, hp.coeff_self]
  have hm' := hm.comp_X_add_C a
  have hd' : (p.comp (Polynomial.X + C a)).natDegree = r := by
    rw [← taylor_apply, natDegree_taylor, hd]
  refine (degree_sub_lt_left ?_ hm'.ne_zero ?_).trans_le ?_
  · rw [degree_X_pow, degree_eq_natDegree hm'.ne_zero, hd']
  · rw [hm'.leadingCoeff, (monic_X_pow r).leadingCoeff]
  · rw [degree_eq_natDegree hm'.ne_zero, hd']

namespace ComplexProjectionBundle

variable {X V W U : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- **A twisting**: a continuous family of bilinear maps `E_x × L_x → F_x` without zero divisors.
For a line bundle `L` and bundles `E`, `F` of the same rank it identifies `F` with `E ⊗ L`. -/
structure Twisting (E : ComplexProjectionBundle X V) (L : ComplexProjectionBundle X W)
    (F : ComplexProjectionBundle X U) where
  /-- The bilinear map over a point. -/
  op : C(X, V →L[ℂ] W →L[ℂ] U)
  /-- The bilinear maps preserve the fibres. -/
  mem : ∀ x, ∀ v ∈ E.fiber x, ∀ l ∈ L.fiber x, op x v l ∈ F.fiber x
  /-- The bilinear maps have no zero divisors on the fibres. -/
  inj : ∀ x, ∀ v ∈ E.fiber x, ∀ l ∈ L.fiber x, op x v l = 0 → v = 0 ∨ l = 0

/-! ### The pairs of unit vectors -/

/-- The pairs of unit vectors of `E` and `L` over the same point. -/
def BiSph (E : ComplexProjectionBundle X V) (L : ComplexProjectionBundle X W) : Type :=
  {z : E.Sph × L.Sph // z.1.pt = z.2.pt}

variable {E : ComplexProjectionBundle X V} {L : ComplexProjectionBundle X W}
  {F : ComplexProjectionBundle X U}

namespace BiSph

instance : TopologicalSpace (BiSph E L) := inferInstanceAs (TopologicalSpace {_z : _ × _ // _})

/-- The torus acts by `(a, b) (v, l) = (a v, b l)`. -/
instance : MulAction (Fin 2 → Circle) (BiSph E L) where
  smul g z := ⟨(g 0 • z.1.1, g 1 • z.1.2), z.2⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))

/-- The unit vector of `E`. -/
def fst : C(BiSph E L, E.Sph) := ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The unit vector of `L`. -/
def snd : C(BiSph E L, L.Sph) := ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩

theorem isOpenQuotientMap_fst (hL : L.HasRank 1) : IsOpenQuotientMap (fst (E := E) (L := L)) := by
  refine ⟨fun v ↦ ?_, fst.continuous, fun O hO ↦ ?_⟩
  · obtain ⟨l, hl⟩ := hL.pt_surjective v.pt
    exact ⟨⟨(v, l), hl.symm⟩, rfl⟩
  · obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨⟨v, l⟩, h⟩, hz, rfl⟩
    obtain ⟨A, B, hA, hB, hv, hl, hAB⟩ := isOpen_prod_iff.1 hO' v l hz
    refine Filter.mem_of_superset ((hA.inter ((Sph.isOpenMap_pt _ hB).preimage
      Sph.continuous_pt)).mem_nhds ⟨hv, l, hl, h.symm⟩) ?_
    rintro v' ⟨hv', l', hl', h'⟩
    exact ⟨⟨(v', l'), h'.symm⟩, hAB ⟨hv', hl'⟩, rfl⟩

/-- The line of the vector of `E`. -/
def line : C(BiSph E L, E.Projective) := E.line.comp fst

theorem isOrbitMap_line (hL : L.HasRank 1) :
    IsOrbitSpaceMap (Fin 2 → Circle) (line (E := E) (L := L)) where
  isOpenQuotientMap := E.isOrbitMap_line.isOpenQuotientMap.comp (isOpenQuotientMap_fst hL)
  eq_iff z z' := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (E.isOrbitMap_line.eq_iff _ _).1 h
      have h₁ : z.1.2.pt = z'.1.2.pt := z.2.symm.trans ((congrArg Sph.pt ha).symm.trans z'.2)
      obtain ⟨b, hb⟩ := (hL.isOrbitMap_pt.eq_iff _ _).1 h₁
      exact ⟨![a, b], Subtype.ext (Prod.ext ha hb)⟩
    · rintro ⟨g, rfl⟩
      exact E.isOrbitMap_line.map_smul (g 0) z'.1.1

end BiSph

/-! ### The map of the projective bundles -/

namespace Twisting

variable (β : Twisting E L F)

theorem op_ne_zero (z : BiSph E L) : β.op z.1.1.pt z.1.1.vec z.1.2.vec ≠ 0 := fun h ↦
  (β.inj _ _ z.1.1.vec_mem _ (z.2 ▸ z.1.2.vec_mem) h).elim z.1.1.vec_ne_zero z.1.2.vec_ne_zero

omit β in
theorem continuous_pt_fst : Continuous fun z : BiSph E L ↦ z.1.1.pt :=
  Sph.continuous_pt.comp BiSph.fst.continuous

theorem continuous_op : Continuous fun z : BiSph E L ↦ β.op z.1.1.pt z.1.1.vec z.1.2.vec :=
  ((β.op.continuous.comp (Sph.continuous_pt.comp BiSph.fst.continuous)).clm_apply
    (Sph.continuous_vec.comp BiSph.fst.continuous)).clm_apply
      (Sph.continuous_vec.comp BiSph.snd.continuous)

/-- The map `(v, l) ↦ β(v, l) / ‖β(v, l)‖`. -/
def biMap : C(BiSph E L, F.Sph) where
  toFun z := .of z.1.1.pt (unitVector (β.op z.1.1.pt z.1.1.vec z.1.2.vec)) ((F.fiber _).smul_mem _
    (β.mem _ _ z.1.1.vec_mem _ (z.2 ▸ z.1.2.vec_mem))) (norm_unitVec (β.op_ne_zero z))
  continuous_toFun := Sph.continuous_iff.2 ⟨continuous_pt_fst,
    continuous_unitVec β.continuous_op β.op_ne_zero⟩

theorem biMap_smul (g : Fin 2 → Circle) (z : BiSph E L) :
    β.biMap (g • z) = (g 0 * g 1) • β.biMap z := by
  refine Sph.ext rfl ?_
  refine Eq.trans (congrArg unitVector ?_) (unitVec_circle_smul (g 0 * g 1) _)
  have h (a b : ℂ) (v : V) (l : W) (T : V →L[ℂ] W →L[ℂ] U) :
      T (a • v) (b • l) = (a * b) • T v l := by
    rw [map_smul, map_smul, smul_apply, smul_smul, mul_comm]
  exact h (g 0) (g 1) z.1.1.vec z.1.2.vec (β.op z.1.1.pt)

variable (hL : L.HasRank 1)

/-- The map `P(E) → P(F)`, `[v] ↦ [β(v, l)]`. -/
def projMap : C(E.Projective, F.Projective) :=
  (BiSph.isOrbitMap_line hL).lift (F.line.comp β.biMap) fun g z ↦
    (congrArg F.line (β.biMap_smul g z)).trans (F.isOrbitMap_line.map_smul _ _)

theorem projMap_line (z : BiSph E L) : β.projMap hL (BiSph.line z) = F.line (β.biMap z) :=
  (BiSph.isOrbitMap_line hL).lift_apply _ _ z

theorem toBase_projMap : F.toBase.comp (β.projMap hL) = E.toBase := by
  ext y
  obtain ⟨z, rfl⟩ := (BiSph.isOrbitMap_line (E := E) hL).surjective y
  refine (congrArg F.toBase (β.projMap_line hL z)).trans ((F.toBase_line _).trans ?_)
  exact (E.toBase_line z.1.1).symm

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U] (K : Type)
  [CommRing K]

/-- The map `P(E) → P(F)` pulls the class `x` back to `x - c_1(L)`. -/
theorem cohomologyMap_projMap : cohomologyMap (TopCat.ofHom (β.projMap hL)) 2 (F.taut K) =
    E.taut K - cohomologyMap (TopCat.ofHom E.toBase) 2 (hL.chernClass K 1) := by
  rw [hL.chernClass_one_of_line K, map_neg, sub_neg_eq_add]
  refine (cohomologyMap_orbitClass_mul K (BiSph.isOrbitMap_line hL) E.isOrbitMap_line _
    E.toJoin_smul hL.isOrbitMap_pt _ L.toJoin_smul F.isOrbitMap_line _ F.toJoin_smul BiSph.fst
    (fun _ _ ↦ rfl) BiSph.snd (fun _ _ ↦ rfl) β.biMap β.biMap_smul (.id _) (fun _ ↦ rfl) E.toBase
    (fun z ↦ (E.toBase_line z.1.1).trans z.2) (β.projMap hL) (β.projMap_line hL)).trans ?_
  exact congrArg (· + _) (cohomologyMap_id 2 _)

variable {r : ℕ} (hr : E.HasRank r) (hF : F.HasRank r)

include β in
/-- **The Chern polynomial of** `E ⊗ L`: `C_{E ⊗ L}(T) = C_E(T + c_1(L))`. -/
theorem chernPoly_eq : hF.chernPoly K =
    (hr.chernPoly K).comp (Polynomial.X + C (hL.evenChern K 1)) := by
  let s := TopCat.ofHom (β.projMap hL)
  have h₁ : (evenMap (K := K) s).toRingHom.comp (F.evenBase K) = E.evenBase K := by
    refine RingHom.ext fun a ↦ ?_
    refine (evenMap_comp s (TopCat.ofHom F.toBase) a).symm.trans ?_
    exact congrArg (fun f ↦ evenMap (TopCat.ofHom f) a) (β.toBase_projMap hL)
  have h₂ : (evenMap (K := K) s).toRingHom (F.evenTaut K) =
      E.evenTaut K + E.evenBase K (-hL.evenChern K 1) := by
    refine (evenMap_evenClass s even_two _).trans ((congrArg _ (β.cohomologyMap_projMap hL K)).trans
      ((map_sub _ _ _).trans ?_))
    rw [map_neg, ← sub_eq_add_neg]
    exact congrArg (E.evenTaut K - ·) (evenMap_evenClass (TopCat.ofHom E.toBase) even_two _).symm
  have h₃ : (hF.chernPoly K).comp (Polynomial.X + C (-hL.evenChern K 1)) = hr.chernPoly K := by
    refine hr.eq_chernPoly ((hF.isMonicOfRank_chernPoly K).comp_X_add_C _) ?_
    rw [eval₂_comp, eval₂_add, eval₂_X, eval₂_C, ← h₂, ← h₁, ← hom_eval₂]
    exact (congrArg _ (hF.eval_chernPoly K)).trans (map_zero _)
  rw [← h₃, comp_assoc, add_comp, X_comp, C_comp, add_assoc, ← C_add, add_neg_cancel, C_0, add_zero,
    comp_X]

include β in
/-- **The total Chern class of** `E ⊗ L` is `∑ c_i(E) (1 + c_1(L))^{r-i}`. -/
theorem totalChern_eq : hF.totalChern K = ∑ i ∈ Finset.range (r + 1),
    hr.evenChern K i * (1 + hL.evenChern K 1) ^ (r - i) := by
  rw [HasRank.totalChern, β.chernPoly_eq hL K hr hF, eval_comp, eval_add, eval_X, eval_C,
    HasRank.chernPoly_eq, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X]

include β in
/-- **The first Chern class of a tensor product of line bundles** is the sum of the first Chern
classes. -/
theorem chernClass_one_eq (h : E.HasRank 1) (h' : F.HasRank 1) :
    h'.chernClass K 1 = h.chernClass K 1 + hL.chernClass K 1 := by
  refine evenClass_injective (even_two_mul 1) ?_
  have h₁ := congrArg (eval 0) (β.chernPoly_eq hL K h h')
  rw [eval_comp, eval_add, eval_X, eval_C, zero_add, HasRank.chernPoly_eq, HasRank.chernPoly_eq,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one] at h₁
  simp only [HasRank.evenChern_zero, C_1, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero,
    mul_one, eval_add, eval_X, eval_C, zero_add] at h₁
  rw [map_add]
  exact h₁.trans (add_comm _ _)

end Twisting

/-! ### The tensor product -/

section Tensor

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (E L)

/-- **The tensor product** `E ⊗ E'` of two bundles, in the tensor product of the surrounding
spaces. -/
def tensor : ComplexProjectionBundle X (V ⊗[ℂ] W) where
  pr := ⟨fun x ↦ LinearMap.toContinuousLinearMap
      (TensorProduct.map (E.pr x).toLinearMap (L.pr x).toLinearMap), by
    refine continuous_clm_apply.2 fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      exact TensorProduct.continuous_tmul.comp ((E.pr.continuous.clm_apply continuous_const).prodMk
        (L.pr.continuous.clm_apply continuous_const))
    | add s t hs ht => exact (hs.add ht).congr fun x ↦ (map_add _ s t).symm⟩
  idem x t := by
    change TensorProduct.map (E.pr x).toLinearMap (L.pr x).toLinearMap
      (TensorProduct.map (E.pr x).toLinearMap (L.pr x).toLinearMap t) = _
    induction t using TensorProduct.inductionOn with
    | tmul v w => exact congrArg₂ (· ⊗ₜ[ℂ] ·) (E.idem x v) (L.idem x w)
    | add s t hs ht => simp only [map_add] at hs ht ⊢; rw [hs, ht]
  symm x s t := by
    change ⟪TensorProduct.map (E.pr x).toLinearMap (L.pr x).toLinearMap s, t⟫_ℂ =
      ⟪s, TensorProduct.map (E.pr x).toLinearMap (L.pr x).toLinearMap t⟫_ℂ
    induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => rw [map_add, inner_add_left, inner_add_left, hs, hs']
    | tmul v w =>
      induction t using TensorProduct.inductionOn with
      | add t t' ht ht' => rw [map_add, inner_add_right, inner_add_right, ht, ht']
      | tmul v' w' => exact congrArg₂ (· * ·) (E.symm x v v') (L.symm x w w')

theorem tmul_mem_tensor {x : X} {v : V} {w : W} (hv : v ∈ E.fiber x) (hw : w ∈ L.fiber x) :
    v ⊗ₜ[ℂ] w ∈ (E.tensor L).fiber x :=
  mem_fiber _ |>.2 (congrArg₂ (· ⊗ₜ[ℂ] ·) (E.mem_fiber.1 hv) (L.mem_fiber.1 hw))

variable {E L} in
/-- The rank of a tensor product. -/
theorem HasRank.tensor {r s : ℕ} (hr : E.HasRank r) (hs : L.HasRank s) :
    (E.tensor L).HasRank (r * s) := fun x ↦ by
  have h {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
      (S : ComplexProjectionBundle X U) :
      LinearMap.trace ℂ U (S.pr x).toLinearMap = (finrank ℂ (S.fiber x) : ℂ) :=
    LinearMap.IsProj.trace ⟨fun v ↦ S.mem_fiber.2 (S.idem x v), fun _ hv ↦ S.mem_fiber.1 hv⟩
  have h₁ : LinearMap.trace ℂ _ ((E.tensor L).pr x).toLinearMap = _ :=
    LinearMap.trace_tensorProduct' (E.pr x).toLinearMap (L.pr x).toLinearMap
  rw [h, h, h, hr x, hs x] at h₁
  exact_mod_cast h₁

/-- The twisting `(v, l) ↦ v ⊗ l`. -/
def tensorTwisting : Twisting E L (E.tensor L) where
  op := .const X (TensorProduct.mkL ℂ V W)
  mem _ _ hv _ hl := E.tmul_mem_tensor L hv hl
  inj _ v _ l _ h := by
    have h₁ : ‖v ⊗ₜ[ℂ] l‖ = 0 := norm_eq_zero.2 h
    rw [TensorProduct.norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h₁
    exact h₁

end Tensor

end ComplexProjectionBundle

end TopComb
