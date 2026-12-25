module

public import TopComb.InvariantTheory.RegularBundleInfinite
public import TopComb.StiefelWhitney.AssociatedTotalSpace

@[expose] public section

/-!
# The bundle of the regular representation of `(ℤ/2)^m` as an associated bundle

Let `E_m = (ℤ/2)^m`, written as the group of the maps `Fin m → {±1}`. Let `L_1, …, L_m` be line
bundles over `X` with the double covers `A_j → X`, and let `P → X` be the fibre product of these
covers (`ProductCover L`), with the action of `E_m`. Then `P ×_{E_m} ℝ[E_m]` is homeomorphic to the
total space of `regularBundle L`, over `X` and linearly on the fibres (`homeomorphRegularBundle`).

This is the form over a base `X` of the description `ν_{2^m} = EE_m ×_{E_m} ℝ[E_m]` of the bundle in
Section 7.2.2 and Theorem 7.15 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*, arXiv:2004.12350, with the
principal `E_m`-bundle `P → X` in place of `EE_m → BE_m`.
-/

noncomputable section

open Module Topology
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples _root_.TopComb.Geometry
open scoped RealInnerProductSpace

namespace TopComb.InvariantTheory

open ProjectionBundle

/-! ### Signs -/

theorem eq_one_iff_init_last {m : ℕ} (e : Fin (m + 1) → ℤˣ) :
    e = 1 ↔ (fun j : Fin m ↦ e j.castSucc) = 1 ∧ e (Fin.last m) = 1 :=
  ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h, h'⟩ ↦ funext fun j ↦
    Fin.lastCases h' (fun i ↦ congrFun h i) j⟩

theorem half_one_add_sign (u : ℤˣ) :
    (1 / 2 : ℝ) * (1 + if u = 1 then 1 else -1) = if u = 1 then 1 else 0 := by
  split_ifs <;> norm_num

/-- If the inner product of `v p'` and `v p` depends only on the signs that relate `p'` and `p`,
then the translates of `v p` under the signs are orthonormal. -/
theorem orthonormal_of_inner_eq {m : ℕ} {P V : Type} [MulAction (Fin m → ℤˣ) P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : P → V}
    (h : ∀ p (e : Fin m → ℤˣ), ⟪v (e • p), v p⟫ = if e = 1 then (1 : ℝ) else 0) (p : P) :
    Orthonormal ℝ fun e : Fin m → ℤˣ ↦ v (e • p) := by
  classical
  refine orthonormal_iff_ite.2 fun e e' ↦ ?_
  have h1 := h (e' • p) (e * e'⁻¹)
  rw [smul_smul, inv_mul_cancel_right] at h1
  rw [h1]
  exact ite_congr (propext mul_inv_eq_one) (fun _ ↦ rfl) fun _ ↦ rfl

/-! ### Orthonormal bases of the fibres of `regularBundle` -/

section Finite

variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X]

section Pair

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}

/-- The vector `v ⊗ (1, u) / √2 = (v, v ⊗ u) / √2`. -/
def pairVec (u : EuclideanSpace ℝ (Fin n)) (v : V) : WithLp 2 (V × PiLp 2 (fun _ : Fin n ↦ V)) :=
  (√2)⁻¹ • WithLp.toLp 2 (v, tensorVec V u v)

theorem continuous_pairVec (g : C(P, EuclideanSpace ℝ (Fin n))) (v : C(P, V)) :
    Continuous fun p ↦ pairVec (g p) (v p) :=
  ((WithLp.prod_continuous_toLp 2 _ _).comp (v.continuous.prodMk
    ((continuous_tensorVec g).clm_apply v.continuous))).const_smul (√2)⁻¹

theorem inner_pairVec (u u' : EuclideanSpace ℝ (Fin n)) (v v' : V) :
    ⟪pairVec u v, pairVec u' v'⟫ = 1 / 2 * (1 + ⟪u, u'⟫) * ⟪v, v'⟫ := by
  have h : ⟪tensorVec V u v, tensorVec V u' v'⟫ = ⟪u, u'⟫ * ⟪v, v'⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tensorVec_apply, tensorVec_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    exact congrArg (· * _) (mul_comm _ _)
  rw [pairVec, pairVec, real_inner_smul_left, real_inner_smul_right, WithLp.prod_inner_apply, h,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt zero_le_two, ← one_div, mul_assoc, one_add_mul]

end Pair

/-- The vector in the fibre of `regularBundle L` that is given by points `π_j(p)` of the double
covers of the line bundles `L_j`: the normalized tensor product of the vectors `(1, g_j(π_j(p)))` in
the fibres of the bundles `1 ⊕ L_j`. -/
def regularVec : ∀ {m : ℕ} (L : Fin m → LineCover X), (∀ j, C(P, (L j).A)) →
    C(P, (regularBundle L).V)
  | 0, _, _ => .const P (1 : ℝ)
  | m + 1, L, π =>
    let v := regularVec (Fin.init L) fun j : Fin m ↦ π j.castSucc
    let g := (L (Fin.last m)).g.comp (π (Fin.last m))
    ⟨fun p ↦ pairVec (g p) (v p), continuous_pairVec g v⟩

theorem inner_regularVec {m : ℕ} (L : Fin m → LineCover X) (π : ∀ j, C(P, (L j).A)) {p p' : P}
    (e : Fin m → ℤˣ) (h : ∀ j, π j p' = e j • π j p) :
    ⟪regularVec L π p', regularVec L π p⟫ = if e = 1 then (1 : ℝ) else 0 := by
  induction m with
  | zero =>
    refine ((real_inner_self_eq_norm_sq (1 : ℝ)).trans ?_).trans
      (ite_eq_left (Subsingleton.elim e 1)).symm
    simp
  | succ m ih =>
    have h1 := ih (Fin.init L) (fun j ↦ π j.castSucc) (fun j ↦ e j.castSucc) fun j ↦ h j.castSucc
    have h2 : ⟪(L (Fin.last m)).g (π (Fin.last m) p'), (L (Fin.last m)).g (π (Fin.last m) p)⟫ =
        if e (Fin.last m) = 1 then (1 : ℝ) else -1 := by
      rw [h]
      rcases Int.units_eq_one_or (e (Fin.last m)) with h | h
      · rw [h, one_smul, ite_eq_left rfl, real_inner_self_eq_norm_sq, (L _).norm_g, one_pow]
      · rw [h, (L _).odd_g, inner_neg_left, ite_eq_right (by decide), real_inner_self_eq_norm_sq,
          (L _).norm_g, one_pow]
    refine (inner_pairVec _ _ _ _).trans ?_
    refine (congrArg₂ (fun s t ↦ 1 / 2 * (1 + s) * t) h2 h1).trans ?_
    rw [half_one_add_sign, ite_mul, one_mul, zero_mul, ← ite_and]
    exact ite_congr (propext ((eq_one_iff_init_last e).trans and_comm).symm) (fun _ ↦ rfl)
      fun _ ↦ rfl

theorem regularVec_mem_fiber {m : ℕ} (L : Fin m → LineCover X) (π : ∀ j, C(P, (L j).A)) {p : P}
    {x : X} (h : ∀ j, (L j).p (π j p) = x) : regularVec L π p ∈ (regularBundle L).E.fiber x := by
  induction m with
  | zero =>
    change _ ∈ (ProjectionBundle.trivial X ℝ).fiber x
    rw [fiber_trivial]
    exact Submodule.mem_top
  | succ m ih =>
    have h1 := ih (Fin.init L) (fun j ↦ π j.castSucc) fun j ↦ h j.castSucc
    obtain rfl := h (Fin.last m)
    exact Submodule.smul_mem _ _ ((mem_fiber_sum _).2 ⟨h1, (mem_fiber_twist _ _ _ _ _).2
      ⟨_, h1, rfl⟩⟩)

end Finite

/-! ### The fibre product of the double covers -/

section ProductCover

variable {X : Type} [TopologicalSpace X] {m : ℕ} (L : Fin m → LineCover X)

/-- The fibre product over `X` of the double covers of `m` line bundles. -/
def ProductCover : Type := {z : X × ∀ j, (L j).A // ∀ j, z.1 = (L j).p (z.2 j)}

instance : TopologicalSpace (ProductCover L) :=
  inferInstanceAs (TopologicalSpace {z : X × ∀ j, (L j).A // ∀ j, z.1 = (L j).p (z.2 j)})

instance : MulAction (Fin m → ℤˣ) (ProductCover L) where
  smul e z := ⟨(z.1.1, fun j ↦ e j • z.1.2 j), fun j ↦
    (z.2 j).trans ((L j).isCover.map_smul (e j)).symm⟩
  one_smul z := Subtype.ext (Prod.ext rfl (funext fun j ↦ one_smul ℤˣ (z.1.2 j)))
  mul_smul e e' z := Subtype.ext (Prod.ext rfl (funext fun j ↦ mul_smul (e j) (e' j) (z.1.2 j)))

namespace ProductCover

/-- The projection to `X`. -/
def base : C(ProductCover L, X) := ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The projections to the double covers. -/
def coord (j : Fin m) : C(ProductCover L, (L j).A) :=
  ⟨fun z ↦ z.1.2 j, (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)⟩

instance : ContinuousConstSMul (Fin m → ℤˣ) (ProductCover L) where
  continuous_const_smul e := ((base L).continuous.prodMk (continuous_pi fun j ↦
    have := (L j).isCover.toContinuousConstSMul
    (coord L j).continuous.const_smul (e j))).subtype_mk _

theorem base_eq_iff (a b : ProductCover L) :
    base L a = base L b ↔ ∃ e : Fin m → ℤˣ, e • a = b := by
  constructor
  · intro h
    have h1 (j) : ∃ e : ℤˣ, e • a.1.2 j = b.1.2 j :=
      (L j).isCover.apply_eq_iff_mem_orbit.1 ((b.2 j).symm.trans (h.symm.trans (a.2 j)))
    choose e he using h1
    exact ⟨e, Subtype.ext (Prod.ext h (funext he))⟩
  · rintro ⟨e, rfl⟩
    rfl

theorem isOpenQuotientMap_base : IsOpenQuotientMap (base L) where
  surjective x := by
    choose a ha using fun j ↦ (L j).isCover.surjective x
    exact ⟨⟨(x, a), fun j ↦ (ha j).symm⟩, rfl⟩
  continuous := (base L).continuous
  isOpenMap := by
    let T : Set (X × (Fin m → X)) := {z | ∀ j, z.1 = z.2 j}
    let e : T ≃ₜ X :=
      { toFun z := z.1.1
        invFun x := ⟨(x, fun _ ↦ x), fun _ ↦ rfl⟩
        left_inv z := Subtype.ext (Prod.ext rfl (funext z.2))
        right_inv _ := rfl
        continuous_toFun := continuous_fst.comp continuous_subtype_val
        continuous_invFun :=
          (continuous_id.prodMk (continuous_pi fun _ ↦ continuous_id)).subtype_mk _ }
    exact e.isOpenMap.comp ((IsOpenMap.id.prodMap (IsOpenQuotientMap.piMap fun j ↦
      ⟨(L j).isCover.surjective, (L j).p.continuous,
        (L j).isCover.isCoveringMap.isOpenMap⟩).isOpenMap).restrictPreimage T)

/-- The orthonormal bases of the fibres of `regularBundle L` over the fibre product. -/
def frame : OrthonormalFrame (Fin m → ℤˣ) (base L) (regularBundle L).E :=
  .ofRank (regularVec L (coord L))
    (orthonormal_of_inner_eq fun _ e ↦ inner_regularVec L (coord L) e fun _ ↦ rfl)
    (fun x ↦ ((regularBundle L).hasRank x).trans ((rank_regularBundle L).trans (by simp)))
    (fun z ↦ regularVec_mem_fiber L (coord L) fun j ↦ (z.2 j).symm) fun _ _ ↦ rfl

end ProductCover

/-- **The bundle of the regular representation is the associated bundle**: for line bundles
`L_1, …, L_m` over `X` and the fibre product `P` of their double covers, the total space of
`regularBundle L` is homeomorphic to `P ×_{(ℤ/2)^m} ℝ[(ℤ/2)^m]`. -/
def homeomorphRegularBundle :
    AssociatedSpace (ProductCover L) (regularRep (Fin m → ℤˣ)) ≃ₜ (regularBundle L).E.TotalSpace :=
  (ProductCover.frame L).fiberFrame.homeomorph (ProductCover.isOpenQuotientMap_base L)
    (ProductCover.base_eq_iff L)

/-- The homeomorphism preserves the projections to `X` and is linear on the fibres. -/
theorem homeomorphRegularBundle_mk (p : ProductCover L) (f : EuclideanSpace ℝ (Fin m → ℤˣ)) :
    (homeomorphRegularBundle L (associatedMk _ (p, f))).1 = (ProductCover.base L p,
      ∑ e, f e • regularVec L (ProductCover.coord L) (e⁻¹ • p)) :=
  Prod.ext rfl (orbitOp_apply _ _ _)

end ProductCover

end TopComb.InvariantTheory
