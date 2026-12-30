module

public import TopComb.EquivariantDiagonal.ManifoldEvaluation

/-!
# Equivariant discs and the bottom component of an equivariant cocycle

The value `TopComb.EquivariantDiagonal.ev φ c` of a cochain on a singular chain modulo two satisfies
Stokes' formula and is natural. For the antipodal action on a Euclidean space `W` of dimension
`n + 1` there are chains `e` of degree `n` of the unit sphere and `c` of degree `n + 1` of `W` with
the following properties (`TopComb.EquivariantDiagonal.exists_disc`).

* `∂((1 + t) c) = (1 + t) e`, and `(1 + t) e` is not a boundary in the unit sphere. Hence
  `(1 + t) c` is a relative cycle of `(W, W ∖ 0)` whose class is not zero.
* If `f₀, …, f_{n+1}` is an equivariant cocycle of the pair `(W, W ∖ 0)`, then the value of `f₀`
  at the origin is the value of `f_{n+1}` on `(1 + t) c`.

The chains are constructed by induction on the dimension: `c` is a cone over a hemisphere `e`, and
the two hemispheres of the sphere of dimension `q` bound the hemisphere of dimension `q + 1`. That
`(1 + t) e` does not bound is the theorem of Borsuk and Ulam. It follows from the vanishing of the
special Smith homology of the sphere in degree `n + 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti TopComb TopComb.InvolutionDegree
open Metric Module AlgebraicTopology

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {W : Type} [NormedAddCommGroup W]

/-- The antipodal map of the space. -/
def negMap (W : Type) [NormedAddCommGroup W] : C(W, W) := ⟨fun w => -w, continuous_neg⟩

/-- The inclusion of the unit sphere. -/
abbrev sphereIncl (W : Type) [NormedAddCommGroup W] : C(sphere (0 : W) 1, W) := incl _

/-- The complement of the origin. -/
abbrev punct (W : Type) [Zero W] : Set W := {0}ᶜ

theorem sphereIncl_mem (w : sphere (0 : W) 1) : sphereIncl W w ∈ punct W :=
  fun h => by
    have h1 := norm_eq_of_mem_sphere w
    rw [show (w : W) = 0 from h, norm_zero] at h1
    exact zero_ne_one h1

theorem push_sphereIncl_mem {q : ℕ} (c : Chain (sphere (0 : W) 1) q) :
    push (sphereIncl W) q c ∈ InvolutionDegree.supp (punct W) q :=
  push_mem_supp (fun w _ => sphereIncl_mem w) (mem_supp_univ c)

variable [InnerProductSpace ℝ W]

/-- The antipodal map of the unit sphere. -/
abbrev antipode (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    C(sphere (0 : W) 1, sphere (0 : W) 1) :=
  sphereMap (LinearIsometryEquiv.neg ℝ (E := W)).toLinearIsometry

theorem antipode_antipode (w : sphere (0 : W) 1) : antipode W (antipode W w) = w :=
  sphereMap_sphereMap _ neg_neg w

/-- The antipodal map of the unit sphere has no fixed points. -/
theorem fix_antipode : Fix (antipode W) = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw => sphereIncl_mem w ?_
  have h1 : -(w : W) = w := congrArg Subtype.val hw
  have h2 : (2 : ℝ) • (w : W) = 0 := by
    rw [two_smul]
    exact (congrArg (· + (w : W)) h1.symm).trans (neg_add_cancel _)
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Invariant chains of the unit sphere are of the form `(1 + t) y`. -/
theorem exists_sig_eq {q : ℕ} {x : Chain (sphere (0 : W) 1) q} (h : sig (antipode W) q x = 0) :
    ∃ y, x = sig (antipode W) q y := by
  obtain ⟨y, z, hz, h7⟩ := (smith (antipode W) antipode_antipode).exists_of_s q _ h
  have h8 : z ∈ InvolutionDegree.supp (∅ : Set (sphere (0 : W) 1)) q := fix_antipode (W := W) ▸ hz
  exact ⟨y, h7.trans ((congrArg (_ + ·) (eq_zero_of_mem_supp_empty h8)).trans (add_zero _))⟩

/-- A cycle of degree `q` of the unit sphere of a space of dimension `n + 1`, with `0 < q < n`, or
with `q = 0 < n` and coefficient sum zero, is a boundary. -/
theorem exists_bd_sphere {n q : ℕ} (hW : finrank ℝ W = n + 1) (hq : q < n)
    {x : Chain (sphere (0 : W) 1) q} (hx : IsCyc q x)
    (h0 : ∀ a, IsCls x a → aug (sphere (0 : W) 1) q a = 0) : ∃ y, x = bd _ q y := by
  obtain ⟨a, ha⟩ := hx.exists_isCls
  refine ha.eq_zero_iff.1 (aug_injective
    (isZero_reducedSingularHomologyFunctor_sphere_of_ne coeffTwo hW hq.ne) ?_)
  rw [h0 a ha, map_zero]

theorem subsingleton_H_punit (j : ℕ) : Subsingleton (H PUnit (j + 1)) :=
  ModuleCat.subsingleton_of_isZero
    ((isZero_reducedSingularHomologyFunctor_of_contractibleSpace coeffTwo
      (TopCat.of PUnit) (j + 1)).of_iso ((reducedSingularHomologySuccIso coeffTwo j).app _).symm)

/-- A cycle of positive degree of a contractible space is a boundary. -/
theorem exists_bd_of_contractible {X : Type} [TopologicalSpace X] [ContractibleSpace X] {q : ℕ}
    {x : Chain X (q + 1)} (hx : bd X q x = 0) : ∃ y, x = bd X (q + 1) y :=
  exists_eq_bd ((isZero_reducedSingularHomologyFunctor_of_contractibleSpace coeffTwo
      (TopCat.of X) (q + 1)).of_iso ((reducedSingularHomologySuccIso coeffTwo q).app _).symm) hx

/-- The sum of a chain of degree zero and its image under an involution becomes a boundary in a
point. -/
theorem aug_sig_eq_zero {X : Type} [TopologicalSpace X] (t : C(X, X)) (x : Chain X 0)
    {a : H X 0} (ha : IsCls (sig t 0 x) a) : aug X 0 a = 0 := by
  obtain ⟨b, hb⟩ := (show IsCyc 0 x from trivial).exists_isCls
  rw [ha.unique (hb.add (hb.map t)), map_add, aug_hmap, SmithComplex.add_self]

variable [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- **Equivariant hemispheres and discs.** For `q ≤ n` there are chains `e` of degree `q` of the
unit sphere of a space of dimension `n + 1` and `c` of degree `q + 1` of the space with the
properties described in the introduction. -/
theorem exists_hemisphere {n : ℕ} (hW : finrank ℝ W = n + 1) (q : ℕ) (hq : q ≤ n) :
    ∃ (e : Chain (sphere (0 : W) 1) q) (c : Chain W (q + 1)),
      IsCyc q (sig (antipode W) q e) ∧
      bd W q (sig (negMap W) (q + 1) c) = push (sphereIncl W) q (sig (antipode W) q e) ∧
      (∀ y y', e + bd _ q y ≠ sig (antipode W) q y') ∧
      ∀ (m : ℕ) (f : ∀ q, Cochain W q), q + 1 ≤ m → IsEquivCocycle (negMap W) (punct W) m f →
        f 0 (pt 0) = ev (f (q + 1)) (sig (negMap W) (q + 1) c) := by
  have hcomm : ∀ x, sphereIncl W (antipode W x) = negMap W (sphereIncl W x) := fun _ => rfl
  have hneg : ∀ x, negMap W (negMap W x) = x := fun x => neg_neg x
  induction q with
  | zero =>
    have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
    obtain ⟨p⟩ : Nonempty (sphere (0 : W) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    let e : Chain (sphere (0 : W) 1) 0 := simplexChain (pt p)
    let o : Chain W 0 := simplexChain (pt 0)
    obtain ⟨c, hc⟩ : ∃ c, push (sphereIncl W) 0 e + o = bd W 0 c := by
      obtain ⟨a, ha⟩ := (show IsCyc 0 (push (sphereIncl W) 0 e + o) from trivial).exists_isCls
      refine ha.eq_zero_iff.1 (aug_injective
        (isZero_reducedSingularHomologyFunctor_of_contractibleSpace coeffTwo (TopCat.of W) 0) ?_)
      refine ((ha.map (.const W PUnit.unit)).unique ?_).trans (map_zero _).symm
      rw [map_add, push_simplexChain, push_simplexChain, push_simplexChain, push_pt, push_pt,
        push_pt]
      exact (SmithComplex.add_self (simplexChain (pt PUnit.unit))).symm ▸ isCls_zero
    have ho : sig (negMap W) 0 o = 0 := by
      rw [sig_apply, push_simplexChain, push_pt, show negMap W 0 = 0 from neg_zero,
        SmithComplex.add_self]
    refine ⟨e, c, trivial, ?_, fun y y' h => ?_, fun m f hm hf => ?_⟩
    · refine (bd_sig _ c).trans ?_
      rw [← hc, map_add, ho, add_zero, sig_push _ hcomm]
    · have h1 := congrArg augm h
      rw [map_add, augm_bd, augm_sig, add_zero, augm, ev_simplexChain] at h1
      exact one_ne_zero h1
    · rw [ev_sig, ← hf.step 0 (by omega), ← ev_bd, ← hc, map_add,
        ev_eq_zero (hf.van 0 (by omega)) (push_sphereIncl_mem e), zero_add, ev_simplexChain]
  | succ q ih =>
    obtain ⟨e, c, h1, h2, h3, h4⟩ := ih (by omega)
    obtain ⟨e', he'⟩ : ∃ e', sig (antipode W) q e = bd _ q e' := by
      refine exists_bd_sphere hW (by omega) h1 fun a ha => ?_
      cases q with
      | zero => exact aug_sig_eq_zero _ _ ha
      | succ q =>
        have := subsingleton_H_punit q
        exact Subsingleton.elim _ _
    obtain ⟨c', hc'⟩ : ∃ c', push (sphereIncl W) (q + 1) e' + sig (negMap W) (q + 1) c =
        bd W (q + 1) c' := by
      refine exists_bd_of_contractible ?_
      rw [map_add, h2, bd_push, he', SmithComplex.add_self]
    refine ⟨e', c', ?_, ?_, fun y y' h => ?_, fun m f hm hf => ?_⟩
    · exact (bd_sig _ e').trans ((congrArg _ he'.symm).trans (sig_sig antipode_antipode e))
    · refine (bd_sig _ c').trans ?_
      rw [← hc', map_add, sig_push _ hcomm, sig_sig hneg, add_zero]
    · have h5 := congrArg (bd _ q) h
      rw [map_add, bd_bd, add_zero, ← he'] at h5
      have h6 : sig (antipode W) q (e + bd _ q y') = 0 := by
        rw [map_add, h5, bd_sig, SmithComplex.add_self]
      obtain ⟨y'', h7⟩ := exists_sig_eq h6
      exact h3 _ _ h7
    · rw [h4 m f (by omega) hf, ev_sig _ (f (q + 1 + 1)), ← hf.step (q + 1) (by omega), ← ev_bd,
        ← hc', map_add,
        ev_eq_zero (hf.van _ (by omega)) (push_sphereIncl_mem e'), zero_add]

/-- The radial projection of the punctured space to the unit sphere. -/
def radial (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    C(punct W, sphere (0 : W) 1) where
  toFun w := ⟨(‖(w : W)‖⁻¹ : ℝ) • (w : W), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (.smul (.inv₀ ?_ fun w => norm_ne_zero_iff.2 w.2) ?_) _
    · exact continuous_subtype_val.norm
    · exact continuous_subtype_val

/-- **Equivariant discs.** For a Euclidean space `W` of dimension `n + 1` there is a chain `z` of
degree `n + 1` of `W` with boundary in `W ∖ 0`, where this boundary is not the boundary of a chain
in `W ∖ 0`, such that for every equivariant cocycle `f₀, …, f_{n+1}` of the pair `(W, W ∖ 0)` the
value of `f₀` at the origin is the value of `f_{n+1}` on `z`. -/
theorem exists_disc {n : ℕ} (hW : finrank ℝ W = n + 1) :
    ∃ z : Chain W (n + 1), bd W n z ∈ InvolutionDegree.supp (punct W) n ∧
      (∀ w ∈ InvolutionDegree.supp (punct W) (n + 1), bd W n z ≠ bd W n w) ∧
      ∀ f : ∀ q, Cochain W q, IsEquivCocycle (negMap W) (punct W) (n + 1) f →
        f 0 (pt 0) = ev (f (n + 1)) z := by
  obtain ⟨e, c, h1, h2, h3, h4⟩ := exists_hemisphere hW n le_rfl
  refine ⟨sig (negMap W) (n + 1) c, h2 ▸ push_sphereIncl_mem _, fun w hw h => ?_,
    fun f hf => h4 _ f le_rfl hf⟩
  -- a bounding chain in the punctured space gives one in the sphere
  obtain ⟨x, hx⟩ : ∃ x, sig (antipode W) n e = bd _ n x := by
    obtain ⟨w', rfl⟩ := mem_supp_iff_exists.1 hw
    rw [h2, bd_push] at h
    let j : C(sphere (0 : W) 1, punct W) :=
      ⟨fun w => ⟨w, sphereIncl_mem w⟩, continuous_subtype_val.subtype_mk _⟩
    have h5 : push j n (sig (antipode W) n e) = bd _ n w' :=
      push_incl_injective _ _ ((push_push (incl (punct W)) j _ _).trans h)
    refine ⟨push (radial W) (n + 1) w', ?_⟩
    rw [bd_push, ← h5, push_push, show (radial W).comp j = .id _ from ?_, push_id]
    ext w
    change ((‖(w : W)‖⁻¹ : ℝ) • (w : W)) = w
    rw [norm_eq_of_mem_sphere, inv_one, one_smul]
  -- the special Smith homology of the sphere vanishes in degree `n + 1`
  have h6 : IsCyc (n + 1) (sig (antipode W) (n + 1) x) := by
    change bd _ n _ = 0
    rw [bd_sig, ← hx, sig_sig antipode_antipode]
  obtain ⟨b, hb⟩ := vanishes_sphere (LinearIsometryEquiv.neg ℝ (E := W)).toLinearIsometry hW
    neg_neg x h6
  have hb' : sig (antipode W) (n + 1) x = bd _ (n + 1) (sig (antipode W) (n + 2) b) := hb
  obtain ⟨y, hy⟩ := exists_sig_eq (x := x + bd _ (n + 1) b) (by
    rw [map_add, hb', bd_sig, SmithComplex.add_self])
  have h7 : sig (antipode W) n (e + bd _ n y) = 0 := by
    have h8 := congrArg (bd _ n) hy
    rw [map_add, bd_bd, add_zero, bd_sig, ← hx] at h8
    rw [map_add, h8, SmithComplex.add_self]
  obtain ⟨y', hy'⟩ := exists_sig_eq h7
  exact h3 _ _ hy'

end TopComb.EquivariantDiagonal
