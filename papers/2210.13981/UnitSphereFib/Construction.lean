module

public import UnitSphereFib.Defs
public import PaperLib.AlgebraicTopology.Sphere.RadonHurwitz
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-!
# The spheres of Example 3.1

Let `J₁, …, J_n` be a Hurwitz–Radon family on `ℝ^{n+1}`: skew-adjoint linear maps with
`J_m² = -1` that pairwise anticommute (`TauCeti.IsHurwitzRadonFamily`). Write
`ℝ^{2n+1} = ℝ^{n+1} × ℝ^n`, where the first `n + 1` coordinates of `ℝ^{2n+1}` are those of
`ℝ^{n+1}` and the last `n` are those of `ℝ^n` (`pt a b` is the point `(a, b)`, and `prodEquiv` is
the underlying linear isometry). For `y ∈ ℝ^{n+1}`:

* `u J y m = (J_m y, e_m)`, `m = 1, …, n`;
* `P J y = span {u J y m}` and `Q J y = (P J y)ᗮ`, the `(n + 1)`-dimensional subspace
  `{(a, b) | b_m = -⟪J_m y, a⟫}`, the range of the injective linear map `graphMap J y`;
* `S J y`, the unit `n`-sphere with center `(y, 0) ∈ Q J y` and subspace `Q J y`.

These are the spheres `S_y` of Example 3.1 of arXiv:2210.13981.

The Parseval identity `‖w‖² ‖x‖² = ⟪w, x⟫² + ∑_m ⟪J_m w, x⟫²` (`parseval`) expresses that
`w, J₁ w, …, J_n w` is an orthogonal basis of `ℝ^{n+1}` for `w ≠ 0`.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace UnitSphereFib

/-! ### `ℝ^k × ℝ^l` as `ℝ^{k+l}` -/

section Pair

variable {k l m : ℕ}

/-- The linear isometry `ℝ^k × ℝ^l ≅ ℝ^m` for `k + l = m` (with the `L²` norm on the product):
the first `k` coordinates of `ℝ^m` are those of `ℝ^k`, the last `l` those of `ℝ^l`. -/
def prodEquiv (h : k + l = m) : WithLp 2 (Euc k × Euc l) ≃ₗᵢ[ℝ] Euc m :=
  ((EuclideanSpace.basisFun (Fin k) ℝ).prod (EuclideanSpace.basisFun (Fin l) ℝ)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.trans (finCongr h)))

/-- The point `(a, b) ∈ ℝ^k × ℝ^l`, as a point of `ℝ^m` (`k + l = m`). -/
def pair (h : k + l = m) (a : Euc k) (b : Euc l) : Euc m :=
  prodEquiv h (WithLp.toLp 2 (a, b))

/-- The first `k` coordinates of `x ∈ ℝ^m`. -/
def fstPart (h : k + l = m) (x : Euc m) : Euc k := ((prodEquiv h).symm x).ofLp.1

/-- The last `l` coordinates of `x ∈ ℝ^m`. -/
def sndPart (h : k + l = m) (x : Euc m) : Euc l := ((prodEquiv h).symm x).ofLp.2

theorem pair_apply_left (h : k + l = m) (a : Euc k) (b : Euc l) (i : Fin k) :
    pair h a b (finCongr h (Fin.castAdd l i)) = a i := by
  simp [pair, prodEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_single_left]

theorem pair_apply_right (h : k + l = m) (a : Euc k) (b : Euc l) (j : Fin l) :
    pair h a b (finCongr h (Fin.natAdd k j)) = b j := by
  simp [pair, prodEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_single_left]

@[simp]
theorem fstPart_pair (h : k + l = m) (a : Euc k) (b : Euc l) : fstPart h (pair h a b) = a := by
  simp [fstPart, pair]

@[simp]
theorem sndPart_pair (h : k + l = m) (a : Euc k) (b : Euc l) : sndPart h (pair h a b) = b := by
  simp [sndPart, pair]

theorem pair_fstPart_sndPart (h : k + l = m) (x : Euc m) :
    pair h (fstPart h x) (sndPart h x) = x := by
  rw [pair, fstPart, sndPart, Prod.mk.eta, WithLp.toLp_ofLp,
    LinearIsometryEquiv.apply_symm_apply]

theorem pair_injective (h : k + l = m) {a a' : Euc k} {b b' : Euc l}
    (he : pair h a b = pair h a' b') : a = a' ∧ b = b' := by
  have h1 := congrArg (fstPart h) he
  have h2 := congrArg (sndPart h) he
  simp only [fstPart_pair, sndPart_pair] at h1 h2
  exact ⟨h1, h2⟩

theorem pair_add (h : k + l = m) (a a' : Euc k) (b b' : Euc l) :
    pair h (a + a') (b + b') = pair h a b + pair h a' b' := by
  rw [pair, pair, pair, ← map_add]; rfl

theorem pair_sub (h : k + l = m) (a a' : Euc k) (b b' : Euc l) :
    pair h (a - a') (b - b') = pair h a b - pair h a' b' := by
  rw [pair, pair, pair, ← map_sub]; rfl

theorem pair_neg (h : k + l = m) (a : Euc k) (b : Euc l) :
    pair h (-a) (-b) = -pair h a b := by
  rw [pair, pair, ← map_neg]; rfl

theorem pair_smul (h : k + l = m) (t : ℝ) (a : Euc k) (b : Euc l) :
    pair h (t • a) (t • b) = t • pair h a b := by
  rw [pair, pair, ← map_smul]; rfl

@[simp]
theorem pair_zero (h : k + l = m) : pair h (0 : Euc k) (0 : Euc l) = 0 := by
  simp [pair]

theorem inner_pair_pair (h : k + l = m) (a a' : Euc k) (b b' : Euc l) :
    ⟪pair h a b, pair h a' b'⟫ = ⟪a, a'⟫ + ⟪b, b'⟫ := by
  simp [pair, LinearIsometryEquiv.inner_map_map]

theorem norm_pair_sq (h : k + l = m) (a : Euc k) (b : Euc l) :
    ‖pair h a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pair_pair, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

theorem continuous_pair (h : k + l = m) :
    Continuous fun p : Euc k × Euc l => pair h p.1 p.2 :=
  (prodEquiv h).continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

theorem continuous_fstPart (h : k + l = m) : Continuous (fstPart h) :=
  continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp (prodEquiv h).symm.continuous)

theorem continuous_sndPart (h : k + l = m) : Continuous (sndPart h) :=
  continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp (prodEquiv h).symm.continuous)

end Pair

/-! ### The construction -/

namespace Ex31

variable {n : ℕ}

theorem add_eq (n : ℕ) : n + 1 + n = 2 * n + 1 := by omega

/-- The point `(a, b) ∈ ℝ^{n+1} × ℝ^n`, as a point of `ℝ^{2n+1}`. -/
def pt (a : Euc (n + 1)) (b : Euc n) : Euc (2 * n + 1) := pair (add_eq n) a b

theorem inner_pt_pt (a a' : Euc (n + 1)) (b b' : Euc n) :
    ⟪pt a b, pt a' b'⟫ = ⟪a, a'⟫ + ⟪b, b'⟫ := inner_pair_pair _ _ _ _ _

theorem pt_add (a a' : Euc (n + 1)) (b b' : Euc n) :
    pt (a + a') (b + b') = pt a b + pt a' b' := pair_add _ _ _ _ _

theorem pt_sub (a a' : Euc (n + 1)) (b b' : Euc n) :
    pt (a - a') (b - b') = pt a b - pt a' b' := pair_sub _ _ _ _ _

theorem pt_smul (t : ℝ) (a : Euc (n + 1)) (b : Euc n) :
    pt (t • a) (t • b) = t • pt a b := pair_smul _ _ _ _

theorem pt_neg (a : Euc (n + 1)) (b : Euc n) : pt (-a) (-b) = -pt a b := pair_neg _ _ _

theorem norm_pt_sq (a : Euc (n + 1)) (b : Euc n) : ‖pt a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
  norm_pair_sq _ _ _

theorem pt_inj {a a' : Euc (n + 1)} {b b' : Euc n} (h : pt a b = pt a' b') : a = a' ∧ b = b' :=
  pair_injective _ h

/-- Every point of `ℝ^{2n+1}` is a point `(a, b)`. -/
theorem exists_eq_pt (x : Euc (2 * n + 1)) : ∃ a b, x = pt a b :=
  ⟨_, _, (pair_fstPart_sndPart (add_eq n) x).symm⟩

theorem continuous_pt : Continuous fun p : Euc (n + 1) × Euc n => pt p.1 p.2 :=
  continuous_pair _

theorem continuous_pt_comp {X : Type*} [TopologicalSpace X] {f : X → Euc (n + 1)}
    {g : X → Euc n} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => pt (f x) (g x) := by
  have h := (continuous_pt (n := n)).comp (hf.prodMk hg)
  exact h

theorem continuousOn_pt_comp {X : Type*} [TopologicalSpace X] {f : X → Euc (n + 1)}
    {g : X → Euc n} {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => pt (f x) (g x)) s := by
  have h := (continuous_pt (n := n)).comp_continuousOn (hf.prodMk hg)
  exact h

variable (J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1))

/-- The vectors `u_m(y) = (J_m y, e_m)` spanning `P_y`. -/
def u (y : Euc (n + 1)) (m : Fin n) : Euc (2 * n + 1) := pt (J m y) (EuclideanSpace.single m 1)

/-- The `n`-dimensional subspace `P_y = span {u_m(y)}`. -/
def P (y : Euc (n + 1)) : Submodule ℝ (Euc (2 * n + 1)) := Submodule.span ℝ (range (u J y))

/-- The subspace `Q_y = P_yᗮ`. -/
def Q (y : Euc (n + 1)) : Submodule ℝ (Euc (2 * n + 1)) := (P J y)ᗮ

/-- The second component `(-⟪J_m y, a⟫)_m` of the graph map. -/
def graphSnd (y : Euc (n + 1)) : Euc (n + 1) →ₗ[ℝ] Euc n where
  toFun a := WithLp.toLp 2 fun m => -⟪J m y, a⟫
  map_add' a a' := by
    ext m
    simp [inner_add_right]
    ring
  map_smul' t a := by
    ext m
    simp [inner_smul_right]

theorem graphSnd_apply (y a : Euc (n + 1)) (m : Fin n) : graphSnd J y a m = -⟪J m y, a⟫ := rfl

/-- The graph map `a ↦ (a, (-⟪J_m y, a⟫)_m)`, a linear isomorphism of `ℝ^{n+1}` onto `Q_y`. -/
def graphMap (y : Euc (n + 1)) : Euc (n + 1) →ₗ[ℝ] Euc (2 * n + 1) where
  toFun a := pt a (graphSnd J y a)
  map_add' a a' := by rw [map_add, pt_add]
  map_smul' t a := by rw [map_smul, RingHom.id_apply, pt_smul]

theorem graphMap_apply (y a : Euc (n + 1)) : graphMap J y a = pt a (graphSnd J y a) := rfl

theorem graphMap_injective (y : Euc (n + 1)) : Function.Injective (graphMap J y) :=
  fun _ _ h => (pt_inj h).1

theorem inner_u_pt (y a : Euc (n + 1)) (b : Euc n) (m : Fin n) :
    ⟪u J y m, pt a b⟫ = ⟪J m y, a⟫ + b m := by
  rw [u, inner_pt_pt, EuclideanSpace.inner_single_left]
  simp

theorem mem_Q_iff {y : Euc (n + 1)} {x : Euc (2 * n + 1)} :
    x ∈ Q J y ↔ ∀ m, ⟪u J y m, x⟫ = 0 := by
  constructor
  · intro hx m
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨m, rfl⟩)
  · intro hx
    refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨m, rfl⟩ := hw
      exact hx m
    | zero => exact inner_zero_left _
    | add w w' _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul t w _ h => rw [real_inner_smul_left, h, mul_zero]

theorem pt_mem_Q_iff {y a : Euc (n + 1)} {b : Euc n} :
    pt a b ∈ Q J y ↔ ∀ m, b m = -⟪J m y, a⟫ := by
  rw [mem_Q_iff]
  refine forall_congr' fun m => ?_
  rw [inner_u_pt]
  constructor <;> intro h <;> linarith

theorem Q_eq_range (y : Euc (n + 1)) : Q J y = LinearMap.range (graphMap J y) := by
  ext x
  obtain ⟨a, b, rfl⟩ := exists_eq_pt x
  rw [pt_mem_Q_iff, LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨a, ?_⟩
    rw [graphMap_apply]
    congr 1
    ext m
    rw [graphSnd_apply, h m]
  · rintro ⟨a', h⟩ m
    rw [graphMap_apply] at h
    obtain ⟨rfl, rfl⟩ := pt_inj h
    rfl

theorem finrank_Q (y : Euc (n + 1)) : Module.finrank ℝ (Q J y) = n + 1 := by
  rw [Q_eq_range, LinearMap.finrank_range_of_inj (graphMap_injective J y), finrank_euclideanSpace,
    Fintype.card_fin]

theorem graphMap_mem_Q (y a : Euc (n + 1)) : graphMap J y a ∈ Q J y := by
  rw [Q_eq_range]
  exact ⟨a, rfl⟩

/-- The sphere `S_y` of Example 3.1: center `(y, 0)`, subspace `Q_y`. -/
def S (y : Euc (n + 1)) : UnitSphere (2 * n + 1) n where
  center := pt y 0
  plane := Q J y
  finrank_plane := finrank_Q J y

@[simp] theorem S_center (y : Euc (n + 1)) : (S J y).center = pt y 0 := rfl

@[simp] theorem S_plane (y : Euc (n + 1)) : (S J y).plane = Q J y := rfl

variable {J}

open TauCeti in
theorem inner_apply_self (hJ : IsHurwitzRadonFamily n J) (m : Fin n) (y : Euc (n + 1)) :
    ⟪J m y, y⟫ = 0 := by
  rw [real_inner_comm]
  exact hJ.inner_self_eq_zero m y

open TauCeti in
/-- The center `(y, 0)` lies in `Q_y`, so the affine plane of `S_y` is `Q_y`. -/
theorem center_mem_Q (hJ : IsHurwitzRadonFamily n J) (y : Euc (n + 1)) : pt y 0 ∈ Q J y := by
  rw [pt_mem_Q_iff]
  intro m
  simp [inner_apply_self hJ]

open TauCeti in
theorem mem_affinePlane_S_iff (hJ : IsHurwitzRadonFamily n J) {y : Euc (n + 1)}
    {x : Euc (2 * n + 1)} : x ∈ (S J y).affinePlane ↔ x ∈ Q J y := by
  rw [UnitSphere.mem_affinePlane, S_center, S_plane]
  exact ⟨fun h => by simpa using (Q J y).add_mem h (center_mem_Q hJ y),
    fun h => (Q J y).sub_mem h (center_mem_Q hJ y)⟩

open TauCeti in
theorem mem_carrier_S_iff (hJ : IsHurwitzRadonFamily n J) {y : Euc (n + 1)}
    {x : Euc (2 * n + 1)} : x ∈ (S J y).carrier ↔ x ∈ Q J y ∧ ‖x - pt y 0‖ = 1 := by
  rw [UnitSphere.mem_carrier, ← UnitSphere.mem_affinePlane, mem_affinePlane_S_iff hJ]
  rfl

open TauCeti in
theorem inner_u_u (hJ : IsHurwitzRadonFamily n J) (y : Euc (n + 1)) (m k : Fin n) :
    ⟪u J y m, u J y k⟫ = if m = k then ‖y‖ ^ 2 + 1 else 0 := by
  rw [u, u, inner_pt_pt, EuclideanSpace.inner_single_left]
  split_ifs with h
  · subst h
    rw [real_inner_self_eq_norm_sq, hJ.norm_apply]
    simp
  · rw [hJ.inner_apply_eq_zero h]
    simp [Ne.symm h]

/-! ### Parseval -/

open TauCeti in
/-- **Parseval** for a Hurwitz–Radon family of size `n` on `ℝ^{n+1}`: for `w ≠ 0` the vectors
`w, J₁ w, …, J_n w` are an orthogonal basis of `ℝ^{n+1}`, all of length `‖w‖`. -/
theorem parseval (hJ : IsHurwitzRadonFamily n J) (w x : Euc (n + 1)) :
    ‖w‖ ^ 2 * ‖x‖ ^ 2 = ⟪w, x⟫ ^ 2 + ∑ m, ⟪J m w, x⟫ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  set w₀ : Euc (n + 1) := ‖w‖⁻¹ • w with hw₀
  have hn₀ : ‖w₀‖ = 1 := by
    rw [hw₀, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
  let f : Option (Fin n) → Euc (n + 1) := fun i => Option.elim i w₀ fun m => J m w₀
  have hon : Orthonormal ℝ f := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · cases i with
      | none => exact hn₀
      | some m => simp only [f, Option.elim_some]; rw [hJ.norm_apply, hn₀]
    · cases i with
      | none =>
        cases j with
        | none => exact absurd rfl hij
        | some k => exact hJ.inner_self_eq_zero k w₀
      | some m =>
        cases j with
        | none =>
          simp only [f, Option.elim_some, Option.elim_none]
          exact inner_apply_self hJ m w₀
        | some k => exact hJ.inner_apply_eq_zero (fun h => hij (by rw [h])) w₀
  have hcard : Fintype.card (Option (Fin n)) = Module.finrank ℝ (Euc (n + 1)) := by
    simp
  let b := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  have hb : ∀ i, b i = f i := fun i => by
    simp [b, coe_basisOfOrthonormalOfCardEqFinrank]
  have key := b.sum_sq_inner_left x
  simp only [hb, Fintype.sum_option, f, Option.elim_none, Option.elim_some, hw₀, map_smul,
    real_inner_smul_right] at key
  rw [← key, mul_add, Finset.mul_sum]
  congr 1
  · rw [real_inner_comm]
    field_simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [real_inner_comm]
    field_simp

end Ex31

end UnitSphereFib
