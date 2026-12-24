module

public import TopComb.TransformationGroups.SigmaSpaceBasic
public import TopComb.TransformationGroups.SigmaHomology.Integral
public import TopComb.Dimension.Sphere

/-!
# The homeomorphism `φ` of `S^{n-1} × S^{n-1}` in homology

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section I.7
(p. 51). For `n ≥ 2` let `α`, `β` be the maps `H_{n-1}(S^{n-1}) → H_{n-1}(S^{n-1} × S^{n-1})`
induced by `x ↦ (x, *)` and `y ↦ (*, y)`; they form an isomorphism of `H_{n-1}(S^{n-1})²` with
`H_{n-1}(S^{n-1} × S^{n-1})`, with inverse given by the two projections. The homeomorphism
`φ(x, y) = (θ_x(y), x)`, `θ_x(y) = 2(x · y)x - y`, satisfies `φ_* α = (1 + (-1)ⁿ)α + β` and
`φ_* β = (-1)^{n-1} α`, hence `φ_*^k` has the matrix `[[1 + k, -k], [k, 1 - k]]` for even `n`, and
for odd `n` it is the identity for even `k` and exchanges `α` and `β` for odd `k`.

The map `y ↦ θ_*(y)` is a linear isometry of determinant `(-1)^{n-1}`. As `θ_x(x) = x`, the
composite of `(x, y) ↦ θ_x(y)` with the diagonal is the identity, so the degrees of `θ_x(y)` in `x`
and in `y` have the sum 1, and the degree in `x` is `1 + (-1)ⁿ`.

* `TopComb.SigmaTorus.map_eq_add`, `TopComb.SigmaTorus.homologyEquiv`.
* `TopComb.map_sigmaTheta_left`, `TopComb.map_sigmaTheta_right`: the two degrees of `θ`.
* `TopComb.push_sigmaPhi_inlSphere`, `TopComb.push_sigmaPhi_inrSphere`: the matrix of `φ_*`.
* `TopComb.push_sigmaPhi_zpow_of_even`, `TopComb.push_sigmaPhi_zpow_of_odd`: the powers.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory MonoidalCategory TopologicalSpace Module

open scoped RealInnerProductSpace

namespace TopComb

open IntegralHomology

/-! ### The torus as a product -/

/-- The unit sphere `S^{n-1}` of `ℝⁿ`. -/
abbrev UnitSph (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin n)) 1

variable {n : ℕ}

theorem UnitSph.norm_coe (x : UnitSph n) : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

namespace SigmaTorus

/-- `S^{n-1} × S^{n-1}` as a product. -/
def prodHomeomorph (n : ℕ) : SigmaTorus n ≃ₜ UnitSph n × UnitSph n where
  toFun a := (⟨a.fst, mem_sphere_zero_iff_norm.2 a.norm_fst⟩,
    ⟨a.snd, mem_sphere_zero_iff_norm.2 a.norm_snd⟩)
  invFun p := mk p.1 p.2 p.1.norm_coe p.2.norm_coe
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.subtype_mk _).prodMk (continuous_snd.subtype_mk _)
  continuous_invFun := continuous_mk (continuous_subtype_val.comp _root_.continuous_fst)
    (continuous_subtype_val.comp _root_.continuous_snd) _ _

/-- The first projection `S^{n-1} × S^{n-1} → S^{n-1}`. -/
def fstMap (n : ℕ) : C(SigmaTorus n, UnitSph n) :=
  .comp .fst (prodHomeomorph n : C(SigmaTorus n, UnitSph n × UnitSph n))

/-- The second projection `S^{n-1} × S^{n-1} → S^{n-1}`. -/
def sndMap (n : ℕ) : C(SigmaTorus n, UnitSph n) :=
  .comp .snd (prodHomeomorph n : C(SigmaTorus n, UnitSph n × UnitSph n))

/-- The inclusion `x ↦ (x, u)`. -/
def inlSphere (u : UnitSph n) : C(UnitSph n, SigmaTorus n) :=
  ⟨fun x => mk x u x.norm_coe u.norm_coe,
    continuous_mk continuous_subtype_val continuous_const _ _⟩

/-- The inclusion `y ↦ (u, y)`. -/
def inrSphere (u : UnitSph n) : C(UnitSph n, SigmaTorus n) :=
  ⟨fun y => mk u y u.norm_coe y.norm_coe,
    continuous_mk continuous_const continuous_subtype_val _ _⟩

@[simp] theorem inlSphere_fst (u x : UnitSph n) : (inlSphere u x).fst = x := rfl

@[simp] theorem inlSphere_snd (u x : UnitSph n) : (inlSphere u x).snd = u := rfl

@[simp] theorem inrSphere_fst (u y : UnitSph n) : (inrSphere u y).fst = u := rfl

@[simp] theorem inrSphere_snd (u y : UnitSph n) : (inrSphere u y).snd = y := rfl

@[simp] theorem coe_fstMap (a : SigmaTorus n) :
    (fstMap n a : EuclideanSpace ℝ (Fin n)) = a.fst := rfl

@[simp] theorem coe_sndMap (a : SigmaTorus n) :
    (sndMap n a : EuclideanSpace ℝ (Fin n)) = a.snd := rfl

end SigmaTorus

/-- `S^{n-1}` is `(n - 2)`-connected. -/
theorem UnitSph.isConnBelow (hn : 1 ≤ n) : IsConnBelow (n - 1) (UnitSph n) :=
  isConnBelow_sphere_of_finrank (by rw [finrank_euclideanSpace_fin]; omega)

variable {Y : Type} [TopologicalSpace Y]

/-- **The homology of `S^{n-1} × S^{n-1}` in degree `n - 1`**: the map induced by
`f : S^{n-1} × S^{n-1} → Y` is the sum of those of `f(·, v)` and `f(u, ·)` composed with the
projections, `n ≥ 2`. -/
theorem SigmaTorus.map_eq_add (hn : 2 ≤ n) (u v : UnitSph n) (f : C(SigmaTorus n, Y))
    (z : IntegralHomology (n - 1) (SigmaTorus n)) :
    push (n - 1) f z = push (n - 1) (f.comp (inlSphere v)) (push (n - 1) (fstMap n) z) +
      push (n - 1) (f.comp (inrSphere u)) (push (n - 1) (sndMap n) z) := by
  have hc := UnitSph.isConnBelow (n := n) (by omega)
  have h := push_prod_add hc hc u v (k := n - 2) (by omega)
    (f.comp ((prodHomeomorph n).symm : C(UnitSph n × UnitSph n, SigmaTorus n)))
  rw [show n - 2 + 1 = n - 1 by omega] at h
  have h' := h (push (n - 1) (prodHomeomorph n : C(SigmaTorus n, UnitSph n × UnitSph n)) z)
  have e₀ : (f.comp ((prodHomeomorph n).symm : C(UnitSph n × UnitSph n, SigmaTorus n))).comp
      (prodHomeomorph n : C(SigmaTorus n, UnitSph n × UnitSph n)) = f :=
    ContinuousMap.ext fun a => congrArg f ((prodHomeomorph n).symm_apply_apply a)
  rw [← push_comp, ← push_comp (n - 1) ContinuousMap.fst, ← push_comp (n - 1) ContinuousMap.snd,
    e₀] at h'
  exact h'

/-- A class of `H_{n-1}(S^{n-1} × S^{n-1})` is determined by its two projections. -/
theorem SigmaTorus.homology_ext (hn : 2 ≤ n) {z w : IntegralHomology (n - 1) (SigmaTorus n)}
    (h₁ : push (n - 1) (fstMap n) z = push (n - 1) (fstMap n) w)
    (h₂ : push (n - 1) (sndMap n) z = push (n - 1) (sndMap n) w) : z = w := by
  obtain ⟨u⟩ : Nonempty (UnitSph n) := (UnitSph.isConnBelow (by omega)).1
  rw [← push_id (n - 1) z, ← push_id (n - 1) w, map_eq_add hn u u, h₁, h₂, ← map_eq_add hn u u]

theorem SigmaTorus.map_fstMap_inlSphere (u : UnitSph n)
    (x : IntegralHomology (n - 1) (UnitSph n)) :
    push (n - 1) (fstMap n) (push (n - 1) (inlSphere u) x) = x :=
  (push_comp _ _ _ _).symm.trans (push_id _ x)

theorem SigmaTorus.map_sndMap_inlSphere (hn : 2 ≤ n) (u : UnitSph n)
    (x : IntegralHomology (n - 1) (UnitSph n)) :
    push (n - 1) (sndMap n) (push (n - 1) (inlSphere u) x) = 0 :=
  (push_comp _ _ _ _).symm.trans (push_const (by omega) u x)

theorem SigmaTorus.map_fstMap_inrSphere (hn : 2 ≤ n) (u : UnitSph n)
    (x : IntegralHomology (n - 1) (UnitSph n)) :
    push (n - 1) (fstMap n) (push (n - 1) (inrSphere u) x) = 0 :=
  (push_comp _ _ _ _).symm.trans (push_const (by omega) u x)

theorem SigmaTorus.map_sndMap_inrSphere (u : UnitSph n)
    (x : IntegralHomology (n - 1) (UnitSph n)) :
    push (n - 1) (sndMap n) (push (n - 1) (inrSphere u) x) = x :=
  (push_comp _ _ _ _).symm.trans (push_id _ x)

/-- **`H_{n-1}(S^{n-1} × S^{n-1}) = H_{n-1}(S^{n-1})²`** through `(x, y) ↦ α x + β y`, for `n ≥ 2`,
where `α`, `β` are induced by `x ↦ (x, u)` and `y ↦ (u, y)`; the inverse is given by the two
projections. -/
def SigmaTorus.homologyEquiv (hn : 2 ≤ n) (u : UnitSph n) :
    (IntegralHomology (n - 1) (UnitSph n) × IntegralHomology (n - 1) (UnitSph n)) ≃+
      IntegralHomology (n - 1) (SigmaTorus n) where
  toFun p := push (n - 1) (inlSphere u) p.1 + push (n - 1) (inrSphere u) p.2
  invFun z := (push (n - 1) (fstMap n) z, push (n - 1) (sndMap n) z)
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [map_add, map_fstMap_inlSphere, map_fstMap_inrSphere hn, add_zero]
    · rw [map_add, map_sndMap_inlSphere hn, map_sndMap_inrSphere, zero_add]
  right_inv z := (map_eq_add hn u u (.id _) z).symm.trans (push_id _ z)
  map_add' p q := by
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
    abel

/-! ### The degrees of `θ` -/

/-- The map `(x, y) ↦ θ_x(y)`, `S^{n-1} × S^{n-1} → S^{n-1}`. -/
def sigmaThetaMap (n : ℕ) : C(SigmaTorus n, UnitSph n) :=
  (SigmaTorus.fstMap n).comp (sigmaPhi n : C(SigmaTorus n, SigmaTorus n))

@[simp] theorem coe_sigmaThetaMap (a : SigmaTorus n) :
    (sigmaThetaMap n a : EuclideanSpace ℝ (Fin n)) = sigmaTheta a.fst a.snd := rfl

/-- `θ_x` is the reflection in the line `ℝx`. -/
theorem reflection_eq_sigmaTheta {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) : (ℝ ∙ x).reflection y = sigmaTheta x y := by
  rw [Submodule.reflection_singleton_apply, sigmaTheta_def, hx]
  simp [two_smul, add_smul, two_mul]

/-- **The degree of `y ↦ θ_u(y)` is `(-1)^{n-1}`**, `n ≥ 2`. -/
theorem map_sigmaTheta_right (hn : 2 ≤ n) (u : UnitSph n)
    (y : IntegralHomology (n - 1) (UnitSph n)) :
    push (n - 1) ((sigmaThetaMap n).comp (SigmaTorus.inrSphere u)) y = (-1 : ℤ) ^ (n - 1) • y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let r := (ℝ ∙ (u : EuclideanSpace ℝ (Fin (m + 2)))).reflection.toLinearIsometry
  have hr : (⟨r.unitSphereMap, r.continuous_unitSphereMap⟩ : C(UnitSph (m + 2), UnitSph (m + 2))) =
      (sigmaThetaMap (m + 2)).comp (SigmaTorus.inrSphere u) :=
    ContinuousMap.ext fun y => Subtype.ext
      ((r.coe_unitSphereMap_apply y).trans (reflection_eq_sigmaTheta u.norm_coe y))
  have hd : (SignType.sign (LinearMap.det r.toLinearMap) : ℤ) = (-1 : ℤ) ^ (m + 1) := by
    have h₁ : LinearMap.det r.toLinearMap = (-1 : ℝ) ^ (m + 1) := by
      refine (Submodule.det_reflection _).trans ?_
      have h₂ := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : EuclideanSpace ℝ (Fin (m + 2))))
      rw [finrank_span_singleton (ne_zero_of_norm_ne_zero (by rw [u.norm_coe]; exact one_ne_zero)),
        finrank_euclideanSpace_fin] at h₂
      rw [show finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin (m + 2))))ᗮ = m + 1 by omega]
    rw [h₁]
    rcases Nat.even_or_odd (m + 1) with he | ho
    · rw [he.neg_one_pow, he.neg_one_pow, sign_one, SignType.coe_one]
    · rw [ho.neg_one_pow, ho.neg_one_pow, Left.sign_neg, sign_one, SignType.coe_neg_one]
  have h := TauCeti.reducedSingularHomologyFunctor_map_unitSphereMap (ModuleCat.of ℤ ℤ)
    (E := EuclideanSpace ℝ (Fin (m + 2))) (n := m + 1) (by simp) r
  rw [hd, hr] at h
  exact push_eq_smul_of_reduced h y

/-- **The degree of `x ↦ θ_x(v)` is `1 + (-1)ⁿ`**, `n ≥ 2`: as `θ_x(x) = x`, the degrees of `θ` in
the two variables have the sum 1. -/
theorem map_sigmaTheta_left (hn : 2 ≤ n) (v : UnitSph n)
    (x : IntegralHomology (n - 1) (UnitSph n)) :
    push (n - 1) ((sigmaThetaMap n).comp (SigmaTorus.inlSphere v)) x =
      (1 + (-1 : ℤ) ^ n) • x := by
  let d : C(UnitSph n, SigmaTorus n) := ⟨fun y => SigmaTorus.mk y y y.norm_coe y.norm_coe,
    SigmaTorus.continuous_mk continuous_subtype_val continuous_subtype_val _ _⟩
  have hd : (sigmaThetaMap n).comp d = .id _ :=
    ContinuousMap.ext fun y => Subtype.ext (sigmaTheta_self y.norm_coe)
  have h := SigmaTorus.map_eq_add hn v v (sigmaThetaMap n) (push (n - 1) d x)
  have h₁ : push (n - 1) (SigmaTorus.fstMap n) (push (n - 1) d x) = x :=
    (push_comp _ _ _ _).symm.trans (push_id _ x)
  have h₂ : push (n - 1) (SigmaTorus.sndMap n) (push (n - 1) d x) = x :=
    (push_comp _ _ _ _).symm.trans (push_id _ x)
  rw [← push_comp, hd, push_id, h₁, h₂, map_sigmaTheta_right hn] at h
  have hs : (-1 : ℤ) ^ n = -(-1) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_neg_one]
  rw [hs, add_zsmul, one_zsmul, neg_zsmul, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq h.symm

/-! ### The matrix of `φ` and of its powers -/

/-- `φ` as a map. -/
abbrev sigmaPhiMap (n : ℕ) (k : ℤ) : C(SigmaTorus n, SigmaTorus n) :=
  ((sigmaPhi n ^ k : SigmaTorus n ≃ₜ SigmaTorus n) : C(SigmaTorus n, SigmaTorus n))

theorem push_sigmaPhiMap_add (q : ℕ) (k l : ℤ) (z : IntegralHomology q (SigmaTorus n)) :
    push q (sigmaPhiMap n (k + l)) z = push q (sigmaPhiMap n k) (push q (sigmaPhiMap n l) z) := by
  rw [← push_comp]
  congr 2
  ext1 a
  exact congrArg (fun e : SigmaTorus n ≃ₜ SigmaTorus n => e a) (zpow_add (sigmaPhi n) k l)

theorem push_sigmaPhiMap_zero (q : ℕ) (z : IntegralHomology q (SigmaTorus n)) :
    push q (sigmaPhiMap n 0) z = z := by
  have : sigmaPhiMap n 0 = .id _ :=
    ContinuousMap.ext fun a => congrArg (fun e : SigmaTorus n ≃ₜ SigmaTorus n => e a)
      (zpow_zero (sigmaPhi n))
  rw [this, push_id]

/-- **The first coordinate of `φ_*`**: `p₁_* φ_* z = (1 + (-1)ⁿ) p₁_* z + (-1)^{n-1} p₂_* z`. -/
theorem push_fstMap_sigmaPhi (hn : 2 ≤ n) (z : IntegralHomology (n - 1) (SigmaTorus n)) :
    push (n - 1) (SigmaTorus.fstMap n) (push (n - 1) (sigmaPhiMap n 1) z) =
      (1 + (-1 : ℤ) ^ n) • push (n - 1) (SigmaTorus.fstMap n) z +
        (-1 : ℤ) ^ (n - 1) • push (n - 1) (SigmaTorus.sndMap n) z := by
  obtain ⟨u⟩ : Nonempty (UnitSph n) := (UnitSph.isConnBelow (by omega)).1
  have h : (SigmaTorus.fstMap n).comp (sigmaPhiMap n 1) = sigmaThetaMap n :=
    ContinuousMap.ext fun a => congrArg (fun e : SigmaTorus n ≃ₜ SigmaTorus n =>
      SigmaTorus.fstMap n (e a)) (zpow_one (sigmaPhi n))
  rw [← push_comp, h, SigmaTorus.map_eq_add hn u u, map_sigmaTheta_left hn,
    map_sigmaTheta_right hn]

/-- **The second coordinate of `φ_*`**: `p₂_* φ_* z = p₁_* z`. -/
theorem push_sndMap_sigmaPhi (q : ℕ) (z : IntegralHomology q (SigmaTorus n)) :
    push q (SigmaTorus.sndMap n) (push q (sigmaPhiMap n 1) z) =
      push q (SigmaTorus.fstMap n) z := by
  have h : (SigmaTorus.sndMap n).comp (sigmaPhiMap n 1) = SigmaTorus.fstMap n :=
    ContinuousMap.ext fun a => congrArg (fun e : SigmaTorus n ≃ₜ SigmaTorus n =>
      SigmaTorus.sndMap n (e a)) (zpow_one (sigmaPhi n))
  rw [← push_comp, h]

/-- **`φ_* α = (1 + (-1)ⁿ)α + β`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 51). -/
theorem push_sigmaPhi_inlSphere (hn : 2 ≤ n) (u : UnitSph n)
    (x : IntegralHomology (n - 1) (UnitSph n)) :
    push (n - 1) (sigmaPhiMap n 1) (push (n - 1) (SigmaTorus.inlSphere u) x) =
      (1 + (-1 : ℤ) ^ n) • push (n - 1) (SigmaTorus.inlSphere u) x +
        push (n - 1) (SigmaTorus.inrSphere u) x := by
  refine SigmaTorus.homology_ext hn ?_ ?_
  · rw [push_fstMap_sigmaPhi hn, map_add, map_zsmul, SigmaTorus.map_fstMap_inlSphere,
      SigmaTorus.map_sndMap_inlSphere hn, SigmaTorus.map_fstMap_inrSphere hn, smul_zero]
  · rw [push_sndMap_sigmaPhi, map_add, map_zsmul, SigmaTorus.map_fstMap_inlSphere,
      SigmaTorus.map_sndMap_inlSphere hn, SigmaTorus.map_sndMap_inrSphere, smul_zero, zero_add]

/-- **`φ_* β = (-1)^{n-1} α`** (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 51). -/
theorem push_sigmaPhi_inrSphere (hn : 2 ≤ n) (u : UnitSph n)
    (y : IntegralHomology (n - 1) (UnitSph n)) :
    push (n - 1) (sigmaPhiMap n 1) (push (n - 1) (SigmaTorus.inrSphere u) y) =
      (-1 : ℤ) ^ (n - 1) • push (n - 1) (SigmaTorus.inlSphere u) y := by
  refine SigmaTorus.homology_ext hn ?_ ?_
  · rw [push_fstMap_sigmaPhi hn, map_zsmul, SigmaTorus.map_fstMap_inlSphere,
      SigmaTorus.map_sndMap_inrSphere, SigmaTorus.map_fstMap_inrSphere hn, smul_zero, zero_add]
  · rw [push_sndMap_sigmaPhi, map_zsmul, SigmaTorus.map_fstMap_inrSphere hn,
      SigmaTorus.map_sndMap_inlSphere hn, smul_zero]

/-- **The powers of `φ_*` for even `n`**: in the coordinates `p₁_*`, `p₂_*` the matrix of `φ_*^k` is
`[[1 + k, -k], [k, 1 - k]]`, `k ∈ ℤ` (Bredon, *Introduction to Compact Transformation Groups*,
Section I.7, p. 51). -/
theorem push_sigmaPhi_zpow_of_even (hn : 2 ≤ n) (he : Even n) (k : ℤ)
    (z : IntegralHomology (n - 1) (SigmaTorus n)) :
    push (n - 1) (SigmaTorus.fstMap n) (push (n - 1) (sigmaPhiMap n k) z) =
        (1 + k) • push (n - 1) (SigmaTorus.fstMap n) z -
          k • push (n - 1) (SigmaTorus.sndMap n) z ∧
      push (n - 1) (SigmaTorus.sndMap n) (push (n - 1) (sigmaPhiMap n k) z) =
        k • push (n - 1) (SigmaTorus.fstMap n) z +
          (1 - k) • push (n - 1) (SigmaTorus.sndMap n) z := by
  have h₁ : (-1 : ℤ) ^ n = 1 := he.neg_one_pow
  have h₂ : (-1 : ℤ) ^ (n - 1) = -1 := (Nat.Even.sub_odd (by omega) he odd_one).neg_one_pow
  have step (w : IntegralHomology (n - 1) (SigmaTorus n)) :
      push (n - 1) (SigmaTorus.fstMap n) (push (n - 1) (sigmaPhiMap n 1) w) =
        (2 : ℤ) • push (n - 1) (SigmaTorus.fstMap n) w -
          push (n - 1) (SigmaTorus.sndMap n) w := by
    rw [push_fstMap_sigmaPhi hn, h₁, h₂, neg_smul, one_smul, sub_eq_add_neg]
    rfl
  induction k using Int.induction_on with
  | zero =>
    rw [push_sigmaPhiMap_zero]
    constructor <;> module
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, push_sigmaPhiMap_add, step, push_sndMap_sigmaPhi, ih.1, ih.2]
    constructor <;> module
  | pred k ih =>
    have hk : push (n - 1) (sigmaPhiMap n (-(k : ℤ))) z =
        push (n - 1) (sigmaPhiMap n 1) (push (n - 1) (sigmaPhiMap n (-(k : ℤ) - 1)) z) := by
      rw [← push_sigmaPhiMap_add]
      congr 3
      ring
    have h₃ := (push_sndMap_sigmaPhi _ _).symm.trans ((congrArg _ hk.symm).trans ih.2)
    have h₄ := (step _).symm.trans ((congrArg _ hk.symm).trans ih.1)
    rw [h₃] at h₄
    exact ⟨h₃.trans (by module),
      (eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h₄).symm).trans (by module)⟩

/-- **The powers of `φ_*` for odd `n`**: `φ_*^k` is the identity for even `k` and exchanges `α` and
`β` for odd `k` (Bredon, *Introduction to Compact Transformation Groups*, Section I.7, p. 51). -/
theorem push_sigmaPhi_zpow_of_odd (hn : 2 ≤ n) (ho : Odd n) (k : ℤ)
    (z : IntegralHomology (n - 1) (SigmaTorus n)) :
    (Even k → push (n - 1) (sigmaPhiMap n k) z = z) ∧
    (Odd k →
      push (n - 1) (SigmaTorus.fstMap n) (push (n - 1) (sigmaPhiMap n k) z) =
          push (n - 1) (SigmaTorus.sndMap n) z ∧
        push (n - 1) (SigmaTorus.sndMap n) (push (n - 1) (sigmaPhiMap n k) z) =
          push (n - 1) (SigmaTorus.fstMap n) z) := by
  have h₁ : (-1 : ℤ) ^ n = -1 := ho.neg_one_pow
  have h₂ : (-1 : ℤ) ^ (n - 1) = 1 := (Nat.Odd.sub_odd ho odd_one).neg_one_pow
  have step (w : IntegralHomology (n - 1) (SigmaTorus n)) :
      push (n - 1) (SigmaTorus.fstMap n) (push (n - 1) (sigmaPhiMap n 1) w) =
        push (n - 1) (SigmaTorus.sndMap n) w := by
    rw [push_fstMap_sigmaPhi hn, h₁, h₂, add_neg_cancel, zero_smul, one_smul, zero_add]
  have two (w : IntegralHomology (n - 1) (SigmaTorus n)) :
      push (n - 1) (sigmaPhiMap n 2) w = w := by
    rw [show (2 : ℤ) = 1 + 1 from rfl, push_sigmaPhiMap_add]
    refine SigmaTorus.homology_ext hn ?_ ?_
    · rw [step, push_sndMap_sigmaPhi]
    · rw [push_sndMap_sigmaPhi, step]
  have even (l : ℤ) : push (n - 1) (sigmaPhiMap n (2 * l)) z = z := by
    induction l using Int.induction_on with
    | zero => exact push_sigmaPhiMap_zero _ z
    | succ l ih => rw [mul_add, mul_one, add_comm, push_sigmaPhiMap_add, two, ih]
    | pred l ih =>
      rw [← two (push (n - 1) (sigmaPhiMap n (2 * (-(l : ℤ) - 1))) z), ← push_sigmaPhiMap_add,
        show 2 + 2 * (-(l : ℤ) - 1) = 2 * -(l : ℤ) by ring, ih]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, rfl⟩
    rw [← two_mul]
    exact even l
  · rintro ⟨l, rfl⟩
    rw [add_comm, push_sigmaPhiMap_add, even]
    exact ⟨step z, push_sndMap_sigmaPhi _ z⟩

end TopComb
