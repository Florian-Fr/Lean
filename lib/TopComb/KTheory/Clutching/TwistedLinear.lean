module

public import TopComb.KTheory.Clutching.TwistedNormal
public import TopComb.KTheory.Clutching.Linear

@[expose] public section

/-!
# Linear clutching functions over the sphere bundle

Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §3; Atiyah,
*K-Theory*, §2.5–2.7. Let `V` be a line bundle over a compact Hausdorff space `X`.

* `TopComb.KTheory.thomClass`: the **Thom class** `λ_V ∈ K(D(V), S(V))`, the difference element
  `(1, V, v)` given by the tautological section `v` over `S(V)`, and
  `TopComb.KTheory.thomHom`, the Thom homomorphism `a ↦ π^* a · λ_V`.
* `TopComb.KTheory.cls_thetaSIso`: for a projection family `R` on `X`, the clutching data
  `(1, (V ⊗ R) ⊕ (1 - R), (v ⊗ R) ⊕ (1 - R))` has the class `π^*[R] · λ_V`.
* `TopComb.KTheory.SMap.cls_eq_thetaSIso`: injective clutching data whose clutching function
  factors as `Y(x) ((v ⊗ R) ⊕ (1 - R))` has the same class.
* `TopComb.KTheory.SMap.cls_mem_range_of_linear`: **linear clutching functions.** If
  `W(x, v) = A(x) + Σᵢ vᵢ Bᵢ(x)` is an injective clutching function, linear in the unit vector `v`
  of the fibre, its class lies in the image of the Thom homomorphism.

For the last statement, on each fibre `ζ ↦ W(x, ζ v)` is a pencil; its Riesz projection
`Q(x) = (2πi)⁻¹ ∮_{|ζ| = 1} (ζ a + b)⁻¹ a dζ` (with `a`, `b` the pencil read through the polar
part of `W(x, v)`) does not depend on the choice of `v`: replacing `v` by `c v`, `|c| = 1`,
rotates the circle of integration (`TopComb.KTheory.rieszProj_rotate`). The homotopy
`(B v + t A) Q + (t B v + A) (1 - Q)` splits `W`, and after replacing `Q` by the orthogonal
projection onto its range the clutching function factors through `(v ⊗ Q) ⊕ (1 - Q)`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Complex Metric Set
open scoped Real Kronecker

section Rotate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Rotation invariance of circle integrals over the unit circle. -/
theorem circleIntegral_rotate (f : ℂ → E) {c : ℂ} (hc : ‖c‖ = 1) :
    (∮ z in C(0, 1), c • f (c * z)) = ∮ z in C(0, 1), f z := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, c = circleMap 0 1 φ := by
    refine ⟨arg c, ?_⟩
    rw [circleMap_zero, Complex.ofReal_one, one_mul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c, hc]
    simp
  have hrot : ∀ θ : ℝ, c * circleMap 0 1 θ = circleMap 0 1 (θ + φ) := fun θ => by
    simp only [hφ, circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    ring
  set G : ℝ → E := fun θ => deriv (circleMap 0 1) θ • f (circleMap 0 1 θ)
  have hG : Function.Periodic G (2 * π) := fun θ => by
    simp only [G, deriv_circleMap, periodic_circleMap 0 1 θ]
  simp only [circleIntegral]
  have e : ∀ θ : ℝ, deriv (circleMap 0 1) θ • c • f (c * circleMap 0 1 θ) = G (θ + φ) := by
    intro θ
    simp only [G, deriv_circleMap, smul_smul, hrot]
    congr 1
    rw [← hrot]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    show 2 * π + φ = φ + 2 * π by ring, hG.intervalIntegral_add_eq φ 0, zero_add]

end Rotate

section RieszRotate

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- The Riesz projection of the pencil `z c g a + g b` (`g` invertible, `|c| = 1`) equals that of
`z a + b`. -/
theorem rieszProj_rotate {a b g : A} (hg : IsUnit g) {c : ℂ} (hc : ‖c‖ = 1)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (z • a + b)) :
    rieszProj (c • (g * a)) (g * b) 1 = rieszProj a b 1 := by
  unfold rieszProj
  congr 1
  have h1 : EqOn (fun z => pencilInv (c • (g * a)) (g * b) z * (c • (g * a)))
      (fun z => c • (pencilInv a b (c * z) * a)) (sphere 0 1) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hu : IsUnit ((c * z) • a + b) := hP _ (by rw [norm_mul, hc, hz1, one_mul])
    have e : z • (c • (g * a)) + g * b = g * ((c * z) • a + b) := by
      rw [mul_add, mul_smul_comm, smul_smul, mul_comm z c]
    have hinv : Ring.inverse (g * ((c * z) • a + b)) =
        Ring.inverse ((c * z) • a + b) * Ring.inverse g := by
      obtain ⟨u, rfl⟩ := hg
      obtain ⟨w, hw⟩ := hu
      rw [← hw, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
        _root_.mul_inv_rev, Units.val_mul]
    change Ring.inverse (z • (c • (g * a)) + g * b) * (c • (g * a)) =
      c • (Ring.inverse ((c * z) • a + b) * a)
    rw [e, hinv, mul_smul_comm, mul_assoc, ← mul_assoc (Ring.inverse g),
      Ring.inverse_mul_cancel _ hg, one_mul]
  rw [circleIntegral.integral_congr zero_le_one h1]
  exact circleIntegral_rotate (fun z => pencilInv a b z * a) hc

end RieszRotate

section Column

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The column `v ⊗ 1 : ℂ^ι → ℂ^N ⊗ ℂ^ι`. -/
def vcol (ι : Type) [DecidableEq ι] (v : Fin N → ℂ) : Matrix (Fin N × ι) ι ℂ :=
  Matrix.of fun p j => if p.2 = j then v p.1 else 0

theorem vcol_conjTranspose_mul {v : Fin N → ℂ} (hv : v ⬝ᵥ star v = 1) :
    (vcol ι v)ᴴ * vcol ι v = 1 := by
  ext j j'
  simp only [vcol, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
  have e : ∀ i b, star (if b = j then v i else 0) * (if b = j' then v i else 0) =
      if b = j then (if j = j' then star (v i) * v i else 0) else 0 := fun i b => by
    by_cases h1 : b = j <;> by_cases h2 : b = j' <;> simp_all
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : j = j'
  · subst h
    simp only [ite_true, Matrix.one_apply_eq]
    rw [← hv, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · simp [h, Matrix.one_apply_ne h]

theorem vcol_mul {μ : Type*} (v : Fin N → ℂ) (M : Matrix ι μ ℂ) :
    vcol ι v * M = Matrix.of fun p b => v p.1 * M p.2 b := by
  ext p b
  simp only [vcol, Matrix.mul_apply, of_apply]
  have e : ∀ m, (if p.2 = m then v p.1 else 0) * M m b = if p.2 = m then v p.1 * M p.2 b
      else 0 := fun m => by split_ifs with h <;> simp [h]
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem vcol_mul_mul_conjTranspose (v : Fin N → ℂ) (M : Matrix ι ι ℂ) :
    vcol ι v * M * (vcol ι v)ᴴ = rankOne v ⊗ₖ M := by
  rw [vcol_mul]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [vcol, Matrix.mul_apply, conjTranspose_apply, of_apply, kroneckerMap_apply,
    rankOne_apply]
  have e : ∀ b, v i * M j b * star (if j' = b then v i' else 0) =
      if j' = b then v i * M j j' * star (v i') else 0 := fun b => by
    split_ifs with h <;> simp [h]
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The block row `(B₁, …, B_N)`. -/
def bRow (B : Fin N → Matrix κ ι ℂ) : Matrix κ (Fin N × ι) ℂ := Matrix.of fun a p => B p.1 a p.2

omit [Fintype κ] in
theorem bRow_mul_vcol (B : Fin N → Matrix κ ι ℂ) (v : Fin N → ℂ) :
    bRow B * vcol ι v = ∑ i, v i • B i := by
  ext a j
  simp only [bRow, vcol, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp [mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem mul_bRow (q : Matrix κ κ ℂ) (B : Fin N → Matrix κ ι ℂ) :
    q * bRow B = bRow fun i => q * B i := by
  ext a p
  simp [bRow, Matrix.mul_apply]

omit [Fintype ι] in
theorem continuous_vcol {Z : Type*} [TopologicalSpace Z] {v : Z → Fin N → ℂ}
    (hv : Continuous v) : Continuous fun z => vcol ι (v z) := by
  refine continuous_pi fun p => continuous_pi fun j => ?_
  simp only [vcol, of_apply]
  split_ifs
  · exact (continuous_apply p.1).comp hv
  · exact continuous_const

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem continuous_bRow {Z : Type*} [TopologicalSpace Z] {B : Fin N → Z → Matrix κ ι ℂ}
    (hB : ∀ i, Continuous (B i)) : Continuous fun z => bRow (fun i => B i z) :=
  continuous_pi fun a => continuous_pi fun p =>
    (continuous_apply p.2).comp ((continuous_apply a).comp (hB p.1))

end Column

variable {X : Type} [TopologicalSpace X] {N : ℕ}

namespace Proj

variable {P : Proj X N}

/-- The circle acts on the sphere bundle by rotating the fibres. -/
def sphRot (P : Proj X N) (c : Circle) (s : P.sphereBundle) : P.sphereBundle :=
  ⟨(s.1.1, (c : ℂ) • s.1.2), by
    change P s.1.1 *ᵥ WithLp.ofLp ((c : ℂ) • s.1.2) = WithLp.ofLp ((c : ℂ) • s.1.2)
    rw [WithLp.ofLp_smul, mulVec_smul, s.2.1], by
    change ‖(c : ℂ) • s.1.2‖ = 1
    rw [norm_smul, Circle.norm_coe, one_mul, s.2.2]⟩

@[simp]
theorem sphRot_fst (c : Circle) (s : P.sphereBundle) : (P.sphRot c s).1.1 = s.1.1 := rfl

theorem sphVec_sphRot (c : Circle) (s : P.sphereBundle) :
    sphVec (P.sphRot c s) = (c : ℂ) • sphVec s := rfl

theorem continuous_sphRot : Continuous fun r : Circle × P.sphereBundle => P.sphRot r.1 r.2 := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

theorem exists_sphRot (hP : P.IsLine) {s s' : P.sphereBundle} (h : s.1.1 = s'.1.1) :
    ∃ c : Circle, s' = P.sphRot c s := by
  obtain ⟨c, hc, hv⟩ := exists_phase hP h
  have hn : ‖c‖ = 1 := by
    have h1 : ((Complex.normSq c : ℝ) : ℂ) = 1 := by
      rw [← Complex.mul_conj]; exact hc
    have h2 : ‖c‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast h1
    nlinarith [norm_nonneg c]
  refine ⟨⟨c, by simpa [Submonoid.unitSphere] using hn⟩, Subtype.ext (Prod.ext h.symm ?_)⟩
  change s'.1.2 = c • s.1.2
  exact WithLp.ofLp_injective 2 (by rw [WithLp.ofLp_smul]; exact hv)

end Proj

variable {P : Proj X N}

/-- The clutching data `(1, P, v)` of the Thom class of a line bundle. -/
def thomSIso (hP : P.IsLine) : SIso P (Fin 1) (Fin N) where
  p := 1
  q := P.toFun
  U := ⟨fun s => unitCol (Proj.sphVec s), continuous_pi fun i => continuous_pi fun _ =>
    (continuous_apply i).comp Proj.continuous_sphVec⟩
  p_mul_self _ := Matrix.mul_one 1
  p_conjTranspose _ := conjTranspose_one
  q_mul_self := P.mul_self
  q_conjTranspose := P.conjTranspose_eq
  U_left s := conjTranspose_unitCol_mul (Proj.sphVec_dotProduct s)
  U_right s := (unitCol_mul_conjTranspose _).trans (Proj.rankOne_sphVec hP s)

/-- **The Thom class** `λ_V ∈ K(D(V), S(V))` of a line bundle: the difference element
`(1, V, v)` with the tautological section `v` over `S(V)`. -/
def thomClass (hP : P.IsLine) : KRel P.discBundle P.discRel := (thomSIso hP).cls

/-- The Thom homomorphism `a ↦ π^* a · λ_V`. -/
def thomHom (hP : P.IsLine) : K X →+ KRel P.discBundle P.discRel :=
  ((smulAddHom (K P.discBundle) (KRel P.discBundle P.discRel)).flip (thomClass hP)).comp
    (pull P.discProj).toAddMonoidHom

theorem thomHom_apply (hP : P.IsLine) (a : K X) :
    thomHom hP a = pull P.discProj a • thomClass hP := rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The clutching data `(R, V ⊗ R, v ⊗ R)` of a projection family `R` on `X`. -/
def projThomSIso (hP : P.IsLine) (R : C(X, Matrix ι ι ℂ)) (hR : ∀ x, R x * R x = R x)
    (hRsa : ∀ x, (R x)ᴴ = R x) : SIso P ι (Fin N × ι) where
  p := R
  q := ⟨fun x => P x ⊗ₖ R x, MvNEquiv.continuous_kronecker P.toFun.continuous R.continuous⟩
  U := ⟨fun s => vcol ι (Proj.sphVec s) * R s.1.1,
    (continuous_vcol Proj.continuous_sphVec).matrix_mul
      (R.continuous.comp P.sphereProj.continuous)⟩
  p_mul_self := hR
  p_conjTranspose := hRsa
  q_mul_self x := by
    change (P x ⊗ₖ R x) * (P x ⊗ₖ R x) = P x ⊗ₖ R x
    rw [← mul_kronecker_mul, P.mul_self, hR]
  q_conjTranspose x := by
    change (P x ⊗ₖ R x)ᴴ = P x ⊗ₖ R x
    rw [conjTranspose_kronecker, P.conjTranspose_eq, hRsa]
  U_left s := by
    change (vcol ι (Proj.sphVec s) * R s.1.1)ᴴ * (vcol ι (Proj.sphVec s) * R s.1.1) = R s.1.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (vcol ι _)ᴴ,
      vcol_conjTranspose_mul (Proj.sphVec_dotProduct s), Matrix.one_mul, hRsa, hR]
  U_right s := by
    change (vcol ι (Proj.sphVec s) * R s.1.1) * (vcol ι (Proj.sphVec s) * R s.1.1)ᴴ =
      P s.1.1 ⊗ₖ R s.1.1
    rw [conjTranspose_mul, hRsa, Matrix.mul_assoc, ← Matrix.mul_assoc (R s.1.1), hR,
      ← Matrix.mul_assoc, vcol_mul_mul_conjTranspose, Proj.rankOne_sphVec hP]

/-- The clutching data `(R, V ⊗ R, v ⊗ R)` has the class `π^*[R] · λ_V`. -/
theorem cls_projThomSIso (hP : P.IsLine) (R : C(X, Matrix ι ι ℂ)) (hR : ∀ x, R x * R x = R x)
    (hRsa : ∀ x, (R x)ᴴ = R x) :
    (projThomSIso hP R hR hRsa).cls =
      thomHom hP (Proj.ofReindex (Fintype.equivFin ι) R R.continuous hR hRsa).toK := by
  rw [thomHom_apply, pull_toK, thomClass, SIso.cls, SIso.cls, KRel.toK_smul_cls]
  symm
  refine Triple.cls_eq_of_iso (Triple.iso_of_reindex_eq
    ((Equiv.prodUnique _ _).trans (Fintype.equivFin ι).symm)
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin ι).symm))
    (Triple.ext (fun d => ?_) (fun d => ?_) fun a => ?_))
  · ext j j'
    simp [Triple.reindex, Triple.ofProj, SIso.toTriple, projThomSIso, thomSIso, Triple.prod,
      Proj.ofReindex, Proj.comp]
  · ext ⟨i, j⟩ ⟨i', j'⟩
    simp [Triple.reindex, Triple.ofProj, SIso.toTriple, projThomSIso, thomSIso, Triple.prod,
      Proj.ofReindex, Proj.comp, mul_comm]
  · ext ⟨i, j⟩ j'
    simp [Triple.reindex, Triple.ofProj, SIso.toTriple, projThomSIso, thomSIso, Triple.prod,
      Proj.ofReindex, Proj.comp, vcol_mul, unitCol, mul_comm]
    exact Or.inl rfl

/-- The clutching data `(1, (V ⊗ R) ⊕ (1 - R), (v ⊗ R) ⊕ (1 - R))` of a projection family `R`. -/
def thetaSIso (hP : P.IsLine) (R : C(X, Matrix ι ι ℂ)) (hR : ∀ x, R x * R x = R x)
    (hRsa : ∀ x, (R x)ᴴ = R x) : SIso P ι ((Fin N × ι) ⊕ ι) where
  p := 1
  q := ⟨fun x => fromBlocks (P x ⊗ₖ R x) 0 0 (1 - R x), Continuous.matrix_fromBlocks
    (MvNEquiv.continuous_kronecker P.toFun.continuous R.continuous) continuous_const
    continuous_const (continuous_const.sub R.continuous)⟩
  U := ⟨fun s => fromRows (vcol ι (Proj.sphVec s) * R s.1.1) (1 - R s.1.1),
    continuous_fromRows ((continuous_vcol Proj.continuous_sphVec).matrix_mul
      (R.continuous.comp P.sphereProj.continuous))
      (continuous_const.sub (R.continuous.comp P.sphereProj.continuous))⟩
  p_mul_self _ := Matrix.mul_one 1
  p_conjTranspose _ := conjTranspose_one
  q_mul_self x := by
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, ← mul_kronecker_mul, P.mul_self, hR,
      one_sub_mul_one_sub_of_idem (hR x)]
    simp
  q_conjTranspose x := by
    change (fromBlocks _ _ _ _)ᴴ = fromBlocks _ _ _ _
    rw [fromBlocks_conjTranspose, conjTranspose_kronecker, P.conjTranspose_eq, hRsa,
      conjTranspose_sub, conjTranspose_one, hRsa]
    simp
  U_left s := by
    change (fromRows _ _)ᴴ * fromRows _ _ = 1
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_mul, hRsa, Matrix.mul_assoc, ← Matrix.mul_assoc (vcol ι _)ᴴ,
      vcol_conjTranspose_mul (Proj.sphVec_dotProduct s), Matrix.one_mul, hR, conjTranspose_sub,
      conjTranspose_one, hRsa, one_sub_mul_one_sub_of_idem (hR _)]
    abel
  U_right s := by
    change fromRows _ _ * (fromRows _ _)ᴴ = fromBlocks _ _ _ _
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
    congr 1
    · rw [conjTranspose_mul, hRsa, Matrix.mul_assoc, ← Matrix.mul_assoc (R s.1.1), hR,
        ← Matrix.mul_assoc, vcol_mul_mul_conjTranspose, Proj.rankOne_sphVec hP]
    · rw [conjTranspose_sub, conjTranspose_one, hRsa, Matrix.mul_assoc,
        mul_one_sub_self (hR _), Matrix.mul_zero]
    · rw [conjTranspose_mul, hRsa, ← Matrix.mul_assoc, one_sub_self_mul (hR _),
        Matrix.zero_mul]
    · rw [conjTranspose_sub, conjTranspose_one, hRsa, one_sub_mul_one_sub_of_idem (hR _)]

/-- The clutching data `(1, (V ⊗ R) ⊕ (1 - R), (v ⊗ R) ⊕ (1 - R))` has the class `π^*[R] · λ_V`. -/
theorem cls_thetaSIso (hP : P.IsLine) (R : C(X, Matrix ι ι ℂ)) (hR : ∀ x, R x * R x = R x)
    (hRsa : ∀ x, (R x)ᴴ = R x) :
    (thetaSIso hP R hR hRsa).cls =
      thomHom hP (Proj.ofReindex (Fintype.equivFin ι) R R.continuous hR hRsa).toK := by
  set R' : C(X, Matrix ι ι ℂ) := ⟨fun x => 1 - R x, continuous_const.sub R.continuous⟩
  have hR' : ∀ x, R' x * R' x = R' x := fun x => one_sub_mul_one_sub_of_idem (hR x)
  have hR'sa : ∀ x, (R' x)ᴴ = R' x := fun x => by
    change (1 - R x)ᴴ = 1 - R x
    rw [conjTranspose_sub, conjTranspose_one, hRsa]
  have e := SIso.cls_sum (projThomSIso hP R hR hRsa) (SIso.ofProj (P := P) R' hR' hR'sa)
  rw [SIso.cls_ofProj hP, add_zero, cls_projThomSIso] at e
  rw [← e]
  refine SIso.cls_eq_of_iso _ _ ⟨fun x => fromRows (R x) (1 - R x),
    continuous_fromRows R.continuous (continuous_const.sub R.continuous)⟩
    (thetaSIso hP R hR hRsa).q (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (fun σ => ?_)
  · change (fromRows (R x) (1 - R x))ᴴ * fromRows (R x) (1 - R x) = 1
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, hRsa, hR,
      conjTranspose_sub, conjTranspose_one, hRsa, one_sub_mul_one_sub_of_idem (hR _)]
    abel
  · change fromRows (R x) (1 - R x) * (fromRows (R x) (1 - R x))ᴴ = fromBlocks (R x) 0 0 (1 - R x)
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols, hRsa,
      conjTranspose_sub, conjTranspose_one, hRsa, hR, mul_one_sub_self (hR _),
      one_sub_self_mul (hR _), one_sub_mul_one_sub_of_idem (hR _)]
  · rw [(thetaSIso hP R hR hRsa).q_conjTranspose, (thetaSIso hP R hR hRsa).q_mul_self]
  · rw [(thetaSIso hP R hR hRsa).q_conjTranspose, (thetaSIso hP R hR hRsa).q_mul_self]; rfl
  · rw [(thetaSIso hP R hR hRsa).q_mul_U]
    change fromBlocks (vcol ι (Proj.sphVec σ) * R σ.1.1) 0 0 (1 - R σ.1.1) *
      fromRows (R σ.1.1) (1 - R σ.1.1) = fromRows (vcol ι (Proj.sphVec σ) * R σ.1.1) (1 - R σ.1.1)
    rw [fromBlocks_mul_fromRows, Matrix.mul_assoc, hR, one_sub_mul_one_sub_of_idem (hR _)]
    simp

namespace SMap

variable [CompactSpace X] [T2Space X]

/-- Injective clutching data factoring as `W(x, v) = Y(x) Θ(x, v)` through the clutching function
`Θ = (v ⊗ R) ⊕ (1 - R)` has the class `π^*[R] · λ_V`. -/
theorem cls_eq_thetaSIso (hP : P.IsLine) (R : C(X, Matrix ι ι ℂ)) (hR : ∀ x, R x * R x = R x)
    (hRsa : ∀ x, (R x)ᴴ = R x) (A : SMap P ι κ) (Y : C(X, Matrix κ ((Fin N × ι) ⊕ ι) ℂ))
    (hY : ∀ x, A.q x * Y x = Y x) (hW : ∀ s, A.W s = Y s.1.1 * (thetaSIso hP R hR hRsa).U s) :
    A.cls = (thetaSIso hP R hR hRsa).cls := by
  set L := thetaSIso hP R hR hRsa with hL
  set E := L.q with hEdef
  have hΘ1 : ∀ s, (L.U s)ᴴ * L.U s = 1 := L.U_left
  have hΘ2 : ∀ s, L.U s * (L.U s)ᴴ = E s.1.1 := L.U_right
  have hEΘ : ∀ s, E s.1.1 * L.U s = L.U s := L.q_mul_U
  have hE : ∀ x, E x * E x = E x := L.q_mul_self
  have hEsa : ∀ x, (E x)ᴴ = E x := L.q_conjTranspose
  -- `Y` is injective on the range of `E`
  have hinj : ∀ x w, Y x *ᵥ (E x *ᵥ w) = 0 → E x *ᵥ w = 0 := by
    intro x w h
    obtain ⟨s, rfl⟩ := Proj.exists_sphere_mk hP x
    have e : E s.1.1 *ᵥ w = L.U s *ᵥ ((L.U s)ᴴ *ᵥ w) := by rw [mulVec_mulVec, hΘ2]
    rw [e] at h ⊢
    rw [mulVec_mulVec, ← hW] at h
    rw [isUnit_gram_iff.1 (A.isUnit s) _ h, mulVec_zero]
  set Y' : C(X, Matrix (κ ⊕ ((Fin N × ι) ⊕ ι)) ((Fin N × ι) ⊕ ι) ℂ) :=
    ⟨fun x => fromRows (Y x * E x) (1 - E x), continuous_fromRows
      (Y.continuous.matrix_mul E.continuous) (continuous_const.sub E.continuous)⟩ with hY'def
  have hY' : ∀ x, IsUnit ((Y' x)ᴴ * Y' x) := by
    intro x
    rw [isUnit_gram_iff]
    intro w hw
    change fromRows (Y x * E x) (1 - E x) *ᵥ w = 0 at hw
    rw [fromRows_mulVec] at hw
    have h1 : (Y x * E x) *ᵥ w = 0 := funext fun i => congrFun hw (Sum.inl i)
    have h2 : (1 - E x) *ᵥ w = 0 := funext fun i => congrFun hw (Sum.inr i)
    have hw' : w = E x *ᵥ w := by
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at h2; exact h2
    rw [hw']
    rw [← mulVec_mulVec] at h1
    exact hinj x w h1
  have hcomm : ∀ x, Commute ((Y' x)ᴴ * Y' x) (E x) := by
    intro x
    have e : (Y' x)ᴴ * Y' x = E x * ((Y x)ᴴ * Y x * E x) + (1 - E x) := by
      change (fromRows _ _)ᴴ * fromRows _ _ = _
      rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
        conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hEsa,
        one_sub_mul_one_sub_of_idem (hE x)]
      simp only [Matrix.mul_assoc]
    rw [e]
    change _ * _ = _ * _
    rw [Matrix.add_mul, Matrix.mul_add, one_sub_self_mul (hE x), mul_one_sub_self (hE x),
      Matrix.mul_assoc, Matrix.mul_assoc, hE, ← Matrix.mul_assoc (E x) (E x), hE]
  have hY'E : ∀ x, Y' x * E x = fromRows (Y x * E x) 0 := fun x => by
    change fromRows _ _ * _ = _
    rw [fromRows_mul, Matrix.mul_assoc, hE, one_sub_self_mul (hE x)]
  have hY'Θ : ∀ s, Y' s.1.1 * L.U s = fromRows (A.W s) 0 := fun s => by
    rw [← hEΘ, ← Matrix.mul_assoc, hY'E, fromRows_mul, Matrix.zero_mul, Matrix.mul_assoc, hEΘ,
      hW]
  have hq'Y' : ∀ x, (A.pad ((Fin N × ι) ⊕ ι)).q x * (Y' x * E x) = Y' x * E x := fun x => by
    rw [hY'E]
    change fromBlocks _ _ _ _ * fromRows _ _ = _
    rw [fromBlocks_mul_fromRows, ← Matrix.mul_assoc, hY]
    simp
  have hq'V : ∀ x, (A.pad ((Fin N × ι) ⊕ ι)).q x * (polarPart (Y' x) * E x) =
      polarPart (Y' x) * E x :=
    fun x => mul_polarPart_mul (hcomm x) (hq'Y' x)
  have hVΘ : ∀ s, polarPart (Y' s.1.1) * E s.1.1 * L.U s = polarPart (Y' s.1.1) * L.U s :=
    fun s => by rw [Matrix.mul_assoc, hEΘ]
  have hiso : ∀ s, (polarPart (Y' s.1.1) * L.U s)ᴴ * (polarPart (Y' s.1.1) * L.U s) = 1 :=
    fun s => by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (polarPart _)ᴴ,
        polarPart_left (hY' _), Matrix.one_mul, hΘ1]
  have hcPY : Continuous fun x => polarPart (Y' x) := continuous_polarPart Y'.continuous hY'
  -- the polar part of the padded clutching function
  let B : SMap P ι (κ ⊕ ((Fin N × ι) ⊕ ι)) :=
    { q := (A.pad ((Fin N × ι) ⊕ ι)).q
      W := ⟨fun s => polarPart (Y' s.1.1) * L.U s,
        (hcPY.comp P.sphereProj.continuous).matrix_mul L.U.continuous⟩
      q_mul_self := (A.pad ((Fin N × ι) ⊕ ι)).q_mul_self
      q_conjTranspose := (A.pad ((Fin N × ι) ⊕ ι)).q_conjTranspose
      q_mul_W := fun s => by
        change _ * (polarPart (Y' s.1.1) * L.U s) = polarPart (Y' s.1.1) * L.U s
        rw [← hVΘ, ← Matrix.mul_assoc, hq'V]
      isUnit := fun s => by
        change IsUnit ((polarPart (Y' s.1.1) * L.U s)ᴴ * (polarPart (Y' s.1.1) * L.U s))
        rw [hiso]; exact isUnit_one
      trace_q := (A.pad ((Fin N × ι) ⊕ ι)).trace_q }
  have e1 : (A.pad ((Fin N × ι) ⊕ ι)).cls = B.cls := by
    refine cls_eq_of_segment hP (A.pad ((Fin N × ι) ⊕ ι)) B (fun _ => rfl) fun t ht₀ ht₁ s => ?_
    have e : ((1 - t : ℝ) : ℂ) • (A.pad ((Fin N × ι) ⊕ ι)).W s + (t : ℂ) • B.W s =
        (((1 - t : ℝ) : ℂ) • Y' s.1.1 + (t : ℂ) • polarPart (Y' s.1.1)) * L.U s := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hY'Θ]; rfl
    rw [e]
    exact isUnit_gram_mul (isUnit_segment_polarPart (hY' _) ht₀ ht₁)
      (by rw [hΘ1]; exact isUnit_one)
  -- the constant part
  set V : C(X, Matrix (κ ⊕ ((Fin N × ι) ⊕ ι)) ((Fin N × ι) ⊕ ι) ℂ) :=
    ⟨fun x => polarPart (Y' x) * E x, hcPY.matrix_mul E.continuous⟩ with hVdef
  have hVV : ∀ x, (V x)ᴴ * V x = E x := fun x => by
    change (polarPart (Y' x) * E x)ᴴ * (polarPart (Y' x) * E x) = E x
    rw [conjTranspose_mul, hEsa, Matrix.mul_assoc, ← Matrix.mul_assoc (polarPart _)ᴴ,
      polarPart_left (hY' _), Matrix.one_mul, hE]
  have htr : ∀ x, ((A.pad ((Fin N × ι) ⊕ ι)).q x).trace = (E x).trace := fun x => by
    obtain ⟨s, rfl⟩ := Proj.exists_sphere_mk hP x
    rw [(A.pad ((Fin N × ι) ⊕ ι)).trace_q, ← hΘ2, trace_mul_comm, hΘ1, trace_one]
  let M : SIso P ((Fin N × ι) ⊕ ι) (κ ⊕ ((Fin N × ι) ⊕ ι)) :=
    { p := E
      q := (A.pad ((Fin N × ι) ⊕ ι)).q
      U := V.comp P.sphereProj
      p_mul_self := hE
      p_conjTranspose := hEsa
      q_mul_self := (A.pad ((Fin N × ι) ⊕ ι)).q_mul_self
      q_conjTranspose := (A.pad ((Fin N × ι) ⊕ ι)).q_conjTranspose
      U_left := fun s => hVV s.1.1
      U_right := fun s => mul_conjTranspose_eq_of_trace (hE _)
        ((A.pad ((Fin N × ι) ⊕ ι)).q_mul_self _)
        ((A.pad ((Fin N × ι) ⊕ ι)).q_conjTranspose _) (hVV _) (hq'V _) (htr _) }
  have hM : M.cls = 0 := SIso.cls_eq_zero_of_const hP M V fun _ => rfl
  have e2 : B.cls = (L.comp M fun _ => rfl).cls := by
    refine SIso.cls_congr _ _ (fun _ => rfl) (fun _ => rfl) fun s => ?_
    change polarPart (polarPart (Y' s.1.1) * L.U s) = polarPart (Y' s.1.1) * E s.1.1 * L.U s
    rw [polarPart_of_isometry (hiso s), hVΘ]
  rw [cls_pad_eq A ((Fin N × ι) ⊕ ι), e1, e2, SIso.cls_comp hP, hM, add_zero]

/-- **Linear clutching functions** (Atiyah–Bott). Injective clutching data whose clutching
function `W(x, v) = A(x) + Σᵢ vᵢ Bᵢ(x)` is linear in the unit vector `v` of the fibre has a class
of the form `π^* a · λ_V`. -/
theorem cls_mem_range_of_linear (hP : P.IsLine) (A : SMap P ι κ) (A0 : C(X, Matrix κ ι ℂ))
    (B : Fin N → C(X, Matrix κ ι ℂ))
    (hW : ∀ s, A.W s = A0 s.1.1 + ∑ i, Proj.sphVec s i • B i s.1.1) :
    A.cls ∈ (thomHom hP).range := by
  -- replace `A0`, `B` by their images under `q`
  set A0' : C(X, Matrix κ ι ℂ) := ⟨fun x => A.q x * A0 x, A.q.continuous.matrix_mul
    A0.continuous⟩ with hA0'
  set B' : Fin N → C(X, Matrix κ ι ℂ) := fun i => ⟨fun x => A.q x * B i x,
    A.q.continuous.matrix_mul (B i).continuous⟩ with hB'
  have hqA0 : ∀ x, A.q x * A0' x = A0' x := fun x => by
    change A.q x * (A.q x * A0 x) = A.q x * A0 x
    rw [← Matrix.mul_assoc, A.q_mul_self]
  have hqB : ∀ i x, A.q x * B' i x = B' i x := fun i x => by
    change A.q x * (A.q x * B i x) = A.q x * B i x
    rw [← Matrix.mul_assoc, A.q_mul_self]
  have hsph : Continuous fun s : P.sphereBundle => s.1.1 := P.sphereProj.continuous
  set Bv : C(P.sphereBundle, Matrix κ ι ℂ) := ⟨fun s => ∑ i, Proj.sphVec s i • B' i s.1.1,
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp Proj.continuous_sphVec).smul
      ((B' i).continuous.comp hsph)⟩ with hBv
  have hW' : ∀ s, A.W s = A0' s.1.1 + Bv s := fun s => by
    rw [← A.q_mul_W s, hW, Matrix.mul_add, Matrix.mul_sum]
    simp only [Matrix.mul_smul]
    rfl
  have hqBv : ∀ s, A.q s.1.1 * Bv s = Bv s := fun s => by
    change A.q s.1.1 * ∑ i, Proj.sphVec s i • B' i s.1.1 = ∑ i, Proj.sphVec s i • B' i s.1.1
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul, hqB]
  have hBvrot : ∀ (c : Circle) s, Bv (P.sphRot c s) = (c : ℂ) • Bv s := fun c s => by
    change ∑ i, Proj.sphVec (P.sphRot c s) i • B' i s.1.1 =
      (c : ℂ) • ∑ i, Proj.sphVec s i • B' i s.1.1
    rw [Proj.sphVec_sphRot, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  have hWrot : ∀ (c : Circle) s, A.W (P.sphRot c s) = A0' s.1.1 + (c : ℂ) • Bv s :=
    fun c s => by rw [hW', hBvrot]; rfl
  -- the pencil read through the polar part
  set U : C(P.sphereBundle, Matrix κ ι ℂ) := A.toSIso.U with hU
  have hUU : ∀ s, (U s)ᴴ * U s = 1 := A.toSIso.U_left
  have hUq : ∀ s, U s * (U s)ᴴ = A.q s.1.1 := A.toSIso.U_right
  have hqU : ∀ s, A.q s.1.1 * U s = U s := A.toSIso.q_mul_U
  set a : C(P.sphereBundle, Matrix ι ι ℂ) := ⟨fun s => (U s)ᴴ * Bv s,
    U.continuous.matrix_conjTranspose.matrix_mul Bv.continuous⟩ with ha
  set b : C(P.sphereBundle, Matrix ι ι ℂ) := ⟨fun s => (U s)ᴴ * A0' s.1.1,
    U.continuous.matrix_conjTranspose.matrix_mul (A0'.continuous.comp hsph)⟩ with hb
  have hpen : ∀ s (z : ℂ), z • a s + b s = (U s)ᴴ * (A0' s.1.1 + z • Bv s) := fun s z => by
    change z • ((U s)ᴴ * Bv s) + (U s)ᴴ * A0' s.1.1 = _
    rw [Matrix.mul_add, Matrix.mul_smul, add_comm]
  have hdetU : ∀ s (M : Matrix κ ι ℂ), A.q s.1.1 * M = M → IsUnit (Mᴴ * M) →
      ((U s)ᴴ * M).det ≠ 0 := by
    intro s M hM hMu h0
    obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hw (isUnit_gram_iff.1 hMu w ?_)
    have e : M *ᵥ w = U s *ᵥ (((U s)ᴴ * M) *ᵥ w) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hUq, hM]
    rw [e, hMw, mulVec_zero]
  have hdet : ∀ s (z : Circle), ((z : ℂ) • a s + b s).det ≠ 0 := fun s z => by
    rw [hpen, ← hWrot]
    exact hdetU s _ (A.q_mul_W (P.sphRot z s)) (A.isUnit _)
  -- the Riesz projection descends to `X`
  obtain ⟨r₁, r₂, h₀, h₁, h₂, hann⟩ := exists_pencil_annulus a b hdet
  set Qs := rieszIdem a b hdet with hQs
  have hφQ : ∀ s, matToEnd ι (Qs s) = rieszProj (matToEnd ι (a s)) (matToEnd ι (b s)) 1 :=
    matToEnd_rieszIdem a b hdet
  have hunit : ∀ s (z : ℂ), ‖z‖ = 1 → IsUnit (z • matToEnd ι (a s) + matToEnd ι (b s)) :=
    fun s z hz => by
      rw [← matToEnd_pencil]
      exact isUnit_matToEnd (hdet s ⟨z, by simpa [Submonoid.unitSphere] using hz⟩)
  have hrot : ∀ (c : Circle) s, Qs (P.sphRot c s) = Qs s := by
    intro c s
    set g := (U (P.sphRot c s))ᴴ * U s with hg
    have hg1 : g * ((U s)ᴴ * U (P.sphRot c s)) = 1 := by
      rw [hg, Matrix.mul_assoc, ← Matrix.mul_assoc (U s), hUq,
        show A.q s.1.1 * U (P.sphRot c s) = U (P.sphRot c s) from hqU (P.sphRot c s)]
      exact hUU _
    have hgu : IsUnit g := ⟨⟨g, _, hg1, mul_eq_one_comm.mp hg1⟩, rfl⟩
    have ha' : a (P.sphRot c s) = (c : ℂ) • (g * a s) := by
      change (U (P.sphRot c s))ᴴ * Bv (P.sphRot c s) =
        (c : ℂ) • ((U (P.sphRot c s))ᴴ * U s * ((U s)ᴴ * Bv s))
      rw [hBvrot, Matrix.mul_assoc, ← Matrix.mul_assoc (U s), hUq, hqBv, Matrix.mul_smul]
    have hb' : b (P.sphRot c s) = g * b s := by
      change (U (P.sphRot c s))ᴴ * A0' s.1.1 =
        (U (P.sphRot c s))ᴴ * U s * ((U s)ᴴ * A0' s.1.1)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U s), hUq, hqA0]
    refine (matToEnd ι).injective ?_
    change matToEnd ι (Qs (P.sphRot c s)) = matToEnd ι (Qs s)
    rw [hφQ, hφQ, ha', hb', map_smul, map_mul, map_mul]
    exact rieszProj_rotate (hgu.map _) (Circle.norm_coe c) (hunit s)
  obtain ⟨Q, hQ⟩ := Proj.exists_sphere_descend hP Qs.toFun fun s s' h => by
    obtain ⟨c, rfl⟩ := Proj.exists_sphRot hP h
    exact (hrot c s).symm
  have hQQ : ∀ x, Q x * Q x = Q x := fun x => by
    obtain ⟨s, rfl⟩ := Proj.exists_sphere_mk hP x
    rw [hQ]
    exact Qs.mul_self s
  have hφQ' : ∀ s, matToEnd ι (Q s.1.1) =
      rieszProj (matToEnd ι (a s)) (matToEnd ι (b s)) 1 := fun s => by rw [hQ]; exact hφQ s
  -- the splitting homotopy `(B v + t A) Q + (t B v + A) (1 - Q)`
  have hQs : Continuous fun s : P.sphereBundle => Q s.1.1 := Q.continuous.comp hsph
  have hA0s : Continuous fun s : P.sphereBundle => A0' s.1.1 := A0'.continuous.comp hsph
  set H : C(unitInterval × P.sphereBundle, Matrix κ ι ℂ) :=
    ⟨fun r => (Bv r.2 + ((r.1 : ℝ) : ℂ) • A0' r.2.1.1) * Q r.2.1.1 +
      (((r.1 : ℝ) : ℂ) • Bv r.2 + A0' r.2.1.1) * (1 - Q r.2.1.1), by
      have h1 : Continuous fun r : unitInterval × P.sphereBundle => ((r.1 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous fun r : unitInterval × P.sphereBundle => Bv r.2 :=
        Bv.continuous.comp continuous_snd
      have h3 : Continuous fun r : unitInterval × P.sphereBundle => A0' r.2.1.1 :=
        hA0s.comp continuous_snd
      have h4 : Continuous fun r : unitInterval × P.sphereBundle => Q r.2.1.1 :=
        hQs.comp continuous_snd
      exact ((h2.add (h1.smul h3)).matrix_mul h4).add
        (((h1.smul h2).add h3).matrix_mul (continuous_const.sub h4))⟩ with hH
  have hHu : ∀ t s, IsUnit ((H (t, s))ᴴ * H (t, s)) := by
    intro t s
    rw [isUnit_gram_iff]
    intro w hw
    have e : (U s)ᴴ * H (t, s) = ((1 : ℂ) • a s + ((t : ℝ) : ℂ) • b s) * Q s.1.1 +
        ((((t : ℝ) : ℂ) * 1) • a s + b s) * (1 - Q s.1.1) := by
      change (U s)ᴴ * ((Bv s + ((t : ℝ) : ℂ) • A0' s.1.1) * Q s.1.1 +
        (((t : ℝ) : ℂ) • Bv s + A0' s.1.1) * (1 - Q s.1.1)) =
        ((1 : ℂ) • ((U s)ᴴ * Bv s) + ((t : ℝ) : ℂ) • ((U s)ᴴ * A0' s.1.1)) * Q s.1.1 +
        ((((t : ℝ) : ℂ) * 1) • ((U s)ᴴ * Bv s) + (U s)ᴴ * A0' s.1.1) * (1 - Q s.1.1)
      simp only [one_smul, mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
    have hd : ((U s)ᴴ * H (t, s)).det ≠ 0 := by
      refine det_ne_zero_of_matToEnd _ fun u hu => ?_
      have e' : matToEnd ι ((U s)ᴴ * H (t, s)) =
          rieszHomotopy (matToEnd ι (a s)) (matToEnd ι (b s)) ((t : ℝ) : ℂ) 1 := by
        rw [e, rieszHomotopy]
        simp only [map_add, map_mul, map_smul, map_sub, map_one, hφQ']
      rw [e'] at hu
      exact rieszHomotopy_eq_zero (pencilUnitOn_matToEnd hann s) h₀ h₁ h₂ t.2.1 t.2.2
        (by simp) hu
    exact Matrix.eq_zero_of_mulVec_eq_zero hd (by rw [← mulVec_mulVec, hw, mulVec_zero])
  have hH0 : ∀ s, H (0, s) = Bv s * Q s.1.1 + A0' s.1.1 * (1 - Q s.1.1) := fun s => by
    change (Bv s + (((0 : unitInterval) : ℝ) : ℂ) • A0' s.1.1) * Q s.1.1 +
      ((((0 : unitInterval) : ℝ) : ℂ) • Bv s + A0' s.1.1) * (1 - Q s.1.1) = _
    simp
  let A₁ : SMap P ι κ :=
    { q := A.q
      W := ⟨fun s => Bv s * Q s.1.1 + A0' s.1.1 * (1 - Q s.1.1),
        (Bv.continuous.matrix_mul hQs).add (hA0s.matrix_mul (continuous_const.sub hQs))⟩
      q_mul_self := A.q_mul_self
      q_conjTranspose := A.q_conjTranspose
      q_mul_W := fun s => by
        change A.q s.1.1 * (Bv s * Q s.1.1 + A0' s.1.1 * (1 - Q s.1.1)) =
          Bv s * Q s.1.1 + A0' s.1.1 * (1 - Q s.1.1)
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hqBv, hqA0]
      isUnit := fun s => by
        have := hHu 0 s
        rwa [hH0] at this
      trace_q := A.trace_q }
  have e1 : A₁.cls = A.cls := by
    refine cls_eq_of_homotopy hP A₁ A (fun _ => rfl) H hH0 (fun s => ?_) (fun t s => ?_) hHu
    · change (Bv s + (((1 : unitInterval) : ℝ) : ℂ) • A0' s.1.1) * Q s.1.1 +
        ((((1 : unitInterval) : ℝ) : ℂ) • Bv s + A0' s.1.1) * (1 - Q s.1.1) = A.W s
      rw [Set.Icc.coe_one, Complex.ofReal_one, one_smul, one_smul, add_comm (Bv s),
        ← Matrix.mul_add,
        add_sub_cancel, Matrix.mul_one, hW']
    · change A.q s.1.1 * ((Bv s + ((t : ℝ) : ℂ) • A0' s.1.1) * Q s.1.1 +
        (((t : ℝ) : ℂ) • Bv s + A0' s.1.1) * (1 - Q s.1.1)) =
        (Bv s + ((t : ℝ) : ℂ) • A0' s.1.1) * Q s.1.1 +
        (((t : ℝ) : ℂ) • Bv s + A0' s.1.1) * (1 - Q s.1.1)
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_add,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hqBv, hqA0]
  -- orthogonalize `Q`
  set Qf : IdemFamily X ι := ⟨Q, hQQ⟩
  set R : C(X, Matrix ι ι ℂ) := Qf.kaplansky.toFun with hRdef
  have hR : ∀ x, R x * R x = R x := Qf.kaplansky.mul_self
  have hRsa : ∀ x, (R x)ᴴ = R x := Qf.kaplansky_conjTranspose
  have hQR : ∀ x, Q x * R x = R x := fun x => IdemFamily.mul_kapProj (hQQ x)
  have hRQ : ∀ x, R x * Q x = Q x := fun x => IdemFamily.kapProj_mul (hQQ x)
  have hQR' : ∀ x, (1 - Q x) * (1 - R x) = 1 - Q x := fun x => by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQR]
    abel
  have hQR'' : ∀ x, (1 - Q x) * R x = 0 := fun x => by
    rw [Matrix.sub_mul, Matrix.one_mul, hQR, sub_self]
  set τ : C(X, Matrix ι ι ℂ) := ⟨fun x => R x + (1 - Q x),
    R.continuous.add (continuous_const.sub Q.continuous)⟩ with hτdef
  have hτ : ∀ x, IsUnit (τ x) := fun x => by
    have h1 : τ x * (Q x + (1 - R x)) = 1 := by
      change (R x + (1 - Q x)) * (Q x + (1 - R x)) = 1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hRQ, mul_one_sub_self (hR x),
        one_sub_self_mul (hQQ x), hQR']
      abel
    exact ⟨⟨τ x, _, h1, mul_eq_one_comm.mp h1⟩, rfl⟩
  have hττ : ∀ x, IsUnit ((τ x)ᴴ * τ x) := fun x => by
    rw [← Matrix.star_eq_conjTranspose]; exact (hτ x).star.mul (hτ x)
  let A₂ : SMap P ι κ :=
    { q := A.q
      W := ⟨fun s => A₁.W s * τ s.1.1, A₁.W.continuous.matrix_mul (τ.continuous.comp hsph)⟩
      q_mul_self := A.q_mul_self
      q_conjTranspose := A.q_conjTranspose
      q_mul_W := fun s => by
        change A.q s.1.1 * (A₁.W s * τ s.1.1) = A₁.W s * τ s.1.1
        rw [← Matrix.mul_assoc, A₁.q_mul_W]
      isUnit := fun s => isUnit_gram_mul (A₁.isUnit s) (hττ _)
      trace_q := A.trace_q }
  have e2 : A₁.cls = A₂.cls := cls_mul_right hP A₁ A₂ (fun _ => rfl) τ hτ fun _ => rfl
  -- factor through `Θ`
  set Y : C(X, Matrix κ ((Fin N × ι) ⊕ ι) ℂ) :=
    ⟨fun x => fromCols (bRow fun i => B' i x) (A0' x * (1 - Q x)),
      continuous_fromCols (continuous_bRow fun i => (B' i).continuous)
        (A0'.continuous.matrix_mul (continuous_const.sub Q.continuous))⟩ with hYdef
  have hY : ∀ x, A.q x * Y x = Y x := fun x => by
    change A.q x * fromCols _ _ = fromCols _ _
    rw [mul_fromCols, mul_bRow, ← Matrix.mul_assoc, hqA0]
    simp only [hqB]
  have hWY : ∀ s, A₂.W s = Y s.1.1 * (thetaSIso hP R hR hRsa).U s := fun s => by
    change (Bv s * Q s.1.1 + A0' s.1.1 * (1 - Q s.1.1)) * (R s.1.1 + (1 - Q s.1.1)) =
      fromCols (bRow fun i => B' i s.1.1) (A0' s.1.1 * (1 - Q s.1.1)) *
        fromRows (vcol ι (Proj.sphVec s) * R s.1.1) (1 - R s.1.1)
    rw [fromCols_mul_fromRows, ← Matrix.mul_assoc, bRow_mul_vcol, Matrix.mul_assoc (A0' s.1.1),
      hQR', Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc,
      hQR, mul_one_sub_self (hQQ _), Matrix.mul_assoc, Matrix.mul_assoc, hQR'',
      one_sub_mul_one_sub_of_idem (hQQ _)]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    rfl
  rw [← e1, e2, cls_eq_thetaSIso hP R hR hRsa A₂ Y hY hWY, cls_thetaSIso]
  exact ⟨_, rfl⟩

end SMap

end TopComb.KTheory
