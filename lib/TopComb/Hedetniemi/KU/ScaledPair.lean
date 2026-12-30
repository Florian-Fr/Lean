module

public import TopComb.Hedetniemi.KU.Cylinder

/-!
# Scaled pairs of projection-valued maps

A `ScaledPair` is a pair of continuous projection-valued maps `p`, `q` with a partial isometry
`w` between them, scaled by a nonnegative function; where the scale is positive the two bundles
are isomorphic. Products of scaled pairs, their values in complex K-theory, the pairs built from
two line bundles, and the difference class of the tautological line on the disk model of `ℂP¹`.
-/

@[expose] public section

noncomputable section
open scoped unitInterval

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Matrix
open scoped Matrix Kronecker

variable {X : Type} [TopologicalSpace X]

/-- A difference of complex bundles with a scaled partial isometry between them.
The scale may vanish; where it is positive the two bundles are isomorphic. -/
structure ScaledPair (X : Type) [TopologicalSpace X] (ι : Type) [Fintype ι] where
  /-- The first projection-valued map. -/
  p : X → Matrix ι ι ℂ
  /-- The second projection-valued map. -/
  q : X → Matrix ι ι ℂ
  /-- The partial isometry from the first to the second bundle, up to the scale. -/
  w : X → Matrix ι ι ℂ
  /-- The scale. -/
  scale : X → ℝ
  cp : Continuous p
  cq : Continuous q
  cw : Continuous w
  cs : Continuous scale
  hp : ∀ x, p x * p x = p x
  hq : ∀ x, q x * q x = q x
  psa : ∀ x, (p x)ᴴ = p x
  qsa : ∀ x, (q x)ᴴ = q x
  hs : ∀ x, 0 ≤ scale x
  wsp : ∀ x, w x * p x = w x
  qsw : ∀ x, q x * w x = w x
  hleft : ∀ x, (w x)ᴴ * w x = (scale x : ℂ) • p x
  hright : ∀ x, w x * (w x)ᴴ = (scale x : ℂ) • q x

namespace ScaledPair
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (A : ScaledPair X ι) (B : ScaledPair X κ)

/-- The first bundle as a projection-valued map. -/
def pProj : Proj X (Fintype.card ι) := Proj.ofReindex (Fintype.equivFin _) A.p A.cp A.hp A.psa
/-- The second bundle as a projection-valued map. -/
def qProj : Proj X (Fintype.card ι) := Proj.ofReindex (Fintype.equivFin _) A.q A.cq A.hq A.qsa
/-- The K-theory class `[p] - [q]` of a scaled pair. -/
def value : K X := A.pProj.toK - A.qProj.toK

theorem wstar_q (x : X) : (A.w x)ᴴ * A.q x = (A.w x)ᴴ := by
  have h := congrArg Matrix.conjTranspose (A.qsw x)
  simpa only [conjTranspose_mul, A.qsa] using h

theorem p_wstar (x : X) : A.p x * (A.w x)ᴴ = (A.w x)ᴴ := by
  have h := congrArg Matrix.conjTranspose (A.wsp x)
  simpa only [conjTranspose_mul, A.psa] using h

/-- The first projection of the product of two scaled pairs. -/
def prodP (x : X) : Matrix ((ι×κ)⊕(ι×κ)) ((ι×κ)⊕(ι×κ)) ℂ :=
  fromBlocks (A.p x ⊗ₖ B.p x) 0 0 (A.q x ⊗ₖ B.q x)

/-- The second projection of the product of two scaled pairs. -/
def prodQ (x : X) : Matrix ((ι×κ)⊕(ι×κ)) ((ι×κ)⊕(ι×κ)) ℂ :=
  fromBlocks (A.q x ⊗ₖ B.p x) 0 0 (A.p x ⊗ₖ B.q x)

/-- The partial isometry of the product of two scaled pairs. -/
def prodW (x : X) : Matrix ((ι×κ)⊕(ι×κ)) ((ι×κ)⊕(ι×κ)) ℂ :=
  fromBlocks (A.w x ⊗ₖ B.p x) (-(A.q x ⊗ₖ (B.w x)ᴴ))
    (A.p x ⊗ₖ B.w x) ((A.w x)ᴴ ⊗ₖ B.q x)

theorem prodW_left (x : X) :
    (A.prodW B x)ᴴ * A.prodW B x = ((A.scale x + B.scale x : ℝ) : ℂ) • A.prodP B x := by
  rw [prodW, fromBlocks_conjTranspose, fromBlocks_multiply, prodP]
  simp only [conjTranspose_kronecker, conjTranspose_neg, conjTranspose_conjTranspose, A.psa, A.qsa,
      B.psa, B.qsa,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← mul_kronecker_mul,
    A.hp, A.hq, B.hp, B.hq, A.hleft, B.hleft, A.hright, B.hright,
    A.wsp, A.qsw, A.wstar_q, A.p_wstar, B.wsp, B.qsw, B.wstar_q, B.p_wstar]
  rw [smul_kronecker, kronecker_smul, smul_kronecker, kronecker_smul]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks, Complex.ofReal_add, add_comm] <;> ring

theorem prodW_right (x : X) :
    A.prodW B x * (A.prodW B x)ᴴ = ((A.scale x + B.scale x : ℝ) : ℂ) • A.prodQ B x := by
  rw [prodW, fromBlocks_conjTranspose, fromBlocks_multiply, prodQ]
  simp only [conjTranspose_kronecker, conjTranspose_neg, conjTranspose_conjTranspose, A.psa, A.qsa,
      B.psa, B.qsa,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← mul_kronecker_mul,
    A.hp, A.hq, B.hp, B.hq, A.hleft, B.hleft, A.hright, B.hright,
    A.wsp, A.qsw, A.wstar_q, A.p_wstar, B.wsp, B.qsw, B.wstar_q, B.p_wstar]
  rw [smul_kronecker, kronecker_smul, smul_kronecker, kronecker_smul]
  ext i j
  cases i <;> cases j <;> simp [fromBlocks, Complex.ofReal_add, add_comm] <;> ring

/-- The product of two scaled pairs, whose class is the product of the classes. -/
def prod : ScaledPair X ((ι×κ)⊕(ι×κ)) where
  p := A.prodP B
  q := A.prodQ B
  w := A.prodW B
  scale := fun x => A.scale x + B.scale x
  cp := Continuous.matrix_fromBlocks (MvNEquiv.continuous_kronecker A.cp B.cp)
    continuous_const continuous_const (MvNEquiv.continuous_kronecker A.cq B.cq)
  cq := Continuous.matrix_fromBlocks (MvNEquiv.continuous_kronecker A.cq B.cp)
    continuous_const continuous_const (MvNEquiv.continuous_kronecker A.cp B.cq)
  cw := Continuous.matrix_fromBlocks (MvNEquiv.continuous_kronecker A.cw B.cp)
    (MvNEquiv.continuous_kronecker A.cq B.cw.matrix_conjTranspose).neg
    (MvNEquiv.continuous_kronecker A.cp B.cw)
    (MvNEquiv.continuous_kronecker A.cw.matrix_conjTranspose B.cq)
  cs := A.cs.add B.cs
  hp x := by rw [prodP, fromBlocks_multiply]; simp [← mul_kronecker_mul,A.hp,A.hq,B.hp,B.hq]
  hq x := by rw [prodQ, fromBlocks_multiply]; simp [← mul_kronecker_mul,A.hp,A.hq,B.hp,B.hq]
  psa x := by rw [prodP,fromBlocks_conjTranspose]; simp
      [conjTranspose_kronecker,A.psa,A.qsa,B.psa,B.qsa]
  qsa x := by rw [prodQ,fromBlocks_conjTranspose]; simp
      [conjTranspose_kronecker,A.psa,A.qsa,B.psa,B.qsa]
  hs x := add_nonneg (A.hs x) (B.hs x)
  wsp x := by
    rw [prodW,prodP,fromBlocks_multiply]
    simp [← mul_kronecker_mul,A.hp,A.hq,B.hp,B.hq,A.wsp,A.wstar_q,B.wsp,B.wstar_q]
  qsw x := by
    rw [prodW,prodQ,fromBlocks_multiply]
    simp [← mul_kronecker_mul,A.hp,A.hq,B.hp,B.hq,A.qsw,A.p_wstar,B.qsw,B.p_wstar]
  hleft := A.prodW_left B
  hright := A.prodW_right B

theorem prod_value : (A.prod B).value = A.value * B.value := by
  have hP (C : ScaledPair X ι) := Proj.mvnEquiv_ofReindex (Fintype.equivFin _) C.p C.cp C.hp C.psa
  have hQ (C : ScaledPair X ι) := Proj.mvnEquiv_ofReindex (Fintype.equivFin _) C.q C.cq C.hq C.qsa
  have hP' (C : ScaledPair X κ) := Proj.mvnEquiv_ofReindex (Fintype.equivFin _) C.p C.cp C.hp C.psa
  have hQ' (C : ScaledPair X κ) := Proj.mvnEquiv_ofReindex (Fintype.equivFin _) C.q C.cq C.hq C.qsa
  have hp₁ : MvNEquiv A.p A.pProj := hP A
  have hq₁ : MvNEquiv A.q A.qProj := hQ A
  have hp₂ : MvNEquiv B.p B.pProj := hP' B
  have hq₂ : MvNEquiv B.q B.qProj := hQ' B
  have hPP : MvNEquiv (fun x => A.p x ⊗ₖ B.p x) (A.pProj.kron B.pProj) :=
    (hp₁.kronecker hp₂).trans (Proj.mvnEquiv_kronecker _ _)
  have hQQ : MvNEquiv (fun x => A.q x ⊗ₖ B.q x) (A.qProj.kron B.qProj) :=
    (hq₁.kronecker hq₂).trans (Proj.mvnEquiv_kronecker _ _)
  have hQP : MvNEquiv (fun x => A.q x ⊗ₖ B.p x) (A.qProj.kron B.pProj) :=
    (hq₁.kronecker hp₂).trans (Proj.mvnEquiv_kronecker _ _)
  have hPQ : MvNEquiv (fun x => A.p x ⊗ₖ B.q x) (A.pProj.kron B.qProj) :=
    (hp₁.kronecker hq₂).trans (Proj.mvnEquiv_kronecker _ _)
  have hprodP : MvNEquiv (A.prod B).p (A.prod B).pProj := Proj.mvnEquiv_ofReindex _ _ _ _ _
  have hprodQ : MvNEquiv (A.prod B).q (A.prod B).qProj := Proj.mvnEquiv_ofReindex _ _ _ _ _
  have heP : (A.prod B).pProj.toK =
      A.pProj.toK * B.pProj.toK + A.qProj.toK * B.qProj.toK := by
    rw [← Proj.toK_kron, ← Proj.toK_kron, ← Proj.toK_blockSum]
    apply Proj.toK_eq_of_mvnEquiv
    exact hprodP.symm.trans ((hPP.fromBlocks hQQ).trans (Proj.mvnEquiv_fromBlocks _ _))
  have heQ : (A.prod B).qProj.toK =
      A.qProj.toK * B.pProj.toK + A.pProj.toK * B.qProj.toK := by
    rw [← Proj.toK_kron, ← Proj.toK_kron, ← Proj.toK_blockSum]
    apply Proj.toK_eq_of_mvnEquiv
    exact hprodQ.symm.trans ((hQP.fromBlocks hPQ).trans (Proj.mvnEquiv_fromBlocks _ _))
  unfold value
  rw [heP,heQ]
  ring

theorem realNormSq_inv_sqrt (t : ℝ) (ht : 0 < t) :
    star (↑(Real.sqrt t)⁻¹ : ℂ) * (↑(Real.sqrt t)⁻¹ : ℂ) * (t : ℂ) = 1 := by
  have hsq := Real.sq_sqrt ht.le
  have hne := Real.sqrt_ne_zero'.mpr ht
  push_cast
  simp only [Complex.star_def, Complex.conj_ofReal, map_inv₀]
  rw [mul_assoc, ← mul_assoc ((↑(Real.sqrt t) : ℂ)⁻¹), ← pow_two, inv_pow,
    ← Complex.ofReal_pow, hsq]
  exact inv_mul_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne')

/-- Simultaneous tensor product is trivial on any locus where one scaled partial
isometry is invertible. -/
def relative {S : Set X} (hS : ∀ x ∈ S, 0 < A.scale x) : Triple X S ι ι where
  p := A.p
  q := A.q
  v := fun x => (↑(Real.sqrt (A.scale x))⁻¹ : ℂ) • A.w x
  continuous_p := A.cp
  continuous_q := A.cq
  continuous_v := (Complex.continuous_ofReal.comp
    ((Real.continuous_sqrt.comp (A.cs.comp continuous_subtype_val)).inv₀
      (fun (x : S) => Real.sqrt_ne_zero'.mpr (hS x.val x.property)))).smul
          (A.cw.comp continuous_subtype_val)
  p_mul_self := A.hp
  q_mul_self := A.hq
  p_conjTranspose := A.psa
  q_conjTranspose := A.qsa
  v_left x := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, A.hleft, smul_smul, smul_smul,
      realNormSq_inv_sqrt _ (hS x x.property), one_smul]
  v_right x := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, A.hright, smul_smul, smul_smul]
    rw [mul_comm (↑(Real.sqrt (A.scale x))⁻¹ : ℂ) (star (↑(Real.sqrt (A.scale x))⁻¹ : ℂ)),
      realNormSq_inv_sqrt _ (hS x x.property), one_smul]

theorem relative_toK {S : Set X} (hS : ∀ x ∈ S, 0 < A.scale x) :
    (A.relative hS).toK = A.value := rfl

theorem value_restrict_zero {S : Set X} (hS : ∀ x ∈ S, 0 < A.scale x) :
    pull (KRel.incl S) A.value = 0 := by
  rw [← A.relative_toK hS, ← KRel.toK_cls]
  exact KRel.pull_incl_toK _

section Lines
variable {N : ℕ}
variable (P Q : Proj X N) (hP : P.IsLine) (hQ : Q.IsLine)

/-- The real part of the trace of `Q x * P x`, the squared overlap of two lines. -/
def lineScale (x : X) : ℝ := (trace (Q x * P x)).re

theorem lineScale_id (x : X) {u v : Fin N→ℂ}
    (hpu : P x = rankOne u) (hqv : Q x = rankOne v) :
    lineScale P Q x = Complex.normSq (star v ⬝ᵥ u) := by
  rw [lineScale,hpu,hqv,rankOne,rankOne,vecMulVec_mul_vecMulVec,
    vecMulVec_smul,trace_smul,trace_vecMulVec,smul_eq_mul]
  have he : v ⬝ᵥ star u = star (star v ⬝ᵥ u) := by
    rw [dotProduct_comm (star v) u, dotProduct_star]
  rw [he]
  change ((star v ⬝ᵥ u) * (starRingEnd ℂ) (star v ⬝ᵥ u)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re]

include hP hQ in
theorem lineScale_nonneg (x : X) : 0 ≤ lineScale P Q x := by
  obtain ⟨u,hu,hpu⟩ := hP x
  obtain ⟨v,hv,hqv⟩ := hQ x
  rw [lineScale_id P Q x hpu hqv]
  exact Complex.normSq_nonneg _

include hP hQ in
theorem line_gram_left (x : X) :
    (Q x * P x)ᴴ * (Q x * P x) = (lineScale P Q x : ℂ) • P x := by
  obtain ⟨u,hu,hpu⟩ := hP x
  obtain ⟨v,hv,hqv⟩ := hQ x
  rw [conjTranspose_mul,P.conjTranspose_eq,Q.conjTranspose_eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Q x), Q.mul_self,lineScale_id P Q x hpu hqv,hpu,hqv]
  unfold rankOne
  rw [vecMulVec_mul_vecMulVec,vecMulVec_smul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,
    vecMulVec_smul,smul_smul]
  have he : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
    rw [dotProduct_comm (star u) v,dotProduct_comm (star v) u,dotProduct_star]
  rw [he]
  change ((star v ⬝ᵥ u) * (starRingEnd ℂ) (star v ⬝ᵥ u)) • _ = _
  rw [Complex.mul_conj]

theorem lineScale_comm (x : X) : lineScale P Q x = lineScale Q P x := by
  unfold lineScale
  rw [trace_mul_comm]

include hP hQ in
theorem line_gram_right (x : X) :
    Q x * P x * (Q x * P x)ᴴ = (lineScale P Q x : ℂ) • Q x := by
  have H := line_gram_left Q P hQ hP x
  simp only [conjTranspose_mul,P.conjTranspose_eq,Q.conjTranspose_eq, Matrix.mul_assoc] at H ⊢
  rw [lineScale_comm]
  exact H

/-- The scaled pair of two line bundles, with partial isometry `Q x * P x`. -/
def ofLines : ScaledPair X (Fin N) where
  p := P
  q := Q
  w := fun x => Q x * P x
  scale := lineScale P Q
  cp := P.continuous
  cq := Q.continuous
  cw := Q.continuous.matrix_mul P.continuous
  cs := Complex.continuous_re.comp (by
    change Continuous (fun x => trace (Q x * P x))
    unfold trace
    fun_prop)
  hp := P.mul_self
  hq := Q.mul_self
  psa := P.conjTranspose_eq
  qsa := Q.conjTranspose_eq
  hs := lineScale_nonneg P Q hP hQ
  wsp x := by rw [Matrix.mul_assoc,P.mul_self]
  qsw x := by rw [← Matrix.mul_assoc,Q.mul_self]
  hleft := line_gram_left P Q hP hQ
  hright := line_gram_right P Q hP hQ

theorem ofLines_value : (ofLines P Q hP hQ).value = P.toK - Q.toK := by
  unfold value
  congr 1
  · apply Proj.toK_eq_of_mvnEquiv
    exact (Proj.mvnEquiv_ofReindex _ _ _ _ _).symm.trans P.mvnEquiv_refl
  · apply Proj.toK_eq_of_mvnEquiv
    exact (Proj.mvnEquiv_ofReindex _ _ _ _ _).symm.trans Q.mvnEquiv_refl

theorem ofLines_scale_eq_one (x : X) (h : P x = Q x) : (ofLines P Q hP hQ).scale x = 1 := by
  change lineScale P Q x = 1
  rw [lineScale,h,Q.mul_self]
  obtain ⟨v,hv,hqv⟩ := hQ x
  rw [hqv,rankOne,trace_vecMulVec,hv,Complex.one_re]

end Lines

end ScaledPair
end TopComb.Hedetniemi.KU

noncomputable section
namespace TopComb.Hedetniemi.KU
open KTheory Matrix Metric Set WithLp

variable {X : Type} [TopologicalSpace X] {N : ℕ}
variable (P : Proj X N)

/-- The projection `1 ⊕ P`. -/
def lineAmbient : Proj X (1+N) := (Proj.one X 1).blockSum P
/-- The projection `1 ⊕ 0`. -/
def zProj : Proj X (1+N) := (Proj.one X 1).blockSum (Proj.zero X N)
/-- The projection `0 ⊕ P`. -/
def iProj : Proj X (1+N) := (Proj.zero X 1).blockSum P

/-- The concatenation of two coordinate vectors. -/
def sumVec {n m : ℕ} (a : Fin n→ℂ) (b : Fin m→ℂ) : Fin (n+m)→ℂ :=
  Sum.elim a b ∘ finSumFinEquiv.symm

theorem sumVec_dot {n m : ℕ} (a : Fin n→ℂ) (b : Fin m→ℂ) :
    sumVec a b ⬝ᵥ star (sumVec a b) = a ⬝ᵥ star a + b ⬝ᵥ star b := by
  rw [dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [sumVec,dotProduct]

theorem rankOne_sumVec_zero {n m : ℕ} (a : Fin n→ℂ) :
    rankOne (sumVec a (0:Fin m→ℂ)) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (rankOne a) 0 0 0) := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [sumVec,rankOne_apply,reindex_apply,fromBlocks]

theorem rankOne_zero_sumVec {n m : ℕ} (b : Fin m→ℂ) :
    rankOne (sumVec (0:Fin n→ℂ) b) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 (rankOne b)) := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [sumVec,rankOne_apply,reindex_apply,fromBlocks]

theorem zProj_line : (zProj (X:=X) (N:=N)).IsLine := by
  intro x
  refine ⟨sumVec (1:Fin 1→ℂ) (0:Fin N→ℂ),?_,?_⟩
  · rw [sumVec_dot]
    simp [dotProduct]
  · rw [zProj,Proj.blockSum_apply,rankOne_sumVec_zero]
    congr 1
    ext i j
    cases i <;> cases j <;> simp [fromBlocks,rankOne_apply,Matrix.one_apply]
    exact Subsingleton.elim _ _

theorem iProj_line (hP : P.IsLine) : (iProj P).IsLine := by
  intro x
  obtain ⟨v,hv,hQ⟩ := hP x
  refine ⟨sumVec (0:Fin 1→ℂ) v,by rw [sumVec_dot,hv];simp,?_⟩
  rw [iProj,Proj.blockSum_apply,rankOne_zero_sumVec,hQ]
  rfl

theorem lineAmbient_z (x : X) : lineAmbient P x * zProj (X:=X) (N:=N) x = zProj x := by
  simp only [lineAmbient,zProj,Proj.blockSum_apply,reindex_apply,submatrix_mul_equiv,
      fromBlocks_multiply]
  simp

theorem lineAmbient_i (x : X) : lineAmbient P x * iProj P x = iProj P x := by
  simp only [lineAmbient,iProj,Proj.blockSum_apply,reindex_apply,submatrix_mul_equiv,
      fromBlocks_multiply]
  simp [P.mul_self]

/-- Fiberwise complex projective line of the direct sum of a trivial line and P. -/
def lineRep : C((lineAmbient P).sphereBundle,X×Matrix (Fin (1+N)) (Fin (1+N)) ℂ) :=
  ⟨fun s => (s.val.1,rankOne (Proj.sphVec s)),
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_rankOne.comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_snd.comp continuous_subtype_val)))⟩

/-- The fiberwise projective line of `1 ⊕ P`, as pairs of a base point and a rank-one projection. -/
def LineComp := Set.range (lineRep P)
instance : TopologicalSpace (LineComp P) :=
    inferInstanceAs (TopologicalSpace (Set.range (lineRep P)))
instance [T2Space X] : T2Space (LineComp P) := inferInstanceAs (T2Space (Set.range (lineRep P)))
instance [CompactSpace X] : CompactSpace (LineComp P) :=
  isCompact_iff_compactSpace.mp (isCompact_range (lineRep P).continuous)

/-- The projection from the fiberwise projective line to the base. -/
def lineBase : C(LineComp P,X) :=
  ⟨fun x => x.val.1,continuous_fst.comp continuous_subtype_val⟩

/-- The tautological line on the fiberwise projective line. -/
def cpTaut : Proj (LineComp P) (1+N) where
  toFun := ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩
  mul_self x := by
    obtain ⟨s,hs⟩ := x.property
    have h := congrArg Prod.snd hs
    change rankOne (Proj.sphVec s) = x.val.2 at h
    change x.val.2 * x.val.2 = x.val.2
    rw [← h]
    exact rankOne_mul_self (Proj.sphVec_dotProduct s)
  conjTranspose_eq x := by
    obtain ⟨s,hs⟩ := x.property
    have h := congrArg Prod.snd hs
    change rankOne (Proj.sphVec s) = x.val.2 at h
    change (x.val.2)ᴴ = x.val.2
    rw [← h]
    exact conjTranspose_rankOne _

theorem cpTaut_line : (cpTaut P).IsLine := by
  intro x
  obtain ⟨s,hs⟩ := x.property
  refine ⟨Proj.sphVec s,Proj.sphVec_dotProduct s,?_⟩
  exact (congrArg Prod.snd hs).symm

theorem section_mem (Q : Proj X (1+N)) (hQ : Q.IsLine)
    (h : ∀ x, lineAmbient P x * Q x = Q x) (x : X) :
    (x,Q x) ∈ Set.range (lineRep P) := by
  obtain ⟨v,hv,hQv⟩ := hQ x
  have hvfix : lineAmbient P x *ᵥ v = v := by
    have h1 : Q x *ᵥ v = v := hQv ▸ rankOne_mulVec_self hv
    have H := congrArg (fun M => M *ᵥ v) (h x)
    rw [← mulVec_mulVec,h1] at H
    exact H
  let s : (lineAmbient P).sphereBundle := ⟨(x,toLp 2 v),by
    rw [Proj.mem_sphereBundle]
    exact ⟨hvfix,norm_toLp_eq_one hv⟩⟩
  exact ⟨s,by change (x,rankOne v)=(x,Q x);rw [hQv]⟩

/-- The projection from the fiberwise projective line to the base. -/
def zeroSection : C(LineComp P, X) := lineBase P

/-- The section of the fiberwise projective line given by the line `1 ⊕ 0`. -/
def lineZero : C(X,LineComp P) :=
  ⟨fun x => ⟨(x,zProj (X:=X) (N:=N) x),section_mem P _ zProj_line (lineAmbient_z P) x⟩,
    (continuous_id.prodMk (zProj (X:=X) (N:=N)).continuous).subtype_mk _⟩

/-- The section of the fiberwise projective line given by the line `0 ⊕ P`. -/
def lineInfinity (hP : P.IsLine) : C(X,LineComp P) :=
  ⟨fun x => ⟨(x,iProj P x),section_mem P _ (iProj_line P hP) (lineAmbient_i P) x⟩,
    (continuous_id.prodMk (iProj P).continuous).subtype_mk _⟩

/-- The scaled pair comparing the tautological line with the pullback of `0 ⊕ P`. -/
def lineDifference (hP : P.IsLine) : ScaledPair (LineComp P) (Fin (1+N)) :=
  ScaledPair.ofLines (cpTaut P) ((iProj P).comp (lineBase P))
    (cpTaut_line P) ((iProj_line P hP).comp _)

theorem lineDifference_zero (hP : P.IsLine) :
    pull (lineZero P) (lineDifference P hP).value = 1-P.toK := by
  unfold lineDifference
  rw [ScaledPair.ofLines_value,map_sub,pull_toK,pull_toK]
  have he1 : (cpTaut P).comp (lineZero P) = zProj (X:=X) (N:=N) := rfl
  have he2 : ((iProj P).comp (lineBase P)).comp (lineZero P) = iProj P := rfl
  rw [he1,he2,zProj,iProj,Proj.toK_blockSum,Proj.toK_blockSum,Proj.toK_one,Proj.toK_zero,
      Proj.toK_zero]
  norm_num

theorem lineDifference_infty (hP : P.IsLine) (x : X) :
    (lineDifference P hP).scale (lineInfinity P hP x)=1 :=
  ScaledPair.ofLines_scale_eq_one _ _ _ _ _ rfl

theorem dotProduct_normSq {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    ofLp v ⬝ᵥ star (ofLp v) = ((‖v‖^2:ℝ):ℂ) := by
  rw [← EuclideanSpace.inner_eq_star_dotProduct]
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v

/-- The unit vector `(√(1 - ‖v‖²), v)` of `1 ⊕ P` attached to a point of the disk bundle of `P`. -/
def diskVec (d : P.discBundle) : Fin (1+N)→ℂ :=
  sumVec (fun _ : Fin 1 => (Real.sqrt (1-‖d.val.2‖^2):ℝ)) (ofLp d.val.2)

theorem diskVec_dot (d : P.discBundle) :
    diskVec P d ⬝ᵥ star (diskVec P d) = 1 := by
  have hnorm : ‖d.val.2‖ ≤ 1 := d.property.2
  have hn : 0 ≤ 1-‖d.val.2‖^2 := by nlinarith [norm_nonneg d.val.2]
  rw [diskVec,sumVec_dot,dotProduct_normSq]
  simp only [dotProduct,Fin.sum_univ_one,Pi.star_apply,Complex.star_def,Complex.conj_ofReal]
  rw [← pow_two,← Complex.ofReal_pow, Real.sq_sqrt hn]
  push_cast
  ring

theorem diskVec_fix (d : P.discBundle) :
    lineAmbient P d.val.1 *ᵥ diskVec P d = diskVec P d := by
  rw [lineAmbient,Proj.blockSum_apply,reindex_apply,submatrix_mulVec_equiv]
  unfold diskVec sumVec
  have h : (Sum.elim (fun _ : Fin 1 => (Real.sqrt (1-‖d.val.2‖^2):ℂ)) (ofLp d.val.2) ∘
    ⇑(finSumFinEquiv : Fin 1 ⊕ Fin N ≃ Fin (1+N)).symm) ∘ ⇑finSumFinEquiv =
      Sum.elim (fun _ : Fin 1 => (Real.sqrt (1-‖d.val.2‖^2):ℂ)) (ofLp d.val.2) := by
    funext i
    simp
  simp only [Equiv.symm_symm]
  rw [h,fromBlocks_mulVec]
  have hp := d.property.1
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [hp,Function.comp_def]

theorem continuous_diskVec : Continuous (diskVec P) := by
  unfold diskVec sumVec
  apply continuous_pi
  intro i
  cases h : (finSumFinEquiv : Fin 1 ⊕ Fin N ≃ Fin (1+N)).symm i <;>
    simp only [Function.comp_apply,h,Sum.elim_inl,Sum.elim_inr]
  · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_const.sub (((continuous_snd.comp continuous_subtype_val).norm).pow 2)))
  · exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_snd.comp continuous_subtype_val))

/-- The map from the disk bundle of `P` to the sphere bundle of `1 ⊕ P` given by `diskVec`. -/
def diskToSphere : C(P.discBundle,(lineAmbient P).sphereBundle) := by
  refine ⟨fun d => ⟨(d.val.1,toLp 2 (diskVec P d)),?_⟩,?_⟩
  · rw [Proj.mem_sphereBundle]
    exact ⟨diskVec_fix P d,norm_toLp_eq_one (diskVec_dot P d)⟩
  · exact ((continuous_fst.comp continuous_subtype_val).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_diskVec P))).subtype_mk _

/-- The map from the disk bundle of `P` onto the fiberwise projective line. -/
def diskComp : C(P.discBundle,LineComp P) :=
  ⟨fun d => ⟨lineRep P (diskToSphere P d),⟨diskToSphere P d,rfl⟩⟩,
    ((lineRep P).continuous.comp (diskToSphere P).continuous).subtype_mk _⟩

theorem diskComp_infty (hP : P.IsLine) (d : P.discBundle) (hd : ‖d.val.2‖=1) :
    diskComp P d = lineInfinity P hP d.val.1 := by
  apply Subtype.ext
  change (d.val.1,rankOne (diskVec P d)) = (d.val.1,iProj P d.val.1)
  have hv : diskVec P d = sumVec (0:Fin 1→ℂ) (ofLp d.val.2) := by
    unfold diskVec
    simp [hd]
    rfl
  rw [hv,rankOne_zero_sumVec,iProj,Proj.blockSum_apply]
  let s : P.sphereBundle := ⟨d.val,⟨d.property.1,hd⟩⟩
  have hs := Proj.rankOne_sphVec hP s
  change rankOne (ofLp d.val.2) = P d.val.1 at hs
  rw [hs]
  rfl

theorem diskComp_zero (x : X) :
    diskComp P (P.zeroSection x) = lineZero P x := by
  apply Subtype.ext
  change (x,rankOne (diskVec P (P.zeroSection x))) = (x,zProj (X:=X) (N:=N) x)
  have hv : diskVec P (P.zeroSection x) = sumVec (1:Fin 1→ℂ) (0:Fin N→ℂ) := by
    simp [diskVec,Proj.zeroSection]
    rfl
  rw [hv,rankOne_sumVec_zero,zProj,Proj.blockSum_apply]
  have he : rankOne (1:Fin 1→ℂ) = 1 := by
    ext i j
    simp [rankOne_apply,Matrix.one_apply]
    exact Subsingleton.elim _ _
  rw [he]
  rfl

end TopComb.Hedetniemi.KU
