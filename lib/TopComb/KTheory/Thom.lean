module

public import TopComb.KTheory.Clutching.TwistedReduce
public import TopComb.KTheory.Clutching.TwistedTrivial

@[expose] public section

/-!
# The Thom class of a complex line bundle generates `K(D(V), S(V))`

Atiyah, *K-Theory*, §2.7 (Thom isomorphism); Atiyah–Bott, *On the periodicity theorem for complex
vector bundles* (1964), §3. Let `V` be a complex line bundle over a compact Hausdorff space `X`,
given by a family `P` of rank-one projections, with disc and sphere bundles `D(V)`, `S(V)`. The
Thom class `λ_V ∈ K(D(V), S(V))` is the difference element `(1, V, v)`, the trivial line bundle
and `V` identified over `S(V)` by the tautological section.

* `TopComb.KTheory.toKZero_thomClass`: the restriction of `λ_V` to the zero section is
  `1 - [V] ∈ K(X)`;
* `TopComb.KTheory.exists_eq_smul_thomClass`: **generation**: every element of `K(D(V), S(V))`
  is `π^* a · λ_V` for some `a ∈ K(X)`;
* `TopComb.KTheory.thomHom_surjective`: the Thom homomorphism `a ↦ π^* a · λ_V` is surjective;
* `TopComb.KTheory.thomHom_injective`, `TopComb.KTheory.thomHom_bijective`: **the Thom
  isomorphism**: the Thom homomorphism is injective, hence bijective;
* `TopComb.KTheory.pull_sphereProj_eq_zero_iff_of_isLine`: the Gysin sequence
  `K(X) → K(X) → K(S(V))`: the kernel of the restriction to `S(V)` consists of the multiples of
  `1 - [V]`.

The generation theorem is the Atiyah–Bott argument for the clutching functions over `S(V)`: every
element is the class of an injective clutching function into the range of a projection
(`TopComb.KTheory.SMap.exists_eq_cls`), which is approximated by tame functions
(Stone–Weierstrass), made polynomial in `v` by multiplication with `v`, linearised, and split by
its Riesz projection (`TopComb.KTheory.SMap.cls_mem_range`).

Injectivity uses the Atiyah–Bott inverse `ν`, the class of the Riesz projection of a linear
clutching function (`TopComb.KTheory.SMap.nuLin`), and its invariance under homotopies of
injective clutching functions (`TopComb.KTheory.SMap.nuLin_eq_of_joined_true`). If
`π^*[R] · λ_V = π^*[R'] · λ_V`, the clutching data `θ(R) ⊕ θ(R')⁻¹` has class zero; after adding an
identity block it is homotopic to clutching data constant on the fibres
(`TopComb.KTheory.SIso.exists_homotopy_const_of_cls_eq_zero`). Composing with `1 ⊕ θ(R') ⊕ 1`
gives a homotopy of injective clutching functions from `θ(R) ⊕ 1 ⊕ 1` to `C (1 ⊕ θ(R') ⊕ 1)`,
whose ends have `ν` equal to `[R]` and `[R']`.
-/

noncomputable section

namespace TopComb.KTheory

variable {X : Type} [TopologicalSpace X] {N : ℕ} {P : Proj X N}

/-- The Thom class restricts to `1 - [V]` on the zero section. -/
theorem toKZero_thomClass (hP : P.IsLine) : P.toKZero (thomClass hP) = 1 - P.toK := by
  rw [Proj.toKZero_apply, thomClass, SIso.cls, KRel.toK_cls,
    Triple.toK_eq _ (Proj.one P.discBundle 1) (P.comp P.discProj) ?_ ?_, map_sub, pull_toK,
    pull_toK]
  · have e1 : (Proj.one P.discBundle 1).comp P.zeroSection = Proj.one X 1 := rfl
    have e2 : (P.comp P.discProj).comp P.zeroSection = P := rfl
    rw [e1, e2, Proj.toK_one, Nat.cast_one]
  · exact MvNEquiv.refl_of (Proj.one P.discBundle 1).toFun.continuous
      (Proj.one P.discBundle 1).mul_self (Proj.one P.discBundle 1).conjTranspose_eq
  · exact MvNEquiv.refl_of (P.comp P.discProj).toFun.continuous
      (P.comp P.discProj).mul_self (P.comp P.discProj).conjTranspose_eq

variable [CompactSpace X] [T2Space X]

/-- **Generation**: every element of `K(D(V), S(V))` is `π^* a · λ_V`. -/
theorem exists_eq_smul_thomClass (hP : P.IsLine) (ξ : KRel P.discBundle P.discRel) :
    ∃ a : K X, ξ = pull P.discProj a • thomClass hP := by
  obtain ⟨n, m, A, rfl⟩ := SMap.exists_eq_cls hP ξ
  obtain ⟨a, ha⟩ := SMap.cls_mem_range hP A
  exact ⟨a, by rw [← thomHom_apply, ha]⟩

theorem thomHom_surjective (hP : P.IsLine) : Function.Surjective (thomHom hP) := fun ξ => by
  obtain ⟨a, ha⟩ := exists_eq_smul_thomClass hP ξ
  exact ⟨a, by rw [thomHom_apply, ha]⟩

/-- **The Gysin sequence** of a line bundle: `x ∈ K(X)` restricts to zero on `S(V)` iff it is a
multiple of `1 - [V]`. -/
theorem pull_sphereProj_eq_zero_iff_of_isLine (hP : P.IsLine) (x : K X) :
    pull P.sphereProj x = 0 ↔ ∃ a : K X, x = a * (1 - P.toK) := by
  rw [Proj.pull_sphereProj_eq_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := exists_eq_smul_thomClass hP y
    exact ⟨a, by rw [Proj.toKZero_smul, toKZero_thomClass]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨pull P.discProj a • thomClass hP, by rw [Proj.toKZero_smul, toKZero_thomClass]⟩

/-! ### Injectivity -/

open Matrix
open scoped ComplexOrder

namespace SIso

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [CompactSpace X] [T2Space X] in
/-- The inverse clutching data `(q, p, Uᴴ)`. -/
def inv (L : SIso P ι κ) : SIso P κ ι where
  p := L.q
  q := L.p
  U := ⟨fun s => (L.U s)ᴴ, L.U.continuous.matrix_conjTranspose⟩
  p_mul_self := L.q_mul_self
  p_conjTranspose := L.q_conjTranspose
  q_mul_self := L.p_mul_self
  q_conjTranspose := L.p_conjTranspose
  U_left s := by
    change (L.U s)ᴴᴴ * (L.U s)ᴴ = L.q s.1.1
    rw [Matrix.conjTranspose_conjTranspose, L.U_right]
  U_right s := by
    change (L.U s)ᴴ * (L.U s)ᴴᴴ = L.p s.1.1
    rw [Matrix.conjTranspose_conjTranspose, L.U_left]

theorem cls_inv (L : SIso P ι κ) : L.inv.cls = -L.cls := by
  rw [cls, cls, ← Triple.cls_neg P.isClosed_discRel]
  exact congrArg Triple.cls (Triple.ext (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

end SIso

/-- A matrix whose Gram matrix is idempotent is a partial isometry: `M (Mᴴ M) = M`. -/
theorem mul_gram_of_idem {m n : Type} [Fintype m] [Fintype n] {M : Matrix m n ℂ}
    (h : (Mᴴ * M) * (Mᴴ * M) = Mᴴ * M) : M * (Mᴴ * M) = M := by
  have h' : Mᴴ * (M * (Mᴴ * M)) = Mᴴ * M := by rw [← Matrix.mul_assoc, h]
  have e : (M - M * (Mᴴ * M))ᴴ * (M - M * (Mᴴ * M)) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, h']
    abel
  exact (sub_eq_zero.1 (Matrix.conjTranspose_mul_self_eq_zero.1 e)).symm

namespace SMap

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [Fintype ι'] [Fintype κ']
  [DecidableEq ι']

omit [CompactSpace X] [T2Space X] in
theorem isLin_blockSum (A : SMap P ι κ) (B : SMap P ι' κ') (hA : A.IsLin) (hB : B.IsLin) :
    (A.blockSum B).IsLin :=
  (isLin_iff _).2 (Proj.MatIn.fromBlocks (fun _ => rfl) ((isLin_iff A).1 hA)
    (Proj.MatIn.const (Proj.baseClosed_hdeg 1) 0 fun _ => rfl)
    (Proj.MatIn.const (Proj.baseClosed_hdeg 1) 0 fun _ => rfl) ((isLin_iff B).1 hB))

omit [CompactSpace X] [T2Space X] in
theorem isLin_one (μ : Type) [Fintype μ] [DecidableEq μ] : (SMap.one P μ).IsLin :=
  ((SMap.one P μ).isLin_of (fun _ => 1) (fun _ => 0) fun _ _ => by simp; rfl).1

omit [CompactSpace X] [T2Space X] in
theorem isLin_of_mul_left (A : SMap P ι κ) (B : SMap P ι κ') (C : C(X, Matrix κ' κ ℂ))
    (hA : A.IsLin) (hB : ∀ s, B.W s = C s.1.1 * A.W s) : B.IsLin :=
  (B.isLin_of (fun s => C s.1.1 * A.wPlus s) (fun s => C s.1.1 * A.wMinus s) fun c s => by
    rw [hB, hA, Matrix.mul_add, Matrix.mul_smul]; rfl).1

omit [CompactSpace X] [T2Space X] in
theorem isLin_thetaSIso (hP : P.IsLine) (R : C(X, Matrix ι ι ℂ)) (hR : ∀ x, R x * R x = R x)
    (hRsa : ∀ x, (R x)ᴴ = R x) : (ofSIso hP (thetaSIso hP R hR hRsa) fun _ => rfl).IsLin :=
  ((ofSIso hP (thetaSIso hP R hR hRsa) fun _ => rfl).isLin_of
    (fun s => fromRows 0 (1 - R s.1.1))
    (fun s => fromRows (vcol ι (Proj.sphVec s) * R s.1.1) 0) fun c s => by
      change fromRows (vcol ι (Proj.sphVec (P.sphRot c s)) * R s.1.1) (1 - R s.1.1) = _
      rw [Proj.sphVec_sphRot, vcol_smul]
      ext (i | i) j <;> simp).1

end SMap

omit [CompactSpace X] [T2Space X] in
/-- The class of a projection family as the class of its matrix family. -/
theorem Proj.toK_eq_ofReindex {M : ℕ} (R : Proj X M) :
    R.toK = (Proj.ofReindex (Fintype.equivFin (Fin M)) R.toFun R.toFun.continuous R.mul_self
      R.conjTranspose_eq).toK :=
  Proj.toK_eq_of_mvnEquiv (Proj.mvnEquiv_ofReindex _ _ _ _ _)

/-- The Thom homomorphism separates classes of projection families. -/
theorem toK_eq_of_thomHom_eq (hP : P.IsLine) {M M' : ℕ} (R : Proj X M) (R' : Proj X M')
    (h : thomHom hP R.toK = thomHom hP R'.toK) : R.toK = R'.toK := by
  classical
  set T := thetaSIso hP R.toFun R.mul_self R.conjTranspose_eq
  set T' := thetaSIso hP R'.toFun R'.mul_self R'.conjTranspose_eq
  have hL : (T.sum T'.inv).cls = 0 := by
    rw [SIso.cls_sum, SIso.cls_inv, cls_thetaSIso, cls_thetaSIso, ← Proj.toK_eq_ofReindex,
      ← Proj.toK_eq_ofReindex, h, add_neg_cancel]
  obtain ⟨μ, _, _, H, hH1, ⟨C, hH0⟩, hHH⟩ :=
    SIso.exists_homotopy_const_of_cls_eq_zero hP (T.sum T'.inv) hL
  set Tθ := SMap.ofSIso hP T fun _ => rfl
  set Tθ' := SMap.ofSIso hP T' fun _ => rfl
  set A₁ := (Tθ.blockSum (SMap.one P (Fin M'))).blockSum (SMap.one P μ)
  set D := ((SMap.one P (Fin M)).blockSum Tθ').blockSum (SMap.one P μ)
  have hlin1 : A₁.IsLin := SMap.isLin_blockSum _ _
    (SMap.isLin_blockSum _ _ (SMap.isLin_thetaSIso hP _ _ _) (SMap.isLin_one _))
    (SMap.isLin_one _)
  have hlinD : D.IsLin := SMap.isLin_blockSum _ _
    (SMap.isLin_blockSum _ _ (SMap.isLin_one _) (SMap.isLin_thetaSIso hP _ _ _))
    (SMap.isLin_one _)
  -- the homotopy of injective clutching functions
  let G : C(unitInterval × P.sphereBundle, Matrix ((((Fin N × Fin M) ⊕ Fin M) ⊕ Fin M') ⊕ μ)
      ((Fin M ⊕ Fin M') ⊕ μ) ℂ) :=
    ⟨fun r => H r * D.W r.2, H.continuous.matrix_mul (D.W.continuous.comp continuous_snd)⟩
  have hidem : ∀ t s, ((H (t, s))ᴴ * H (t, s)) * ((H (t, s))ᴴ * H (t, s)) =
      (H (t, s))ᴴ * H (t, s) := fun t s => by
    rw [(hHH t s).1, fromBlocks_multiply, (T.sum T'.inv).p_mul_self]
    simp
  have hG : ∀ t s, A₁.q s.1.1 * G (t, s) = G (t, s) := fun t s => by
    change fromBlocks ((T.sum T'.inv).q s.1.1) 0 0 1 * (H (t, s) * D.W s) = H (t, s) * D.W s
    rw [← (hHH t s).2, Matrix.mul_assoc, ← Matrix.mul_assoc (H (t, s))ᴴ,
      ← Matrix.mul_assoc (H (t, s)), mul_gram_of_idem (hidem t s)]
  have hU' : ∀ s, (T'.U s)ᴴ * T'.U s = 1 := fun s => T'.U_left s
  have hGu : ∀ t s, (G (t, s))ᴴ * G (t, s) = 1 := fun t s => by
    change (H (t, s) * D.W s)ᴴ * (H (t, s) * D.W s) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (H (t, s))ᴴ,
      (hHH t s).1]
    change (fromBlocks (fromBlocks 1 0 0 (T'.U s)) 0 0 1)ᴴ *
      (fromBlocks (fromBlocks 1 0 0 (T'.q s.1.1)) 0 0 1 *
        fromBlocks (fromBlocks 1 0 0 (T'.U s)) 0 0 1) = 1
    rw [← T'.U_right s]
    simp only [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add]
    simp only [← Matrix.mul_assoc, hU', Matrix.one_mul, fromBlocks_one]
  let 𝓗 := A₁.ofHom G hG fun t s => by rw [hGu]; exact isUnit_one
  let A₀ : SMap P ((Fin M ⊕ Fin M') ⊕ μ) ((((Fin N × Fin M) ⊕ Fin M) ⊕ Fin M') ⊕ μ) :=
    𝓗.pull (unitIncl X 0)
  have hA₀ : ∀ s, A₀.W s = C s.1.1 * D.W s := fun s => by
    change H (0, s) * D.W s = _
    rw [hH0]
  have hlin0 : A₀.IsLin := SMap.isLin_of_mul_left D A₀ C hlinD hA₀
  have hJ : SMap.Joined (fun _ => True) A₀ A₁ :=
    ⟨fun _ => rfl, 𝓗, trivial, fun _ => rfl, fun _ => rfl, fun (s : P.sphereBundle) => by
      change H (1, s) * D.W s = A₁.W s
      rw [hH1]
      change fromBlocks (fromBlocks (T.U s) 0 0 (T'.U s)ᴴ) 0 0 1 *
        fromBlocks (fromBlocks 1 0 0 (T'.U s)) 0 0 1 =
        fromBlocks (fromBlocks (T.U s) 0 0 1) 0 0 1
      simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, hU']⟩
  have e := SMap.nuLin_eq_of_joined_true hP hlin0 hlin1 hJ
  rw [SMap.nuLin_mul_left hP D A₀ C hlinD hA₀] at e
  rw [SMap.nuLin_blockSum hP _ _ (SMap.isLin_blockSum _ _ (SMap.isLin_one _)
      (SMap.isLin_thetaSIso hP _ _ _)) (SMap.isLin_one _),
    SMap.nuLin_blockSum hP _ _ (SMap.isLin_one _) (SMap.isLin_thetaSIso hP _ _ _),
    SMap.nuLin_blockSum hP _ _ (SMap.isLin_blockSum _ _ (SMap.isLin_thetaSIso hP _ _ _)
      (SMap.isLin_one _)) (SMap.isLin_one _),
    SMap.nuLin_blockSum hP _ _ (SMap.isLin_thetaSIso hP _ _ _) (SMap.isLin_one _),
    SMap.nuLin_thetaSIso, SMap.nuLin_thetaSIso,
    SMap.nuLin_eq_zero_of_const hP (SMap.one P _) 1 fun _ => rfl,
    SMap.nuLin_eq_zero_of_const hP (SMap.one P _) 1 fun _ => rfl,
    SMap.nuLin_eq_zero_of_const hP (SMap.one P _) 1 fun _ => rfl] at e
  rw [Proj.toK_eq_ofReindex R, Proj.toK_eq_ofReindex R']
  simpa using e.symm

/-- **The Thom isomorphism** (injectivity): `a ↦ π^* a · λ_V` is injective. -/
theorem thomHom_injective (hP : P.IsLine) : Function.Injective (thomHom hP) := by
  refine (injective_iff_map_eq_zero (thomHom hP)).2 fun x hx => ?_
  obtain ⟨M, R, n, rfl⟩ := K.exists_eq_toK_sub_natCast x
  rw [map_sub, sub_eq_zero, ← Proj.toK_one (X := X) n] at hx
  rw [toK_eq_of_thomHom_eq hP R (Proj.one X n) hx, Proj.toK_one, sub_self]

/-- **The Thom isomorphism** `K(X) ≅ K(D(V), S(V))`, `a ↦ π^* a · λ_V`, for a complex line bundle
over a compact Hausdorff space: Bott periodicity in the form of Atiyah, *K-Theory*, §2.7, proved
as in Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §3. -/
theorem thomHom_bijective (hP : P.IsLine) : Function.Bijective (thomHom hP) :=
  ⟨thomHom_injective hP, thomHom_surjective hP⟩

end TopComb.KTheory
