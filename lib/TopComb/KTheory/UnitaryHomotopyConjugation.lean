module

public import TopComb.KTheory.UnitaryHomotopyReal
public import TopComb.KTheory.BottClutching
public import TopComb.KTheory.Bott

@[expose] public section

/-!
# Complex conjugation in the K-theory of spheres

Complex conjugation of matrices defines an involution of the ring `K(X)`, which maps the class of a
bundle to the class of the conjugate bundle. It acts by `-1` on the reduced group of the 2-sphere,
and hence by `(-1)ⁿ` on the reduced group of the sphere of dimension `2n`, by Bott periodicity. The
last statement is used in the form that an element of `K(S^{4j+2})` which is invariant under
conjugation is a multiple of the unit.

* `TopComb.KTheory.conjK`: the involution, with `TopComb.KTheory.conjK_pull`;
* `TopComb.KTheory.conjK_bottK`: `[H̄] = 2 - [H]` for the Hopf bundle `H` over `X × S²`;
* `TopComb.KTheory.exists_eq_intCast_of_conjK_eq`: the statement for the spheres of dimension
  `4j + 2`.

Reference: M. F. Atiyah, *K-theory*, Sections 2.3 and 3.2.
-/

noncomputable section

open Set Topology Function Matrix
open Metric (sphere)
open scoped Kronecker

namespace TopComb.KTheory

/-! ### The involution -/

section Involution

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem MvNEquiv.map_star {ι κ : Type*} [Fintype ι] [Fintype κ] {p : X → Matrix ι ι ℂ}
    {q : X → Matrix κ κ ℂ} (h : MvNEquiv p q) :
    MvNEquiv (fun x => (p x).map (starRingEnd ℂ)) (fun x => (q x).map (starRingEnd ℂ)) := by
  obtain ⟨hp, hq, v, hc, h1, h2⟩ := h
  have hs : ∀ {m n : Type _} (a : Matrix m n ℂ),
      (a.map (starRingEnd ℂ))ᴴ = aᴴ.map (starRingEnd ℂ) := fun a => rfl
  refine ⟨fun x => ?_, fun x => ?_, fun x => (v x).map (starRingEnd ℂ),
    hc.matrix_map Complex.continuous_conj, fun x => ?_, fun x => ?_⟩
  · rw [← Matrix.map_mul, hp]
  · rw [← Matrix.map_mul, hq]
  · refine (congrArg (· * _) (hs (v x))).trans (Matrix.map_mul.symm.trans ?_)
    rw [h1]
  · refine (congrArg (_ * ·) (hs (v x))).trans (Matrix.map_mul.symm.trans ?_)
    rw [h2]

/-- The family of the complex conjugate projections. -/
def Proj.conj {N : ℕ} (P : Proj X N) : Proj X N :=
  ⟨⟨fun x => (P x).map (starRingEnd ℂ), P.continuous.matrix_map Complex.continuous_conj⟩,
    fun x => Matrix.map_mul.symm.trans (congrArg (Matrix.map · _) (P.mul_self x)),
    fun x => congrArg (Matrix.map · (starRingEnd ℂ)) (P.conjTranspose_eq x)⟩

theorem Proj.conj_apply {N : ℕ} (P : Proj X N) (x : X) :
    P.conj x = (P x).map (starRingEnd ℂ) := rfl

theorem Proj.conj_blockSum {N M : ℕ} (P : Proj X N) (Q : Proj X M) :
    (P.blockSum Q).conj = P.conj.blockSum Q.conj := Proj.ext fun x => by
  rw [conj_apply, blockSum_apply, blockSum_apply, reindex_apply, reindex_apply, ← submatrix_map,
    fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
  rfl

theorem Proj.conj_kron {N M : ℕ} (P : Proj X N) (Q : Proj X M) :
    (P.kron Q).conj = P.conj.kron Q.conj := Proj.ext fun x => by
  rw [conj_apply, kron_apply, kron_apply]
  ext i j
  exact map_mul (starRingEnd ℂ) _ _

theorem Proj.conj_one (N : ℕ) : (Proj.one X N).conj = Proj.one X N :=
  Proj.ext fun _ => Matrix.map_one _ (map_zero _) (map_one _)

/-- Complex conjugation on the semiring of the classes of families of projections. -/
def Vect.conj : Vect X →+* Vect X where
  toFun := Quotient.map (fun a => ⟨a.1, a.2.conj⟩) fun _ _ h => MvNEquiv.map_star h
  map_one' := congrArg Proj.toVect (Proj.conj_one 1)
  map_mul' a b := by
    induction a using Vect.ind with | h N P => ?_
    induction b using Vect.ind with | h M Q => ?_
    exact congrArg Proj.toVect (Proj.conj_kron P Q)
  map_zero' := Proj.toVect_eq_toVect (Proj.mvnEquiv_zero_of_eq_zero
    (fun _ => Matrix.map_zero _ (map_zero _)) 0)
  map_add' a b := by
    induction a using Vect.ind with | h N P => ?_
    induction b using Vect.ind with | h M Q => ?_
    exact congrArg Proj.toVect (Proj.conj_blockSum P Q)

/-- **Complex conjugation** on the ring `K(X)`. -/
def conjK : K X →+* K X := K.liftRingHom (Vect.toK.comp Vect.conj)

theorem conjK_toK {N : ℕ} (P : Proj X N) : conjK P.toK = P.conj.toK := K.liftRingHom_toK _ _

/-- Complex conjugation is natural. -/
theorem conjK_pull (f : C(X, Y)) (a : K Y) : conjK (pull f a) = pull f (conjK a) :=
  DFunLike.congr_fun (K.ringHom_ext (f := conjK.comp (pull f)) (g := (pull f).comp conjK)
    fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, pull_toK, conjK_toK, conjK_toK, pull_toK]
      rfl) a

end Involution

/-! ### The Bott class -/

section Bott

variable (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem trace_bottClutch_idem (q : X × Sphere2) : ((bottClutch X).idem q).trace = 1 := by
  obtain ⟨p, rfl⟩ := suspMap_surjective q
  rw [ClutchPath.idem_suspMap, ClutchPath.cyl_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    inv_mul_of_det_ne_zero ((bottClutch X).det_ne_zero _), Matrix.one_mul]
  change (trivBase X Unit p.1).trace = 1
  simp [trivBase, IdemFamily.blockDiag_apply, trace, Fintype.sum_sum_type]

/-- The rotation of the plane by a right angle. -/
def planeTurn : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ := fromBlocks 0 1 (-1) 0

/-- For a self-adjoint matrix `e` of size 2 with trace 1, the conjugate matrix of `e` is similar to
`1 - e`. -/
theorem planeTurn_conj {e : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ} (h : eᴴ = e) (ht : e.trace = 1) :
    planeTurn * e.map (starRingEnd ℂ) * planeTurnᴴ = 1 - e := by
  have h1 : e.map (starRingEnd ℂ) = eᵀ := by
    conv_rhs => rw [← h]
    rfl
  have h2 : e (Sum.inl ()) (Sum.inl ()) + e (Sum.inr ()) (Sum.inr ()) = 1 := by
    simpa [trace, Fintype.sum_sum_type] using ht
  rw [h1]
  ext i j
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases j with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
    simp [planeTurn, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_conjTranspose] <;>
    linear_combination h2

theorem planeTurn_mul : planeTurnᴴ * planeTurn = 1 := by
  simp [planeTurn, fromBlocks_conjTranspose, fromBlocks_multiply]

/-- **The conjugate of the Hopf bundle**: `[H̄] = 2 - [H]` in `K(X × S²)`. -/
theorem conjK_bottK : conjK (bottK X) = 2 - bottK X := by
  let e := (bottClutch X).idem
  have he : ∀ q, (e q)ᴴ = e q := bottClutch_idem_conjTranspose
  have hk : e.kaplansky = e := IdemFamily.kaplansky_eq_self e he
  let σ := Fintype.equivFin (Unit ⊕ Unit)
  have hP : ∀ q, e.toProj.conj q = reindex σ σ ((e q).map (starRingEnd ℂ)) := fun q => by
    change (reindex σ σ (e.kaplansky q)).map _ = _
    rw [hk]
    rfl
  have hq : ∀ q, planeTurn * (e q).map (starRingEnd ℂ) * planeTurnᴴ = e.compl q := fun q =>
    planeTurn_conj (he q) (trace_bottClutch_idem X q)
  have hs : ∀ q, ((e q).map (starRingEnd ℂ))ᴴ = (e q).map (starRingEnd ℂ) := fun q =>
    congrArg (Matrix.map · (starRingEnd ℂ)) (he q)
  have hm : ∀ q, (e q).map (starRingEnd ℂ) * (e q).map (starRingEnd ℂ) =
      (e q).map (starRingEnd ℂ) := fun q =>
    Matrix.map_mul.symm.trans (congrArg (Matrix.map · _) (e.mul_self q))
  have h1 : MvNEquiv (fun q => (e q).map (starRingEnd ℂ)) (fun q => e.compl q) := by
    refine ⟨hm, e.compl.mul_self, fun q => planeTurn * (e q).map (starRingEnd ℂ),
      continuous_const.matrix_mul (e.continuous.matrix_map Complex.continuous_conj),
      fun q => ?_, fun q => ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ planeTurn, planeTurn_mul,
        Matrix.one_mul, hs, hm]
    · rw [conjTranspose_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ planeTurnᴴ, hm,
        ← Matrix.mul_assoc, hq]
  have h2 : MvNEquiv (fun q => e.compl q) e.toProj.conj := by
    refine h1.symm.trans ?_
    have h3 := mvnEquiv_reindex (e.continuous.matrix_map Complex.continuous_conj) hm hs σ
    convert h3 using 1
    exact funext hP
  have h4 : e.compl.toK = e.toProj.conj.toK := by
    refine IdemFamily.toK_eq_of_selfAdjoint _ (fun q => ?_) _ h2
    rw [IdemFamily.compl_apply, conjTranspose_sub, conjTranspose_one, he]
  refine (conjK_toK e.toProj).trans (h4.symm.trans ((IdemFamily.toK_compl e).trans ?_))
  simp only [Fintype.card_sum, Fintype.card_unit]
  norm_num
  rfl

end Bott

/-! ### Invariant elements -/

section Sign

/-- Every element `a` of `K(Y)` for which `ā - ε a` is a multiple of the unit is a multiple of the
unit. For `ε = 1` this says that the elements invariant under conjugation are the multiples of the
unit, if this holds for the restrictions to a point. -/
def ConjSign (ε : ℤ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (a : K Y) (m : ℤ), conjK a = ε • a + m → ∃ m' : ℤ, a = m'

theorem ConjSign.of_homeomorph {ε : ℤ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ConjSign ε X) (e : X ≃ₜ Y) : ConjSign ε Y := fun a m ha => by
  obtain ⟨m', hm'⟩ := h (pull ⟨e, e.continuous⟩ a) m (by
    rw [conjK_pull, ha, map_add, map_zsmul, map_intCast])
  refine ⟨m', ?_⟩
  have h1 := congrArg (pull ⟨e.symm, e.symm.continuous⟩) hm'
  rw [map_intCast, ← RingHom.comp_apply, ← pull_comp] at h1
  rw [← h1, show ContinuousMap.comp ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩ = .id Y from
    ContinuousMap.ext e.apply_symm_apply, pull_id, RingHom.id_apply]

/-- The elements of the K-theory of a point have no torsion. -/
theorem eq_zero_of_two_mul_eq_zero {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ContractibleSpace X] {a : K X} (h : 2 * a = 0) : a = 0 := by
  obtain ⟨m, rfl⟩ := K.exists_eq_intCast_of_contractible a
  have h1 := congrArg (K.rankAt (Classical.arbitrary X)) h
  rw [map_mul, map_intCast, map_zero, map_ofNat] at h1
  rw [show m = 0 by simpa using h1, Int.cast_zero]

theorem conjK_eq_self_of_contractible {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ContractibleSpace X] (a : K X) : conjK a = a := by
  obtain ⟨m, rfl⟩ := K.exists_eq_intCast_of_contractible a
  rw [map_intCast]

/-- The elements of `K(S²)` which are invariant under conjugation are the multiples of the unit. -/
theorem conjSign_sphere2 : ConjSign 1 Sphere2 := by
  refine ConjSign.of_homeomorph (X := PUnit.{1} × Sphere2) (fun a m ha => ?_)
    (Homeomorph.punitProd Sphere2)
  obtain ⟨⟨b, c⟩, rfl⟩ := (bottSplitEquiv PUnit.{1}).surjective a
  rw [one_smul, bottSplitEquiv_apply, map_add, map_mul, map_sub, map_one, conjK_pull, conjK_pull,
    conjK_eq_self_of_contractible, conjK_eq_self_of_contractible, conjK_bottK] at ha
  have h1 : bottSplitHom PUnit.{1} ((m : K PUnit.{1}), 2 * c) = bottSplitHom PUnit.{1} (0, 0) := by
    rw [bottSplitHom_apply, bottSplitHom_apply, map_mul, map_ofNat, map_intCast, map_zero]
    linear_combination -ha
  have h2 : c = 0 := eq_zero_of_two_mul_eq_zero (Prod.ext_iff.1 (bottSplitHom_injective _ h1)).2
  obtain ⟨k, rfl⟩ := K.exists_eq_intCast_of_contractible b
  exact ⟨k, by rw [bottSplitEquiv_apply, h2, map_zero, zero_mul, add_zero, map_intCast]⟩

/-- An element of `K(S²)` whose restriction to a point vanishes is mapped to its negative by the
conjugation. -/
theorem conjK_eq_neg_of_sphere2 {b : K Sphere2} (s : Sphere2)
    (hb : pull (ContinuousMap.const PUnit.{1} s) b = 0) : conjK b = -b := by
  let p : C(PUnit.{1} × Sphere2, Sphere2) := ⟨Prod.snd, continuous_snd⟩
  let j : C(Sphere2, PUnit.{1} × Sphere2) := ⟨fun s => (PUnit.unit, s), by fun_prop⟩
  let c : C(Sphere2, PUnit.{1}) := .const _ PUnit.unit
  obtain ⟨⟨u, v⟩, huv⟩ := (bottSplitEquiv PUnit.{1}).surjective (pull p b)
  have h1 : b = pull c u + pull c v * (pull j (bottK PUnit.{1}) - 1) := by
    have h2 := congrArg (pull j) huv
    rw [← RingHom.comp_apply (pull j), ← pull_comp, bottSplitEquiv_apply, map_add, map_mul,
      map_sub, map_one, ← RingHom.comp_apply, ← RingHom.comp_apply, ← pull_comp] at h2
    exact (congrArg (fun f : K Sphere2 →+* K Sphere2 => f b) (pull_id (X := Sphere2))).symm.trans
      h2.symm
  have h2 : conjK b = pull c (2 * u) - b := by
    rw [h1, map_add, map_mul, map_sub, map_one, conjK_pull, conjK_pull, conjK_pull,
      conjK_eq_self_of_contractible, conjK_eq_self_of_contractible, conjK_bottK, map_sub, map_ofNat,
      map_mul, map_ofNat]
    ring
  have h3 : 2 * u = 0 := by
    have h4 := congrArg (pull (ContinuousMap.const PUnit.{1} s)) h2
    rw [← conjK_pull, hb, map_zero, map_sub, hb, sub_zero, ← RingHom.comp_apply, ← pull_comp] at h4
    exact ((congrArg (fun f : K PUnit.{1} →+* K PUnit.{1} => f (2 * u))
      (pull_id (X := PUnit.{1}))).symm.trans h4.symm)
  rw [h2, h3, map_zero, zero_sub]

end Sign

/-! ### Spheres of even dimension -/

section Spheres

open BurnsideRing PointedGSpace

variable {G : Type} [Group G] [Subsingleton G]

/-- The class in `K(S²)` which defines the periodicity isomorphisms. -/
def planeBott : K Sphere2 := complexKEquiv Sphere2 BurnsideRing.bottK

theorem unitKEquiv_bottClass (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y] :
    unitKEquiv G (SphereProd G Y) (bottClass G Y) =
      pull (⟨Prod.snd, continuous_snd⟩ : C(Y × Sphere2, Sphere2)) planeBott := by
  refine Eq.trans ?_ (complexKEquiv_natural
    (⟨Prod.snd, continuous_snd⟩ : C(Y × Sphere2, Sphere2)) BurnsideRing.bottK)
  refine congrArg (complexKEquiv (Y × Sphere2)) ?_
  let l : MulActionHom (1 : Unit →* Unit) (TrivialGSpace Unit (SphereProd G Y))
    (TrivialGSpace Unit Sphere2) := ⟨fun p => p.2, fun _ _ => rfl⟩
  refine (resK_resK (sphereSnd G Y) (continuous_sphereSnd G Y) (unitMap G (SphereProd G Y))
    continuous_id l continuous_snd (fun _ => rfl) (fun _ => rfl) BurnsideRing.bottK).trans ?_
  rfl

theorem pull_const_planeBott :
    pull (ContinuousMap.const PUnit.{1} (spherePole OneElementGroup)) planeBott = 0 := by
  let _ : MulAction OneElementGroup PUnit.{1} :=
    { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have h := congrArg (unitKEquiv OneElementGroup PUnit.{1})
    (pull_poleIncl_bottClass (G := OneElementGroup) (X := PUnit.{1}))
  rw [unitKEquiv_pull, map_zero, unitKEquiv_bottClass] at h
  refine Eq.trans ?_ h
  exact DFunLike.congr_fun (pull_comp (⟨Prod.snd, continuous_snd⟩ : C(PUnit.{1} × Sphere2, Sphere2))
    ⟨fun _ => (PUnit.unit, spherePole OneElementGroup), continuous_const⟩) planeBott

theorem conjK_planeBott : conjK planeBott = -planeBott :=
  conjK_eq_neg_of_sphere2 _ pull_const_planeBott

/-- **Periodicity and conjugation**: the external product with the Bott class changes the sign. -/
theorem ConjSign.suspension {ε : ℤ} {Y : PointedGSpace.{0} G} (hY : IsCompactT2 Y)
    (h : ConjSign ε Y) : ConjSign (-ε) ((PointedGSpace.suspension (TrivialRep G 2)).obj Y) := by
  have := hY.compactSpace
  have hS := hY.suspension 2
  have := hS.compactSpace
  intro w m hw
  let S := (PointedGSpace.suspension (TrivialRep G 2)).obj Y
  let bS : C(PUnit.{1}, S) := ⟨baseMap S, continuous_const⟩
  let bY : C(PUnit.{1}, Y) := ⟨baseMap Y, continuous_const⟩
  obtain ⟨k, hk⟩ := K.exists_eq_intCast_of_contractible (pull bS w)
  -- the reduced element
  let w' : K S := w - k
  have hw0 : pull bS w' = 0 := by rw [map_sub, map_intCast, hk, sub_self]
  have hw' : conjK w' = (-ε) • w' := by
    have h1 : conjK w' = (-ε) • w' + ((m - k + (-ε) * k : ℤ) : K S) := by
      rw [map_sub, map_intCast, hw]
      push_cast [w', smul_sub, zsmul_eq_mul]
      ring
    have h2 := congrArg (pull bS) h1
    rw [← conjK_pull, hw0, map_zero, map_add, map_zsmul, hw0, smul_zero, zero_add,
      map_intCast] at h2
    have h3 : (((m - k + (-ε) * k : ℤ)) : ℤ) = 0 := by
      have h4 := congrArg (K.rankAt PUnit.unit) h2
      rw [map_zero, map_intCast] at h4
      exact_mod_cast h4.symm
    rw [h1, h3, Int.cast_zero, add_zero]
  have hbase : ∀ (Z : PointedGSpace.{0} G) [CompactSpace Z] (x : ContinuousK G Z),
      x ∈ reducedContinuousK Z ↔
        pull (⟨baseMap Z, continuous_const⟩ : C(PUnit.{1}, Z)) (unitKEquiv G Z x) = 0 :=
    fun Z _ x => by
      rw [mem_reducedContinuousK, ← unitKEquiv_pull (baseMap Z) continuous_const,
        map_eq_zero_iff _ (RingEquiv.injective _)]
  let z : reducedContinuousK S := ⟨(unitKEquiv G S).symm w', (hbase S _).2 (by
    rw [RingEquiv.apply_symm_apply]; exact hw0)⟩
  obtain ⟨y, hy⟩ := (bottEquiv hY).surjective z
  let q : C(Y × Sphere2, S) := ⟨sphereQuot Y, continuous_sphereQuot Y⟩
  let p : C(Y × Sphere2, Y) := ⟨Prod.fst, continuous_fst⟩
  let s : C(Y × Sphere2, Sphere2) := ⟨Prod.snd, continuous_snd⟩
  let u := unitKEquiv G Y y.1
  let U : ContinuousK G (SphereProd G Y) ≃+* K (Y × Sphere2) := unitKEquiv G (SphereProd G Y)
  have hprod : ∀ a : ContinuousK G Y, U (bottProd G Y a) =
      pull p (unitKEquiv G Y a) * pull s planeBott := fun a =>
    (congrArg U (bottProd_apply a)).trans ((map_mul U _ _).trans (congrArg₂ (· * ·)
      (unitKEquiv_pull (BurnsideRing.sphereFst G Y) BurnsideRing.continuous_sphereFst a)
        (unitKEquiv_bottClass Y)))
  have h1 : pull q w' = pull p u * pull s planeBott := by
    have h2 := (congrArg U (pull_bottEquiv hY y)).trans (hprod y.1)
    rw [hy] at h2
    refine Eq.trans ?_
      ((unitKEquiv_pull (sphereQuot Y) (continuous_sphereQuot Y) z.1).symm.trans h2)
    exact congrArg (pull q) (RingEquiv.apply_symm_apply _ _).symm
  have h2 : pull p (conjK u - ε • u) * pull s planeBott = 0 := by
    have h3 := congrArg conjK h1
    rw [conjK_pull, hw', map_zsmul, h1, map_mul, conjK_pull, conjK_pull, conjK_planeBott,
      map_neg] at h3
    rw [map_sub, map_zsmul, sub_mul, smul_mul_assoc]
    rw [neg_smul, mul_neg, neg_inj] at h3
    rw [h3, sub_self]
  have h3 : conjK u = ε • u := by
    have h4 : bottProd G Y ((unitKEquiv G Y).symm (conjK u - ε • u)) = bottProd G Y 0 :=
      U.injective (by
        rw [hprod, RingEquiv.apply_symm_apply, h2]
        exact ((congrArg U (map_zero _)).trans (map_zero U)).symm)
    have h5 := bottProd_injective h4
    rw [EmbeddingLike.map_eq_zero_iff] at h5
    exact sub_eq_zero.1 h5
  obtain ⟨m', hm'⟩ := h u 0 (by rw [h3, Int.cast_zero, add_zero])
  have h6 : m' = 0 := by
    have h7 := (hbase Y _).1 y.2
    have h8 := congrArg (K.rankAt PUnit.unit) ((congrArg (pull bY) hm').symm.trans h7)
    rw [map_intCast, map_intCast, map_zero] at h8
    exact_mod_cast h8
  have h7 : y = 0 := Subtype.ext ((EmbeddingLike.map_eq_zero_iff (f := unitKEquiv G Y)).1 (by
    rw [show unitKEquiv G Y y.1 = m' from hm', h6, Int.cast_zero]))
  have h8 : z = 0 := by rw [← hy, h7]; exact LinearEquiv.map_zero _
  have h9 : w' = 0 := (EmbeddingLike.map_eq_zero_iff (f := (unitKEquiv G S).symm)).1
    (congrArg Subtype.val h8)
  exact ⟨k, sub_eq_zero.1 h9⟩

theorem conjSign_onePoint (n : ℕ) :
    ConjSign ((-1) ^ n) (OnePoint (TrivialRep OneElementGroup (2 * n + 2))) := by
  induction n with
  | zero => exact conjSign_sphere2.of_homeomorph (sphereCoord OneElementGroup)
  | succ n ih =>
    have h1 := (ih.of_homeomorph (smashZeroSphere OneElementGroup
      (TrivialRep OneElementGroup (2 * n + 2)))).suspension
        (Y := (PointedGSpace.suspension (TrivialRep OneElementGroup (2 * n + 2))).obj
          unitZeroSphere) (isCompactT2_unitSphere (2 * n + 2))
    have h2 := (h1.of_homeomorph (sphereSumHomeomorph unitZeroSphere.smul_pt
      (joinCoord OneElementGroup (Nat.add_comm 2 (2 * n + 2))))).of_homeomorph
        (smashZeroSphere OneElementGroup (TrivialRep OneElementGroup (2 * n + 2 + 2))).symm
    rw [pow_succ, mul_neg_one]
    exact h2

/-- **Conjugation in the K-theory of a sphere of dimension `4j + 2`**: the elements `a` for which
`ā - a` is a multiple of the unit are the multiples of the unit. -/
theorem conjSign_sphere (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {j : ℕ} (hE : Module.finrank ℝ E = 4 * j + 3) :
    ConjSign 1 (sphere (0 : E) 1) := by
  have h1 : Module.finrank ℝ (TrivialRep OneElementGroup (2 * (2 * j) + 2)) = 2 * (2 * j) + 2 :=
    Module.finrank_fin_fun ℝ (n := 2 * (2 * j) + 2)
  obtain ⟨e⟩ := nonempty_onePoint_homeomorph_sphere
    (V := TrivialRep OneElementGroup (2 * (2 * j) + 2)) (E := E) (by rw [h1, hE]; ring)
  have h2 := (conjSign_onePoint (2 * j)).of_homeomorph e
  rwa [pow_mul, neg_one_sq, one_pow] at h2

/-- **Elements invariant under conjugation**: an element `a` of `K(S^{4j+2})` with `ā = a` is a
multiple of the unit. -/
theorem exists_eq_intCast_of_conjK_eq (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {j : ℕ} (hE : Module.finrank ℝ E = 4 * j + 3) {a : K (sphere (0 : E) 1)}
    (ha : conjK a = a) : ∃ m : ℤ, a = m :=
  conjSign_sphere E hE a 0 (by rw [one_smul, Int.cast_zero, add_zero, ha])

end Spheres

end TopComb.KTheory

/-! ### Conjugation and clutching functions -/

namespace TopComb

open LinearBundle KTheory CategoryTheory Bundle TopVectorBundle
open Algebra (GrothendieckAddGroup)
open scoped unitInterval TensorProduct TauCeti.Complexification

section Clutching

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]

/-- **Bundles with a conjugation**: let `C` be the complex vector bundle over `SX` with clutching
function `f : X → GL(V)`, and let the automorphisms `f(x)` commute with an involution `κ` of `V`
which is conjugate linear. Then the class of `C` in `K(SX)` is invariant under conjugation. -/
theorem IsClutching.exists_conjK_eq {C : TopVectorBundle.{0, 0, 0} ℂ (Suspension X)}
    {f : X → V ≃ₗ[ℂ] V} (hf : IsContinuousFamily f) (h : IsClutching C f)
    (κ : V →ₛₗ[starRingEnd ℂ] V) (hκ : ∀ v, κ (κ v) = v) (hκc : Continuous κ)
    (hfκ : ∀ x v, f x (κ v) = κ (f x v)) :
    ∃ a : K (Suspension X), kBundleEquiv _ a = GrothendieckAddGroup.of C.cls ∧ conjK a = a := by
  obtain ⟨N, P, hP⟩ := TopVectorBundle.exists_splits C
  let C' := TopVectorBundle.ofProj P.conj
  have hP' : C'.Splits P.conj.toFun := TopVectorBundle.splits_ofProj P.conj
  refine ⟨P.toK, kBundleEquiv_toK hP, ?_⟩
  suffices hiso : Nonempty (C' ≅ C) by
    obtain ⟨φ⟩ := hiso
    refine (conjK_toK P).trans ((kBundleEquiv _).injective ?_)
    rw [kBundleEquiv_toK hP, kBundleEquiv_toK hP', TopVectorBundle.cls_eq_cls_iff.2 ⟨φ⟩]
  suffices h' : IsClutching C' f by
    exact h'.nonempty_iso_of_homotopy h hf (H := fun p => f p.1) (hf.comp continuous_fst)
      (fun _ => rfl) fun _ => rfl
  obtain ⟨i, r, hir, hri⟩ := hP
  obtain ⟨i', r', hir', hri'⟩ := hP'
  obtain ⟨M, c₀, c₁, hM, h0, h1⟩ := h
  let ι : ∀ s, C.Fiber s →ₗ[ℂ] (Fin N → ℂ) := fun s => TopVectorBundle.Hom.app i s
  let ρ : ∀ s, (Fin N → ℂ) →ₗ[ℂ] C.Fiber s := fun s => TopVectorBundle.Hom.app r s
  let ι' : ∀ s, C'.Fiber s →ₗ[ℂ] (Fin N → ℂ) := fun s => TopVectorBundle.Hom.app i' s
  let ρ' : ∀ s, (Fin N → ℂ) →ₗ[ℂ] C'.Fiber s := fun s => TopVectorBundle.Hom.app r' s
  have hρι : ∀ s v, ρ s (ι s v) = v := fun s v =>
    LinearMap.congr_fun (congrArg (fun f : C ⟶ C => TopVectorBundle.Hom.app f s) hir) v
  have hρι' : ∀ s v, ρ' s (ι' s v) = v := fun s v =>
    LinearMap.congr_fun (congrArg (fun f : C' ⟶ C' => TopVectorBundle.Hom.app f s) hir') v
  have hιρ : ∀ s (v : Fin N → ℂ), ι s (ρ s v) = P s *ᵥ v := fun s v =>
    (LinearMap.congr_fun (congrArg (fun f : coordinateBundle _ N ⟶ coordinateBundle _ N =>
      TopVectorBundle.Hom.app f s) hri) v).trans (coordinateMap_matrixHom P.toFun s v)
  have hιρ' : ∀ s (v : Fin N → ℂ), ι' s (ρ' s v) = P.conj s *ᵥ v := fun s v =>
    (LinearMap.congr_fun (congrArg (fun f : coordinateBundle _ N ⟶ coordinateBundle _ N =>
      TopVectorBundle.Hom.app f s) hri') v).trans (coordinateMap_matrixHom P.conj.toFun s v)
  have hstar : ∀ s (v : Fin N → ℂ), P.conj s *ᵥ star v = star (P s *ᵥ v) := fun s v =>
    funext fun j => by
      simp [Matrix.mulVec, dotProduct, Proj.conj_apply]
  let φ := TopVectorBundle.productHomeomorph ℂ (Suspension X) (Fin N → ℂ)
  let T : C.Total → C'.Total := fun e => ⟨e.proj, ρ' e.proj (star (ι e.proj e.2))⟩
  have hT : Continuous T :=
    r'.continuous_total.comp (φ.symm.continuous.comp ((C.continuous_proj).prodMk
      (continuous_star.comp (continuous_snd.comp (φ.continuous.comp i.continuous_total)))))
  let L : ∀ p : X × I, V →ₗ[ℂ] C'.Fiber (.mk p.1 p.2) := fun p =>
    { toFun := fun v => ρ' _ (star (ι _ (M p (κ v))))
      map_add' := fun v w => by
        rw [map_add, map_add, map_add]
        exact (congrArg (ρ' _) (star_add _ _)).trans (map_add _ _ _)
      map_smul' := fun a v => by
        rw [map_smulₛₗ, map_smul, map_smul]
        refine (congrArg (ρ' _) ((star_smul _ _).trans ?_)).trans (map_smul (ρ' _) a _)
        exact congrArg (· • _) (Complex.conj_conj a) }
  have hιL : ∀ p v, ι' _ (L p v) = star (ι _ (M p (κ v))) := fun p v => by
    refine (hιρ' _ _).trans ((hstar _ _).trans (congrArg star ?_))
    exact (hιρ _ _).symm.trans (congrArg (ι _) (hρι _ _))
  have hLi : ∀ p, Injective (L p) := fun p v w hvw => by
    have h2 := (hιL p v).symm.trans ((congrArg (ι' _) hvw).trans (hιL p w))
    have h3 := congrArg (ρ (.mk p.1 p.2)) (star_injective h2)
    rw [hρι, hρι] at h3
    exact ((hκ v).symm.trans (congrArg κ ((M p).injective h3))).trans (hκ w)
  have hLs : ∀ p, Surjective (L p) := fun p w => by
    refine ⟨κ ((M p).symm (ρ _ (star (ι' _ w)))), ?_⟩
    refine (hρι' _ _).symm.trans (Eq.trans (congrArg (ρ' _) ?_) (hρι' _ w))
    refine (hιL p _).trans ?_
    rw [hκ, LinearEquiv.apply_symm_apply]
    refine (congrArg star (hιρ _ _)).trans ((hstar _ _).symm.trans ?_)
    refine (congrArg (P.conj _ *ᵥ ·) (star_star _)).trans ((hιρ' _ _).symm.trans ?_)
    exact congrArg (ι' _) (hρι' _ w)
  refine ⟨fun p => .ofBijective (L p) ⟨hLi p, hLs p⟩, fun v => T (c₀ (κ v)),
    fun v => T (c₁ (κ v)), ?_, fun x v => ?_, fun x v => ?_⟩
  · exact hT.comp (hM.comp (continuous_fst.prodMk (hκc.comp continuous_snd)))
  · exact congrArg T (h0 x (κ v))
  · exact congrArg T ((h1 x (κ v)).trans (congrArg c₁ (hfκ x v)))

end Clutching

/-! ### Real bundles over spheres of dimension `4j + 2` -/

section Real

/-- The conjugation of the complexification of a real vector space. -/
def complexifiedConj (V : Type) [AddCommGroup V] [Module ℝ V] :
    ComplexifiedSpace V →ₛₗ[starRingEnd ℂ] ComplexifiedSpace V :=
  { (TensorProduct.map Complex.conjAe.toLinearMap (LinearMap.id : V →ₗ[ℝ] V) :
      ℂ ⊗[ℝ] V →ₗ[ℝ] ℂ ⊗[ℝ] V) with
    map_smul' := fun a v => by
      change TensorProduct.map Complex.conjAe.toLinearMap (LinearMap.id : V →ₗ[ℝ] V)
        (a • (show ℂ ⊗[ℝ] V from v)) = starRingEnd ℂ a • TensorProduct.map
          Complex.conjAe.toLinearMap (LinearMap.id : V →ₗ[ℝ] V) (show ℂ ⊗[ℝ] V from v)
      induction (show ℂ ⊗[ℝ] V from v) using TensorProduct.inductionOn with
      | tmul z v => simp [TensorProduct.smul_tmul']
      | add v w hv hw => rw [smul_add, map_add, map_add, hv, hw, smul_add] }

variable (V : Type) [AddCommGroup V] [Module ℝ V]

theorem complexifiedConj_conj (v : ComplexifiedSpace V) :
    complexifiedConj V (complexifiedConj V v) = v := by
  change TensorProduct.map Complex.conjAe.toLinearMap (LinearMap.id : V →ₗ[ℝ] V)
    (TensorProduct.map Complex.conjAe.toLinearMap (LinearMap.id : V →ₗ[ℝ] V)
      (show ℂ ⊗[ℝ] V from v)) = (show ℂ ⊗[ℝ] V from v)
  induction (show ℂ ⊗[ℝ] V from v) using TensorProduct.inductionOn with
  | tmul z v => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw]

variable {V}

theorem complexifiedEquiv_conj (e : V ≃ₗ[ℝ] V) (v : ComplexifiedSpace V) :
    complexifiedEquiv e (complexifiedConj V v) = complexifiedConj V (complexifiedEquiv e v) := by
  change LinearMap.baseChange ℂ e.toLinearMap (TensorProduct.map Complex.conjAe.toLinearMap
      (LinearMap.id : V →ₗ[ℝ] V) (show ℂ ⊗[ℝ] V from v)) =
    TensorProduct.map Complex.conjAe.toLinearMap (LinearMap.id : V →ₗ[ℝ] V)
      (LinearMap.baseChange ℂ e.toLinearMap (show ℂ ⊗[ℝ] V from v))
  induction (show ℂ ⊗[ℝ] V from v) using TensorProduct.inductionOn with
  | tmul z v => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]

/-- **Real vector bundles over a sphere of dimension `4j + 2`**, as the suspension of a sphere of
dimension `4j + 1`: `2 a` is a multiple of the class of the trivial line bundle for all `a`. -/
theorem exists_two_nsmul_eq_suspension_sphere (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {j : ℕ} (hE : Module.finrank ℝ E = 4 * j + 2)
    (a : TopVectorBundle.KGroup.{0, 0, 0} ℝ (Suspension (sphere (0 : E) 1))) :
    ∃ m : ℤ, 2 • a = m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty (sphere (0 : E) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hs : ConjSign 1 (Suspension (sphere (0 : E) 1)) :=
    (conjSign_sphere (WithLp 2 (E × ℝ)) (j := j)
      (by rw [finrank_withLp_prod_real, hE])).of_homeomorph
      (Suspension.sphereHomeomorph E).symm
  have h : ∀ D : TopVectorBundle.{0, 0, 0} ℝ (Suspension (sphere (0 : E) 1)), ∃ m : ℤ,
      2 • (GrothendieckAddGroup.of D.cls : TopVectorBundle.KGroup.{0, 0, 0} ℝ _) =
        m • GrothendieckAddGroup.of (TopVectorBundle.lineClass ℝ _) := fun D => by
    obtain ⟨n, f, hf, h⟩ := exists_isClutching_of_bundle D
    obtain ⟨C, hC⟩ := exists_isClutching hf.complexified
    have : ContinuousSMul ℝ (ComplexifiedSpace (Fin n → ℝ)) := IsScalarTower.continuousSMul ℂ
    have hc : Continuous (complexifiedConj (Fin n → ℝ)) :=
      ({ (complexifiedConj (Fin n → ℝ)).toAddMonoidHom with
        map_smul' := fun a v => by
          change complexifiedConj (Fin n → ℝ) (a • v) = a • complexifiedConj (Fin n → ℝ) v
          rw [← algebraMap_smul ℂ a v, map_smulₛₗ, ← algebraMap_smul ℂ a]
          exact congrArg (· • _) (Complex.conj_ofReal a) } :
        ComplexifiedSpace (Fin n → ℝ) →ₗ[ℝ]
          ComplexifiedSpace (Fin n → ℝ)).continuous_of_finiteDimensional
    obtain ⟨b, hb, hb'⟩ := hC.exists_conjK_eq hf.complexified (complexifiedConj _)
      (complexifiedConj_conj _) hc fun x v => complexifiedEquiv_conj (f x) v
    obtain ⟨m, rfl⟩ := hs b 0 (by rw [one_smul, Int.cast_zero, add_zero, hb'])
    refine h.exists_two_nsmul_eq hC ((TopVectorBundle.exists_of_eq_zsmul_iff C).1 ⟨m, ?_⟩)
    rw [← hb, kBundleEquiv_intCast]
  obtain ⟨b, c, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of a
  obtain ⟨D, rfl⟩ := TopVectorBundle.cls_surjective b
  obtain ⟨D', rfl⟩ := TopVectorBundle.cls_surjective c
  obtain ⟨m, hm⟩ := h D
  obtain ⟨m', hm'⟩ := h D'
  exact ⟨m - m', by rw [smul_sub, hm, hm', sub_smul]⟩

end Real

end TopComb
