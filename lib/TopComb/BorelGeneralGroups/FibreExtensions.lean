module

public import TopComb.BorelGeneralGroups.Restriction
public import TopComb.SerreGeneralGroups.BorelLerayHirsch

/-!
# Cohomology extensions of the fibre and the Leray–Hirsch theorem for topological groups

Let `G` be a topological group, `(X, A)` a pair of `G`-spaces, `k` a commutative ring and
`j : (X, A) → (X_G, A_G)`, `x ↦ [e, x]`, the inclusion of a fibre of `X_G → BG`. A cohomology
extension of the fibre consists of linear maps `t : Hⁿ(X, A; k) → Hⁿ_G(X, A; k)` with `j^* t = id`.
If `H*(X, A; k)` is free and finitely generated in every degree, then

`φ_t : H*(BG; k) ⊗ H*(X, A; k) → H*_G(X, A; k)`, `u ⊗ v ↦ p_X^*(u) ⌣ t(v)`,

is an isomorphism of `H*(BG; k)`-modules. This is T. tom Dieck, *Transformation Groups*, de Gruyter
1987, III.(1.12)–(1.15).

* `TopComb.bijective_toModule_lift_of_basis`: a map on a direct sum of tensor products is bijective
  if it is bijective in the coordinates of a basis of the second factors;
* `TopComb.JoinBorel.IsFiberExtension`, `TopComb.JoinBorel.isFiberExtension_congr`: cohomology
  extensions of the fibre do not depend on the fibre;
* `TopComb.JoinBorel.extensionMap`, `TopComb.JoinBorel.extensionMap_baseAct`: the maps `φ_t`;
* `TopComb.JoinBorel.bijective_extensionMap`, `TopComb.JoinBorel.exists_extensionEquiv`: the
  Leray–Hirsch theorem in the single degrees and for the total cohomology;
* `TopComb.JoinBorel.exists_isFiberExtension`: existence of extensions.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti TopCat Module
open scoped DirectSum TensorProduct

namespace TopComb

section Algebra

variable {k : Type*} [CommRing k] {ι : ℕ → Type*} [∀ q, Fintype (ι q)] {U V : ℕ → Type*} {N : Type*}
  [∀ p, AddCommGroup (U p)] [∀ p, Module k (U p)] [∀ p, AddCommGroup (V p)] [∀ p, Module k (V p)]
  [AddCommGroup N] [Module k N]

/-- Let `b q` be finite bases of modules `V q`. A map on `⨁_{p + q = n} U p ⊗ V q`, given by
bilinear maps `Φ`, is bijective if the map `(u_{p,q,i}) ↦ ∑ Φ(u_{p,q,i}, b q i)` is bijective. -/
theorem bijective_toModule_lift_of_basis (b : ∀ q, Basis (ι q) k (V q)) {n : ℕ}
    (Φ : ∀ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, U pq.1.1 →ₗ[k] V pq.1.2 →ₗ[k] N)
    (h : Function.Bijective fun u : ∀ j : LHIndex ι n, U j.1.1.2 ↦
      ∑ j : LHIndex ι n, Φ ⟨(j.1.1.2, j.1.1.1), j.add_eq⟩ (u j) (b j.1.1.1 j.2)) :
    Function.Bijective (DirectSum.toModule k {pq : ℕ × ℕ // pq.1 + pq.2 = n} N
      fun pq ↦ TensorProduct.lift (Φ pq)) := by
  classical
  let T := DirectSum.toModule k {pq : ℕ × ℕ // pq.1 + pq.2 = n} N fun pq ↦ TensorProduct.lift (Φ pq)
  let c : (∀ j : LHIndex ι n, U j.1.1.2) →ₗ[k]
      ⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, U pq.1.1 ⊗[k] V pq.1.2 :=
    ∑ j : LHIndex ι n, DirectSum.lof k {pq : ℕ × ℕ // pq.1 + pq.2 = n}
      (fun pq ↦ U pq.1.1 ⊗[k] V pq.1.2) ⟨(j.1.1.2, j.1.1.1), j.add_eq⟩ ∘ₗ
        (TensorProduct.mk k (U j.1.1.2) (V j.1.1.1)).flip (b j.1.1.1 j.2) ∘ₗ LinearMap.proj j
  have hc (u : ∀ j : LHIndex ι n, U j.1.1.2) : T (c u) =
      ∑ j : LHIndex ι n, Φ ⟨(j.1.1.2, j.1.1.1), j.add_eq⟩ (u j) (b j.1.1.1 j.2) := by
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (DirectSum.toModule_lof k _ _).trans (TensorProduct.lift.tmul _ _)
  have hs : LinearMap.range c = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | of pq z =>
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
      | tmul x v =>
        obtain ⟨⟨p, q⟩, hpq⟩ := pq
        rw [← (b q).sum_repr v, TensorProduct.tmul_sum, map_sum]
        refine sum_mem fun i _ ↦ ?_
        let j : LHIndex ι n := ⟨⟨(q, p), (add_comm q p).trans hpq⟩, i⟩
        refine ⟨Pi.single j ((b q).repr v i • x), ?_⟩
        refine (LinearMap.sum_apply _ _ _).trans ((Finset.sum_eq_single j (fun j' _ hj ↦ ?_)
          (by simp)).trans ?_)
        · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Pi.single_eq_of_ne hj, map_zero, map_zero]
        · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
            LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.smul_tmul]
          rfl
  constructor
  · refine (injective_iff_map_eq_zero T).2 fun x hx ↦ ?_
    obtain ⟨u, rfl⟩ : x ∈ LinearMap.range c := hs ▸ trivial
    have hu : u = 0 := h.1 (((hc u).symm.trans hx).trans (by simp))
    rw [hu, map_zero]
  · intro y
    obtain ⟨u, hu⟩ := h.2 y
    exact ⟨c u, (hc u).trans hu⟩

end Algebra

section Total

open PairCohomology

/-- Let `g : X → Y` be a map, `(X, A)` a pair and `t q : V q → H^q(X, A; k)` linear maps on modules
`V q` with finite bases `b q`. If the Leray–Hirsch map of the classes `t(b q i)` is bijective in
degree `n`, so is `⨁_{p + q = n} Hᵖ(Y; k) ⊗ V q → Hⁿ(X, A; k)`, `u ⊗ v ↦ g^*(u) ⌣ t(v)`. -/
theorem bijective_toModule_of_pairLerayHirsch {k : Type} [CommRing k] {P : TopPair.{0}}
    {Y : TopCat.{0}} (g : P.fst ⟶ Y) {V : ℕ → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module k (V q)]
    (t : ∀ q, V q →ₗ[k] PairCohomology.Group k P q) {ι : ℕ → Type} [∀ q, Fintype (ι q)]
    (b : ∀ q, Basis (ι q) k (V q)) {n : ℕ} (h : Function.Bijective
      (pairLerayHirsch (ModuleCat.of k k) P g (fun q (i : ι q) ↦ t q (b q i)) n)) :
    Function.Bijective (DirectSum.toModule k {pq : ℕ × ℕ // pq.1 + pq.2 = n}
      (PairCohomology.Group k P n) fun pq ↦ TensorProduct.lift
        (((cup pq.2).comp (cohomologyMap g pq.1.1)).compl₂ (t pq.1.2))) := by
  let Φ (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) :
      CohomologyGroup k Y pq.1.1 →ₗ[k] V pq.1.2 →ₗ[k] PairCohomology.Group k P n :=
    ((cup pq.2).comp (cohomologyMap g pq.1.1)).compl₂ (t pq.1.2)
  have hΦ (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) u v :
      Φ pq u v = cup pq.2 (cohomologyMap g pq.1.1 u) (t pq.1.2 v) := rfl
  have he (u : ∀ j : LHIndex ι n, CohomologyGroup k Y j.1.1.2) :
      ∑ j : LHIndex ι n, Φ ⟨(j.1.1.2, j.1.1.1), j.add_eq⟩ (u j) (b j.1.1.1 j.2) =
        pairLerayHirsch (ModuleCat.of k k) P g (fun q (i : ι q) ↦ t q (b q i)) n u := by
    rw [pairLerayHirsch_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hΦ, TopPair.pullbackCup_apply]
    exact (SerrePages.pairSingularCup_rightUnitor_eq _ _ _).symm
  have h₁ : Function.Bijective fun u : ∀ j : LHIndex ι n, CohomologyGroup k Y j.1.1.2 ↦
      ∑ j : LHIndex ι n, Φ ⟨(j.1.1.2, j.1.1.1), j.add_eq⟩ (u j) (b j.1.1.1 j.2) := by
    rw [funext he]
    exact h
  exact bijective_toModule_lift_of_basis b Φ h₁

/-- Let `g : X → Y` be a map, `(X, A)` a pair and `t q : V q → H^q(X, A; k)` linear maps on free
modules `V q` that carry bases of the modules `V q` to a basis of `H*(X, A; k)` over `H*(Y; k)`.
Then `u ⊗ v ↦ g^*(u) ⌣ t(v)` is an isomorphism `H*(Y; k) ⊗ (⨁ V q) ≅ H*(X, A; k)` of
`H*(Y; k)`-modules. -/
theorem exists_tensorEquiv_of_basis {k : Type} [CommRing k] {P : TopPair.{0}} {Y : TopCat.{0}}
    (g : P.fst ⟶ Y) {V : ℕ → Type} [∀ q, AddCommGroup (V q)] [∀ q, Module k (V q)]
    (t : ∀ q, V q →ₗ[k] PairCohomology.Group k P q) {ι : ℕ → Type} (b : ∀ q, Basis (ι q) k (V q))
    (h : letI := SerrePages.pairPullbackModule (K := k) g
      ∃ B : Basis (Σ q, ι q) (CohomologyRing k Y) (Total k P),
        ∀ s, B s = of s.1 (t s.1 (b s.1 s.2))) :
    letI := SerrePages.pairPullbackModule (K := k) g
    ∃ φ : (CohomologyRing k Y ⊗[k] ⨁ q, V q) ≃ₗ[CohomologyRing k Y] Total k P,
      ∀ (p q n : ℕ) (h : p + q = n) (u : CohomologyGroup k Y p) (v : V q),
        φ (cohomologyOf p u ⊗ₜ DirectSum.lof k ℕ V q v) =
          of n (cup h (cohomologyMap g p u) (t q v)) := by
  classical
  let _ := SerrePages.pairPullbackModule (K := k) g
  have hdef (a : CohomologyRing k Y) (x : Total k P) : a • x = cohomologyRingMap g a • x := rfl
  have hcomm (a : CohomologyRing k Y) (r : k) (x : Total k P) : a • r • x = r • a • x := by
    rw [hdef, hdef, smul_comm]
  have hsmul (r : k) (a : CohomologyRing k Y) (x : Total k P) : (r • a) • x = r • a • x := by
    rw [hdef, hdef, map_smul, smul_assoc]
  have : IsScalarTower k (CohomologyRing k Y) (Total k P) := ⟨hsmul⟩
  have : SMulCommClass (CohomologyRing k Y) k (Total k P) := ⟨hcomm⟩
  have : SMulCommClass k (CohomologyRing k Y) (Total k P) := ⟨fun r a x ↦ (hcomm a r x).symm⟩
  let τ : (⨁ q, V q) →ₗ[k] Total k P := DirectSum.toModule k ℕ _ fun q ↦ of q ∘ₗ t q
  have hτ (q : ℕ) (v : V q) : τ (DirectSum.lof k ℕ V q v) = of q (t q v) :=
    DirectSum.toModule_lof k q v
  let φ₀ : (CohomologyRing k Y ⊗[k] ⨁ q, V q) →ₗ[CohomologyRing k Y] Total k P :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton (CohomologyRing k Y) _ τ)
  have hφ₀ (a : CohomologyRing k Y) x : φ₀ (a ⊗ₜ x) = a • τ x := rfl
  obtain ⟨B, hB⟩ := h
  let B₀ : Basis (Σ q, ι q) k (⨁ q, V q) := DFinsupp.basis b
  let B₁ := Algebra.TensorProduct.basis (CohomologyRing k Y) B₀
  let φ := B₁.equiv B (Equiv.refl _)
  have hB₀ (s : Σ q, ι q) : B₀ s = DirectSum.lof k ℕ V s.1 (b s.1 s.2) := by
    refine B₀.repr.injective ((B₀.repr_self s).trans ?_)
    refine (sigmaFinsuppLequivDFinsupp (R := k) (N := k)).injective ?_
    refine (sigmaFinsuppEquivDFinsupp_single s (1 : k)).trans ?_
    refine Eq.trans ?_ ((sigmaFinsuppLequivDFinsupp (R := k) (N := k)).apply_symm_apply _).symm
    refine Eq.trans ?_ (DFinsupp.mapRange_single (hf := fun i ↦ map_zero (b i).repr)).symm
    exact congrArg _ ((b s.1).repr_self s.2).symm
  have hφ : φ₀ = φ.toLinearMap := B₁.ext fun s ↦ by
    refine Eq.trans ?_ (B₁.equiv_apply s B (Equiv.refl _)).symm
    rw [Algebra.TensorProduct.basis_apply, hφ₀, one_smul, hB₀, hτ]
    exact (hB s).symm
  refine ⟨φ, fun p q n h u v ↦ ?_⟩
  refine (LinearMap.congr_fun hφ _).symm.trans ((hφ₀ _ _).trans ?_)
  rw [hτ, hdef, cohomologyRingMap_of]
  exact cohomologyOf_smul_of h _ _

end Total

namespace JoinBorel

open MilnorJoin

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (A : SubMulAction G X) {k : Type}
  [CommRing k]

/-- **Cohomology extensions of the fibre** (T. tom Dieck, *Transformation Groups*, III.(1.12)):
linear maps `t : Hⁿ(X, A; k) → Hⁿ_G(X, A; k)` with `j^* t = id` for the inclusion
`j : (X, A) → (X_G, A_G)`, `x ↦ [e, x]`, of a fibre. -/
def IsFiberExtension (e : MilnorJoin G)
    (t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (pair A) n) : Prop :=
  ∀ n v, PairLocalization.rel (ModuleCat.of k k) (fiberAt A e) n (t n v) = v

/-- The notion of a cohomology extension of the fibre does not depend on the fibre. -/
theorem isFiberExtension_congr (e e' : MilnorJoin G)
    (t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (pair A) n) :
    IsFiberExtension A e t ↔ IsFiberExtension A e' t :=
  forall_congr' fun n ↦ forall_congr' fun v ↦ by
    have h : PairLocalization.rel (ModuleCat.of k k) (fiberAt A e) n (t n v) =
        PairLocalization.rel (ModuleCat.of k k) (fiberAt A e') n (t n v) :=
      ConcreteCategory.congr_hom (singularCohomologyMap_fiberAt_eq' A e e' n) (t n v)
    rw [h]

/-- The map `Hᵖ(BG; k) ⊗ H^q(X, A; k) → Hⁿ_G(X, A; k)`, `u ⊗ v ↦ p_X^*(u) ⌣ t(v)`, `p + q = n`
(T. tom Dieck, *Transformation Groups*, III.(1.13)). -/
def extensionMap (t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (pair A) n)
    (p q n : ℕ) (h : p + q = n) :
    CohomologyGroup k (of (MilnorJoin.Base G)) p ⊗[k] pairCohomology A k q →ₗ[k]
      PairCohomology.Group k (pair A) n :=
  TensorProduct.lift ((baseAct A h).compl₂ (t q))

variable (t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (pair A) n)

/-- The formula for the Leray–Hirsch map. -/
theorem extensionMap_tmul (p q n : ℕ) (h : p + q = n)
    (u : CohomologyGroup k (of (MilnorJoin.Base G)) p) (v : pairCohomology A k q) :
    extensionMap A t p q n h (u ⊗ₜ v) = baseAct A h u (t q v) :=
  (TensorProduct.lift.tmul _ _).trans rfl

/-- The Leray–Hirsch map is linear over `H*(BG; k)`. -/
theorem extensionMap_baseAct {p q r m m' n : ℕ} (hpq : p + q = m) (hmr : m + r = n)
    (hqr : q + r = m') (hpm : p + m' = n) (x : CohomologyGroup k (of (MilnorJoin.Base G)) p)
    (u : CohomologyGroup k (of (MilnorJoin.Base G)) q) (v : pairCohomology A k r) :
    extensionMap A t m r n hmr (cohomologyCup hpq x u ⊗ₜ v) =
      baseAct A hpm x (extensionMap A t q r m' hqr (u ⊗ₜ v)) := by
  rw [extensionMap_tmul, extensionMap_tmul]
  exact baseAct_cup hpq hmr hqr hpm x u (t r v)

variable {A t} {e : MilnorJoin G} (ht : IsFiberExtension A e t)
  (hfree : ∀ q, Module.Free k (pairCohomology A k q))
  (hfin : ∀ q, Module.Finite k (pairCohomology A k q))
include ht hfree hfin

omit hfree hfin in
/-- The Leray–Hirsch maps of the images of bases under an extension of the fibre are bijective. -/
theorem bijective_pairLerayHirsch_of_isFiberExtension {ι : ℕ → Type} [∀ q, Fintype (ι q)]
    (b : ∀ q, Basis (ι q) k (pairCohomology A k q)) (n : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (pair A) (projHom G X)
      (fun q (i : ι q) ↦ t q (b q i)) n) :=
  (chartSystem A k).bijective_pairLerayHirsch (e₀ := pointSimplex e)
    (j := TopPair.toSSetPair.map (fiberAt A e)) (isFibre_fiberAt (k := k) A e) b _
    (fun q i ↦ (ht q (b q i)).symm) n

/-- **The Leray–Hirsch theorem** (T. tom Dieck, *Transformation Groups*, III.(1.14)) for a
topological group `G`, a commutative ring `k` and a pair `(X, A)` whose cohomology is free and
finitely generated in every degree: for a cohomology extension `t` of the fibre the map
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X, A; k) → Hⁿ_G(X, A; k)`, `u ⊗ v ↦ p_X^*(u) ⌣ t(v)`, is
bijective. -/
theorem bijective_extensionMap (n : ℕ) :
    Function.Bijective (DirectSum.toModule k {pq : ℕ × ℕ // pq.1 + pq.2 = n} _
      fun pq ↦ extensionMap A t pq.1.1 pq.1.2 n pq.2) := by
  let b (q : ℕ) := Module.Free.chooseBasis k (pairCohomology A k q)
  have h := bijective_pairLerayHirsch_of_isFiberExtension ht b n
  have h' := bijective_toModule_of_pairLerayHirsch (P := pair A) (projHom G X) t b h
  exact h'

/-- **The Leray–Hirsch theorem for the total cohomology** (T. tom Dieck, *Transformation Groups*,
III.(1.14)): under the assumptions of `TopComb.JoinBorel.bijective_extensionMap` the maps `φ_t`
form an isomorphism `H*(BG; k) ⊗ H*(X, A; k) ≅ H*_G(X, A; k)` of `H*(BG; k)`-modules. -/
theorem exists_extensionEquiv :
    letI := SerrePages.pairPullbackModule (K := k) (P := pair A)
      (Y := of (MilnorJoin.Base G)) (projHom G X)
    ∃ φ : (CohomologyRing k (of (MilnorJoin.Base G)) ⊗[k] ⨁ q, pairCohomology A k q)
        ≃ₗ[CohomologyRing k (of (MilnorJoin.Base G))] PairCohomology.Total k (pair A),
      ∀ (p q n : ℕ) (h : p + q = n) (u : CohomologyGroup k (of (MilnorJoin.Base G)) p)
        (v : pairCohomology A k q),
        φ (cohomologyOf p u ⊗ₜ DirectSum.lof k ℕ (fun q ↦ pairCohomology A k q) q v) =
          PairCohomology.of n (baseAct A h u (t q v)) := by
  let b (q : ℕ) := Module.Free.chooseBasis k (pairCohomology A k q)
  have h := exists_basis_fiberAt A b (fun q i ↦ t q (b q i)) e fun q i ↦ (ht q (b q i)).symm
  have h' := exists_tensorEquiv_of_basis (P := pair A) (projHom G X) t b h
  exact h'

omit ht hfree hfin in
/-- **Existence of extensions of the fibre** (T. tom Dieck, *Transformation Groups*, III.(1.15)):
if `H*(X, A; k)` is free (projective suffices) and `(X, A)` is totally nonhomologous to zero in
`(X_G, A_G)`, that is, the restriction to the fibre is surjective, then a cohomology extension of
the fibre exists. -/
theorem exists_isFiberExtension (hproj : ∀ q, Module.Projective k (pairCohomology A k q))
    (h : ∀ n, Function.Surjective (PairLocalization.rel (ModuleCat.of k k) (fiberAt A e) n)) :
    ∃ t : ∀ n, pairCohomology A k n →ₗ[k] PairCohomology.Group k (pair A) n,
      IsFiberExtension A e t := by
  choose t ht using fun n ↦ haveI := hproj n
    Module.projective_lifting_property (PairLocalization.rel (ModuleCat.of k k) (fiberAt A e) n)
      LinearMap.id (h n)
  exact ⟨t, fun n v ↦ LinearMap.congr_fun (ht n) v⟩

omit hfree hfin in
/-- If a cohomology extension of the fibre exists, `(X, A)` is totally nonhomologous to zero in
`(X_G, A_G)`. -/
theorem IsFiberExtension.surjective (n : ℕ) :
    Function.Surjective (PairLocalization.rel (ModuleCat.of k k) (fiberAt A e) n) :=
  fun v ↦ ⟨t n v, ht n v⟩

end JoinBorel

end TopComb
