module

public import TopComb.BorelCech.GysinSequence
public import TopComb.GysinModules.Freeness
public import TopComb.Cech.CircleProduct
public import TopComb.CechBorel.DualityFibre

/-!
# Equivariant Čech cohomology as a Gysin module

Let `G` be a compact path connected group with a Thom class of degree `d`
(`Cech.EvenThom.IsThomGroup`), for instance the circle (`d = 2`), and let `X` be a paracompact
Hausdorff `G`-space with a closed invariant subset `A`. The groups `Ȟⁿ_G(X, A; M)`, `Ȟⁿ(X, A; M)`,
the Euler class `t ∈ Hᵈ(BG; R)`, the restriction `i^*` to the fibre and the boundary map form a
Gysin sequence of degree `d` in the sense of `GysinModules.IsGysinSequence`
(`BorelCech.isGysinSequence`). So the algebra of `GysinModules/` applies.

* `BorelCech.TotallyNonhomologous G A M`: **`(X, A)` is totally nonhomologous to zero** in
  `(X_G, A_G)`: the restriction `i^* : Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` is onto for all `n` (Bredon,
  *Introduction to Compact Transformation Groups*, p. 373).
* `BorelCech.totallyNonhomologous_iff`: equivalently, multiplication with `t` is injective.
* `BorelCech.rankENat_cohomology_le`, `BorelCech.rankENat_cohomology_eq_iff`: over a field `K`,
  `dim Ȟⁿ_G(X, A; K) ≤ ∑ dim Ȟⁱ(X, A; K)`, the sum over `i ≤ n`, `i ≡ n` modulo `d`; if the spaces
  `Ȟⁱ(X, A; K)` are finite dimensional, equality holds for all `n` if and only if `(X, A)` is
  totally nonhomologous to zero.
* `BorelCech.bijective_act_eulerClass`: `t` is an isomorphism above the degrees in which
  `Ȟ^*(X, A; M)` is not zero.
* `BorelCech.free_cohomology`: if `(X, A)` is totally nonhomologous to zero, then
  `⨁ Ȟⁿ_G(X, A; K)` is a free module over the polynomial ring in `t`.
* `BorelCech.eulerPow`: the powers `tᵏ ∈ Hᵈᵏ(BG; R)`; `BorelCech.act_eulerPow`: their action.
* `BorelCech.bijective_smul_eulerPow`, `BorelCech.subsingleton_classifyingCohomology`: the group
  `Hⁿ(BG; R)` is free on `tᵏ` for `n = d k`, and zero if `d` does not divide `n`;
  `BorelCech.classifyingRingEquiv`: **`H^*(BG; R) = R[t]`** as algebras.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.Cech.EvenThom TopComb.JoinStages
  TopComb.GysinModules

universe v

namespace TopComb.BorelCech

variable {G : Type} [Group G] [TopologicalSpace G]

/-- **Totally nonhomologous to zero**: the restriction `Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` to the fibre of
`EG ×_G X → BG` is onto for all `n` (Bredon, *Introduction to Compact Transformation Groups*,
p. 373). -/
def TotallyNonhomologous (G : Type) [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X]
    [MulAction G X] {R : Type v} [CommRing R] (A : Set X) (M : ModuleCat.{v} R) : Prop :=
  ∀ n, Function.Surjective (fibreMap (G := G) A M n).hom

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G]

section General

variable {R : Type v} [CommRing R] {d : ℕ}
  {V : Cech.cohomology PUnit.{1} (PUnit.{1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, 0} R) d} (hT : IsThomGroup G V)
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [ParacompactSpace X] {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (M : ModuleCat.{v} R)

/-- **The equivariant cohomology groups form a Gysin sequence of degree** `d`. -/
theorem isGysinSequence : IsGysinSequence (H := fun n => cohomology G X (A : Set X) M n)
    (F := fun n => Cech.cohomology PUnit.{1} X (A : Set X) M n) d
    (fun _ _ h => act h (eulerClass hT)) (fun n => (fibreMap (G := G) (A : Set X) M n).hom)
    (fun _ _ h => boundary hT hA h) where
  pos := hT.pos
  exact_t_π h := exact_act_fibreMap hT hA h
  exact_π_δ h := exact_fibreMap_boundary hT hA h
  exact_δ_t h := exact_boundary_act hT hA h
  injective_π _ h := injective_fibreMap hT hA h
  surjective_π _ h := (bijective_fibreMap hT hA h).2

include hA in
/-- **`(X, A)` is totally nonhomologous to zero if and only if multiplication with the Euler class
is injective** on `Ȟ_G^*(X, A; M)`. -/
theorem totallyNonhomologous_iff : TotallyNonhomologous G (A : Set X) M ↔
    ∀ (i n : ℕ) (h : d + i = n), Function.Injective
      (act (X := X) (A := (A : Set X)) (M := M) h (eulerClass hT)) :=
  (isGysinSequence hT hA M).forall_surjective_iff

include hA in
/-- **Multiplication with the Euler class is bijective** on `Ȟⁱ_G(X, A; M)` if `Ȟᵐ(X, A; M) = 0` for
`m ≥ d + i − 1`. -/
theorem bijective_act_eulerClass {i n : ℕ} (h : d + i = n)
    (hm : ∀ m, n ≤ m + 1 → Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M m)) :
    Function.Bijective (act (X := X) (A := (A : Set X)) (M := M) h (eulerClass hT)) :=
  (isGysinSequence hT hA M).bijective_t h (fun m h' => hm m h'.ge) (hm n n.le_succ)

end General

section Ranks

variable {K : Type v} [Field K] {d : ℕ} {V : Cech.cohomology PUnit.{1} (PUnit.{1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, 0} K) d} (hT : IsThomGroup G V)
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [ParacompactSpace X] {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (M : ModuleCat.{v} K)

include hT hA

/-- **The rank inequality for the equivariant cohomology** over a field:
`dim Ȟⁿ_G(X, A; M) ≤ ∑ dim Ȟⁱ(X, A; M)`, the sum over `i ≤ n` with `i ≡ n` modulo `d`. -/
theorem rankENat_cohomology_le (n : ℕ) : rankENat K (cohomology G X (A : Set X) M n) ≤
    residueSum d (fun i => rankENat K (Cech.cohomology PUnit.{1} X (A : Set X) M i)) n :=
  (isGysinSequence hT hA M).rankENat_le n

/-- **Equality in the rank inequality**: if the spaces `Ȟⁱ(X, A; M)` are finite dimensional, then
`dim Ȟⁿ_G(X, A; M) = ∑ dim Ȟⁱ(X, A; M)`, the sum over `i ≤ n` with `i ≡ n` modulo `d`, holds for all
`n` if and only if `(X, A)` is totally nonhomologous to zero. -/
theorem rankENat_cohomology_eq_iff
    (hF : ∀ i, FiniteDimensional K (Cech.cohomology PUnit.{1} X (A : Set X) M i)) :
    (∀ n, rankENat K (cohomology G X (A : Set X) M n) =
      residueSum d (fun i => rankENat K (Cech.cohomology PUnit.{1} X (A : Set X) M i)) n) ↔
        TotallyNonhomologous G (A : Set X) M :=
  (isGysinSequence hT hA M).rankENat_eq_iff hF

/-- **Freeness of the equivariant cohomology**: if `(X, A)` is totally nonhomologous to zero, then
`⨁ Ȟⁿ_G(X, A; M)` is a free module over the polynomial ring `K[t]`, where `t` acts as the Euler
class. -/
theorem free_cohomology (h : TotallyNonhomologous G (A : Set X) M) :
    Module.Free (Polynomial K) (PolynomialAction fun i n h =>
      act (X := X) (A := (A : Set X)) (M := M) (p := d) (q := i) (n := n) h (eulerClass hT)) :=
  (isGysinSequence hT hA M).free_polynomialAction h

end Ranks

section Powers

variable {R : Type v} [CommRing R] {d : ℕ}
  {V : Cech.cohomology PUnit.{1} (PUnit.{1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, 0} R) d} (hT : IsThomGroup G V)

/-- The product in the cohomology of the classifying space. -/
abbrev classifyingCup {p q n : ℕ} (h : p + q = n) : classifyingCohomology G R p →ₗ[R]
    classifyingCohomology G R q →ₗ[R] classifyingCohomology G R n :=
  cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) h

/-- **The powers of the Euler class** `tᵏ ∈ Hᵈᵏ(BG; R)`. -/
def eulerPow : ∀ k : ℕ, classifyingCohomology G R (d * k)
  | 0 => one G (MilnorJoin G) PUnit.{1} R
  | k + 1 => classifyingCup (by rw [Nat.mul_succ, Nat.add_comm]) (eulerClass hT) (eulerPow k)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
/-- The restriction to the fibre preserves the unit. -/
theorem fibreMapOver_one {X : Type} [TopologicalSpace X] [MulAction G X] (e : MilnorJoin G) :
    (fibreMapOver (G := G) e ∅ _ 0).hom (one G (MilnorJoin G) X R) = Cech.one PUnit.{1} X R :=
  (cohomologyMap_cohomologyMap_apply _ 0 (fibreIncl G X e).continuous continuous_id
    (fibreIncl G X e).continuous (fun _ => rfl) _ _ (empty_subset _) _).trans
      (Cech.cohomologyMap_one _)

/-- **The powers of the Euler class act as the powers of** `t`. -/
theorem act_eulerPow {X : Type} [TopologicalSpace X] [MulAction G X] {A : Set X}
    {M : ModuleCat.{v} R} {k i n : ℕ} (h : d * k + i = n) (x : cohomology G X A M i) :
    act h (eulerPow hT k) x = tPow (H := fun n => cohomology G X A M n)
      (fun _ _ h => act h (eulerClass hT)) i n x := by
  induction k generalizing n with
  | zero =>
    obtain rfl : i = n := by omega
    rw [tPow_self _ hT.pos]
    exact one_act x
  | succ k ih =>
    have h' : d + (d * k + i) = n := by rw [← h, Nat.mul_succ]; omega
    rw [← t_tPow (H := fun n => cohomology G X A M n) _ hT.pos h' (by omega), ← ih rfl]
    exact (act_act _ _ _ _ _ _ _).symm

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
/-- On the cohomology of `BG` the action is the product. -/
theorem act_classifyingCohomology {p q n : ℕ} (h : p + q = n) (a : classifyingCohomology G R p)
    (b : classifyingCohomology G R q) : act (X := PUnit.{1}) h a b = classifyingCup h a b := by
  rw [act_apply]
  refine congrArg (fun a => cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) h a b) ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mapOver_id _ _)) a

/-- `tʲ ∪ tᵏ = tʲ⁺ᵏ`. -/
theorem eulerPow_cup {j k n : ℕ} (h : d * j + d * k = d * n) :
    classifyingCup h (eulerPow hT j) (eulerPow hT k) = eulerPow hT n := by
  obtain rfl : j + k = n := Nat.eq_of_mul_eq_mul_left hT.pos (by rw [Nat.mul_add, h])
  rw [← act_classifyingCohomology]
  induction j with
  | zero =>
    have : ∀ {m : ℕ} (_ : k = m) (h : d * 0 + d * k = d * m),
        act (X := PUnit.{1}) h (eulerPow hT 0) (eulerPow hT k) = eulerPow hT m := by
      rintro _ rfl h
      exact one_act _
    exact this (Nat.zero_add k).symm h
  | succ j ih =>
    have h₁ : d * j + d * k = d * (j + k) := (Nat.mul_add _ _ _).symm
    have h₂ : d + d * (j + k) = d * (j + k + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    have : ∀ {m : ℕ} (_ : j + k + 1 = m) (h : d * (j + 1) + d * k = d * m),
        act (X := PUnit.{1}) h (eulerPow hT (j + 1)) (eulerPow hT k) = eulerPow hT m := by
      rintro _ rfl h
      refine (act_act h₁ h₂ _ h (eulerClass hT) (eulerPow hT j) (eulerPow hT k)).symm.trans ?_
      rw [ih h₁, act_classifyingCohomology]
      rfl
    exact this (by omega) h

/-- The Gysin sequence of a point. -/
theorem isGysinSequence_point : IsGysinSequence (H := fun n => classifyingCohomology G R n)
    (F := fun n => Cech.cohomology PUnit.{1} PUnit.{1} ∅ (Smith.fieldCoeff.{v, 0} R) n) d
    (fun _ _ h => act (X := PUnit.{1}) h (eulerClass hT))
    (fun n => (fibreMap (G := G) (∅ : Set PUnit.{1}) (Smith.fieldCoeff.{v, 0} R) n).hom)
    (fun _ _ h => boundary (A := (⊥ : SubMulAction G PUnit.{1})) hT isClosed_empty h) :=
  isGysinSequence (A := (⊥ : SubMulAction G PUnit.{1})) hT isClosed_empty _

/-- Multiplication with `t` is bijective on `H^*(BG; R)`. -/
theorem bijective_act_eulerClass_point {i n : ℕ} (h : d + i = n) :
    Function.Bijective (act (X := PUnit.{1}) (A := ∅) (M := Smith.fieldCoeff.{v, 0} R) h
      (eulerClass hT)) := by
  have hd : 1 < d := by
    have h₁ := hT.pos
    obtain ⟨e, he⟩ := hT.even
    omega
  refine bijective_act_eulerClass (A := (⊥ : SubMulAction G PUnit.{1})) hT isClosed_empty _ h
    fun m hm => ?_
  obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  exact ModuleCat.subsingleton_of_isZero (isZero_cohomology_point.{0, v} _ m)

/-- **The cohomology of the classifying space in the degrees that `d` divides**: `Hᵈᵏ(BG; R)` is
free on `tᵏ`. -/
theorem bijective_smul_eulerPow (k : ℕ) :
    Function.Bijective fun r : R => r • eulerPow hT k := by
  induction k with
  | zero =>
    have hd : 0 + 1 < d := by
      have h₁ := hT.pos
      obtain ⟨e, he⟩ := hT.even
      omega
    have h₁ : Function.Bijective (fibreMap (G := G) (∅ : Set PUnit.{1})
        (Smith.fieldCoeff.{v, 0} R) 0).hom :=
      bijective_fibreMap (A := (⊥ : SubMulAction G PUnit.{1})) hT isClosed_empty hd
    refine (Function.Bijective.of_comp_iff' h₁ _).1 ((congrArg Function.Bijective
      (funext fun r => ?_)).mp (bijective_smul_one (X := PUnit.{1})
        ((pointEquiv.{0, v} (Smith.fieldCoeff.{v, 0} R)).trans ULift.moduleEquiv)))
    exact ((map_smul _ r _).trans (congrArg (r • ·) (fibreMapOver_one _))).symm
  | succ k ih =>
    have h : d + d * k = d * (k + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp
      ((bijective_act_eulerClass_point hT h).comp ih)
    exact (map_smul _ r _).trans (congrArg (r • ·) (act_classifyingCohomology h _ _))

include hT in
/-- **The cohomology of the classifying space in the other degrees** is zero. -/
theorem subsingleton_classifyingCohomology {n : ℕ} (h : ¬ d ∣ n) :
    Subsingleton (classifyingCohomology G R n) := by
  have := hT.pos
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n d with hn | hn
    · obtain ⟨m, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by
        rcases n with _ | n
        · exact absurd (dvd_zero d) h
        · rfl⟩
      have := ModuleCat.subsingleton_of_isZero
        (isZero_cohomology_point.{0, v} (Smith.fieldCoeff.{v, 0} R) m)
      exact ((isGysinSequence_point hT).injective_π _ hn).subsingleton
    · have h' := Nat.add_sub_cancel' hn
      have := ih (n - d) (by have := hT.pos; omega) fun hd =>
        h (h' ▸ (Nat.dvd_add_right (dvd_refl d)).2 hd)
      exact (bijective_act_eulerClass_point hT h').2.subsingleton

/-! ### The cohomology ring -/

variable (G R) in
/-- The cohomology of the space `BG = EG ×_G pt`, as a space without a subspace. -/
def baseEquiv (n : ℕ) : classifyingCohomology G R n ≃ₗ[R]
    CohomologyGroup R (AssocSpace G (MilnorJoin G) PUnit.{1}) n :=
  LinearEquiv.ofBijective (Cech.cohomologyMap (G := PUnit.{1}) .rel _ n continuous_id
    (fun _ _ => rfl) (empty_subset _)).hom (bijective_cohomologyMap_id_of_eq orbitSet_empty.symm _)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
theorem baseEquiv_cup {p q n : ℕ} (h : p + q = n) (a : classifyingCohomology G R p)
    (b : classifyingCohomology G R q) : baseEquiv G R n (classifyingCup h a b) =
      ringCup h (baseEquiv G R p a) (baseEquiv G R q b) :=
  Cech.cohomologyMap_cup continuous_id (fun _ _ => rfl) _ _ _ _ _ _ h a b

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G] in
theorem baseEquiv_one : baseEquiv G R 0 (one G (MilnorJoin G) PUnit.{1} R) =
    Cech.one PUnit.{1} _ R :=
  (cohomologyMap_cohomologyMap_apply _ 0 continuous_id continuous_id continuous_id (fun _ => rfl)
    _ _ (empty_subset _) _).trans (Cech.cohomologyMap_one _)

open DirectSum in
/-- The Euler class as an element of the cohomology ring `H^*(BG; R)`. -/
def eulerElement : CohomologyRing R (AssocSpace G (MilnorJoin G) PUnit.{1}) :=
  DirectSum.of (CohomologyGroup R _) d (baseEquiv G R d (eulerClass hT))

theorem eulerElement_pow (k : ℕ) : eulerElement hT ^ k =
    DirectSum.of (CohomologyGroup R _) (d * k) (baseEquiv G R (d * k) (eulerPow hT k)) := by
  induction k with
  | zero => rw [pow_zero, ← of_one]; exact congrArg _ baseEquiv_one.symm
  | succ k ih =>
    rw [pow_succ', ih, eulerElement, of_mul_of_eq (n := d * (k + 1)) (by
      rw [Nat.mul_succ, Nat.add_comm]), ← baseEquiv_cup]
    rfl

open Polynomial in
/-- The component of degree `d k` of the value of a polynomial at `t`. -/
theorem aeval_eulerElement_apply (f : R[X]) (k : ℕ) : aeval (eulerElement hT) f (d * k) =
    baseEquiv G R (d * k) (f.coeff k • eulerPow hT k) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, DirectSum.add_apply, hf, hg, coeff_add, add_smul, map_add]
  | monomial l r =>
    rw [aeval_monomial, eulerElement_pow, ← Algebra.smul_def, ← DirectSum.lof_eq_of R, ← map_smul,
      coeff_monomial, ← map_smul]
    by_cases h : l = k
    · subst h
      rw [Finsupp.single_eq_same]
      exact DirectSum.of_eq_same _ _
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), zero_smul, map_zero]
      exact DirectSum.of_eq_of_ne _ _ _ fun h' => h (Nat.eq_of_mul_eq_mul_left hT.pos h').symm

open Polynomial in
/-- **The cohomology ring of the classifying space**: `R[t] → H^*(BG; R)`, `t` the Euler class, is
an isomorphism of algebras. -/
theorem bijective_aeval_eulerElement :
    Function.Bijective (aeval (R := R) (eulerElement hT)) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => AddMonoidAlgebra.ext
      (Finsupp.ext fun k => ?_), fun x => ?_⟩
  · have h := aeval_eulerElement_apply hT f k
    rw [hf] at h
    have h' : f.coeff k • eulerPow hT k = 0 :=
      (baseEquiv G R (d * k)).injective (h.symm.trans (map_zero _).symm)
    exact (bijective_smul_eulerPow hT k).1 (h'.trans (zero_smul R _).symm)
  · induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := hy
      exact ⟨f + g, map_add _ _ _⟩
    | of n x =>
      obtain ⟨x, rfl⟩ := (baseEquiv G R n).surjective x
      by_cases h : d ∣ n
      · obtain ⟨k, rfl⟩ := h
        obtain ⟨r, rfl⟩ := (bijective_smul_eulerPow hT k).2 x
        refine ⟨monomial k r, ?_⟩
        rw [aeval_monomial, eulerElement_pow, ← Algebra.smul_def, ← DirectSum.lof_eq_of R,
          ← map_smul, ← map_smul]
        rfl
      · have := subsingleton_classifyingCohomology hT h
        exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]⟩

open Polynomial in
/-- **`H^*(BG; R) = R[t]`** for a compact path connected group `G` with a Thom class of degree `d`,
where `t` is the Euler class of degree `d`. -/
def classifyingRingEquiv :
    R[X] ≃ₐ[R] CohomologyRing R (AssocSpace G (MilnorJoin G) PUnit.{1}) :=
  AlgEquiv.ofBijective (aeval (eulerElement hT)) (bijective_aeval_eulerElement hT)

/-- The isomorphism `H^*(BG; R) = R[t]` maps `t` to the Euler class. -/
theorem classifyingRingEquiv_X : classifyingRingEquiv hT Polynomial.X = eulerElement hT :=
  Polynomial.aeval_X _

end Powers

end TopComb.BorelCech
