module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import TopComb.StageLocalization.Formula
public import TopComb.StageLocalization.Representations

/-!
# Division by the Euler class of a normal bundle

Let the circle act trivially on the compact space `F`, with `H^n(F; K) = 0` for `n > f`, let
`c ∈ H²(BS¹; K)` be an Euler class of the universal line, and let
`e ∈ H^{2q}(S(ℂ^{N+1}) ×_{S¹} F; K)` be a class whose restriction to every point of `F` is `a c^q`,
`a ≠ 0`. For example `e` is the Euler class of a normal bundle with nonzero weights `m_1, …, m_q`,
`a = ± m_1 ⋯ m_q`. Then the product with `e` is bijective from `H^p` to `H^{p+2q}` for `p ≥ f` and
large `N`. So the classes `b_F` with `b_F ⌣ e = α|_F` in the localization formula exist and are
unique; they are the quotients by `e` in `H^*(F; K)[c, c⁻¹]`.

The reason is that `e - a c^q` is nilpotent and that the product with `c` is bijective by the Gysin
sequence.

* `TopComb.StageLocalization.bijective_cup_class`,
  `TopComb.StageLocalization.bijective_cup_classPow`: the product with `c` and with `c^q`;
* `TopComb.StageLocalization.bijective_cup_add`: the product with the sum of two classes, the second
  of them nilpotent;
* `TopComb.StageLocalization.pow_eq_zero_of_cover`: nilpotency from an open cover;
* `TopComb.StageLocalization.exists_bijective_cup_euler`: the product with `e`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

namespace TopComb.StageLocalization

/-! ### The product with powers of the generator -/

section Generator

variable {S : Type} [TopologicalSpace S] [MulAction Circle S] [ContinuousSMul Circle S]
  (l : C(S, MilnorJoin Circle)) (hl : ∀ (g : Circle) s, l (g • s) = g • l s)
  {K : Type} [CommRing K] (X : Type) [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
  (hc : universalNumeration.IsLineEulerClass 1 c)

include hc

/-- **The product with the generator** `H^p(S ×_{S¹} X) → H^{p+2}(S ×_{S¹} X)` is bijective if
`H^{p+1}(S × X) = 0` and `H^{p+2}(S × X) = 0`, by the Gysin sequence. -/
theorem bijective_cup_class {p m : ℕ} (h : p + 2 = m)
    (h0 : ∀ n, p < n → n ≤ m → ∀ a : CohomologyGroup K (TopCat.of (S × X)) n, a = 0) :
    Function.Bijective fun b : CohomologyGroup K (TopCat.of (Stage S X)) p ↦
      cohomologyCup h b (pull (stageProj l hl X) 2 c) := by
  subst h
  obtain ⟨N⟩ := nonempty_numeration l hl X
  have he := hc.pullback N (l.comp ContinuousMap.fst) fun g (z : S × X) ↦ hl g z.1
  obtain ⟨⟨ψ, h1, -, h3⟩, -⟩ := he.exists_gysin (M := ModuleCat.of K K)
  constructor
  · intro b b' hb
    refine sub_eq_zero.1 ?_
    have hb' : cohomologyCup rfl (b - b') (pull (stageProj l hl X) 2 c) = 0 := by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact hb
    obtain ⟨a, ha⟩ := (h3 (p + 1) p rfl (b - b')).1 ((cupRight_eq_cohomologyCup _ _ _).trans hb')
    rw [← ha, h0 _ (by omega) (by omega) a, map_zero]
  · intro a
    obtain ⟨b, hb⟩ := (h1 p (p + 2) rfl a).1 (h0 _ (by omega) le_rfl _)
    exact ⟨b, (cupRight_eq_cohomologyCup _ _ _).symm.trans hb⟩

/-- **The product with a power of the generator** is bijective from `H^p` to `H^{p+2q}` if
`H^n(S × X) = 0` for `p < n ≤ p + 2q`. -/
theorem bijective_cup_classPow (q : ℕ) {p m : ℕ} (h : p + 2 * q = m)
    (h0 : ∀ n, p < n → n ≤ m → ∀ a : CohomologyGroup K (TopCat.of (S × X)) n, a = 0) :
    Function.Bijective fun b : CohomologyGroup K (TopCat.of (Stage S X)) p ↦
      cohomologyCup h b (pull (stageProj l hl X) (2 * q) (classPow c q)) := by
  induction q generalizing m with
  | zero =>
    subst h
    have e (b : CohomologyGroup K (TopCat.of (Stage S X)) p) :
        cohomologyCup (rfl : p + 2 * 0 = p + 2 * 0) b (pull (stageProj l hl X) (2 * 0)
          (classPow c 0)) = b := by
      have e₁ : pull (stageProj l hl X) (2 * 0) (classPow c 0) = cohomologyOne :=
        cohomologyMap_one _
      rw [e₁]
      exact cohomologyCup_one_right _ b
    simp only [e]
    exact Function.bijective_id
  | succ q ih =>
    subst h
    have h1 := ih rfl fun n hn hn' ↦ h0 n hn (by omega)
    have h2 := bijective_cup_class l hl X hc (rfl : p + 2 * q + 2 = p + 2 * (q + 1))
      fun n hn hn' ↦ h0 n (by omega) hn'
    refine (congrArg Function.Bijective (funext fun b ↦ ?_)).mpr (h2.comp h1)
    change _ = cohomologyCup _ (cohomologyCup _ b _) _
    rw [classPow, pull_cup]
    exact (cohomologyCup_assoc _ _ _ _ _ _ _).symm

end Generator

/-! ### Nilpotent perturbations -/

section Nilpotent

variable {K : Type} [CommRing K] {W : Type} [TopologicalSpace W]

/-- A homogeneous class times a power of a homogeneous class is homogeneous. -/
theorem exists_of_mul_pow {p r : ℕ} (x : CohomologyGroup K (TopCat.of W) p)
    (n : CohomologyGroup K (TopCat.of W) r) (k : ℕ) :
    ∃ y : CohomologyGroup K (TopCat.of W) (p + r * k),
      cohomologyOf p x * cohomologyOf r n ^ k = cohomologyOf (p + r * k) y := by
  induction k with
  | zero => exact ⟨x, by rw [pow_zero, mul_one]; rfl⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨cohomologyCup (by ring) y n, ?_⟩
    rw [pow_succ, ← mul_assoc, hy, cohomologyOf_mul]

/-- A homogeneous class is zero if it is zero in the cohomology ring. -/
theorem cohomologyOf_eq_zero {p : ℕ} {x : CohomologyGroup K (TopCat.of W) p}
    (h : cohomologyOf p x = 0) : x = 0 :=
  DirectSum.of_injective (β := CohomologyGroup K (TopCat.of W)) p (h.trans (map_zero _).symm)

/-- **The product with** `v + n`, for classes `v` and `n` of the same even degree `r` such that `n`
is nilpotent and the product with `v` is bijective in the degrees `p, p + r, …, p + r M`, is
bijective on `H^p`. -/
theorem bijective_cup_add {p r m M : ℕ} (hr : Even r) (h : p + r = m)
    (v n : CohomologyGroup K (TopCat.of W) r) (hn : cohomologyOf r n ^ M = 0)
    (hv : ∀ k ≤ M, Function.Bijective fun b : CohomologyGroup K (TopCat.of W) (p + r * k) ↦
      cohomologyCup rfl b v) :
    Function.Bijective fun b : CohomologyGroup K (TopCat.of W) p ↦ cohomologyCup h b (v + n) := by
  subst h
  let V := cohomologyOf (K := K) (X := TopCat.of W) r v
  let N := cohomologyOf (K := K) (X := TopCat.of W) r n
  have hV (z) : V * z = z * V := (commute_of_even hr v z).eq.symm
  have hN (z) : N * z = z * N := (commute_of_even hr n z).eq.symm
  have hNk (k : ℕ) (z) : N ^ k * z = z * N ^ k := ((Commute.pow_left (hN z) k)).eq
  have hinj (k : ℕ) (hk : k ≤ M) (y : CohomologyGroup K (TopCat.of W) (p + r * k))
      (hy : cohomologyOf _ y * V = 0) : y = 0 := by
    refine (hv k hk).1 ?_
    change cohomologyCup rfl y v = cohomologyCup rfl 0 v
    rw [cohomologyOf_mul rfl] at hy
    rw [cohomologyOf_eq_zero hy, map_zero, LinearMap.zero_apply]
  constructor
  · -- injectivity
    have key : ∀ k ≤ M, ∀ x : CohomologyGroup K (TopCat.of W) p,
        cohomologyOf p x * (V + N) = 0 → cohomologyOf p x * N ^ k = 0 → x = 0 := by
      intro k
      induction k with
      | zero => exact fun _ x _ hx ↦ cohomologyOf_eq_zero (by rwa [pow_zero, mul_one] at hx)
      | succ k ih =>
        intro hk x hx hxk
        refine ih (by omega) x hx ?_
        obtain ⟨y, hy⟩ := exists_of_mul_pow x n k
        have hy0 : y = 0 := by
          refine hinj k (by omega) y ?_
          have e : cohomologyOf p x * (V + N) * N ^ k =
              cohomologyOf p x * N ^ k * V + cohomologyOf p x * N ^ (k + 1) := by
            rw [mul_add, add_mul, mul_assoc, hV, mul_assoc, pow_succ', ← mul_assoc, ← mul_assoc,
              mul_assoc]
          rw [hx, hxk, zero_mul, add_zero] at e
          rw [← hy]
          exact e.symm
        exact hy.trans (by rw [hy0, map_zero])
    intro b b' hb
    refine sub_eq_zero.1 (key M le_rfl (b - b') ?_ ?_)
    · have e : cohomologyCup rfl (b - b') (v + n) = 0 := by
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        exact hb
      rw [← map_add, cohomologyOf_mul rfl, e, map_zero]
    · exact (congrArg _ hn).trans (mul_zero _)
  · -- surjectivity
    have key : ∀ k ≤ M, ∀ y : CohomologyGroup K (TopCat.of W) (p + r),
        cohomologyOf (p + r) y * N ^ k = 0 →
          ∃ x : CohomologyGroup K (TopCat.of W) p, cohomologyCup rfl x (v + n) = y := by
      intro k
      induction k with
      | zero =>
        intro _ y hy
        rw [pow_zero, mul_one] at hy
        exact ⟨0, by rw [map_zero, LinearMap.zero_apply, cohomologyOf_eq_zero hy]⟩
      | succ k ih =>
        intro hk y hy
        obtain ⟨x₀, hx₀⟩ := (hv 0 (by omega)).2 y
        have hx₀' : cohomologyCup rfl (show CohomologyGroup K (TopCat.of W) p from x₀) v = y := hx₀
        let x₁ : CohomologyGroup K (TopCat.of W) p := x₀
        have hy₁ : cohomologyOf (p + r) (cohomologyCup rfl x₁ n) * N ^ k = 0 := by
          rw [← cohomologyOf_mul rfl]
          have e : cohomologyOf p x₁ * N * N ^ k = cohomologyOf p x₁ * N ^ (k + 1) := by
            rw [mul_assoc, ← pow_succ']
          refine e.trans ?_
          obtain ⟨w, hw⟩ := exists_of_mul_pow x₁ n (k + 1)
          rw [show w = 0 from hinj (k + 1) hk w ?_, map_zero] at hw
          · exact hw
          · rw [← hw, mul_assoc, hNk, ← mul_assoc, cohomologyOf_mul rfl, hx₀']
            exact hy
        obtain ⟨x₂, hx₂⟩ := ih (by omega) (-cohomologyCup rfl x₁ n) (by
          rw [map_neg, neg_mul, hy₁, neg_zero])
        refine ⟨x₁ + x₂, ?_⟩
        rw [LinearMap.map_add₂, hx₂, map_add, hx₀', add_neg_cancel_right]
    exact fun y ↦ key M le_rfl y ((congrArg _ hn).trans (mul_zero _))

/-- **Nilpotency from an open cover**: a class that vanishes on the members of an open cover with
`M` members has the `M`-th power zero. -/
theorem pow_eq_zero_of_cover {r M : ℕ} (n : CohomologyGroup K (TopCat.of W) r) {V : ℕ → Set W}
    (hV : ∀ j, IsOpen (V j)) (hn : ∀ j < M, VanishesOn (V j) n) (hcov : ∀ w, ∃ j < M, w ∈ V j) :
    cohomologyOf r n ^ M = 0 := by
  have key : ∀ j ≤ M, ∃ (d : ℕ) (y : CohomologyGroup K (TopCat.of W) d),
      cohomologyOf r n ^ j = cohomologyOf d y ∧ VanishesOn (⋃ i ∈ Iio j, V i) y := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, cohomologyOne, (pow_zero _).trans cohomologyOf_one.symm, ?_⟩
      refine (vanishesOn_iUnion (ι := Empty) (U := fun _ ↦ ∅) (fun i ↦ i.elim) (fun i ↦ i.elim)
        fun i ↦ i.elim).mono fun w hw ↦ ?_
      simp at hw
    | succ j ih =>
      intro hj
      obtain ⟨d, y, hy, hyV⟩ := ih (by omega)
      refine ⟨d + r, cohomologyCup rfl y n, by rw [pow_succ, hy, cohomologyOf_mul rfl], ?_⟩
      refine (hyV.cup rfl (isOpen_biUnion fun i _ ↦ hV i) (hV j) (hn j (by omega))).mono ?_
      intro w hw
      obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw
      obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · exact Or.inl (mem_iUnion₂.2 ⟨i, hi, hwi⟩)
      · exact Or.inr hwi
  obtain ⟨d, y, hy, hyV⟩ := key M le_rfl
  rw [hy, (hyV.mono fun w _ ↦ let ⟨j, hj, h⟩ := hcov w; mem_iUnion₂.2 ⟨j, hj, h⟩).eq_zero, map_zero]

end Nilpotent

/-! ### Trivial actions -/

section Trivial

variable {F : Type} [TopologicalSpace F] [MulAction Circle F]
  (hF : ∀ (g : Circle) (x : F), g • x = x)

/-- The inclusion `S/S¹ → S ×_{S¹} F` of a point `x` of `F`, for the trivial action on `F`. -/
def pointIncl (S : Type) [TopologicalSpace S] [MulAction Circle S] (x : F) :
    C(Stage S PUnit.{1}, Stage S F) :=
  stageMap S (ContinuousMap.const _ x) fun g _ ↦ (hF g x).symm

/-- Finitely many open sets cover a compact locally contractible space with trivial circle action
such that a class of `S ×_{S¹} F` that restricts to zero at every point of `F` vanishes over each of
them. -/
theorem exists_cover_vanishesOn [CompactSpace F] [StronglyLocallyContractibleSpace F] :
    ∃ (M : ℕ) (U : ℕ → Set F), (∀ j, IsOpen (U j)) ∧ (∀ x, ∃ j < M, x ∈ U j) ∧
      ∀ (K : Type) [CommRing K] (S : Type) [TopologicalSpace S] [MulAction Circle S]
        [ContinuousConstSMul Circle S] (r : ℕ)
        (n : CohomologyGroup K (TopCat.of (Stage S F)) r),
        (∀ x, pull (pointIncl hF S x) r n = 0) → ∀ j, VanishesOn (stageSet S (U j)) n := by
  choose s hs using fun x : F ↦ (contractible_basis x).ex_mem
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ interior (s x))
    fun x ↦ interior_mem_nhds.2 (hs x).1
  let I := T.equivFin
  obtain ⟨V, hV1, hV0⟩ : ∃ V : ℕ → Set F,
      (∀ j (h : j < T.card), V j = interior (s (I.symm ⟨j, h⟩))) ∧ ∀ j, ¬ j < T.card → V j = ∅ :=
    ⟨fun j ↦ if h : j < T.card then interior (s (I.symm ⟨j, h⟩)) else ∅, fun _ h ↦ dite_eq_left h,
      fun _ h ↦ dite_eq_right h⟩
  refine ⟨T.card, V, fun j ↦ ?_, fun x ↦ ?_, fun K _ S _ _ _ r n hn j ↦ ?_⟩
  · by_cases h : j < T.card
    · rw [hV1 j h]
      exact isOpen_interior
    · rw [hV0 j h]
      exact isOpen_empty
  · obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 (hT.ge (mem_univ x))
    refine ⟨I ⟨y, hy⟩, (I ⟨y, hy⟩).2, ?_⟩
    rw [hV1 _ (I ⟨y, hy⟩).2, Fin.eta, I.symm_apply_apply]
    exact hx
  · by_cases h : j < T.card
    · rw [hV1 j h]
      let x : F := I.symm ⟨j, h⟩
      let U : SubMulAction Circle F :=
        { carrier := interior (s x)
          smul_mem' := fun g y hy ↦ by rwa [hF] }
      let i : C(U, F) := ContinuousMap.subtypeVal (U : Set F)
      let k : C(Stage S U, Stage S F) := stageMap S i fun _ _ ↦ rfl
      have : ContinuousConstSMul Circle F := ⟨fun g ↦ continuous_id.congr fun y ↦ (hF g y).symm⟩
      have hk : IsOpenEmbedding k :=
        isOpenEmbedding_stageMap (isOpen_interior.isOpenEmbedding_subtypeVal)
      have hr : range k = stageSet S (interior (s x)) := by
        ext w
        induction w using Quotient.inductionOn with | _ z
        refine stageMk_mem_range.trans (Iff.trans ?_ (stageMk_mem_stageSet U.smul_mem').symm)
        exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨z.2, h⟩, rfl⟩⟩
      refine hr ▸ vanishesOn_range hk ?_
      -- the inclusion of the contractible neighbourhood is homotopic to a constant map
      have : ContractibleSpace (s x) := (hs x).2
      let a : C(U, s x) := ⟨fun y ↦ ⟨y, interior_subset y.2⟩, by fun_prop⟩
      let b : C(s x, F) := ContinuousMap.subtypeVal (s x)
      obtain ⟨y, hy⟩ := id_nullhomotopic (s x)
      obtain ⟨H⟩ := (ContinuousMap.Homotopic.refl b).comp (hy.comp (.refl a))
      have hH : i.HomotopicWith (ContinuousMap.const U (y : F))
          fun p ↦ ∀ (g : Circle) y, p (g • y) = g • p y :=
        ⟨⟨H, fun t g w ↦ by rw [hF, show g • w = w from Subtype.ext (hF g w)]⟩⟩
      have e := pull_eq_of_homotopic (K := K) (stageMap_homotopic (S := S) (fun _ _ ↦ rfl)
        (fun g _ ↦ (hF g y).symm) hH) r n
      refine e.trans ?_
      have e' : stageMap S (ContinuousMap.const U (y : F)) (fun g _ ↦ (hF g y).symm) =
          (pointIncl hF S y).comp (stageMap S (ContinuousMap.const U PUnit.unit) fun _ _ ↦ rfl) :=
        ContinuousMap.ext fun w ↦ Quotient.inductionOn w fun _ ↦ rfl
      rw [e', pull_comp, hn, map_zero]
    · rw [hV0 j h]
      refine (vanishesOn_iUnion (ι := Empty) (U := fun _ ↦ ∅) (fun i ↦ i.elim) (fun i ↦ i.elim)
        fun i ↦ i.elim).mono fun w hw ↦ ?_
      obtain ⟨z, hz, -⟩ := hw
      exact absurd hz (notMem_empty _)

/-- **Division by the Euler class.** Let the circle act trivially on the compact and locally
contractible space `F`, for example a closed manifold. There is a number `M` such that for every
field `K`, every circle space `S` with an equivariant map to `ES¹`, every Euler class `c` of the
universal line, and all `p` and `q` with `H^n(S × F; K) = 0` for `p < n ≤ p + 2q (M + 1)` the
following holds: if the restriction of `e ∈ H^{2q}(S ×_{S¹} F; K)` to every point of `F` is `a c^q`,
for one `a ≠ 0`, then `b ↦ b ⌣ e` is bijective from `H^p` to `H^{p+2q}`. -/
theorem exists_bijective_cup_euler [CompactSpace F] [StronglyLocallyContractibleSpace F] :
    ∃ M : ℕ, ∀ (K : Type) [Field K] (S : Type) [TopologicalSpace S] [MulAction Circle S]
      [ContinuousSMul Circle S] (l : C(S, MilnorJoin Circle))
      (hl : ∀ (g : Circle) s, l (g • s) = g • l s)
      {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
      (_ : universalNumeration.IsLineEulerClass 1 c) {p q m : ℕ} (h : p + 2 * q = m),
      (∀ n, p < n → n ≤ p + 2 * q * (M + 1) →
        ∀ a : CohomologyGroup K (TopCat.of (S × F)) n, a = 0) →
      ∀ (e : CohomologyGroup K (TopCat.of (Stage S F)) (2 * q)) (a : K), a ≠ 0 →
        (∀ x, pull (pointIncl hF S x) (2 * q) e =
          a • pull (stageProj l hl PUnit.{1}) (2 * q) (classPow c q)) →
        Function.Bijective fun b : CohomologyGroup K (TopCat.of (Stage S F)) p ↦
          cohomologyCup h b e := by
  obtain ⟨M, U, hU, hUF, hM⟩ := exists_cover_vanishesOn hF
  refine ⟨M, fun K _ S _ _ _ l hl c hc p q m h h0 e a ha he ↦ ?_⟩
  have : ContinuousSMul Circle F := ⟨continuous_snd.congr fun z ↦ (hF z.1 z.2).symm⟩
  have hinv (j : ℕ) (g : Circle) (x : F) (hx : x ∈ U j) : g • x ∈ U j := by rwa [hF]
  let v := pull (stageProj l hl F) (2 * q) (classPow c q)
  have hn (x : F) : pull (pointIncl hF S x) (2 * q) (e - a • v) = 0 := by
    have e₁ : pull (pointIncl hF S x) (2 * q) v = pull (stageProj l hl PUnit.{1}) (2 * q)
        (classPow c q) := (pull_comp _ _ _ _).symm.trans
      (congrArg (fun f ↦ pull f (2 * q) (classPow c q)) (stageProj_comp_stageMap _ _ _ _))
    rw [map_sub, he, map_smul, e₁, sub_self]
  have hnil := pow_eq_zero_of_cover (M := M) (e - a • v) (V := fun j ↦ stageSet S (U j))
    (fun j ↦ isOpen_stageSet (hinv j) (hU j)) (fun j _ ↦ hM K S (2 * q) _ hn j) fun w ↦ by
      induction w using Quotient.inductionOn with | _ z
      obtain ⟨j, hj, hz⟩ := hUF z.2
      exact ⟨j, hj, z, hz, rfl⟩
  have key := bijective_cup_add (even_two_mul q) h (a • v) (e - a • v) hnil fun k hk ↦ by
    have hb := bijective_cup_classPow l hl F hc q (rfl : p + 2 * q * k + 2 * q = _)
      fun n hn hn' ↦ h0 n (by omega) (hn'.trans (by nlinarith))
    convert (LinearEquiv.smulOfNeZero K _ a ha).bijective.comp hb using 2 with b
    exact map_smul _ _ _
  rwa [add_sub_cancel] at key

/-- **The classes** `b_F` **exist and are unique**, for the stages `S(ℂ^{N+1}) ×_{S¹} F`. Let the
circle act trivially on the compact and locally contractible space `F`. There is a number `M` such
that for every field `K` with `H^n(F; K) = 0` for `n > f`, all `p ≥ f`, `q` and
`N ≥ p + q (M + 1)`, and every class `e ∈ H^{2q}` of the stage whose restriction to every point of
`F` is `a c^q`, for one `a ≠ 0`: every class of degree `p + 2q` is `b ⌣ e` for exactly one `b`. -/
theorem exists_existsUnique_cup_euler [CompactSpace F] [StronglyLocallyContractibleSpace F] :
    ∃ M : ℕ, ∀ (K : Type) [Field K] (f : ℕ),
      (∀ n, f < n → ∀ a : CohomologyGroup K (TopCat.of F) n, a = 0) →
      ∀ {p q m N : ℕ} (h : p + 2 * q = m), f ≤ p → p + q * (M + 1) ≤ N →
      ∀ {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
        (_ : universalNumeration.IsLineEulerClass 1 c)
        (e : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) F)) (2 * q)) (a : K), a ≠ 0 →
        (∀ x, pull (pointIncl hF (ScalarSphere N) x) (2 * q) e =
          a • pull (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) PUnit.{1})
            (2 * q) (classPow c q)) →
        ∀ y : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) F)) m,
          ∃! b : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) F)) p,
            cohomologyCup h b e = y := by
  obtain ⟨M, hM⟩ := exists_bijective_cup_euler hF
  refine ⟨M, fun K _ f hf p q m N h hp hN c hc e a ha he y ↦ ?_⟩
  refine (hM K (ScalarSphere N) (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) hc h
    (fun n hn hn' ↦ eq_zero_of_sphere_prod K (by nlinarith) (hf n (by omega))) e a ha
      he).existsUnique y

end Trivial

end TopComb.StageLocalization
