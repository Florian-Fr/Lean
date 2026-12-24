module

public import TopComb.CechBorel.DualitySocle

/-!
# Components with Poincaré duality

* `Cech.isClopen_connectedComponent_of_finite`: if `Ȟ⁰(Y; k)` has finite dimension over a finite
  field `k`, the components of `Y` are open and closed;
* `Cech.exists_isPoincareDualityPair_of_socle`: a criterion for a connected space `C` with a closed
  subset `B` to form a Poincaré duality pair: the socle classes of `Ȟ^*(C, B; k)` form a line, and
  every class of `Ȟ^*(C; k)` that is not zero has a product with a class of `Ȟ^*(C, B; k)` that is
  not zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set

universe u

namespace TopComb.Cech

variable {k : Type} [Field k] {Y : Type u} [TopologicalSpace Y] [T2Space Y]

section Components

variable [ParacompactSpace Y]

/-- The class in degree zero that is one on an open and closed set and zero on its complement. -/
def indicatorClass (k : Type) [Field k] (U : {U : Set Y // IsClopen U}) : PairGroup k Y ∅ 0 :=
  extendZero isClosed_empty U.2 0 (one PUnit.{1} U.1 k)

theorem injective_indicatorClass : Function.Injective (indicatorClass (Y := Y) k) := by
  have h : ∀ U V : {U : Set Y // IsClopen U}, indicatorClass k U = indicatorClass k V →
      U.1 ⊆ V.1 := fun U V h y hy => by
    by_contra hy'
    have h₁ : groupMap (continuous_subtype_val : Continuous (Subtype.val : U.1 → Y)) 0
        (indicatorClass k U) = one PUnit.{1} U.1 k := restrict_extendZero isClosed_empty U.2 _
    have h₂ : groupMap (continuous_subtype_val : Continuous (Subtype.val : ↥V.1ᶜ → Y)) 0
        (indicatorClass k V) = 0 := restrict_compl_extendZero isClosed_empty V.2 _
    have e₁ := groupMap_const_of_mem hy (indicatorClass k U)
    have e₂ := groupMap_const_of_mem (show y ∈ V.1ᶜ from hy') (indicatorClass k V)
    rw [h₁, groupMap_one] at e₁
    rw [h₂, map_zero, ← h, e₁] at e₂
    exact one_ne_zero_of_nonempty (k := k) (Y := PUnit.{u + 1}) e₂
  exact fun U V hUV => Subtype.ext ((h U V hUV).antisymm (h V U hUV.symm))

/-- **The components are open and closed** if `Ȟ⁰(Y; k)` has finite dimension over a finite field
`k`. -/
theorem isClopen_connectedComponent_of_finite [Finite k]
    [FiniteDimensional k (PairGroup k Y ∅ 0)] (y : Y) : IsClopen (connectedComponent y) := by
  have : Finite (PairGroup k Y ∅ 0) := Module.finite_of_finite k
  have : Finite {U : Set Y // IsClopen U} :=
    Finite.of_injective _ (injective_indicatorClass (k := k))
  let Q : Set Y := ⋂ U : {U : {U : Set Y // IsClopen U} // y ∈ U.1}, U.1.1
  have hQ : IsClopen Q := isClopen_iInter_of_finite fun U => U.1.2
  have hy : y ∈ Q := mem_iInter.2 fun U => U.2
  have hle : ∀ U : Set Y, IsClopen U → y ∈ U → Q ⊆ U := fun U hU hyU =>
    iInter_subset _ (⟨⟨U, hU⟩, hyU⟩ : {U : {U : Set Y // IsClopen U} // y ∈ U.1})
  have hpre : PreconnectedSpace Q := preconnectedSpace_iff_clopen.2 fun s hs => by
    have key : ∀ s : Set Q, IsClopen s → (⟨y, hy⟩ : Q) ∈ s → s = univ := fun s hs hys => by
      have hs' : IsClopen (Subtype.val '' s) :=
        ⟨hQ.isClosed.isClosedMap_subtype_val _ hs.isClosed, hQ.isOpen.isOpenMap_subtype_val _
          hs.isOpen⟩
      refine eq_univ_of_forall fun z => ?_
      obtain ⟨z', hz', h⟩ := hle _ hs' ⟨_, hys, rfl⟩ z.2
      exact Subtype.ext h ▸ hz'
    by_cases hys : (⟨y, hy⟩ : Q) ∈ s
    · exact .inr (key s hs hys)
    · exact .inl (compl_univ_iff.1 (key sᶜ hs.compl hys))
  have h : connectedComponent y = Q := (hQ.connectedComponent_subset hy).antisymm
    ((isPreconnected_iff_preconnectedSpace.2 hpre).subset_connectedComponent hy)
  rwa [h]

end Components

omit [T2Space Y] in
/-- **A criterion for Poincaré duality.** Let `B` be a closed subset of a connected space `C` such
that the groups `Ȟⁱ(C; k)` have finite dimension and `Ȟⁱ(C, B; k) = 0` for `i > n`. If two socle
classes of `Ȟ^*(C, B; k)` that are not zero have the same degree and are proportional, and if every
class of `Ȟ^*(C; k)` that is not zero has a product with a class of `Ȟ^*(C, B; k)` that is not zero,
then `(C, B)` is a Poincaré duality pair of a formal dimension `r ≤ n`, and `Ȟʳ(C, B; k)` consists
of socle classes. -/
theorem exists_isPoincareDualityPair_of_socle [ConnectedSpace Y] {B : Set Y} (hB : IsClosed B)
    {n : ℕ} (hfin : ∀ i, FiniteDimensional k (PairGroup k Y ∅ i))
    (hV : ∀ i > n, Subsingleton (PairGroup k Y B i))
    (h₁ : ∀ {q r : ℕ}, q ≤ n → r ≤ n → q ≠ r → ∀ {b : PairGroup k Y B q} {o : PairGroup k Y B r},
      IsSocle b → IsSocle o → o ≠ 0 → b = 0)
    (h₂ : ∀ {r : ℕ}, r ≤ n → ∀ {b o : PairGroup k Y B r}, IsSocle b → IsSocle o → o ≠ 0 →
      ∃ γ : k, b = γ • o)
    (hU : ∀ {q : ℕ} {u : PairGroup k Y ∅ q}, u ≠ 0 → ∃ (i : ℕ) (v : PairGroup k Y B i),
      pairCup (rfl : q + i = q + i) u v ≠ 0) :
    ∃ r ≤ n, IsPoincareDualityPair k Y B r ∧ ∃ o : PairGroup k Y B r, IsSocle o ∧ o ≠ 0 := by
  classical
  have hle : ∀ {i : ℕ} {v : PairGroup k Y B i}, v ≠ 0 → i ≤ n := fun {i v} hv => by
    by_contra hi
    have := hV i (not_le.1 hi)
    exact hv (Subsingleton.elim _ _)
  -- the top degree of the relative cohomology
  obtain ⟨i₀, v₀, hv₀⟩ := hU (one_ne_zero_of_nonempty (k := k) (Y := Y))
  have hv₀' : v₀ ≠ 0 := by
    rintro rfl
    exact hv₀ (map_zero _)
  let P : ℕ → Prop := fun i => ∃ v : PairGroup k Y B i, v ≠ 0
  have hP := Nat.findGreatest_spec (P := P) (hle hv₀') ⟨v₀, hv₀'⟩
  let r := Nat.findGreatest P n
  have hrn : r ≤ n := Nat.findGreatest_le n
  have hmax : ∀ {i : ℕ} {v : PairGroup k Y B i}, v ≠ 0 → i ≤ r := fun hv =>
    Nat.le_findGreatest (hle hv) ⟨_, hv⟩
  have hsoc : ∀ v : PairGroup k Y B r, IsSocle v := fun v i hi m h u => by
    by_contra hne
    have := hmax hne
    omega
  obtain ⟨o, ho⟩ : ∃ o : PairGroup k Y B r, o ≠ 0 := hP
  -- relative classes
  have hD₁ : ∀ d {q : ℕ} {b : PairGroup k Y B q}, b ≠ 0 → d = r - q →
      ∃ (i : ℕ) (h : i + q = r) (u : PairGroup k Y ∅ i), pairCup h u b ≠ 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro q b hb hd
      rcases (hmax hb).eq_or_lt with rfl | hlt
      · exact ⟨0, zero_add _, one PUnit.{1} Y k, by rwa [one_pairCup]⟩
      · have hns : ¬ IsSocle b := fun h => hb (h₁ (hle hb) hrn hlt.ne h (hsoc o) ho)
        rw [IsSocle] at hns
        push Not at hns
        obtain ⟨i, hi, m, h, u, hu⟩ := hns
        obtain ⟨i', h', u', hu'⟩ := ih (r - m) (by have := hmax hu; omega) hu rfl
        refine ⟨i' + i, by omega, pairCup rfl u' u, ?_⟩
        rwa [pairCup_assoc rfl _ h h']
  -- absolute classes
  have hD₂ : ∀ {q : ℕ} {u : PairGroup k Y ∅ q}, u ≠ 0 →
      ∃ (i : ℕ) (h : q + i = r) (v : PairGroup k Y B i), pairCup h u v ≠ 0 := by
    intro q u hu
    obtain ⟨i, v, hv⟩ := hU hu
    obtain ⟨j, h, u', hu'⟩ := hD₁ _ hv rfl
    refine ⟨j + i, by omega, pairCup rfl u' v, fun h0 => hu' ?_⟩
    rw [pairCup_left_comm rfl h rfl (by omega), h0, smul_zero]
  refine ⟨r, hrn, ⟨hB, hfin, fun i hi => ⟨fun a b => ?_⟩, ?_, fun {i j} h => ⟨fun u hu => ?_,
    fun v hv => ?_⟩, fun i hi => ⟨fun a b => ?_⟩⟩, o, hsoc o, ho⟩
  · by_contra hne
    exact absurd (hmax (sub_ne_zero.2 hne)) (not_le.2 hi)
  · refine (finrank_eq_one_iff_of_ne_zero' o ho).2 fun v => ?_
    obtain ⟨γ, hγ⟩ := h₂ hrn (hsoc v) (hsoc o) ho
    exact ⟨γ, hγ.symm⟩
  · by_contra hne
    obtain ⟨j', h', v, hv⟩ := hD₂ hne
    obtain rfl : j' = j := by omega
    exact hv (hu v)
  · by_contra hne
    obtain ⟨i', h', u, hu⟩ := hD₁ _ hne rfl
    obtain rfl : i' = i := by omega
    exact hu (hv u)
  · by_contra hne
    obtain ⟨j', h', -⟩ := hD₂ (sub_ne_zero.2 hne)
    omega

end TopComb.Cech
