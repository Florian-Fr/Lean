module

public import TopComb.Cech.OddSphereProducts
public import TopComb.CechBorel.SquaresDuality
public import TopComb.CechBorel.DualityClassification
public import TopComb.CechBorel.ProjectiveFreeness
public import TopComb.CechBorel.FixedPointExercises.PermutedMonomials

/-!
# Involutions on products of spheres of the same dimension

Let `G = {1, T}` act on a finitistic space `X` whose cohomology ring over `ℤ₂` is that of a product
of `2k` copies of `Sⁿ`, `n ≥ 1`, and suppose that the invariants of `T^*` on `Ȟⁿ(X; ℤ₂)` have rank
`k`. Then the fixed set `F` is not empty and has the cohomology ring over `ℤ₂` of a product of `k`
copies of `Sⁿ` (`CechBorel.isSphereProduct_fixedPoints_of_finrank_invariants`). This is
Exercise VII.6 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 429.

The group `Ȟⁿ(X; ℤ₂)` has a basis `cᵢ, T^*cᵢ`. The bound `rk Ȟ^*(F; ℤ₂) ≤ 2ᵏ` comes from the ranks
of `Ȟᴺ_G(X; ℤ₂)`, which is spanned by the products `t^{N - 2n|I|} ∏_{i ∈ I} Q(cᵢ)` and by the image
of the transfer; the transfer is zero for large `N`.

Over `ℤ₂` the exterior algebra on generators `eᵢ` is `ℤ₂[e₁, …, e_m]/(e₁², …, e_m²)`. So
`Cech.IsOddSphereProduct (ZMod 2) X fun _ => n` says for every `n ≥ 1`, even or odd, that `X` has
the cohomology ring of a product of spheres `Sⁿ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset Module TopComb.Smith TopComb.Cech

universe u

namespace TopComb

/-- Homomorphisms of rings preserve anticommuting families of square zero. -/
theorem IsAnticommuting.map {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) {k : ℕ} {f : Fin k → A}
    (hf : IsAnticommuting f) : IsAnticommuting fun i => φ (f i) where
  sq i := by rw [← map_mul, hf.sq, map_zero]
  anti i j := by rw [← map_mul, ← map_mul, ← map_neg, hf.anti]

namespace CechBorel

section Classes

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (hG : Nat.card G = 2) (T : G)

variable (X) in
/-- **The ring homomorphism `T^*`** of `Ȟ^*(X; ℤ₂)`. -/
def pullRing : CohomologyRing (ZMod 2) X →ₐ[ZMod 2] CohomologyRing (ZMod 2) X :=
  cohomologyRingMap (continuous_const_smul T)

theorem pullRing_of (n : ℕ) (x : CohomologyGroup (ZMod 2) X n) :
    pullRing X T (DirectSum.of (CohomologyGroup (ZMod 2) X) n x) =
      DirectSum.of (CohomologyGroup (ZMod 2) X) n (pullTwo X T n x) :=
  cohomologyRingMap_of _ n x

theorem pullRing_apply (x : CohomologyRing (ZMod 2) X) (n : ℕ) :
    pullRing X T x n = pullTwo X T n (x n) :=
  cohomologyRingMap_apply _ x n

/-- **The basis `cᵢ, T^*cᵢ`**: if `X` has the cohomology ring over `ℤ₂` of a product of `2k` spheres
`Sⁿ`, `n ≥ 1`, and the invariants of `T^*` on `Ȟⁿ(X; ℤ₂)` have rank `k`, then `Ȟ^*(X; ℤ₂)` is the
exterior algebra on classes `c₁, …, c_k, T^*c₁, …, T^*c_k` of degree `n`. -/
theorem exists_swapped_generators (hG : Nat.card G = 2) {k n : ℕ} (hn : 1 ≤ n)
    (hS : IsOddSphereProduct (ZMod 2) X fun _ : Fin (k + k) => n)
    (hk : finrank (ZMod 2) (LinearMap.ker (LinearMap.id + pullTwo X T n)) = k) :
    ∃ (c : Fin k → CohomologyGroup (ZMod 2) X n) (hc : IsAnticommuting
      (Fin.append (fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i))
        (pullRing X T ∘ fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i)))),
      Function.Bijective (exteriorMap (ZMod 2) hc) := by
  have hfd := hS.finrank.1
  obtain ⟨a, ha, hb⟩ := isOddSphereProduct_iff.1 hS
  obtain ⟨hs, hl⟩ := span_eq_top_of_exteriorMap ha hb hn
  have hV : finrank (ZMod 2) (CohomologyGroup (ZMod 2) X n) = k + k := by
    rw [← finrank_top (ZMod 2) (CohomologyGroup (ZMod 2) X n), ← hs, finrank_span_eq_card hl,
      Fintype.card_fin]
  have : FiniteDimensional (ZMod 2) (CohomologyGroup (ZMod 2) X n) := finiteDimensional_degree n
  obtain ⟨c, hc⟩ := exists_involution_basis (pullTwo X T n) (pullTwo_pullTwo hG T n) hV hk
  obtain ⟨h1, h2⟩ := bijective_exteriorMap_of_linearIndependent
    (V := CohomologyGroup (ZMod 2) X) ha hb
    (b := Fin.append c (pullTwo X T n ∘ c)) (fun i => hs ▸ Submodule.mem_top) hc
  have e : (fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n
      (Fin.append c (pullTwo X T n ∘ c) i)) =
        Fin.append (fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i))
          (pullRing X T ∘ fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i)) :=
    funext (Fin.addCases (fun i => by rw [Fin.append_left, Fin.append_left]) fun i => by
      rw [Fin.append_right, Fin.append_right, Function.comp_apply, Function.comp_apply,
        pullRing_of])
  revert h1 h2
  rw [e]
  exact fun h1 h2 => ⟨c, h1, h2⟩

end Classes

section Fixed

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X] (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1) {k n : ℕ}
  {c : Fin k → CohomologyGroup (ZMod 2) X n} (hc : IsAnticommuting
    (Fin.append (fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i))
      (pullRing X T ∘ fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i))))
  (hb : Function.Bijective (exteriorMap (ZMod 2) hc))

include hG hT hb in
/-- **The rank bound**: if `Ȟ^*(X; ℤ₂)` is the exterior algebra on classes
`c₁, …, c_k, T^*c₁, …, T^*c_k` of degree `n` and `Ȟᴺ(X; ℤ₂) = 0`, then `Ȟᴺ_G(X; ℤ₂)` has rank at
most `2ᵏ`. -/
theorem finrank_HG_le_of_swapped [∀ i, FiniteDimensional (ZMod 2) (CohomologyGroup (ZMod 2) X i)]
    (N : ℕ) [Subsingleton (CohomologyGroup (ZMod 2) X N)] :
    finrank (ZMod 2) (BorelGroup 2 G X N) ≤ 2 ^ k := by
  classical
  have := finite_of_card hG
  obtain ⟨g, hg, -⟩ := exists_generator_two.{u} hG
  have hfin : ∀ N, FiniteDimensional (ZMod 2) (BorelGroup 2 G X N) := fun N =>
    (finrank_HG_le (p := 2) hG (∅ : Set X) smul_empty_subset N).1
  let Q : Fin k → BorelGroup 2 G X (n + n) := fun i =>
    steenrodClass ∅ smul_empty_subset hG hT n (n + n) (c i)
  have hQ : ∀ i, fibreRingMap 2 G X (DirectSum.of (BorelGroup 2 G X) (n + n) (Q i)) =
      DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i) *
        pullRing X T (DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i)) := fun i => by
    rw [fibreRingMap_of, pullRing_of, of_mul_of_eq rfl]
    exact congrArg _ (toCech_steenrodClass smul_empty_subset hG hT rfl (c i))
  have hΘ : ∀ i, pullRing X T (pullRing X T (DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i))) =
      DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i) := fun i => by
    rw [pullRing_of, pullRing_of, pullTwo_pullTwo hG]
  have hτr : ∀ N b, (toCech (G := G) (∅ : Set X) (Fp.{u} 2) N).hom
      ((transfer 2 ∅ smul_empty_subset hG N).hom b) = b + pullTwo X T N b := fun N b =>
    toCech_transfer_two smul_empty_subset hG hT N b
  let q : ∀ N, Finset (Fin k) → BorelGroup 2 G X N := fun N I =>
    (I.toList.map fun i => DirectSum.of (BorelGroup 2 G X) (n + n) (Q i)).prod N
  have hq : ∀ N I, (toCech (G := G) (∅ : Set X) (Fp.{u} 2) N).hom (q N I) =
      (I.toList.map fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i) *
        pullRing X T (DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i))).prod N := fun N I => by
    rw [← fibreRingMap_apply, map_list_prod, List.map_map]
    exact congrArg (fun l : List (CohomologyRing (ZMod 2) X) => l.prod N)
      (List.map_congr_left fun i _ => hQ i)
  have hq0 : ∀ N I, #I * (n + n) ≠ N → q N I = 0 := fun N I h => by
    obtain ⟨y, hy⟩ := exists_of_eq_list_prod Q I.toList rfl
    refine (congrArg (· N) hy).trans (DirectSum.of_eq_of_ne _ _ _ fun h' => h ?_)
    rw [h', length_toList]
  have hinv : ∀ N z, pullTwo X T N ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) N).hom z) =
      (toCech (G := G) (∅ : Set X) (Fp.{u} 2) N).hom z := fun N z =>
    smulCohomologyMap_toCech _ _ _ _
  have key := finrank_quotient_range_le (K := ZMod 2) (A := BorelGroup 2 G X)
    (B := CohomologyGroup (ZMod 2) X)
    (fun N => (toCech (G := G) (∅ : Set X) (Fp.{u} 2) N).hom)
    (fun N => (transfer 2 ∅ smul_empty_subset hG N).hom)
    (fun N => act Set.univ ∅ (trivialCoeff G (Fp.{u} 2)) (Nat.add_comm 1 N) (sOne 2 hG g hg))
    (injective_toCech_zero 2 ∅ smul_empty_subset)
    (fun N z hz => (exact_gysin_two 2 hG g hg ∅ rfl N smul_empty_subset z).1 hz)
    (fun N z => ((exact_gysin_two_transfer 2 hG g hg ∅ rfl N smul_empty_subset).2
      _).2 ⟨z, rfl⟩)
    (fun I : Finset (Fin k) => #I * (n + n)) (fun N => ⟨fun I => q N I, fun z => ?_⟩) N
  · have h1 : LinearMap.range (transfer 2 (∅ : Set X) smul_empty_subset hG N).hom = ⊥ :=
      LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero])
    rw [← (Submodule.quotEquivOfEqBot _ h1).finrank_eq]
    refine key.trans ((card_filter_le _ _).trans_eq ?_)
    rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  · have h1 := mem_span_of_involution cohomologyRing_two_mul_comm (pullRing X T) hΘ hc hb
      (y := DirectSum.of (CohomologyGroup (ZMod 2) X) N
        ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) N).hom z)) (by rw [pullRing_of, hinv])
    obtain ⟨x, hx, _, ⟨y, rfl⟩, h⟩ := Submodule.mem_sup.1 h1
    have h2 := congrArg (fun z => z N) h
    rw [DirectSum.add_apply, DirectSum.of_eq_same] at h2
    rw [← h2]
    refine Submodule.add_mem_sup ?_ ⟨y N, ?_⟩
    · clear h2 h h1
      induction hx using Submodule.span_induction with
      | zero => exact Submodule.zero_mem _
      | add x x' _ _ hx hx' => exact Submodule.add_mem _ hx hx'
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
      | mem x hx =>
        obtain ⟨I, rfl⟩ := hx
        rw [← hq N I]
        by_cases hI : #I * (n + n) = N
        · exact Submodule.subset_span ⟨⟨I, hI⟩, rfl⟩
        · rw [hq0 N I hI, map_zero]
          exact Submodule.zero_mem _
    · exact (hτr N (y N)).trans (congrArg (y N + ·) (pullRing_apply T y N).symm)

/-- **Involutions on products of spheres of the same dimension** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise VII.6, p. 429): let `G = {1, T}` act on the finitistic space `X`
with the cohomology ring over `ℤ₂` of a product of `2k` copies of `Sⁿ`, `n ≥ 1`. If the invariants
of `T^*` on `Ȟⁿ(X; ℤ₂)` have rank `k`, then the fixed set is not empty and has the cohomology ring
over `ℤ₂` of a product of `k` copies of `Sⁿ`. -/
theorem isSphereProduct_fixedPoints_of_finrank_invariants [ParacompactSpace X]
    (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1) (hX : Finitistic X) {k n : ℕ} (hn : 1 ≤ n)
    (hS : IsOddSphereProduct (ZMod 2) X fun _ : Fin (k + k) => n)
    (hk : finrank (ZMod 2) (LinearMap.ker (LinearMap.id + pullTwo X T n)) = k) :
    (MulAction.fixedPoints G X).Nonempty ∧
      IsOddSphereProduct (ZMod 2) (MulAction.fixedPoints G X) fun _ : Fin k => n := by
  have hfd := hS.finrank.1
  have hfin : ∀ i, FiniteDimensional (ZMod 2) (CohomologyGroup (ZMod 2) X i) :=
    finiteDimensional_degree
  obtain ⟨c, hc, hb⟩ := exists_swapped_generators T hG hn hS hk
  obtain ⟨a, ha, hab⟩ := isOddSphereProduct_iff.1 hS
  have hm : ∀ i > (k + k) * n, Subsingleton (CohomologyGroup (ZMod 2) X i) := fun i hi =>
    subsingleton_of_exteriorMap ha hab fun j hj h => by
      have := Nat.mul_le_mul_right n hj
      omega
  have htop : finrank (ZMod 2) (CohomologyGroup (ZMod 2) X ((k + k) * n)) = 1 :=
    finrank_top_of_exteriorMap ha hab hn
  -- the class with a nontrivial restriction
  obtain ⟨x, hx⟩ := exists_of_eq_list_prod c (List.ofFn id) (N := k * n) (by rw [List.length_ofFn])
  rw [List.map_ofFn] at hx
  have hxT := prod_mul_ne_zero_of_involution cohomologyRing_two_mul_comm (pullRing X T) hc hb
  rw [show (List.ofFn fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i)).prod =
    DirectSum.of (CohomologyGroup (ZMod 2) X) (k * n) x from hx, pullRing_of,
    of_mul_of_eq (Nat.add_mul k k n).symm] at hxT
  have hr := restrict_ne_zero_of_cup_smul_ne_zero smul_empty_subset hG hT isClosed_empty hX
    (Nat.add_mul k k n).symm hm
    (eq_self_of_finrank_eq_one htop (injective_pullTwo (X := X) hG T _)) (a := x)
    fun h0 => hxT ((congrArg _ h0).trans (map_zero _))
  have hF := nonempty_fixedPoints_of_ne_zero hr
  refine ⟨hF, ?_⟩
  -- the ranks of the fixed set
  have hfd₁ := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hm).1
  have hz := fun i => subsingleton_fixedPoints hG hX hm (i := i)
  have hrank : finrank (ZMod 2) (CohomologyRing (ZMod 2) (MulAction.fixedPoints G X)) ≤ 2 ^ k := by
    have h1 := finrank_HG_eq_sum_fixed 2 hG (∅ : Set X) isClosed_empty smul_empty_subset hX _ hm
      ((k + k) * n + 1) (Nat.lt_succ_self _)
    have := hm _ (Nat.lt_succ_self _)
    rw [finrank_eq_sum_of_bounded (N := (k + k) * n + 1 + 1) fun i hi => hz i (by omega)]
    exact h1.symm.trans_le (finrank_HG_le_of_swapped hG hT hc hb _)
  let r := cohomologyRingMap (R := ZMod 2)
    (continuous_subtype_val : Continuous (Subtype.val : MulAction.fixedPoints G X → X))
  have hc₁ : IsAnticommuting fun i => DirectSum.of (CohomologyGroup (ZMod 2) X) n (c i) :=
    ⟨fun i => by simpa using hc.sq (Fin.castAdd k i), fun i j => by
      simpa using hc.anti (Fin.castAdd k i) (Fin.castAdd k j)⟩
  have hc₂ : IsAnticommuting fun i => DirectSum.of (CohomologyGroup (ZMod 2)
      (MulAction.fixedPoints G X)) n (groupMap continuous_subtype_val n (c i)) := by
    have h := hc₁.map r.toRingHom
    exact (funext fun i => cohomologyRingMap_of continuous_subtype_val n (c i)) ▸ h
  have : FiniteDimensional (ZMod 2) (CohomologyRing (ZMod 2) (MulAction.fixedPoints G X)) :=
    finiteDimensional_of_bounded (N := (k + k) * n + 1) fun i hi => hz i (by omega)
  refine isOddSphereProduct_iff.2 ⟨_, hc₂, bijective_exteriorMap _ (fun h0 => hr ?_) hrank⟩
  refine DirectSum.of_injective (β := CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X)) (k * n)
    (Eq.trans ?_ (h0.trans (map_zero _).symm))
  refine (cohomologyRingMap_of continuous_subtype_val (k * n) x).symm.trans ?_
  rw [← hx, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn
    (funext fun i => cohomologyRingMap_of continuous_subtype_val n (c i)))

omit [T2Space X] in
/-- The invariants of a group `G = {1, T}` in `Ȟⁿ(X; ℤ₂)` are the kernel of `1 + T^*`. -/
theorem iInf_eqLocus_eq_ker (hG : Nat.card G = 2) {T : G} (hT : T ≠ 1) (n : ℕ) :
    ⨅ g : G, LinearMap.eqLocus (groupMap (R := ZMod 2) (continuous_const_smul g :
      Continuous fun x : X => g • x) n) LinearMap.id =
        LinearMap.ker (LinearMap.id + pullTwo X T n) := by
  ext x
  rw [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
  have h2 : x + pullTwo X T n x = 0 ↔ pullTwo X T n x = x := by
    constructor
    · intro h
      exact (add_left_cancel (h.trans (zmod_two_add_self x).symm))
    · intro h
      rw [h, zmod_two_add_self]
  rw [h2]
  refine ⟨fun h => h T, fun h g => ?_⟩
  by_cases hg : g = 1
  · subst hg
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (smulCohomologyMap_one (Fp.{u} 2) n (smul_empty_subset (G := G) (X := X)))) x
  · obtain rfl : g = T := by
      have hf := Nat.finite_of_card_ne_zero (hG ▸ two_ne_zero)
      have := Fintype.ofFinite G
      classical
      by_contra hgT
      have h3 : #({1, T, g} : Finset G) = 3 := by
        rw [card_insert_of_notMem, card_pair (Ne.symm hgT)]
        rw [mem_insert, mem_singleton, not_or]
        exact ⟨hT.symm, Ne.symm hg⟩
      have h4 := card_le_univ ({1, T, g} : Finset G)
      rw [h3, ← Nat.card_eq_fintype_card, hG] at h4
      omega
    exact h

end Fixed

end CechBorel

end TopComb
