module

public import TopComb.CechBorel.ProjectiveFreeness

/-!
# Fixed sets on cohomology projective spaces

Let `p` be a prime, let `G` have order `p` and act on the finitistic space `X ∼_p Pʰ(n)`, `n ≥ 1`,
with nonempty fixed set `F`. Then `F` has at most `p` components, they are open, each component
`C` satisfies `C ∼_p P^{h_C}(n_C)` with `n_C ≤ n`, and `h + 1 = ∑ (h_C + 1)`. If `p` is odd and
`h ≥ 2`, then `n` is even, and if `p` is odd and `n` is even, then all `n_C` are even.
If `n_C = n` and `h_C ≥ 1`, then the restriction
`Ȟⁿ(X; ℤ_p) → Ȟⁿ(C; ℤ_p)` is an isomorphism
(`TopComb.CechBorel.exists_fixed_projective_components`; G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, Theorem VII.3.1, p. 378).
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith
open scoped Pointwise

universe u

namespace TopComb.CechBorel

/-- The truncated difference of even numbers is even. -/
theorem even_tsub {a b : ℕ} (ha : Even a) (hb : Even b) : Even (a - b) := by
  rw [Nat.even_iff] at *
  omega

section Trivial

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (W : ClassifyingGenerators.{u} p G)
  {F : Type u} [TopologicalSpace F] [T2Space F] [MulAction G F] (hG : Nat.card G = p)
  (hF : ∀ (g : G) (x : F), g • x = x)

/-- A class of degree `n` has at `t = 1` no components of degrees greater than `n`. -/
theorem dehomogenize_of_apply_of_gt {n i : ℕ} (hi : n < i) (z : BorelGroup p G F n) :
    dehomogenize W hG hF (DirectSum.of (BorelGroup p G F) n z) i = 0 := by
  obtain ⟨y, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  rw [dehomogenize_of_trivialEquiv, DirectSum.sum_apply]
  exact Finset.sum_eq_zero fun j _ => DirectSum.of_eq_of_ne _ _ _ (by omega)

omit [T2Space F] in
/-- The classes `w_a` with `a ≥ 1` restrict to zero on the fibre. -/
theorem fibreRingMap_pull {a : ℕ} (ha : a ≠ 0) : fibreRingMap p G F (W.pull F a) = 0 := by
  have h : W.pull F a = borelRingMap (f := fun _ : F => PUnit.unit.{u + 1}) continuous_const
      (fun _ _ => rfl) (DirectSum.of (BorelGroup p G PUnit.{u + 1}) a (W.w a)) :=
    (borelRingMap_of _ _ _ _).symm
  have h0 := Cech.subsingleton_cohomologyGroup_point.{u} (ZMod p) ha
  rw [h, borelRingMap_of, fibreRingMap_of, toCech_borelGroupMap, Subsingleton.elim
    ((toCech (G := G) (∅ : Set PUnit.{u + 1}) (Fp.{u} p) a).hom (W.w a)) 0, map_zero, map_zero]

omit [T2Space F] in
/-- The restriction to the fibre of a class of the base. -/
theorem fibreRingMap_baseRingMap (x : Cech.CohomologyRing (ZMod p) F) :
    fibreRingMap p G F (baseRingMap hF x) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of i x => rw [baseRingMap_of, fibreRingMap_of, toCech_fromBase hF]

/-- **The top component at `t = 1`** of a class of degree `n` is its restriction to the fibre. -/
theorem dehomogenize_of_apply_self (n : ℕ) (z : BorelGroup p G F n) :
    dehomogenize W hG hF (DirectSum.of (BorelGroup p G F) n z) n =
      (toCech (G := G) (∅ : Set F) (Fp.{u} p) n).hom z := by
  obtain ⟨y, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  refine DirectSum.of_injective n ?_
  rw [dehomogenize_of_trivialEquiv, DirectSum.sum_apply, Finset.sum_eq_single (Fin.last n)
    (fun j _ hj => DirectSum.of_eq_of_ne _ _ _ fun h => hj (Fin.ext h.symm))
      fun h => absurd (Finset.mem_univ _) h, ← fibreRingMap_of, of_trivialEquiv, map_sum]
  rw [Finset.sum_eq_single (Fin.last n) (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [map_mul, fibreRingMap_baseRingMap]
    change _ = fibreRingMap p G F (W.pull F (n - n)) * _
    rw [Nat.sub_self, pull_zero, map_one, one_mul]
    exact congrArg _ (DirectSum.of_eq_same (β := Cech.CohomologyGroup (ZMod p) F)
      (Fin.last n : ℕ) (y (Fin.last n)))
  · have hjn : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
    rw [map_mul, fibreRingMap_pull W (by omega), zero_mul]

include hG in
/-- **Classes in the even part**: if `p = 2`, or if `n` is even and `Ȟ^*(F; ℤ_p)` vanishes in odd
degrees, then every class of degree `n` is a sum of products `w_a · x` with `a` even or
`p = 2`. -/
theorem of_mem_evenPart {n : ℕ} (h : p = 2 ∨ Even n ∧ ∀ i, Odd i →
    Subsingleton (Cech.CohomologyGroup (ZMod p) F i)) (z : BorelGroup p G F n) :
    DirectSum.of (BorelGroup p G F) n z ∈ evenPart W hF := by
  obtain ⟨y, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  rw [of_trivialEquiv]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases h with h | ⟨hn, hodd⟩
  · exact Submodule.subset_span ⟨_, _, Or.inl h, rfl⟩
  · rcases Nat.even_or_odd (i : ℕ) with hi | hi
    · exact Submodule.subset_span ⟨_, _, Or.inr (even_tsub hn hi), rfl⟩
    · have := hodd i hi
      rw [Subsingleton.elim (y i) 0, map_zero, map_zero, mul_zero]
      exact Submodule.zero_mem _

end Trivial

section Main

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

omit [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X] in
/-- The square of a class of odd degree vanishes if `p` is odd. -/
theorem of_mul_self_eq_zero (hp : p ≠ 2) {n : ℕ} (hn : Odd n) (α : BorelGroup p G X n) :
    DirectSum.of (BorelGroup p G X) n α * DirectSum.of (BorelGroup p G X) n α = 0 := by
  rw [borelOf_mul_of_eq rfl]
  have h : borelCup rfl α α = (-1 : ZMod p) ^ (n * n) • borelCup rfl α α :=
    cup_comm (scalarPairing (trivialCoeff G (Fp.{u} p))) (scalarPairing (trivialCoeff G (Fp.{u} p)))
      (fun a b : Fp.{u} p => ULift.down_injective (mul_comm b.down a.down)) _
      (Set.empty_subset _) rfl rfl α α
  rw [(hn.mul hn).neg_one_pow, neg_one_smul] at h
  have h2 : (2 : ZMod p) • borelCup rfl α α = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  have h3 : (2 : ZMod p) ≠ 0 := by
    intro h3
    have h4 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
    rw [ZMod.natCast_eq_zero_iff] at h4
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h4)
  rw [(smul_eq_zero.1 h2).resolve_left h3, map_zero]

omit [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X] in
/-- The ranks of a cohomology projective space have a finite sum. -/
theorem tsum_rank_lt_top {h n : ℕ} {a : Cech.CohomologyGroup (ZMod p) X n}
    (ha : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
      ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ)) :
    ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X ∅ (Fp.{u} p) i) < ⊤ := by
  have hfd : FiniteDimensional (ZMod p) (Cech.CohomologyRing (ZMod p) X) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Fintype.linearCombination (ZMod p)
      fun j : Fin (h + 1) => DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ)) ha)
  obtain ⟨N, hN⟩ := exists_forall_subsingleton (ZMod p) (Cech.CohomologyGroup (ZMod p) X)
  have hfdi : ∀ i, FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) :=
    finiteDimensional_degree
  rw [tsum_eq_sum (s := Finset.range N) fun i hi => by
    have := hN i (not_lt.1 fun h => hi (Finset.mem_range.2 h))
    exact rankENat_eq_zero]
  refine ENat.sum_lt_top.2 fun i _ => ?_
  rw [rankENat_eq_finrank (M := Cech.CohomologyGroup (ZMod p) X i)]
  exact ENat.natCast_lt_top _

include hG in
/-- **Fixed sets on cohomology projective spaces, the space `F` formed as a `G`-space.** See
`exists_fixed_projective_components`. -/
theorem exists_fixedSub_projective_components (hX : Cech.Finitistic X) {h n : ℕ} (hn : 1 ≤ n)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n)
    (hF : (MulAction.fixedPoints G X).Nonempty) :
    ∃ a : Cech.CohomologyGroup (ZMod p) X n, IsTruncatedGenerator (ZMod p) h
        (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a) ∧
      Finite (ConnectedComponents (fixedSub G X)) ∧
      Nat.card (ConnectedComponents (fixedSub G X)) ≤ p ∧
      (∀ C : ConnectedComponents (fixedSub G X), IsClopen (Cech.componentSet C)) ∧
      ∃ h' n' : ConnectedComponents (fixedSub G X) → ℕ,
        (∀ C, Cech.IsCohomologyProjectiveSpace (ZMod p) (Cech.componentSet C) (h' C) (n' C)) ∧
        (∀ C, n' C ≤ n) ∧ ∑ᶠ C, (h' C + 1) = h + 1 ∧
        (p ≠ 2 → 2 ≤ h → Even n) ∧ (p ≠ 2 → Even n → ∀ C, Even (n' C)) ∧
        ∀ C, 1 ≤ h' C → 1 ≤ n' C ∧ (n' C = n → Cech.groupMap (R := ZMod p)
          (continuous_subtype_val : Continuous (Subtype.val : Cech.componentSet C → fixedSub G X)) n
            (Cech.groupMap (continuous_subtype_val :
              Continuous (Subtype.val : fixedSub G X → X)) n a) ≠ 0) := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨a, haT⟩ := hP
  have ha := haT.bijective
  obtain ⟨α, hα⟩ := exists_lift_generator hG hn ha hF
  let β : BorelGroup p G (fixedSub G X) n := borelGroupMap
    (f := (Subtype.val : fixedSub G X → X)) continuous_subtype_val (fun _ _ => rfl) n α
  have hβ : fixedRingMap p G X (DirectSum.of (BorelGroup p G X) n α) =
      DirectSum.of (BorelGroup p G (fixedSub G X)) n β := fixedRingMap_of n α
  have hFt := fixedSub_smul (G := G) (X := X)
  let c := dehomogenize W hG hFt (DirectSum.of (BorelGroup p G (fixedSub G X)) n β)
  have hodd : p ≠ 2 → Even n → ∀ i, Odd i →
      Subsingleton (Cech.CohomologyGroup (ZMod p) (fixedSub G X) i) := by
    intro hp hne
    obtain ⟨l, hl, -⟩ := exists_power_lifts ha hα
    refine subsingleton_fixed_of_odd p hG (∅ : Set X) hp isClosed_empty smul_empty_subset hX
      (fun i x => ⟨l i x, hl i x⟩) (tsum_rank_lt_top p ha) fun i hi => ?_
    refine subsingleton_of_bijective_powers ha fun j _ hij => ?_
    exact Nat.not_even_iff_odd.2 hi (hij ▸ hne.mul_left j)
  have hsq : p ≠ 2 → Odd n → h ≤ 1 := by
    intro hp hno
    by_contra hh
    have h1 := congrArg (fibreRingMap p G X) (of_mul_self_eq_zero p hp hno α)
    rw [map_mul, fibreRingMap_of, hα, map_zero, ← pow_two] at h1
    have h2 := @ha.1 (Pi.single ⟨2, by omega⟩ 1) 0 (by
      refine (Finset.sum_eq_zero fun j _ => ?_).trans
        (Finset.sum_eq_zero fun j _ => zero_smul (ZMod p) _).symm
      by_cases hj : j = ⟨2, by omega⟩
      · rw [hj, h1, smul_zero]
      · rw [Pi.single_eq_of_ne hj, zero_smul])
    have h3 := congrFun h2 ⟨2, by omega⟩
    rw [Pi.single_eq_same] at h3
    exact one_ne_zero h3
  have hstar : ∀ M, ∃ N ≥ M, ∀ j ≤ h, dehomogenize W hG hFt (W.pull _ (N - j * n) *
      fixedRingMap p G X (DirectSum.of (BorelGroup p G X) n α) ^ j) = c ^ j := by
    intro M
    rw [hβ]
    by_cases hp : p = 2
    · refine ⟨M, le_rfl, fun j _ => ?_⟩
      rw [dehomogenize_pull_mul W hG hFt (Or.inl hp)]
      exact (dehomogenize_pow W hG hFt (of_mem_evenPart W hG hFt (Or.inl hp) β) j).2
    rcases Nat.even_or_odd n with hne | hno
    · refine ⟨2 * M, by omega, fun j _ => ?_⟩
      rw [dehomogenize_pull_mul W hG hFt
        (Or.inr (even_tsub (even_two_mul M) (hne.mul_left j)))]
      exact (dehomogenize_pow W hG hFt
        (of_mem_evenPart W hG hFt (Or.inr ⟨hne, hodd hp hne⟩) β) j).2
    · refine ⟨2 * M + 1, by omega, fun j hj => ?_⟩
      have hj1 := hj.trans (hsq hp hno)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj1 with rfl | rfl
      · rw [pow_zero, pow_zero, mul_one, dehomogenize_pull]
      · rw [pow_one, pow_one, one_mul, dehomogenize_pull_mul W hG hFt
          (Or.inr (Nat.Odd.sub_odd (odd_two_mul_add_one M) hno))]
  have hbij := bijective_powers_fixed W hG ha hα hX c hstar
  have hclosed : IsClosed (fixedSub G X : Set X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have : ParacompactSpace (fixedSub G X) := hclosed.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨h1, h2, h3, h', n', h4, h5, h6, h7, h8⟩ := Cech.exists_projective_components c hbij
    fun i hi => dehomogenize_of_apply_of_gt W hG hFt hi β
  rw [Nat.card_zmod] at h2
  refine ⟨a, haT, h1, h2, h3, h', n', h4, h5, h6, fun hp hh => ?_, fun hp hne C => ?_,
    fun C hC => ⟨(h8 C hC).1, ?_⟩⟩
  · by_contra hno
    have := hsq hp (Nat.not_even_iff_odd.1 hno)
    omega
  · by_contra hC
    rcases Nat.eq_zero_or_pos (h' C) with h0 | h0
    · rw [h7 C h0] at hC
      exact hC (by decide)
    · have := hodd hp hne _ (Nat.not_even_iff_odd.1 hC)
      exact (h8 C h0).2 (by rw [Subsingleton.elim (c (n' C)) 0, map_zero])
  · intro hCn
    have h9 := (h8 C hC).2
    rw [hCn] at h9
    have h10 : c n = Cech.groupMap (continuous_subtype_val :
        Continuous (Subtype.val : fixedSub G X → X)) n a := by
      rw [← hα, ← toCech_borelGroupMap]
      exact dehomogenize_of_apply_self W hG hFt n β
    rwa [h10] at h9

end Main

section Statement

variable {p : ℕ} [Fact p.Prime]

/-- **The generating degree**: if `Y ∼_p Pʰ(n)` with `h, n ≥ 1`, then `Ȟⁿ(Y; ℤ_p)` has rank
one. -/
theorem finrank_cohomologyGroup_eq_one {Y : Type u} [TopologicalSpace Y] {h n : ℕ}
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) Y h n) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) Y n) = 1 := by
  obtain ⟨a, ha⟩ := hP
  replace ha := ha.bijective
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h1 := @ha.1 (Pi.single ⟨1, by omega⟩ 1) 0 (by
      refine (Finset.sum_eq_zero fun j _ => ?_).trans
        (Finset.sum_eq_zero fun j _ => zero_smul (ZMod p) _).symm
      by_cases hj : j = ⟨1, by omega⟩
      · rw [hj, pow_one, map_zero, smul_zero]
      · rw [Pi.single_eq_of_ne hj, zero_smul])
    have h2 := congrFun h1 ⟨1, by omega⟩
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  refine (finrank_eq_one_iff_of_ne_zero' a ha0).2 fun y => ?_
  obtain ⟨c, hc⟩ := ha.2 (DirectSum.of (Cech.CohomologyGroup (ZMod p) Y) n y)
  refine ⟨c ⟨1, by omega⟩, DirectSum.of_injective n ?_⟩
  have h2 := degreePart_sum_pow (R := ZMod p) a hn c 1
  rw [one_mul, dite_eq_left (show 1 < h + 1 by omega), pow_one] at h2
  exact ((DirectSum.lof (ZMod p) ℕ (Cech.CohomologyGroup (ZMod p) Y) n).map_smul _ _).trans
    (h2.symm.trans ((congrArg _ hc).trans (degreePart_of_same (R := ZMod p) n y)))

/-- A linear map between spaces of rank one is bijective if it has a nonzero value. -/
theorem bijective_of_finrank_one {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (hV : Module.finrank k V = 1) (hW : Module.finrank k W = 1)
    (f : V →ₗ[k] W) {v : V} (hv : f v ≠ 0) : Function.Bijective f := by
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  constructor
  · refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv0).1 hV x
    rw [map_smul] at hx
    rw [(smul_eq_zero.1 hx).resolve_right hv, zero_smul]
  · intro y
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).1 hW y
    exact ⟨c • v, map_smul f c v⟩

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **Fixed sets on cohomology projective spaces** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.3.1, p. 378). Let `p` be a prime, let `G` have order `p` and
act on the finitistic space `X ∼_p Pʰ(n)`, `n ≥ 1`. Then the fixed set `F` is empty, or `F` has at
most `p` components, they are open, and there are numbers `h_C`, `n_C ≤ n` for the components
`C` with `C ∼_p P^{h_C}(n_C)` and `h + 1 = ∑ (h_C + 1)`. If `p` is odd and `h ≥ 2`, then `n` is
even; if `p` is odd and `n` is even, then all `n_C` are even. If
`n_C = n` and `h_C ≥ 1`, then the restriction `Ȟⁿ(X; ℤ_p) → Ȟⁿ(C; ℤ_p)` is an
isomorphism. -/
theorem exists_fixed_projective_components (hG : Nat.card G = p) (hX : Cech.Finitistic X)
    {h n : ℕ} (hn : 1 ≤ n) (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n) :
    MulAction.fixedPoints G X = ∅ ∨
      Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G X)) ≤ p ∧
      (∀ C : ConnectedComponents (MulAction.fixedPoints G X), IsClopen (Cech.componentSet C)) ∧
      ∃ h' n' : ConnectedComponents (MulAction.fixedPoints G X) → ℕ,
        (∀ C, Cech.IsCohomologyProjectiveSpace (ZMod p) (Cech.componentSet C) (h' C) (n' C)) ∧
        ∑ᶠ C, (h' C + 1) = h + 1 ∧ (∀ C, n' C ≤ n) ∧
        (p ≠ 2 → 2 ≤ h → Even n) ∧ (p ≠ 2 → Even n → ∀ C, Even (n' C)) ∧
        (∀ C, 1 ≤ h' C → 1 ≤ n' C) ∧
        ∀ C, 1 ≤ h' C → n' C = n → Function.Bijective (Cech.groupMap (R := ZMod p)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : MulAction.fixedPoints G X → X) ∘
              (Subtype.val : Cech.componentSet C → MulAction.fixedPoints G X))) n) := by
  rcases Set.eq_empty_or_nonempty (MulAction.fixedPoints G X) with hF | hF
  · exact Or.inl hF
  obtain ⟨a, ha, h1, h2, h3, h', n', h4, h5, h6, h7, h7', h8⟩ :=
    exists_fixedSub_projective_components p hG hX hn hP hF
  refine Or.inr ⟨h1, h2, h3, h', n', h4, h6, h5, h7, h7', fun C hC => (h8 C hC).1,
    fun C hC hCn => ?_⟩
  have hh : 1 ≤ h := by
    have hle : h' C + 1 ≤ h + 1 := by
      have h1' : Finite (ConnectedComponents (MulAction.fixedPoints G X)) := h1
      have := Fintype.ofFinite (ConnectedComponents (MulAction.fixedPoints G X))
      have h6' : ∑ᶠ C : ConnectedComponents (MulAction.fixedPoints G X), (h' C + 1) = h + 1 := h6
      rw [← h6', finsum_eq_sum_of_fintype]
      exact Finset.single_le_sum (f := fun C => h' C + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ C)
    omega
  refine bijective_of_finrank_one (finrank_cohomologyGroup_eq_one hP hh hn)
    (finrank_cohomologyGroup_eq_one (hCn ▸ h4 C) hC hn) _ (v := a) ?_
  rw [Cech.groupMap_comp continuous_subtype_val continuous_subtype_val]
  exact (h8 C hC).2 hCn

end Statement

end TopComb.CechBorel
