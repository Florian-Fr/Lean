module

public import TopComb.CechBorel.DualitySocle

/-!
# Duality in the fixed point set

The setting is that of `TopComb.CechBorel.DualitySocle`: `(X, A)` is a Poincaré duality pair over
`ℤ_p` of formal dimension `n` with an action of a group `G` of prime order `p`, the space `X` is
totally nonhomologous to zero, `Y` is a space with the trivial action, and `f : (Y, B) → (X, A)`
induces isomorphisms in the Čech–Borel cohomology of the pairs and of the spaces in the degrees
greater than `n`.

* `CechBorel.socle_eq_zero_of_ne`, `CechBorel.socle_eq_smul`: two socle classes of an open and
  closed connected `C ⊆ Y` that are not zero have the same degree and are proportional;
* `CechBorel.even_sub_of_socle`: for `p ≠ 2` this degree `r` satisfies `n − r ≡ 0 (mod 2)`;
* `CechBorel.exists_product_ne_zero`: a class of `Ȟ^*(C; ℤ_p)` that is not zero has a product with a
  class of `Ȟ^*(C, B ∩ C; ℤ_p)` that is not zero;
* `CechBorel.surjective_relMap_top`: the map `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ(Y, B; ℤ_p)` is onto.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {A : Set X} {B : Set Y} [T2Space Y]
  (hY : ∀ (g : G) (y : Y), g • y = y) (hG : Nat.card G = p) [ContinuousConstSMul G X] [T2Space X]
  {n : ℕ} {f : Y → X} (hf : Continuous f) (hfe : ∀ (g : G) y, f (g • y) = g • f y)
  (hAB : B ⊆ f ⁻¹' A) (hP : IsPoincareDualityPair (ZMod p) X A n) (hA : ∀ g : G, g • A ⊆ A)
  (hT : TotallyNonhomologous (G := G) p (∅ : Set X))
  (hJ : ∀ m > n, Function.Bijective (pairPull (p := p) hf hfe hAB m))
  (hJ' : ∀ m > n, Function.Bijective
    (pairPull (p := p) (A := ∅) hf hfe (Set.empty_subset _ : (∅ : Set Y) ⊆ _) m))

section Socle

variable [ParacompactSpace Y] (hB : IsClosed B) {C : Set Y} (hC : IsClopen C) [ConnectedSpace C]

include hY hG hP hA hT hJ hB hC in
/-- **Two socle classes are proportional in the equivariant cohomology.** -/
theorem exists_smul_of_socle (W : ClassifyingGenerators.{u} p G) {q r m : ℕ} (hq : q ≤ n)
    (hr : r ≤ n) (hm : n < m) {b : PairGroup (ZMod p) C (Subtype.val ⁻¹' B) q}
    {o : PairGroup (ZMod p) C (Subtype.val ⁻¹' B) r} (hb : IsSocle b) (ho : IsSocle o)
    (ho0 : o ≠ 0) : ∃ γ : ZMod p,
      wAct W m q ((fromBase (G := G) p B hY q).hom (extendZero hB hC q b)) =
        γ • wAct W m r ((fromBase (G := G) p B hY r).hom (extendZero hB hC r o)) := by
  choose l hl using fun i => exists_section (totallyNonhomologous_pair hG hP hA hT i)
  obtain ⟨z, hz⟩ := (hJ m hm).2
    (wAct W m q ((fromBase (G := G) p B hY q).hom (extendZero hB hC q b)))
  obtain ⟨z', hz'⟩ := (hJ m hm).2
    (wAct W m r ((fromBase (G := G) p B hY r).hom (extendZero hB hC r o)))
  have hne : coord W hG hA l hl n m z' ≠ 0 := fun h => by
    have h₁ := eq_zero_of_coord_eq_zero W hG hA hP hT hf hfe hAB hJ l hl hm (fun h => by
      obtain ⟨κ, hκ⟩ := exists_eigenvalue hY W hB hC hG h
      exact ⟨κ, hz' ▸ hκ (by omega) o ho⟩) h
    rw [h₁, map_zero] at hz'
    refine ho0 (injective_extendZero hB hC r (injective_wAct_fromBase hY hG W
      (by omega : r ≤ m) ?_))
    simp only [map_zero]
    exact hz'.symm
  obtain ⟨γ, hγ⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hP.finrank_top
    (coord W hG hA l hl n m z)
  refine ⟨γ, sub_eq_zero.1 ?_⟩
  have h₀ : z - γ • z' = 0 :=
    eq_zero_of_coord_eq_zero W hG hA hP hT hf hfe hAB hJ l hl hm (fun h => by
      obtain ⟨κ, hκ⟩ := exists_eigenvalue hY W hB hC hG h
      refine ⟨κ, ?_⟩
      have h₁ := hκ (by omega : q ≤ m) b hb
      have h₂ := hκ (by omega : r ≤ m) o ho
      rw [← hz] at h₁
      rw [← hz'] at h₂
      rw [map_sub, map_smul, map_sub, map_smul, h₁, h₂, map_sub, map_smul, smul_sub,
        smul_comm γ κ]) (by rw [map_sub, map_smul, hγ, sub_self])
  rw [← hz, ← hz', ← map_smul, ← map_sub, h₀, map_zero]

include hY hG hf hfe hAB hP hA hT hJ hB hC in
/-- **Socle classes that are not zero have the same degree.** -/
theorem socle_eq_zero_of_ne {q r : ℕ} (hq : q ≤ n) (hr : r ≤ n) (hqr : q ≠ r)
    {b : PairGroup (ZMod p) C (Subtype.val ⁻¹' B) q}
    {o : PairGroup (ZMod p) C (Subtype.val ⁻¹' B) r} (hb : IsSocle b) (ho : IsSocle o)
    (ho0 : o ≠ 0) : b = 0 := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨γ, hγ⟩ := exists_smul_of_socle hY hG hf hfe hAB hP hA hT hJ hB hC W hq hr
    (Nat.lt_succ_self n) hb ho ho0
  rw [← map_smul, ← map_smul] at hγ
  exact injective_extendZero hB hC q ((eq_zero_of_wAct_fromBase hY hG W (by omega) (by omega) hqr
    hγ).trans (map_zero _).symm)

include hY hG hf hfe hAB hP hA hT hJ hB hC in
/-- **Socle classes of the same degree are proportional.** -/
theorem socle_eq_smul {r : ℕ} (hr : r ≤ n) {b o : PairGroup (ZMod p) C (Subtype.val ⁻¹' B) r}
    (hb : IsSocle b) (ho : IsSocle o) (ho0 : o ≠ 0) : ∃ γ : ZMod p, b = γ • o := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨γ, hγ⟩ := exists_smul_of_socle hY hG hf hfe hAB hP hA hT hJ hB hC W hr hr
    (Nat.lt_succ_self n) hb ho ho0
  refine ⟨γ, injective_extendZero hB hC r (injective_wAct_fromBase hY hG W
    (by omega : r ≤ n + 1) ?_)⟩
  simp only [map_smul]
  exact hγ

include hY hG hf hfe hAB hP hA hT hJ hB hC in
/-- **The parity of the degree of a socle class**: for `p ≠ 2` it is congruent to the formal
dimension modulo two. -/
theorem even_sub_of_socle (hp : p ≠ 2) {r : ℕ} (hr : r ≤ n)
    {o : PairGroup (ZMod p) C (Subtype.val ⁻¹' B) r} (ho : IsSocle o) (ho0 : o ≠ 0) :
    Even (n - r) := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  choose l hl using fun i => exists_section (totallyNonhomologous_pair hG hP hA hT i)
  let m := r + 2 * (n + 1)
  obtain ⟨z, hz⟩ := (hJ m (by omega)).2
    (wAct W m r ((fromBase (G := G) p B hY r).hom (extendZero hB hC r o)))
  have hs : wSign p 1 (m - r) = 1 := wSign_eq_one (.inr (.inr ⟨n + 1, by omega⟩))
  have hz' : pairPull hf hfe hAB (1 + m)
      (act Set.univ A (trivialCoeff G (Fp.{u} p)) rfl (W.w 1) z) =
        wAct W (1 + m) r ((fromBase (G := G) p B hY r).hom (extendZero hB hC r o)) := by
    rw [pairPull_act, hz, act_wAct W _ (by omega), hs, one_smul]
  have h₁ : coord W hG hA l hl n (1 + m)
      (act Set.univ A (trivialCoeff G (Fp.{u} p)) rfl (W.w 1) z) ≠ 0 := fun h => by
    have h₁ := eq_zero_of_coord_eq_zero W hG hA hP hT hf hfe hAB hJ l hl (by omega) (fun h => by
      obtain ⟨κ, hκ⟩ := exists_eigenvalue hY W hB hC hG h
      exact ⟨κ, hz' ▸ hκ (by omega) o ho⟩) h
    rw [h₁, map_zero] at hz'
    refine ho0 (injective_extendZero hB hC r (injective_wAct_fromBase hY hG W
      (by omega : r ≤ 1 + m) ?_))
    simp only [map_zero]
    exact hz'.symm
  rw [coord_act W hG hA l hl _ (by omega)] at h₁
  have h₂ : p = 2 ∨ Even 1 ∨ Even (m - n) := by
    by_contra h
    exact h₁ (by rw [wSign, ite_eq_right h, zero_smul])
  have h₃ := (h₂.resolve_left hp).resolve_left Nat.not_even_one
  rw [Nat.even_iff] at h₃ ⊢
  omega

include hY hG hf hfe hAB hP hA hT hJ hJ' hB hC in
omit [ConnectedSpace C] in
/-- **Nondegeneracy in the fixed point set**: a class of `C` that is not zero has a product with a
class of `(C, B ∩ C)` that is not zero. -/
theorem exists_product_ne_zero {q : ℕ} {u : PairGroup (ZMod p) C ∅ q} (hu : u ≠ 0) :
    ∃ (i : ℕ) (v : PairGroup (ZMod p) C (Subtype.val ⁻¹' B) i),
      Cech.pairCup (rfl : q + i = q + i) u v ≠ 0 := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  choose l hl using fun i => exists_section (totallyNonhomologous_pair hG hP hA hT i)
  let u' : PairGroup (ZMod p) Y ∅ q := extendZero isClosed_empty hC q u
  have hu' : u' ≠ 0 := fun h => hu (injective_extendZero isClosed_empty hC q
    (h.trans (map_zero _).symm))
  -- the product in `Y`
  obtain ⟨i, v, hv⟩ : ∃ (i : ℕ) (v : PairGroup (ZMod p) Y B i),
      Cech.pairCup (rfl : q + i = q + i) u' v ≠ 0 := by
    let m := q + (n + 1)
    obtain ⟨z, hz⟩ := (hJ' m (by omega)).2
      (wAct W m q ((fromBase (G := G) p (∅ : Set Y) hY q).hom u'))
    have hz0 : z ≠ 0 := fun h => by
      rw [h, map_zero] at hz
      refine hu' (injective_wAct_fromBase hY hG W (by omega : q ≤ m) ?_)
      simp only [map_zero]
      exact hz.symm
    obtain ⟨j, y, hy⟩ := exists_pairCup_ne_zero W hG hA l hl hP hT hz0
    have hJy : pairPull hf hfe hAB (m + j) (pairCup rfl z y) ≠ 0 := fun h =>
      hy ((hJ _ (by omega)).1 (h.trans (map_zero _).symm))
    rw [pairPull_cup, hz] at hJy
    obtain ⟨x, hx⟩ := exists_sum_fromBase hY hG W (pairPull hf hfe hAB j y)
    by_contra! h
    refine hJy ?_
    rw [← hx, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [pairCup_wAct_left W (by omega) _ rfl, pairCup_wAct_right W
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _ rfl, ← fromBase_pairCup, h, map_zero, map_zero,
      smul_zero, map_zero]
  refine ⟨i, relRestrict C i v, fun h => hv (ext_relRestrict hB hC ?_ ?_)⟩
  · refine (relMap_cup _ _ rfl _ _).trans (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg (fun a => Cech.pairCup rfl a (relRestrict C i v))
      (restrict_extendZero isClosed_empty hC u)).trans h
  · refine (relMap_cup _ _ rfl _ _).trans (Eq.trans ?_ (map_zero _).symm)
    refine (congrArg (fun a => Cech.pairCup rfl a (relRestrict Cᶜ i v))
      (restrict_compl_extendZero isClosed_empty hC u)).trans ?_
    exact LinearMap.map_zero₂ _ _

end Socle

include hY hG hf hfe hP hA hT hJ in
/-- **The top degree**: the map `Ȟⁿ(X, A; ℤ_p) → Ȟⁿ(Y, B; ℤ_p)` is onto for the formal dimension
`n`. -/
theorem surjective_relMap_top : Function.Surjective (relMap (k := ZMod p) hf hAB n) := fun v => by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  choose l hl using fun i => exists_section (totallyNonhomologous_pair hG hP hA hT i)
  have := continuousConstSMul_of_trivial hY
  obtain ⟨z, hz⟩ := (hJ (n + 1) (Nat.lt_succ_self n)).2
    (wAct W (n + 1) n ((fromBase (G := G) p B hY n).hom v))
  have hB' := smul_subset_of_trivial hY B
  have h := congrArg (coord W hG hB' (fun i => (fromBase p B hY i).hom) (toCech_fromBase hY) n
    (n + 1)) hz
  rw [coord_wAct W hG hB' _ _ (Nat.le_succ n), toCech_fromBase] at h
  refine ⟨coord W hG hA l hl n (n + 1) z, Eq.trans ?_ h⟩
  conv_rhs => rw [← sum_wAct_coord W hG hA l hl (n + 1) z]
  rw [map_sum, map_sum, Finset.sum_eq_single n]
  · rw [pairPull_wAct, coord_wAct W hG hB' _ _ (Nat.le_succ n), toCech_pairPull, hl]
  · intro i hi hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [pairPull_wAct, coord_wAct_of_lt W hG hB' _ _ hlt]
    · have := hP.subsingleton i hlt
      rw [Subsingleton.elim (coord W hG hA l hl i (n + 1) z) 0, map_zero, map_zero, map_zero,
        map_zero]
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

include hY hG hf hfe hP hA hJ in
/-- **Finite generation**: the groups `Ȟⁱ(Y, B; ℤ_p)` have finite dimension. -/
theorem finiteDimensional_relative_of_bijective_pull (i : ℕ) :
    FiniteDimensional (ZMod p) (PairGroup (ZMod p) Y B i) := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  have := hP.finite_relative
  have h₁ := (finrank_HG_le p hG A hA (i + n + 1)).1
  have h₂ : FiniteDimensional (ZMod p) (HG p G B (i + n + 1)) :=
    Module.Finite.of_surjective _ (hJ (i + n + 1) (by omega)).2
  exact Module.Finite.of_injective
    (wAct W (i + n + 1) i ∘ₗ (fromBase (G := G) p B hY i).hom)
    (injective_wAct_fromBase hY hG W (by omega))

include hY hG hf hfe hP hJ' in
/-- **Finite generation**: the groups `Ȟⁱ(Y; ℤ_p)` have finite dimension. -/
theorem finiteDimensional_of_bijective_pull (i : ℕ) :
    FiniteDimensional (ZMod p) (PairGroup (ZMod p) Y ∅ i) := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  have := hP.finite
  have h₁ := (finrank_HG_le p hG (∅ : Set X) smul_empty_subset (i + n + 1)).1
  have h₂ : FiniteDimensional (ZMod p) (HG p G (∅ : Set Y) (i + n + 1)) :=
    Module.Finite.of_surjective _ (hJ' (i + n + 1) (by omega)).2
  exact Module.Finite.of_injective
    (wAct W (i + n + 1) i ∘ₗ (fromBase (G := G) p (∅ : Set Y) hY i).hom)
    (injective_wAct_fromBase hY hG W (by omega))

end TopComb.CechBorel
