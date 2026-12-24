module

public import TopComb.CechBorel.Localization

/-!
# Lifting the classes of lowest degree to Čech–Borel cohomology

Let `G` be a group of prime order `p` that acts on `X`, and let `A ⊆ X` be invariant.

* `TopComb.CechBorel.subsingleton_coefficients`: if `Ȟⁿ_G(X, A; ℤ_p) = 0`, then
  `Ȟⁿ_G(X, A; M) = 0` for every finite-dimensional representation `M` of `G` over `ℤ_p`, because
  `M` has a filtration with quotients `ℤ_p`.
* `TopComb.CechBorel.surjective_toCech_of_lowest`: if `Ȟⁱ(X, A; ℤ_p) = 0` for `i < n` and
  `Ȟⁿ(X, A; ℤ_p)` has rank at most one, then the restriction to the fibre
  `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ(X, A; ℤ_p)` is onto.

This is the statement that the generator is a permanent cocycle in the proof of Theorem VII.3.1 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 379.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith
open scoped Pointwise

universe u

namespace TopComb.CechBorel

section Coefficients

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

/-- **A nonzero representation of a group of order `p` over `ℤ_p` has a nonzero invariant
vector.** -/
theorem exists_invariant_ne_zero (hG : Nat.card G = p) {M : Type u} [AddCommGroup M]
    [Module (ZMod p) M] [FiniteDimensional (ZMod p) M] [Nontrivial M]
    (ρ : Representation (ZMod p) G M) : ∃ v : M, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let _ : MulAction G M :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g h v => by change ρ (g * h) v = ρ g (ρ h v); rw [map_mul]; rfl }
  have hfin : Finite M := Module.finite_of_finite (ZMod p)
  have hdvd : p ∣ Nat.card M := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := M), Nat.card_zmod]
    exact dvd_pow_self p Module.finrank_pos.ne'
  have hp : IsPGroup p G := IsPGroup.of_card (n := 1) (by rw [hG, pow_one])
  obtain ⟨v, hv, hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hdvd
    (a := (0 : M)) (fun g => map_zero (ρ g))
  exact ⟨v, hne.symm, fun g => hv g⟩

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X}

/-- **Vanishing for all coefficients**: if `Ȟⁿ_G(X, A; ℤ_p) = 0`, then `Ȟⁿ_G(X, A; M) = 0` for
every finite-dimensional representation `M` of the group `G` of order `p`. -/
theorem subsingleton_coefficients (hG : Nat.card G = p) (hA : ∀ g : G, g • A ⊆ A) (n : ℕ)
    (h : Subsingleton (HG p G A n)) (d : ℕ) :
    ∀ (M : ModuleCat.{u} (ZMod p)) (ρ : Representation (ZMod p) G M)
      [FiniteDimensional (ZMod p) M], Module.finrank (ZMod p) M = d →
        Subsingleton (cohomology (G := G) A ρ n) := by
  induction d with
  | zero =>
    intro M ρ _ hd
    have hM : Subsingleton M := Module.finrank_zero_iff.1 hd
    have hex : CoeffExact (CoeffHom.id ρ) (CoeffHom.id ρ) :=
      { injective := Function.injective_id
        exact := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => Subsingleton.elim _ _⟩
        surjective := Function.surjective_id }
    have e : ∀ x, (coeffCohomologyMap Set.univ A (CoeffHom.id ρ) n).hom x = x := fun x => by
      rw [← cohomologyInMap_eq_coeffCohomologyMap, cohomologyInMap_id]
      rfl
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have h1 := (exact_coeff_coeff (A := Set.univ) (B := A) hex
      (fun _ => Set.subset_univ _) hA n).apply_apply_eq_zero x
    rwa [e, e] at h1
  | succ d ih =>
    intro M ρ _ hd
    have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
    obtain ⟨v, hv, hρ⟩ := exists_invariant_ne_zero hG ρ
    let L : Submodule (ZMod p) M := Submodule.span (ZMod p) {v}
    have hL : ∀ g, L ≤ L.comap (ρ g) := fun g => Submodule.span_le.2 (by
      intro w hw
      rw [Set.mem_singleton_iff.1 hw]
      change ρ g v ∈ L
      rw [hρ g]
      exact Submodule.mem_span_singleton_self v)
    let M' : ModuleCat.{u} (ZMod p) := ModuleCat.of (ZMod p) (M ⧸ L)
    let ρ' : Representation (ZMod p) G M' := ρ.quotient L hL
    let i : CoeffHom (MonoidHom.id G) (trivialCoeff G (Fp.{u} p)) ρ :=
      ⟨(LinearMap.toSpanSingleton (ZMod p) M v) ∘ₗ ULift.moduleEquiv.toLinearMap, fun g a => by
        change a.down • v = ρ g (a.down • v)
        rw [map_smul, hρ]⟩
    let q : CoeffHom (MonoidHom.id G) ρ ρ' := ⟨L.mkQ, fun _ _ => rfl⟩
    have hex : CoeffExact i q :=
      { injective := by
          intro a b hab
          exact ULift.down_injective (smul_left_injective (ZMod p) hv hab)
        exact := by
          intro x
          change L.mkQ x = 0 ↔ _
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
          exact ⟨fun ⟨a, ha⟩ => ⟨⟨a⟩, ha⟩, fun ⟨a, ha⟩ => ⟨a.down, ha⟩⟩
        surjective := L.mkQ_surjective }
    have hd' : Module.finrank (ZMod p) M' = d := by
      have h1 := Submodule.finrank_quotient_add_finrank L
      rw [finrank_span_singleton hv, hd] at h1
      exact Nat.succ_injective h1
    have hfin : FiniteDimensional (ZMod p) M' := inferInstanceAs (FiniteDimensional _ (M ⧸ L))
    have := ih M' ρ' hd'
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := (exact_coeff_coeff (A := Set.univ) (B := A) hex
      (fun _ => Set.subset_univ _) hA n x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

variable [T2Space X] [ContinuousConstSMul G X]

/-- **Vanishing below the first degree of the fibre**: if `Ȟⁱ(X, A; ℤ_p) = 0` for `i ≤ n`, then
`Ȟⁿ_G(X, A; ℤ_p) = 0`. -/
theorem subsingleton_HG_of_forall_le (hG : Nat.card G = p) (hA : ∀ g : G, g • A ⊆ A) (n : ℕ)
    (h : ∀ i ≤ n, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)) :
    Subsingleton (HG p G A n) := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  induction n with
  | zero =>
    have := h 0 le_rfl
    exact (injective_toCech_zero p A hA).subsingleton
  | succ n ih =>
    have := h (n + 1) le_rfl
    have h1 := subsingleton_coefficients hG hA n (ih fun i hi => h i (hi.trans n.le_succ)) _ _
      (sumKernel.{u} p G) rfl
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := (exact_fromKernel_toCech p A hA hg n x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

/-- **The classes of the lowest degree lift** (Bredon, *Introduction to Compact Transformation
Groups*, p. 379): if `Ȟⁱ(X, A; ℤ_p) = 0` for `i < n` and `Ȟⁿ(X, A; ℤ_p)` has rank at most one,
then `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ(X, A; ℤ_p)` is onto. -/
theorem surjective_toCech_of_lowest (hG : Nat.card G = p) (hA : ∀ g : G, g • A ⊆ A) (n : ℕ)
    (h : ∀ i < n, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i))
    (h1 : Module.finrank (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) n) = 1) :
    Function.Surjective (toCech (G := G) A (Fp.{u} p) n).hom := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  by_contra hns
  have h0 : ∀ x, (toCech (G := G) A (Fp.{u} p) n).hom x = 0 := by
    intro x
    by_contra hx
    refine hns fun y => ?_
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hx).1 h1 y
    exact ⟨c • x, by rw [map_smul, hc]⟩
  have hE : Subsingleton (HG p G A n) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    cases n with
    | zero => exact injective_toCech_zero p A hA ((h0 x).trans (map_zero _).symm)
    | succ n =>
      have h2 := subsingleton_coefficients hG hA n (subsingleton_HG_of_forall_le hG hA n
        fun i hi => h i (Nat.lt_succ_of_le hi)) _ _ (sumKernel.{u} p G) rfl
      obtain ⟨y, rfl⟩ := (exact_fromKernel_toCech p A hA hg n x).1 (h0 x)
      rw [Subsingleton.elim y 0, map_zero]
  have hfin : FiniteDimensional (ZMod p) (ModuleCat.of.{u} (ZMod p) (G → Fp.{u} p)) := by
    have := Fintype.ofFinite G
    exact inferInstanceAs (FiniteDimensional (ZMod p) (G → Fp.{u} p))
  have h3 := subsingleton_coefficients hG hA n hE _ _ (coinduced G (Fp.{u} p)) rfl
  have h4 : Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) n) :=
    (shapiroIso A hA (Fp.{u} p) n).toLinearEquiv.symm.toEquiv.subsingleton
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

end Coefficients

end TopComb.CechBorel
