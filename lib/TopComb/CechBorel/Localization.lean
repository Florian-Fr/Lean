module

public import TopComb.CechBorel.Excision
public import TopComb.CechBorel.Lifts

@[expose] public section

/-!
# The restriction to the fixed set in Čech–Borel cohomology

Let `G` be a group of prime order `p` that acts on a finitistic paracompact Hausdorff space `X`
with fixed set `F`, and let `A` be a closed invariant set (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.1.5, p. 374).

* `CechBorel.bijective_toFixed`: if `Ȟⁱ(X, A; ℤ_p) = 0` for `i > m`, the restriction
  `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ_G(F, A ∩ F; ℤ_p)` is an isomorphism for `n > m`.
* `CechBorel.injective_toFixed`: if `(X, A)` is totally nonhomologous to zero, the restriction is
  injective in all degrees.

By excision the restriction is that to `(A ∪ F, A)`. The classes of `Ȟ_G^*(X, A ∪ F; ℤ_p)` are
annihilated by a power of `t ∈ H²(BG; ℤ_p)`, whereas the product with `t` is bijective on
`Ȟ_G^*(X, A; ℤ_p)` in degrees above `m`, injective in all degrees if `(X, A)` is totally
nonhomologous to zero, and injective on `Ȟ_G^*(F, A ∩ F; ℤ_p)`.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Restrict

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {R : Type v}
  [CommRing R] {M : ModuleCat.{max u v} R} {ρ : Representation R G M} {A B A' B' A'' B'' : Set X}

/-- **Restrictions compose**, on elements. -/
theorem cohomologyInRestrict_restrict (hA : A' ⊆ A) (hB : B' ⊆ B) (hA' : A'' ⊆ A')
    (hB' : B'' ⊆ B') (n : ℕ) (x : cohomologyIn A B ρ n) :
    (cohomologyInRestrict ρ n hA' hB').hom ((cohomologyInRestrict ρ n hA hB).hom x) =
      (cohomologyInRestrict ρ n (hA'.trans hA) (hB'.trans hB)).hom x := by
  rw [← cohomologyInMap_eq_restrict, ← cohomologyInMap_eq_restrict, ← cohomologyInMap_eq_restrict]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp
    (α := MonoidHom.id G) (β := MonoidHom.id G) (f := (id : X → X)) (f' := (id : X → X))
    continuous_id (fun _ _ => rfl) continuous_id (fun _ _ => rfl) continuous_id (fun _ _ => rfl)
    hA' hB' hA hB (hA'.trans hA) (hB'.trans hB) (CoeffHom.id ρ) (CoeffHom.id ρ) n)) x).symm

/-- **Restrictions are linear over `H^*(BG)`.** -/
theorem cohomologyInRestrict_act (hA : A' ⊆ A) (hB : B' ⊆ B) {q r n : ℕ} (h : q + r = n)
    (a : classifyingCohomology.{u} G R q) (x : cohomologyIn A B ρ r) :
    (cohomologyInRestrict ρ n hA hB).hom (act A B ρ h a x) =
      act A' B' ρ h a ((cohomologyInRestrict ρ r hA hB).hom x) := by
  rw [← cohomologyInMap_eq_restrict, ← cohomologyInMap_eq_restrict]
  exact cohomologyInMap_act continuous_id (fun _ _ => rfl) hA hB (CoeffHom.id ρ) h a x

end Restrict

section Prime

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [MulAction G X] (A : Set X)

section Power

variable (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)

/-- **The powers `tᵏ ∈ H^{2k}(BG; ℤ_p)`.** -/
def tPow : ∀ k : ℕ, HBG.{u} p G (2 * k)
  | 0 => classifyingOne.{u} G (ZMod p)
  | k + 1 => classifyingCup G (ZMod p) (Nat.add_comm 2 (2 * k)) (tTwo p hG g hg) (tPow k)

variable {p} {M : ModuleCat.{u} (ZMod p)} {ρ : Representation (ZMod p) G M} {A B : Set X}

/-- If the product with `t` has a property that passes to composites in the degrees `≥ n`, so has
the product with `tᵏ` in degree `n`. -/
theorem act_tPow_induction (P : ∀ {i j : ℕ}, (cohomologyIn A B ρ i → cohomologyIn A B ρ j) → Prop)
    (hid : ∀ i, P (id : cohomologyIn A B ρ i → cohomologyIn A B ρ i))
    (hcomp : ∀ {i j k : ℕ} (f : cohomologyIn A B ρ i → cohomologyIn A B ρ j)
      (f' : cohomologyIn A B ρ j → cohomologyIn A B ρ k), P f → P f' → P (f' ∘ f)) {n : ℕ}
    (ht : ∀ j ≥ n, P (act A B ρ (Nat.add_comm 2 j) (tTwo p hG g hg))) (k : ℕ) {s : ℕ}
    (h : 2 * k + n = s) : P (act A B ρ h (tPow p hG g hg k)) := by
  induction k generalizing s with
  | zero =>
    obtain rfl : n = s := by omega
    exact (congrArg P (funext fun x => (one_act x).symm)).mp (hid n)
  | succ k ih =>
    obtain rfl : 2 * k + n + 2 = s := by omega
    refine (congrArg P (funext fun x => ?_)).mp
      (hcomp _ _ (ih rfl) (ht (2 * k + n) (Nat.le_add_left _ _)))
    exact act_act rfl _ (Nat.add_comm 2 (2 * k)) _ (tTwo p hG g hg) (tPow p hG g hg k) x

end Power

variable [ContinuousConstSMul G X] [T2Space X]

/-- **The restriction to the fixed set** `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ_G(F, A ∩ F; ℤ_p)`, formed in `X`. -/
abbrev toFixed (n : ℕ) : HG p G A n ⟶ cohomologyIn (MulAction.fixedPoints G X)
    (A ∩ MulAction.fixedPoints G X) (trivialCoeff G (Fp.{u} p)) n :=
  cohomologyInRestrict _ n (Set.subset_univ _) Set.inter_subset_left

variable (G X) in
/-- The fixed set as an invariant subspace. -/
def fixedSub : SubMulAction G X :=
  ⟨MulAction.fixedPoints G X, fun g _ hx => (hx g).symm ▸ hx⟩

omit [TopologicalSpace X] [ContinuousConstSMul G X] [T2Space X] in
theorem fixedSub_smul (g : G) (x : fixedSub G X) : g • x = x :=
  Subtype.ext (x.2 g)

/-- **The groups of the fixed set formed in `X`** are those of the space `F` with the trivial
action. -/
def fixedIso [Finite G] (n : ℕ) : cohomologyIn (MulAction.fixedPoints G X)
    (A ∩ MulAction.fixedPoints G X) (trivialCoeff G (Fp.{u} p)) n ≅
      HG p G (Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X) : Set (fixedSub G X)) n :=
  @asIso _ _ _ _ (cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G)
      (f := Subtype.val) continuous_subtype_val (fun _ _ => rfl) (A := Set.univ)
      (A' := MulAction.fixedPoints G X) (fun a _ => a.2) subset_rfl (CoeffHom.id _) n)
    (isIso_restrictSubspace (fixedSub G X) TauCeti.isClosed_fixedPoints_of_continuousConstSMul
      (A ∩ MulAction.fixedPoints G X) Set.inter_subset_right (trivialCoeff G (Fp.{u} p)) n)

variable (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)

/-- **The product with `t` is injective on the fixed set.** -/
theorem injective_t_fixed (n : ℕ) : Function.Injective (act (MulAction.fixedPoints G X)
    (A ∩ MulAction.fixedPoints G X) (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 2 n)
      (tTwo p hG g hg)) := by
  have := finite_of_card hG
  have hX := fixedSub_smul (G := G) (X := X)
  have h := injective_t_of_totallyNonhomologous p
    (Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X) : Set (fixedSub G X)) hG (fun g => by
      rintro _ ⟨x, hx, rfl⟩
      change g • x ∈ _
      rwa [hX g x]) g hg (fun n x => ⟨_, toCech_fromBase hX n x⟩) n
  refine Function.Injective.of_comp (f := (fixedIso p A (n + 2)).hom.hom) ?_
  refine (congrArg Function.Injective (funext fun x => ?_)).mp
    (h.comp (fixedIso p A n).toLinearEquiv.injective)
  exact (cohomologyInMap_act (X := fixedSub G X) (Y := X) continuous_subtype_val (fun _ _ => rfl)
    (A := Set.univ) (A' := MulAction.fixedPoints G X) (fun a _ => a.2) subset_rfl (CoeffHom.id _)
    (Nat.add_comm 2 n) (tTwo p hG g hg) x).symm

variable [ParacompactSpace X] (hX : Finitistic X) (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)

include hG hX in
/-- **Classes of `Ȟ_G^*(X, A ∪ F; ℤ_p)` are annihilated by a power of `t`.** -/
theorem exists_tPow_act_eq_zero (hA' : ∀ g : G, g • A ⊆ A) (n : ℕ)
    (x : HG p G (A ∪ MulAction.fixedPoints G X) n) : ∃ k, ∀ s (h : 2 * k + n = s),
      act Set.univ (A ∪ MulAction.fixedPoints G X) (trivialCoeff G (Fp.{u} p)) h
        (tPow p hG g hg k) x = 0 :=
  have := finite_of_card hG
  let ⟨N, hN⟩ := exists_forall_subsingleton_of_free hX _ (smul_union_fixedPoints_subset hA')
    (eq_one_of_notMem_fixedPoints hG A) (Fp.{u} p) n x
  ⟨N, fun s h => hN (2 * N) (by omega) s h _⟩

include hG hX hA hA' g hg in
/-- **The restriction to the fixed set is injective** where the products with `t` are. -/
theorem injective_toFixed_of_injective (n : ℕ) (ht : ∀ j ≥ n, Function.Injective
    (act Set.univ A (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 2 j) (tTwo p hG g hg))) :
    Function.Injective (toFixed (G := G) p A n).hom := by
  have := finite_of_card hG
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h₁ := (bijective_restrict_excision hA hA'
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
    (fun g => by simpa using smul_union_fixedPoints_subset (A := (∅ : Set X)) (fun g => by simp) g)
    (trivialCoeff G (Fp.{u} p)) n).1 (((cohomologyInRestrict_restrict (Set.subset_univ _)
      (subset_refl A) _ _ n x).trans hx).trans (map_zero _).symm)
  obtain ⟨z, rfl⟩ := (exact_restrict_restrict (trivialCoeff G (Fp.{u} p)) (Set.subset_univ _)
    Set.subset_union_left (smul_union_fixedPoints_subset hA') n x).1 h₁
  obtain ⟨k, hk⟩ := exists_tPow_act_eq_zero p hG A g hg hX hA' n z
  refine act_tPow_induction hG g hg (fun f => Function.Injective f)
    (fun _ => Function.injective_id) (fun _ _ hf hf' => hf'.comp hf) ht k rfl ?_
  rw [map_zero, ← cohomologyInRestrict_act, hk _ rfl, map_zero]

include hG hX hA hA' in
/-- **Theorem VII.1.5, injectivity** (Bredon, *Introduction to Compact Transformation Groups*,
p. 374): if `(X, A)` is totally nonhomologous to zero, the restriction to the fixed set is
injective in all degrees. -/
theorem injective_toFixed (hT : TotallyNonhomologous (G := G) p A) (n : ℕ) :
    Function.Injective (toFixed (G := G) p A n).hom := by
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact injective_toFixed_of_injective p hG A g hg hX hA hA' n fun j _ =>
    injective_t_of_totallyNonhomologous p A hG hA' g hg hT j

include hG in
/-- **Theorem VII.1.5** (Bredon, *Introduction to Compact Transformation Groups*, p. 374): for a
finitistic `G`-space `X`, `G` of prime order `p`, and a closed invariant `A ⊆ X` with
`Ȟⁱ(X, A; ℤ_p) = 0` for `i > m`, the restriction `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ_G(F, A ∩ F; ℤ_p)` to the
fixed set is an isomorphism for `n > m`. -/
theorem bijective_toFixed (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) (m : ℕ)
    (hm : ∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i))
    (hX : Finitistic X) (n : ℕ) (hn : m < n) :
    Function.Bijective (toFixed (G := G) p A n).hom := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have ht := fun j (hj : j ≥ n) => bijective_t_of_large p hG g hg A hA' m hm j (hn.trans_le hj)
  refine ⟨injective_toFixed_of_injective p hG A g hg hX hA hA' n fun j hj => (ht j hj).1,
    fun y => ?_⟩
  let ρ := trivialCoeff G (Fp.{u} p)
  have hB := smul_union_fixedPoints_subset hA'
  obtain ⟨y, rfl⟩ := (bijective_restrict_excision hA hA'
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
    (fun g => by simpa using smul_union_fixedPoints_subset (A := (∅ : Set X)) (fun g => by simp) g)
    ρ n).2 y
  obtain ⟨k, hk⟩ := exists_tPow_act_eq_zero p hG A g hg hX hA' (n + 1)
    ((cohomologyInConnecting ρ (Set.subset_univ _) Set.subset_union_left hB n).hom y)
  obtain ⟨x, hx⟩ := (exact_restrict_connecting ρ (Set.subset_univ _) Set.subset_union_left hB
    (2 * k + n) (act _ _ ρ rfl (tPow p hG g hg k) y)).1 (by
      rw [connecting_act, hk, smul_zero])
  obtain ⟨x, rfl⟩ := (act_tPow_induction hG g hg (fun f => Function.Surjective f)
    (fun _ => Function.surjective_id) (fun _ _ hf hf' => hf'.comp hf) (fun j hj => (ht j hj).2) k
      rfl) x
  refine ⟨x, act_tPow_induction hG g hg (fun f => Function.Injective f)
    (fun _ => Function.injective_id) (fun _ _ hf hf' => hf'.comp hf)
    (fun j _ => injective_t_fixed p hG A g hg j) k rfl ?_⟩
  rw [← cohomologyInRestrict_act, ← cohomologyInRestrict_act, ← hx]
  exact (cohomologyInRestrict_restrict (Set.subset_univ _) (subset_refl A) _ _ _ _).symm

end Prime

end TopComb.CechBorel
