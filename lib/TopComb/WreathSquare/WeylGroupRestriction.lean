module

public import TopComb.Covering.ClassifyingCW
public import TopComb.InvariantTheory.TranslationNormalizer
public import TopComb.WreathSquare.SylowRestriction

/-!
# Restriction to subgroups, Weyl groups and Sylow subgroups for general coefficients

For a homomorphism `φ : K → G` and an `R`-module `M` let
`coeffRes M φ n : Hⁿ(BG; M) → Hⁿ(BK; M)` be the restriction, where `BG = classifyingSpace G` is the
orbit space of the contractible free `G`-space `EG = universalGSpace G`.

* `homotopic_classifyingSpaceMap_conj`: the map `BG → BG` induced by the conjugation by an element
  of `G` is homotopic to the identity, because any two equivariant maps `EG → EG` are equivariantly
  homotopic (`equivariantHomotopic_universalGSpace`);
* `weylAction M S n`: the action of the Weyl group `N_G(S)/S` on `Hⁿ(BS; M)`, and
  `range_coeffRes_subtype_le`: **the image of the restriction `Hⁿ(BG; M) → Hⁿ(BS; M)` consists of
  invariants of the Weyl group**;
* `coeffRes_injective_of_index_ne_zero`: for coefficients in a field `k`, the restriction to a
  subgroup whose index is not zero in `k` is injective. So the restriction to a Sylow `p`-subgroup
  is injective for the coefficients `𝔽_p` (`coeffRes_sylow_injective`);
* `coeffRes_translations_injective`: for a prime number `p`, the cohomology `H*(𝔖_p; 𝔽_p)` is
  detected by the group of translations of `ℤ/p`;
* `eq_zero_of_coeffRes_perm`: for `n < p²` the cohomology `H*(𝔖_n; 𝔽_p)` is detected by the
  elementary abelian `p`-subgroups.

These are Lemmas 7.22 and 7.23, a remark in Section 7.4.1, the case `m = 1` of Theorem 7.20 (1), and
the case `n < p²` of Theorem 7.21 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück,
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology MulAction
open TopComb.Postnikov (H pull pull_comp pull_id pull_homotopic)

namespace TopComb.GroupRestriction

variable {G K L : Type} [Group G] [Group K] [Group L]

/-! ### Conjugation -/

/-- The `G`-equivariant map `EG → EG`, `x ↦ a⁻¹ • E(k_a)(x)`, for the conjugation
`k_a(g) = a g a⁻¹`. -/
def conjTranslate (a : G) : EquivariantMap G (universalGSpace G) (universalGSpace G) where
  toContinuousMap := ⟨fun x ↦ a⁻¹ • (MulAut.conj a : G →* G).universalGSpaceMap x,
    (continuous_const_smul a⁻¹).comp (ContinuousMap.continuous _)⟩
  map_smul' g x := by
    change a⁻¹ • (MulAut.conj a : G →* G).universalGSpaceMap (g • x) =
      g • a⁻¹ • (MulAut.conj a : G →* G).universalGSpaceMap x
    rw [MonoidHom.universalGSpaceMap_smul, ← mul_smul, ← mul_smul]
    exact congrArg (· • _) (by simp [mul_assoc])

/-- **Conjugation is homotopic to the identity**: the map `BG → BG` induced by `g ↦ a g a⁻¹` is
homotopic to the identity. This is Lemma 7.22 (ii) of arXiv:2004.12350, here for all groups. -/
theorem homotopic_classifyingSpaceMap_conj (a : G) :
    (MulAut.conj a : G →* G).classifyingSpaceMap.Homotopic (.id _) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h := hasEquivariantCharts_classifyingSpaceProj G
  rw [h.eq_classifyingMap (conjTranslate a) (MulAut.conj a : G →* G).classifyingSpaceMap fun x ↦
      (MonoidHom.classifyingSpaceMap_proj _ x).trans (classifyingSpaceProj_smul a⁻¹ _).symm,
    h.eq_classifyingMap ⟨.id _, fun _ _ ↦ rfl⟩ (.id _) fun _ ↦ rfl]
  exact h.homotopic_classifyingMap _ _

/-! ### The restriction -/

section Coefficients

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- **The restriction** `Hⁿ(BG; M) → Hⁿ(BK; M)` along a homomorphism `φ : K → G`, for the
coefficients in an `R`-module `M`. -/
def coeffRes (φ : K →* G) (n : ℕ) : H (classifyingSpace G) M n →ₗ[R] H (classifyingSpace K) M n :=
  (pull φ.classifyingSpaceMap M n).hom

theorem coeffRes_comp (φ : K →* G) (ψ : L →* K) (n : ℕ) (x : H (classifyingSpace G) M n) :
    coeffRes M (φ.comp ψ) n x = coeffRes M ψ n (coeffRes M φ n x) := by
  change pull (φ.comp ψ).classifyingSpaceMap M n x = _
  rw [MonoidHom.classifyingSpaceMap_comp]
  exact pull_comp _ _ M n x

@[simp] theorem coeffRes_id (n : ℕ) (x : H (classifyingSpace G) M n) :
    coeffRes M (.id G) n x = x := by
  change pull (MonoidHom.id G).classifyingSpaceMap M n x = x
  rw [MonoidHom.classifyingSpaceMap_id]
  exact pull_id x

/-- Conjugation by an element of `G` induces the identity of `Hⁿ(BG; M)`. -/
theorem coeffRes_conj (a : G) (n : ℕ) (x : H (classifyingSpace G) M n) :
    coeffRes M (MulAut.conj a : G →* G) n x = x :=
  (ConcreteCategory.congr_hom (pull_homotopic (homotopic_classifyingSpaceMap_conj a) M n) x).trans
    (pull_id x)

/-- Homomorphisms that differ by a conjugation of the target induce the same restriction. -/
theorem coeffRes_eq_of_conj {φ ψ : K →* G} (a : G) (h : ∀ k, ψ k = a * φ k * a⁻¹) (n : ℕ) :
    coeffRes M ψ n = coeffRes M φ n := by
  ext x
  rw [show ψ = (MulAut.conj a : G →* G).comp φ from MonoidHom.ext h, coeffRes_comp, coeffRes_conj]

/-! ### The Weyl group -/

variable (S : Subgroup G)

/-- The action of the normalizer of `S` on `Hⁿ(BS; M)`: an element `a` acts by the map induced by
the automorphism `s ↦ a⁻¹ s a` of `S`. -/
def normalizerRepresentation (n : ℕ) :
    Subgroup.normalizer (S : Set G) →* Module.End R (H (classifyingSpace S) M n) where
  toFun a := coeffRes M (S.normalizerMonoidHom a⁻¹ : S →* S) n
  map_one' := by
    ext x
    rw [inv_one, map_one]
    exact coeffRes_id M n x
  map_mul' a b := by
    ext x
    rw [mul_inv_rev, map_mul]
    exact coeffRes_comp M (S.normalizerMonoidHom b⁻¹ : S →* S) (S.normalizerMonoidHom a⁻¹ : S →* S)
      n x

theorem normalizerRepresentation_apply (a : Subgroup.normalizer (S : Set G)) (n : ℕ)
    (x : H (classifyingSpace S) M n) : normalizerRepresentation M S n a x =
      coeffRes M (S.normalizerMonoidHom a⁻¹ : S →* S) n x := rfl

/-- **The action of the Weyl group** `W_G(S) = N_G(S)/S` on `Hⁿ(BS; M)`. -/
def weylAction (n : ℕ) :
    Subgroup.normalizer (S : Set G) ⧸ S.subgroupOf (Subgroup.normalizer (S : Set G)) →*
      Module.End R (H (classifyingSpace S) M n) :=
  QuotientGroup.lift _ (normalizerRepresentation M S n) fun a ha ↦ by
    ext x
    refine (congrArg (fun φ ↦ coeffRes M φ n x) ?_).trans
      (coeffRes_conj M (⟨a, Subgroup.mem_subgroupOf.1 ha⟩⁻¹ : S) n x)
    exact MonoidHom.ext fun s ↦ Subtype.ext rfl

theorem weylAction_mk (a : Subgroup.normalizer (S : Set G)) (n : ℕ)
    (x : H (classifyingSpace S) M n) : weylAction M S n (QuotientGroup.mk a) x =
      coeffRes M (S.normalizerMonoidHom a⁻¹ : S →* S) n x := rfl

/-- The invariants of the Weyl group in `Hⁿ(BS; M)`. -/
def weylInvariants (n : ℕ) : Submodule R (H (classifyingSpace S) M n) :=
  ⨅ w, LinearMap.eqLocus (weylAction M S n w) .id

theorem mem_weylInvariants {n : ℕ} {x : H (classifyingSpace S) M n} :
    x ∈ weylInvariants M S n ↔ ∀ w, weylAction M S n w x = x := by
  simp only [weylInvariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]

/-- **The image of the restriction to a subgroup is invariant under the Weyl group.** This is Lemma
7.23 of arXiv:2004.12350, here for all groups `G`. -/
theorem range_coeffRes_subtype_le (n : ℕ) :
    LinearMap.range (coeffRes M S.subtype n) ≤ weylInvariants M S n := by
  rintro _ ⟨x, rfl⟩
  refine (mem_weylInvariants M S).2 fun w ↦ ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective w
  rw [weylAction_mk, ← coeffRes_comp, coeffRes_eq_of_conj M (φ := S.subtype)
    ((a⁻¹ : Subgroup.normalizer (S : Set G)) : G) fun _ ↦ rfl]

end Coefficients

/-! ### Subgroups whose index is invertible -/

section Field

variable (k : Type) [Field k]

/-- A covering with `d` sheets is injective in cohomology with coefficients in a field in which `d`
is not zero. -/
theorem pull_injective_of_card_fibre {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (hp : IsCoveringMap p) (hfin : ∀ b, Finite (p ⁻¹' {b})) {d : ℕ}
    (hd : (d : k) ≠ 0) (hcard : ∀ b, Nat.card (p ⁻¹' {b}) = d) (n : ℕ) :
    Function.Injective (pull p (ModuleCat.of k k) n) := by
  let R := ModuleCat.of k k
  let c : TopCat.of E ⟶ TopCat.of B := TopCat.ofHom p
  have hc : IsCoveringMap c := hp
  let t : (TopCat.of E).singularCohomology R k R n ⟶ (TopCat.of B).singularCohomology R k R n :=
    (PeriodicExtensions.dualCohomology R n).map (hc.singularTransfer hfin R).op
  have h : pull p R n ≫ t = d • 𝟙 _ := by
    have h1 : hc.singularTransfer hfin R ≫ PeriodicExtensions.chains R c = d • 𝟙 _ :=
      hc.singularTransfer_comp_chainComplexMap hfin R hcard
    have h2 : (PeriodicExtensions.dualCohomology R n).map
        (hc.singularTransfer hfin R ≫ PeriodicExtensions.chains R c).op = d • 𝟙 _ := by
      rw [h1, show (d • 𝟙 ((TopCat.toSSet.obj (TopCat.of B)).chainComplex R)).op =
          d • (𝟙 ((TopCat.toSSet.obj (TopCat.of B)).chainComplex R)).op from
            map_nsmul (opHom _ _) _ _, Functor.map_nsmul, op_id, CategoryTheory.Functor.map_id]
    exact ((PeriodicExtensions.dualCohomology R n).map_comp (PeriodicExtensions.chains R c).op
      (hc.singularTransfer hfin R).op).symm.trans h2
  have h' (x : H B R n) : t (pull p R n x) = (d : k) • x := by
    refine (ConcreteCategory.congr_hom h x).trans ?_
    change d • x = _
    rw [Nat.cast_smul_eq_nsmul]
  intro x y hxy
  have h2 := (h' x).symm.trans ((congrArg t hxy).trans (h' y))
  exact smul_right_injective _ hd h2

/-- If `X` is contractible, the projection `EG ×_G X → BG` induces isomorphisms in cohomology with
coefficients in a field. -/
theorem bijective_pull_borelBaseProj_field {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [ContractibleSpace X] (n : ℕ) :
    Function.Bijective (pull (borelBaseProj G X) (ModuleCat.of k k) n) := by
  let f : EquivariantMap G X PUnit := ⟨.const X PUnit.unit, fun _ _ ↦ rfl⟩
  have h := PeriodicExtensions.isWeakHomotopyEquivalence_borelMap f
    (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)
  have h' := (borelUniqueHomeomorph G PUnit).toHomotopyEquiv.isWeakHomotopyEquivalence.comp h
  have he : borelBaseProj G X = ((borelUniqueHomeomorph G PUnit).toHomotopyEquiv.toFun).comp
      (borelMap f) := ContinuousMap.ext fun z ↦ by
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    change borelBaseProj G X (borelMk G e x) =
      borelUniqueHomeomorph G PUnit (borelMap f (borelMk G e x))
    rw [borelMap_mk, borelUniqueHomeomorph_mk, borelBaseProj_mk]
  rw [he]
  exact bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence k h' n

/-- **The restriction to a subgroup whose index is not zero in the field `k` is injective** in the
cohomology with coefficients in `k`. -/
theorem coeffRes_injective_of_index_ne_zero (S : Subgroup G) (hS : (S.index : k) ≠ 0) (n : ℕ) :
    Function.Injective (coeffRes (ModuleCat.of k k) S.subtype n) := by
  have hq := isQuotientCoveringMap_classifyingSpaceProj G
  have hq' := isQuotientCoveringMap_subgroup_universalGSpace S
  let r : C(orbitRel.Quotient S (universalGSpace G), classifyingSpace G) :=
    ⟨Quotient.lift (classifyingSpaceProj G) fun x y ⟨s, hs⟩ ↦ hs ▸ classifyingSpaceProj_smul _ _,
      (continuous_classifyingSpaceProj G).quotient_lift _⟩
  have hcard := GroupCohomologyTwo.card_fibre_eq_index hq S hq' r fun _ ↦ rfl
  have hr := pull_injective_of_card_fibre k r (hq.isCoveringMap_of_comp hq' rfl)
    (fun b ↦ (Nat.card_pos_iff.mp ((hcard b).trans_gt
      (Nat.pos_of_ne_zero fun h ↦ hS (by rw [h, Nat.cast_zero])))).2) hS hcard n
  let c := borelChangeOfGroup S.subtype (.id (universalGSpace G)) fun _ _ ↦ rfl
  have h1 : r.comp (borelQuotientProj hq') = (borelQuotientProj hq).comp c :=
    ContinuousMap.ext fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      rfl
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := (bijective_borelCohomology_of_quotientCovering hq k n).2
    (pull (borelBaseProj G (universalGSpace G)) (ModuleCat.of k k) n x)
  change pull (borelQuotientProj hq) (ModuleCat.of k k) n y = _ at hy
  have h2 : pull r (ModuleCat.of k k) n y = 0 := by
    refine (bijective_borelCohomology_of_quotientCovering hq' k n).injective ?_
    change pull (borelQuotientProj hq') (ModuleCat.of k k) n _ =
      pull (borelQuotientProj hq') (ModuleCat.of k k) n 0
    have h3 : (borelBaseProj G (universalGSpace G)).comp c =
        S.subtype.classifyingSpaceMap.comp (borelBaseProj S (universalGSpace G)) :=
      borelBaseProj_comp_borelChangeOfGroup _ _ _
    rw [← pull_comp, h1, pull_comp, hy, ← pull_comp, h3, pull_comp, map_zero]
    exact (congrArg _ hx).trans (map_zero _)
  have h3 : y = 0 := hr (h2.trans (map_zero _).symm)
  rw [h3, map_zero] at hy
  exact (bijective_pull_borelBaseProj_field k n).injective (hy.symm.trans (map_zero _).symm)

/-- **The restriction to a Sylow `p`-subgroup is injective** in the cohomology with coefficients in
`𝔽_p`, see Section 7.4.1 of arXiv:2004.12350. -/
theorem coeffRes_sylow_injective [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) (n : ℕ) :
    Function.Injective
      (coeffRes (ModuleCat.of (ZMod p) (ZMod p)) P.toSubgroup.subtype n) :=
  coeffRes_injective_of_index_ne_zero (ZMod p) _
    (fun h ↦ P.not_dvd_index ((ZMod.natCast_eq_zero_iff _ _).1 h)) n

/-- **The cohomology `H*(𝔖_p; 𝔽_p)` is detected by the group of translations of `ℤ/p`.** This is
the case `m = 1` of Theorem 7.20 (1) of arXiv:2004.12350, for all prime numbers `p`; in this case
the groups `𝔖_{p^{m-1}}` are trivial. -/
theorem coeffRes_translations_injective (p : ℕ) [Fact p.Prime] (n : ℕ) : Function.Injective
    (coeffRes (ModuleCat.of (ZMod p) (ZMod p))
      (InvariantTheory.translations (ZMod p)).subtype n) := by
  refine coeffRes_injective_of_index_ne_zero (ZMod p) _ (fun h ↦ ?_) n
  have hp : p.Prime := Fact.out
  have hc : Nat.card (InvariantTheory.translations (ZMod p)) = p := by
    have h1 : Function.Injective (InvariantTheory.translationHom (ZMod p)) := fun a b hab ↦ by
      have := congrArg (fun σ : Equiv.Perm (ZMod p) ↦ σ 0) hab
      exact Multiplicative.toAdd.injective (by simpa [InvariantTheory.translationHom] using this)
    exact (Nat.card_congr (MonoidHom.ofInjective h1).toEquiv).symm.trans (Nat.card_zmod p)
  have h1 := (InvariantTheory.translations (ZMod p)).index_mul_card
  rw [hc, Nat.card_perm, Nat.card_zmod, ← Nat.mul_factorial_pred hp.ne_zero, mul_comm] at h1
  have h2 := Nat.eq_of_mul_eq_mul_left hp.pos h1
  rw [ZMod.natCast_eq_zero_iff, h2, hp.dvd_factorial] at h
  exact absurd h (by have := hp.pos; omega)

end Field

/-! ### Symmetric groups on fewer than `p²` letters -/

section ElementaryAbelian

variable {p : ℕ} [hp : Fact p.Prime] {α : Type} [Finite α]

/-- The stabilizer of a letter in a `p`-subgroup of the symmetric group on fewer than `p²` letters
is the whole group or a normal subgroup of index `p`. -/
theorem index_stabilizer_eq_one_or_prime (hα : Nat.card α < p ^ 2)
    {P : Subgroup (Equiv.Perm α)} (hP : IsPGroup p P) (x : α) :
    (stabilizer P x).index = 1 ∨ (stabilizer P x).index = p := by
  obtain ⟨n, hn⟩ := hP.index (stabilizer P x)
  have h1 : (stabilizer P x).index < p ^ 2 := by
    rw [index_stabilizer]
    exact (Set.ncard_le_card _).trans_lt hα
  rw [hn] at h1 ⊢
  have h2 := (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 h1
  interval_cases n
  · exact .inl (pow_zero p)
  · exact .inr (pow_one p)

/-- For elements `a` and `b` of a `p`-subgroup of the symmetric group on fewer than `p²` letters,
`(b a)⁻¹ a b` and `a^p` fix every letter. -/
theorem mem_stabilizer_of_isPGroup (hα : Nat.card α < p ^ 2)
    {P : Subgroup (Equiv.Perm α)} (hP : IsPGroup p P) (x : α) (a b : P) :
    (b * a)⁻¹ * (a * b) ∈ stabilizer P x ∧ a ^ p ∈ stabilizer P x := by
  rcases index_stabilizer_eq_one_or_prime hα hP x with h | h
  · rw [Subgroup.index_eq_one.1 h]
    exact ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
  · have hN : (stabilizer P x).Normal := by
      refine Subgroup.normal_of_index_eq_minFac_card ?_
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
      have h0 : n ≠ 0 := by
        rintro rfl
        have h1 := (stabilizer P x).index_dvd_card
        rw [h, hn, pow_zero, Nat.dvd_one] at h1
        exact hp.out.one_lt.ne' h1
      rw [h, hn, hp.out.pow_minFac h0]
    have hc : Nat.card (P ⧸ stabilizer P x) = p := h
    have := isCyclic_of_prime_card hc
    constructor
    · refine QuotientGroup.eq.1 ?_
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
      exact IsMulCommutative.is_comm.comm _ _
    · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hc, pow_card_eq_one']

/-- A `p`-subgroup of the symmetric group on fewer than `p²` letters is elementary abelian. -/
theorem isElementaryAbelian_of_isPGroup (hα : Nat.card α < p ^ 2)
    {P : Subgroup (Equiv.Perm α)} (hP : IsPGroup p P) :
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ ∀ a ∈ P, a ^ p = 1 := by
  refine ⟨fun a ha b hb ↦ (inv_mul_eq_one.1 (Equiv.ext fun x ↦ ?_)).symm, fun a ha ↦
    Equiv.ext fun x ↦ ?_⟩
  · exact (mem_stabilizer_of_isPGroup hα hP x ⟨a, ha⟩ ⟨b, hb⟩).1
  · exact (mem_stabilizer_of_isPGroup hα hP x ⟨a, ha⟩ ⟨a, ha⟩).2

/-- **Detection by elementary abelian subgroups.** Let `n < p²`. A class of `Hⁱ(𝔖_n; 𝔽_p)` is zero
if its restrictions to all elementary abelian `p`-subgroups are zero. This is Theorem 7.21 of
arXiv:2004.12350 for `n < p²`, where the Sylow `p`-subgroups are elementary abelian. -/
theorem eq_zero_of_coeffRes_perm (hα : Nat.card α < p ^ 2) {i : ℕ}
    {x : H (classifyingSpace (Equiv.Perm α)) (ModuleCat.of (ZMod p) (ZMod p)) i}
    (hx : ∀ A : Subgroup (Equiv.Perm α), (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      (∀ a ∈ A, a ^ p = 1) → coeffRes _ A.subtype i x = 0) : x = 0 := by
  let P : Sylow p (Equiv.Perm α) := default
  have h := isElementaryAbelian_of_isPGroup hα P.isPGroup
  exact coeffRes_sylow_injective p P i ((hx P.toSubgroup h.1 h.2).trans (map_zero _).symm)

end ElementaryAbelian

end TopComb.GroupRestriction
