module

public import TopComb.InvolutionSignature.SheetClasses

@[expose] public section

/-!
# The Thom isomorphism over a pair

Let `q : T → B` be a map, `Z` an open subset of `T` and `u ∈ Hʳ(T, Z; k)`, `r ≥ 1`, a class for
which `x ↦ q^*x ⌣ u` is an isomorphism `Hⁱ(B; k) → Hⁱ⁺ʳ(T, Z; k)` in each degree, and suppose that
the same is true over an open subset `S` of `B`. Then the product with `u` is an isomorphism
`Hⁱ(B, S; k) → Hⁱ⁺ʳ(T, q⁻¹(S) ∪ Z; k)`, `i ≥ 1`
(`TopComb.InvolutionSignature.bijective_unionCup_of_bijective`). The proof corrects cochains: the
cochains of `S` are extended by zero to `B`.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Module MonoidalCategory
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k]

section Cochains

theorem rho_apply (a b : k) : (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (a ⊗ₜ[k] b) = a * b :=
  (ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _).trans (mul_comm b a)

variable {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {Z : Set T} {n p r : ℕ}

/-- The cochain `q^*ξ ⌣ ω`. -/
def thomCochain (q : C(T, B)) (h : p + r = n) (ω : Sing (TopCat.of T) r → k)
    (ξ : Sing (TopCat.of B) p → k) : Sing (TopCat.of T) n → k :=
  prod (AddMonoidHom.mul (R := k)) h (fun σ ↦ ξ (push (TopCat.ofHom q) σ)) ω

theorem thomCochain_apply (q : C(T, B)) (h : p + r = n) (ω : Sing (TopCat.of T) r → k)
    (ξ : Sing (TopCat.of B) p → k) (σ : Sing (TopCat.of T) n) : thomCochain q h ω ξ σ =
      ξ (push (TopCat.ofHom q) (SimplexCochains.face 0 p (by omega) σ)) *
        ω (SimplexCochains.face p r (by omega) σ) := rfl

theorem thomCochain_add (q : C(T, B)) (h : p + r = n) (ω : Sing (TopCat.of T) r → k)
    (ξ ξ' : Sing (TopCat.of B) p → k) :
    thomCochain q h ω (ξ + ξ') = thomCochain q h ω ξ + thomCochain q h ω ξ' :=
  funext fun _ ↦ add_mul _ _ _

theorem thomCochain_sub (q : C(T, B)) (h : p + r = n) (ω : Sing (TopCat.of T) r → k)
    (ξ ξ' : Sing (TopCat.of B) p → k) :
    thomCochain q h ω (ξ - ξ') = thomCochain q h ω ξ - thomCochain q h ω ξ' :=
  funext fun _ ↦ sub_mul _ _ _

/-- The product with a cocycle commutes with the coboundary. -/
theorem coboundary_thomCochain (q : C(T, B)) (h : p + r = n) (h' : p + 1 + r = n + 1)
    {ω : Sing (TopCat.of T) r → k} (hω : IsCocycle ω) (ξ : Sing (TopCat.of B) p → k) :
    coboundary (thomCochain q h ω ξ) = thomCochain q h' ω (coboundary ξ) := by
  refine (coboundary_prod _ h _ ω).trans ?_
  have h₀ : coboundary ω = 0 := funext hω
  have h₁ : prod (AddMonoidHom.mul (R := k)) (by omega : p + (r + 1) = n + 1)
      (fun σ ↦ ξ (push (TopCat.ofHom q) σ)) (coboundary ω) = 0 :=
    funext fun σ ↦ (congrArg (_ * ·) (congrFun h₀ _)).trans (mul_zero _)
  rw [h₁, smul_zero, add_zero]
  exact congrArg (fun φ ↦ prod (AddMonoidHom.mul (R := k)) h' φ ω)
    (funext fun σ ↦ coboundary_push (TopCat.ofHom q) ξ σ)

theorem thomCochain_eq_zero (q : C(T, B)) (h : p + r = n) {ω : Sing (TopCat.of T) r → k}
    (hω : VanishesOn (X := TopCat.of T) Z ω) (ξ : Sing (TopCat.of B) p → k)
    {σ : Sing (TopCat.of T) n} (hσ : Inside Z σ) : thomCochain q h ω ξ σ = 0 := by
  refine (congrArg (_ * ·) ?_).trans (mul_zero _)
  obtain ⟨τ, hτ⟩ := (hσ.face p r (by omega)).exists_push
  rw [← hτ]
  exact hω τ

/-- The product `q^*x ⌣ u` on cochains. -/
theorem relRepresents_cupPull (q : C(T, B)) (h : p + r = n) {ω : Sing (TopCat.of T) r → k}
    {u : PairH k T Z r}
    (hω : RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of T) ω u)
    {ξ : Sing (TopCat.of B) p → k} {x : AbsH k B p}
    (hξ : Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of B) ξ x) :
    RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of T) (thomCochain q h ω ξ)
      (cupPull Z q h u x) := by
  have hq := hξ.push (TopCat.ofHom q)
  have h₂ := TopPair.pullbackCup_apply (M := ModuleCat.of k k)
    (TopPair.ofSubset (X := TopCat.of T) Z) (TopCat.ofHom q) h u x
  obtain ⟨y, hy, hy'⟩ := hq
  obtain ⟨z, rfl, rfl⟩ := hω
  have h₃ := h₂.trans ((congrArg (fun w ↦ (TopPair.ofSubset (X := TopCat.of T) Z).singularCup k
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p r n h w _) hy.symm).trans
      (LinearMap.congr_fun₂ (TopPair.singularCup_def k (TopPair.ofSubset (X := TopCat.of T) Z)
        (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p r n h) _ _))
  refine ⟨_, (h₃.trans (TauCeti.ChainComplex.cup_homologyπ _ _ p r n h y z)).symm, ?_⟩
  refine (congrArg (relValues (X := TopCat.of T) Z n)
    (TauCeti.ChainComplex.iCycles_cupCycles _ _ p r n h y z)).trans ?_
  have h₁ := TopPair.singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal (k := k)
    (TopPair.ofSubset (X := TopCat.of T) Z) (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p r n h
    (((TopCat.of T).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles p y)
    (((TopPair.ofSubset (X := TopCat.of T) Z).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).iCycles r z)
  refine (congrArg (cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of T)) n) h₁).trans (funext fun σ ↦ ?_)
  refine (values_cupCochain (ρ_ (𝟙_ (ModuleCat.{0} k))).hom h _ _ σ).trans ?_
  refine (rho_apply _ _).trans ?_
  exact congrArg (· * _) (congrFun hy' _)

/-- **Surjectivity of the product with `u`** on cochains. -/
theorem exists_thomCochain_sub (q : C(T, B)) {l : ℕ} (h : p + r = l + 1)
    {ω : Sing (TopCat.of T) r → k} {u : PairH k T Z r}
    (hω : RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of T) ω u)
    (hu : Function.Surjective (cupPull Z q h u)) {ψ : Sing (TopCat.of T) (l + 1) → k}
    (hψ : IsCocycle ψ) (hψ' : ∀ σ, Inside Z σ → ψ σ = 0) :
    ∃ (υ : Sing (TopCat.of B) p → k) (ε : Sing (TopCat.of T) l → k), IsCocycle υ ∧
      (∀ σ, Inside Z σ → ε σ = 0) ∧ coboundary ε = ψ - thomCochain q h ω υ := by
  obtain ⟨c, hc⟩ := hψ.exists_relRepresents (k := k) (M := ModuleCat.of k k)
    ((vanishesOn_iff (A := Z) ψ).2 hψ')
  obtain ⟨x, rfl⟩ := hu c
  obtain ⟨υ, hυ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of B) x
  have h₁ := hc.add ((relRepresents_cupPull q h hω hυ).smul (-1))
  obtain ⟨ε, hε, hε'⟩ := h₁.eq_zero_iff.1 (by rw [neg_one_smul (R := k)]; exact add_neg_cancel _)
  refine ⟨υ, ε, hυ.isCocycle, (vanishesOn_iff (A := Z) ε).1 hε, hε'.trans ?_⟩
  rw [neg_one_smul, sub_eq_add_neg]

/-- **Injectivity of the product with `u`** on cochains. -/
theorem isCoboundary_of_thomCochain (q : C(T, B)) {l : ℕ} (h : p + r = l + 1)
    {ω : Sing (TopCat.of T) r → k} {u : PairH k T Z r}
    (hω : RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of T) ω u)
    (hu : Function.Injective (cupPull Z q h u)) {ξ : Sing (TopCat.of B) p → k}
    (hξ : IsCocycle ξ) {γ : Sing (TopCat.of T) l → k} (hγ : ∀ σ, Inside Z σ → γ σ = 0)
    (hγ' : coboundary γ = thomCochain q h ω ξ) : IsCoboundary ξ := by
  obtain ⟨x, hx⟩ := hξ.exists_represents (k := k) (M := ModuleCat.of k k)
  have h₁ := (relRepresents_cupPull q h hω hx).eq_zero_iff.2
    ⟨γ, (vanishesOn_iff (A := Z) γ).2 hγ, hγ'⟩
  exact hx.eq_zero_iff.1 (hu (h₁.trans (map_zero _).symm))

end Cochains

section Pairs

variable {T B T' S' : Type} [TopologicalSpace T] [TopologicalSpace B] [TopologicalSpace T']
  [TopologicalSpace S'] {S : Set B} {Z : Set T} {n i r : ℕ}

/-- The coboundary of the extension by zero along an embedding. -/
theorem coboundary_extendZero_push {ι : C(S', B)} (hι : IsEmbedding ι)
    (φ : Sing (TopCat.of S') n → k) (τ : Sing (TopCat.of S') (n + 1)) :
    coboundary (extendZero (TopCat.ofHom ι) φ) (push (TopCat.ofHom ι) τ) = coboundary φ τ := by
  have : Mono (TopCat.ofHom ι) := (TopCat.mono_iff_injective _).2 hι.injective
  exact (coboundary_push _ _ τ).symm.trans
    (congrArg (fun ψ ↦ coboundary ψ τ) (funext (extendZero_push _ φ)))

/-- The values of a cochain of the relative chains of a family vanish on the simplices of its
members. -/
theorem vanishesOn_smallValues {X : TopCat.{0}} {I : Type} {F : I → Set X}
    (x : (((smallPair F).chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k k)).X n)
    (i : I) : VanishesOn (F i) (smallValues F n x) := by
  have h₀ : (SSet.chainComplexMap (X.smallSingularSubcomplex F).ι (ModuleCat.of k k)).f n ≫
      ((smallPair F).chainComplexπ (ModuleCat.of k k)).f n = 0 :=
    (smallPair F).chainComplex_condition_f (ModuleCat.of k k) n
  refine (vanishesOn_iff (X := X) (A := F i) _).2 fun σ hσ ↦ ?_
  have h₁ : (σ : (TopCat.toSSet.obj X).obj _) ∈ (X.smallSingularSubcomplex F).obj _ :=
    (TopCat.mem_smallSingularSubcomplex_iff X F σ).2 ⟨i, by rintro _ ⟨t, rfl⟩; exact hσ t⟩
  refine (cochainValuesEquiv_chainComplexMap k (ModuleCat.of k k) _
    (X.smallSingularSubcomplex F).ι n _ ⟨σ, h₁⟩).symm.trans ?_
  have h₂ := (Category.assoc _ _ x).symm.trans ((congrArg (· ≫ x) h₀).trans zero_comp)
  exact congrFun ((congrArg (cochainValuesEquiv k (ModuleCat.of k k) _ n) h₂).trans
    (map_zero _)) ⟨σ, h₁⟩

theorem exists_d_eq_iCycles {R : Type} [Ring R] (L : CochainComplex (ModuleCat.{0} R) ℕ)
    (w : L.cycles (n + 1)) (h : L.homologyπ (n + 1) w = 0) :
    ∃ t : L.X n, L.d n (n + 1) t = L.iCycles (n + 1) w := by
  obtain ⟨t, rfl⟩ := (L.moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) w).1 h
  exact ⟨t, (HomologicalComplex.moduleCat_iCycles_toCycles_apply _ _ _ _).symm⟩

theorem exists_coboundary_smallValues {X : TopCat.{0}} {I : Type} {F : I → Set X}
    (w : (((smallPair F).chainComplex (ModuleCat.of k k)).linearYonedaObj k
      (ModuleCat.of k k)).cycles (n + 1))
    (h : (((smallPair F).chainComplex (ModuleCat.of k k)).linearYonedaObj k
      (ModuleCat.of k k)).homologyπ (n + 1) w = 0) :
    ∃ θ : Sing X n → k, (∀ i, VanishesOn (F i) θ) ∧
      coboundary θ = smallValues F (n + 1) ((((smallPair F).chainComplex
        (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k k)).iCycles (n + 1) w) := by
  obtain ⟨t, ht⟩ := exists_d_eq_iCycles _ w h
  exact ⟨_, vanishesOn_smallValues t, (smallValues_d t).symm.trans (congrArg _ ht)⟩

/-- A product with values in the cohomology of a union that is zero is the coboundary of a cochain
that vanishes on both sets. -/
theorem exists_coboundary_of_unionCup_eq_zero {A : Set T} {p q : ℕ} (hA : IsOpen A)
    (hZ : IsOpen Z) (h : p + q = n + 1) {a : PairH k T A p} {b : PairH k T Z q}
    {φ : Sing (TopCat.of T) p → k} {ψ : Sing (TopCat.of T) q → k}
    (hφ : RelRepresents (k := k) (M := ModuleCat.of k k) φ a)
    (hψ : RelRepresents (k := k) (M := ModuleCat.of k k) ψ b) (h₀ : unionCup hA hZ h a b = 0) :
    ∃ θ : Sing (TopCat.of T) n → k, VanishesOn (X := TopCat.of T) A θ ∧
      VanishesOn (X := TopCat.of T) Z θ ∧
        coboundary θ = prod (AddMonoidHom.mul (R := k)) h φ ψ := by
  obtain ⟨w, hw, hw'⟩ := excisiveCup_represents (isExcisiveFamily_union (k := k) hA hZ) h hφ hψ
  have h₁ := hw.trans ((congrArg _ h₀).trans (map_zero _))
  obtain ⟨θ, hθ, hθ'⟩ := exists_coboundary_smallValues w h₁
  exact ⟨θ, hθ 0, hθ 1, hθ'.trans hw'⟩

variable (q : C(T, B)) (hS : IsOpen S) (hZ : IsOpen Z) {ι : C(S', B)} {j : C(T', T)}
  {q' : C(T', S')} (hι : IsEmbedding ι) (hι' : range ι = S) (hj : IsEmbedding j)
  (hj' : range j = q ⁻¹' S) (hq : ι.comp q' = q.comp j) (u : PairH k T Z r) (hr : 1 ≤ r)
  (hB : ∀ (p n : ℕ) (h : p + r = n), Function.Bijective (cupPull Z q h u))
  (hS' : ∀ (p n : ℕ) (h : p + r = n), Function.Bijective (cupPull (j ⁻¹' Z) q' h
    (pairPull j (mapsTo_preimage' j Z) r u)))

include hq in
theorem thomCochain_push {p : ℕ} (h : p + r = n) (ω : Sing (TopCat.of T) r → k)
    (ξ : Sing (TopCat.of B) p → k) (t : Sing (TopCat.of T') n) :
    thomCochain q h ω ξ (push (TopCat.ofHom j) t) =
      thomCochain q' h (fun σ ↦ ω (push (TopCat.ofHom j) σ))
        (fun σ ↦ ξ (push (TopCat.ofHom ι) σ)) t :=
  congrArg (fun f ↦ ξ (push (TopCat.ofHom f) (SimplexCochains.face 0 p (by omega) t)) *
    ω (push (TopCat.ofHom j) (SimplexCochains.face p r (by omega) t))) hq.symm

include hι hι' hj hj' hq hr hB hS' in
/-- **The Thom isomorphism over a pair**: if the product with `u` is an isomorphism over `B` and
over the open subset `S`, then it is an isomorphism `Hⁱ(B, S; k) → Hⁱ⁺ʳ(T, q⁻¹(S) ∪ Z; k)`,
`i ≥ 1`. -/
theorem bijective_unionCup_of_bijective (h : i + 1 + r = n + 1) :
    Function.Bijective fun a : PairH k B S (i + 1) ↦ unionCup (hS.preimage q.continuous) hZ h
      (pairPull q (mapsTo_preimage' q S) (i + 1) a) u := by
  have hn : i + r = n := by omega
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ω, hω⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of T) u
  have hω' := hω.push (X := TopCat.of T') (TopCat.ofHom j) (mapsTo_preimage' j Z)
  have hωZ := (vanishesOn_iff (A := Z) ω).1 hω.vanishesOn
  have hjZ {m : ℕ} {t : Sing (TopCat.of T') m} (ht : Inside (j ⁻¹' Z) t) :
      Inside Z (push (TopCat.ofHom j) t) := ht
  -- the simplices of `S` and of `q⁻¹(S)`
  have hιS {m : ℕ} {φ : Sing (TopCat.of B) m → k} (hφ : ∀ t, φ (push (TopCat.ofHom ι) t) = 0) :
      VanishesOn (X := TopCat.of B) S φ := (vanishesOn_iff (A := S) φ).2 fun σ hσ ↦ by
    obtain ⟨t, rfl⟩ := exists_push_of_mem hι σ fun x ↦ hι' ▸ hσ x
    exact hφ t
  have hjS {m : ℕ} {φ : Sing (TopCat.of T) m → k} (hφ : ∀ t, φ (push (TopCat.ofHom j) t) = 0) :
      VanishesOn (X := TopCat.of T) (q ⁻¹' S) φ :=
    (vanishesOn_iff (A := q ⁻¹' S) φ).2 fun σ hσ ↦ by
      obtain ⟨t, rfl⟩ := exists_push_of_mem hj σ fun x ↦ hj' ▸ hσ x
      exact hφ t
  have hS₀ {m : ℕ} {φ : Sing (TopCat.of B) m → k} (hφ : VanishesOn (X := TopCat.of B) S φ) (t) :
      φ (push (TopCat.ofHom ι) t) = 0 :=
    (vanishesOn_iff (A := S) φ).1 hφ _ fun x ↦ hι' ▸ mem_range_self (simplexMap t x)
  have hT₀ {m : ℕ} {φ : Sing (TopCat.of T) m → k} {A : Set T} (hA : q ⁻¹' S ⊆ A)
      (hφ : VanishesOn (X := TopCat.of T) A φ) (t) : φ (push (TopCat.ofHom j) t) = 0 :=
    (vanishesOn_iff (A := A) φ).1 hφ _ fun x ↦ hA (hj' ▸ mem_range_self (simplexMap t x))
  have : Mono (TopCat.ofHom ι) := (TopCat.mono_iff_injective _).2 hι.injective
  have : Mono (TopCat.ofHom j) := (TopCat.mono_iff_injective _).2 hj.injective
  have hext {m : ℕ} {ε : Sing (TopCat.of T') m → k} (hε : ∀ t, Inside (j ⁻¹' Z) t → ε t = 0)
      (σ) (hσ : Inside Z σ) : extendZero (TopCat.ofHom j) ε σ = 0 := by
    by_cases h₀ : ∃ t, push (TopCat.ofHom j) t = σ
    · obtain ⟨t, rfl⟩ := h₀
      exact (extendZero_push _ ε t).trans (hε t hσ)
    · exact extendZero_of_ne _ _ _ fun t ht ↦ h₀ ⟨t, ht⟩
  constructor
  · let L : PairH k B S (i + 1) →ₗ[k] PairH k T (q ⁻¹' S ∪ Z) (l + 1 + 1) :=
      ((unionCup (hS.preimage q.continuous) hZ h).flip u) ∘ₗ
        pairPull q (mapsTo_preimage' q S) (i + 1)
    refine (injective_iff_map_eq_zero L).2 fun a ha ↦ ?_
    obtain ⟨ξ, hξ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of B) a
    obtain ⟨γ, hγS, hγZ, hγ⟩ := exists_coboundary_of_unionCup_eq_zero (hS.preimage q.continuous) hZ
      h (hξ.push (X := TopCat.of T) (TopCat.ofHom q) (mapsTo_preimage' q S)) hω ha
    have hγZ' := (vanishesOn_iff (A := Z) γ).1 hγZ
    obtain ⟨η, hη⟩ := isCoboundary_of_thomCochain q h hω (hB _ _ h).1 hξ.isCocycle hγZ' hγ
    obtain ⟨υ, ε, hυ, hε, hε'⟩ := exists_thomCochain_sub q hn hω (hB _ _ hn).2
      (ψ := thomCochain q hn ω η - γ) (fun σ ↦ by
        rw [coboundary_sub, coboundary_thomCochain q hn h hω.isCocycle, hη, hγ]
        exact sub_self _) fun σ hσ ↦ by
          rw [Pi.sub_apply, thomCochain_eq_zero q hn hω.vanishesOn η hσ, hγZ' σ hσ, sub_zero]
    have h₁ : IsCoboundary fun t : Sing (TopCat.of S') i ↦ (η - υ) (push (TopCat.ofHom ι) t) := by
      refine isCoboundary_of_thomCochain q' hn hω' (hS' _ _ hn).1 (fun t ↦ ?_)
        (γ := fun t ↦ ε (push (TopCat.ofHom j) t)) (fun t ht ↦ hε _ (hjZ ht)) (funext fun t ↦ ?_)
      · refine (coboundary_push _ _ t).trans ?_
        rw [coboundary_sub, hη, Pi.sub_apply, hS₀ hξ.vanishesOn, hυ, sub_zero]
      · refine (coboundary_push _ ε t).trans ?_
        rw [hε', ← thomCochain_push q hq hn ω, thomCochain_sub]
        simp only [Pi.sub_apply]
        rw [hT₀ subset_rfl hγS, sub_zero]
    refine hξ.eq_zero_iff.2 ?_
    obtain ⟨ζ, hζ, hζ'⟩ : ∃ ζ : Sing (TopCat.of B) i → k, coboundary ζ = 0 ∧
        ∀ t, ζ (push (TopCat.ofHom ι) t) = (η - υ) (push (TopCat.ofHom ι) t) := by
      cases i with
      | zero => exact ⟨0, by ext; simp [coboundary], fun t ↦ (congrFun h₁ t).symm⟩
      | succ i =>
        obtain ⟨κ, hκ⟩ := h₁
        refine ⟨coboundary (extendZero (TopCat.ofHom ι) κ), coboundary_coboundary _, fun t ↦ ?_⟩
        exact (coboundary_extendZero_push hι κ t).trans (congrFun hκ t)
    refine ⟨η - υ - ζ, hιS fun t ↦ sub_eq_zero.2 (hζ' t).symm, ?_⟩
    rw [coboundary_sub, coboundary_sub, hη, hζ, show coboundary υ = 0 from funext hυ, sub_zero,
      sub_zero]
  · intro c
    obtain ⟨χ, hχ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of T) c
    have hχZ := (vanishesOn_iff (A := q ⁻¹' S ∪ Z) χ).1 hχ.vanishesOn
    obtain ⟨ξ, γ, hξ, hγ, hγ'⟩ := exists_thomCochain_sub q h hω (hB _ _ h).2 hχ.isCocycle
      fun σ hσ ↦ hχZ σ fun x ↦ .inr (hσ x)
    obtain ⟨η, hη⟩ : ∃ η, coboundary η = fun t : Sing (TopCat.of S') (i + 1) ↦
        ξ (push (TopCat.ofHom ι) t) := by
      refine isCoboundary_of_thomCochain q' h hω' (hS' _ _ h).1 (fun t ↦ ?_)
        (γ := fun t ↦ (-γ) (push (TopCat.ofHom j) t)) (fun t ht ↦ ?_) (funext fun t ↦ ?_)
      · exact (coboundary_push _ ξ t).trans (hξ _)
      · rw [Pi.neg_apply, hγ _ (hjZ ht), neg_zero]
      · refine (coboundary_push _ (-γ) t).trans ?_
        rw [← zero_sub, coboundary_sub, hγ', ← thomCochain_push q hq h ω]
        have h₀ : coboundary (0 : Sing (TopCat.of T) (l + 1) → k) = 0 := by ext; simp [coboundary]
        rw [h₀]
        simp only [Pi.sub_apply, Pi.zero_apply]
        rw [hT₀ subset_union_left hχ.vanishesOn, zero_sub, zero_sub, neg_neg]
    let η₁ := extendZero (TopCat.ofHom ι) η
    let γ₁ := γ + thomCochain q hn ω η₁
    have hγ₁ : coboundary γ₁ = χ - thomCochain q h ω (ξ - coboundary η₁) := by
      rw [coboundary_add, coboundary_thomCochain q hn h hω.isCocycle, hγ', thomCochain_sub]
      abel
    have hγ₁Z (σ) (hσ : Inside Z σ) : γ₁ σ = 0 := by
      change γ σ + thomCochain q hn ω η₁ σ = 0
      rw [hγ σ hσ, thomCochain_eq_zero q hn hω.vanishesOn η₁ hσ, add_zero]
    have hξS (t) : (ξ - coboundary η₁) (push (TopCat.ofHom ι) t) = 0 := by
      rw [Pi.sub_apply, coboundary_extendZero_push hι, hη, sub_self]
    obtain ⟨υ, ε, hυ, hε, hε'⟩ := exists_thomCochain_sub q' hn hω' (hS' _ _ hn).2
      (ψ := fun t ↦ γ₁ (push (TopCat.ofHom j) t)) (fun t ↦ by
        refine (coboundary_push _ γ₁ t).trans ?_
        rw [hγ₁, Pi.sub_apply, hT₀ subset_union_left hχ.vanishesOn, thomCochain_push q hq h ω]
        exact (zero_sub _).trans (neg_eq_zero.2 ((congrArg (· * _) (hξS _)).trans (zero_mul _))))
      fun t ht ↦ hγ₁Z _ (hjZ ht)
    let υ₁ := extendZero (TopCat.ofHom ι) υ
    let ε₁ := extendZero (TopCat.ofHom j) ε
    let γ₂ := γ₁ - thomCochain q hn ω υ₁ - coboundary ε₁
    let ξ₂ := ξ - coboundary η₁ + coboundary υ₁
    have hξ₂ : IsCocycle ξ₂ := fun σ ↦ by
      have h₀ : coboundary ξ = 0 := funext hξ
      rw [coboundary_add, coboundary_sub, coboundary_coboundary, coboundary_coboundary, h₀]
      simp
    have hυ₁ (t) : υ₁ (push (TopCat.ofHom ι) t) = υ t := extendZero_push _ υ t
    obtain ⟨a, ha⟩ := hξ₂.exists_relRepresents (k := k) (M := ModuleCat.of k k) (A := S)
      (hιS fun t ↦ by
        change (ξ - coboundary η₁) _ + coboundary υ₁ _ = 0
        rw [hξS, zero_add, coboundary_extendZero_push hι, hυ])
    refine ⟨a, ?_⟩
    have hγ₂S (t) : γ₂ (push (TopCat.ofHom j) t) = 0 := by
      have h₁ := congrFun hε' t
      have h₂ : coboundary ε₁ (push (TopCat.ofHom j) t) = coboundary ε t :=
        coboundary_extendZero_push hj ε t
      change γ₁ _ - thomCochain q hn ω υ₁ _ - coboundary ε₁ _ = 0
      rw [h₂, h₁, thomCochain_push q hq hn ω, funext hυ₁]
      exact sub_self _
    have hγ₂Z (σ) (hσ : Inside Z σ) : γ₂ σ = 0 := by
      change γ₁ _ - thomCochain q hn ω υ₁ _ - coboundary ε₁ _ = 0
      rw [hγ₁Z σ hσ, thomCochain_eq_zero q hn hω.vanishesOn υ₁ hσ,
        coboundary_eq_zero (hext hε) hσ, sub_zero, sub_zero]
    have hγ₂ : coboundary γ₂ = χ - thomCochain q h ω ξ₂ := by
      rw [coboundary_sub, coboundary_sub, hγ₁, coboundary_thomCochain q hn h hω.isCocycle,
        coboundary_coboundary, thomCochain_add]
      abel
    refine unionCup_eq_of_coboundary (hS.preimage q.continuous) hZ h
      (ha.push (X := TopCat.of T) (TopCat.ofHom q) (mapsTo_preimage' q S)) hω hχ (θ := -γ₂)
      (hjS fun t ↦ ?_) ((vanishesOn_iff (A := Z) _).2 fun σ hσ ↦ ?_) ?_
    · rw [Pi.neg_apply, hγ₂S, neg_zero]
    · rw [Pi.neg_apply, hγ₂Z σ hσ, neg_zero]
    · have h₀ : coboundary (0 : Sing (TopCat.of T) (l + 1) → k) = 0 := by ext; simp [coboundary]
      rw [← zero_sub, coboundary_sub, hγ₂, h₀, zero_sub, neg_sub]
      rfl

end Pairs

end TopComb.InvolutionSignature
