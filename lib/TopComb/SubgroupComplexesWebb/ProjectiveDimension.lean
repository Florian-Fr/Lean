module

public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow
public import TopComb.SubgroupComplexesWebb.CohomologyFormula
public import TopComb.SubgroupComplexesWebb.VirtualProjectivity

/-!
# Dimensions of projective modules and Brown's theorem

Let `k` be a finite field of characteristic `p`. The order of a Sylow `p`-subgroup `S` of a finite
group `G` divides the dimension of every finite-dimensional projective representation of `G` over
`k`. Together with Webb's theorem this gives a second proof of the theorem of K. S. Brown that the
Euler characteristic of `S_p(G)` is congruent to one modulo the order of `S`.

* `TopComb.SubgroupComplexes.natCard_mul_finrank_map_norm_le`: for a finite `p`-group `S` and an
  invariant subspace `U` of a representation the dimension of `U` is at least `|S|` times the
  dimension of the image of `U` under the norm `∑ s, s`.
* `TopComb.SubgroupComplexes.natCard_dvd_finrank_of_projective`: the divisibility for projective
  representations.
* `TopComb.SubgroupComplexes.natCard_dvd_eulerChar_sub_one_of_hasContractibleFixedPoints`: **Brown's
  theorem as a corollary of Webb's theorem**, for all finite posets with an action of `G` such that
  the fixed points of the `p`-subgroups `H ≠ 1` are contractible.

## References

* K. S. Brown, *Euler characteristics of groups: the `p`-fractional part*, Invent. Math. 29 (1975),
  1–5.
* P. J. Webb, *A split exact sequence of Mackey functors*, Comment. Math. Helv. 66 (1991), 34–69.
-/

@[expose] public section

universe u v w

noncomputable section

open CategoryTheory CategoryTheory.Limits MulAction TauCeti.AbstractSimplicialComplex

namespace TopComb.SubgroupComplexes

/-! ### The norm of a `p`-group -/

section Norm

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [Finite k]
  {S : Type v} [Group S] [Fintype S] {V : Type w} [AddCommGroup V] [Module k V]

omit [Finite k] [Fintype S] in
theorem permRep_apply_smul {X : Type*} [MulAction S X] (s : S) (c : X →₀ k) (x : X) :
    permRep k S X s c (s • x) = c x :=
  Finsupp.mapDomain_apply_of_injective (MulAction.injective s) c x

/-- The norm `∑ s, s` of a finite group, as an endomorphism of a representation. -/
def normEnd (ρ : Representation k S V) : V →ₗ[k] V := ∑ s, ρ s

omit [Finite k] in
theorem normEnd_apply (ρ : Representation k S V) (v : V) : normEnd ρ v = ∑ s, ρ s v :=
  LinearMap.sum_apply ..

omit [Fintype S] in
/-- Invariant subspaces `U ≠ 0` of the permutation module of a finite set contain a fixed vector
that is not zero, for a finite `p`-group and a finite field of characteristic `p`. -/
theorem exists_fixed_ne_zero (hS : IsPGroup p S) {X : Type*} [Finite X] [MulAction S X]
    (U : Submodule k (X →₀ k)) (hU : ∀ s, ∀ c ∈ U, permRep k S X s c ∈ U) (hne : U ≠ ⊥) :
    ∃ c ∈ U, c ≠ 0 ∧ ∀ s, permRep k S X s c = c := by
  let _ : MulAction S U :=
    { smul := fun s c => ⟨permRep k S X s c.1, hU s c.1 c.2⟩
      one_smul := fun c => Subtype.ext (by
        change permRep k S X 1 c.1 = c.1
        rw [map_one, one_apply_eq_self])
      mul_smul := fun s t c => Subtype.ext (by
        change permRep k S X (s * t) c.1 = permRep k S X s (permRep k S X t c.1)
        rw [map_mul, mul_apply_eq_comp]) }
  have hfin : Finite (X →₀ k) := .of_injective (fun c => (c : X → k)) DFunLike.coe_injective
  have hcard : p ∣ Nat.card U := by
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hne
    have h1 : p ∣ Nat.card k := by
      have := Fintype.ofFinite k
      rw [Nat.card_eq_fintype_card]
      exact (CharP.cast_eq_zero_iff k p _).1 (FiniteField.cast_card_eq_zero k)
    rw [Module.natCard_eq_pow_finrank (K := k)]
    exact dvd_pow h1 (Module.finrank_pos (R := k) (M := U)).ne'
  obtain ⟨c, hc, hne'⟩ := hS.exists_fixed_point_of_prime_dvd_card_of_fixed_point U hcard
    (a := 0) fun s => Subtype.ext (map_zero (permRep k S X s))
  exact ⟨c.1, c.2, fun h => hne' (Subtype.ext h.symm), fun s => congrArg Subtype.val (hc s)⟩

/-- **The dimension of an invariant subspace** is at least the order of the `p`-group times the
dimension of the image under the norm. -/
theorem natCard_mul_finrank_map_norm_le (hS : IsPGroup p S) (ρ : Representation k S V)
    [Module.Finite k V] (U : Submodule k V) (hU : ∀ s, ∀ v ∈ U, ρ s v ∈ U) :
    Nat.card S * Module.finrank k (U.map (normEnd ρ)) ≤ Module.finrank k U := by
  let r := Module.finrank k (U.map (normEnd ρ))
  let b : Module.Basis (Fin r) k (U.map (normEnd ρ)) := Module.finBasis k _
  choose u hu hub using fun i => (Submodule.mem_map.1 (b i).2)
  let _ : MulAction S (S × Fin r) :=
    { smul := fun s x => (s * x.1, x.2)
      one_smul := fun x => Prod.ext (one_mul x.1) rfl
      mul_smul := fun s t x => Prod.ext (mul_assoc s t x.1) rfl }
  let Φ : (S × Fin r →₀ k) →ₗ[k] V := Finsupp.linearCombination k fun x => ρ x.1 (u x.2)
  have hΦs (s : S) (c) : Φ (permRep k S _ s c) = ρ s (Φ c) := by
    refine LinearMap.congr_fun (f := Φ ∘ₗ permRep k S _ s) (g := ρ s ∘ₗ Φ) ?_ c
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine (congrArg Φ (permRep_single s x 1)).trans
      ((Finsupp.linearCombination_single ..).trans ?_)
    refine Eq.trans ?_ (congrArg (ρ s) (Finsupp.linearCombination_single ..)).symm
    rw [one_smul, one_smul]
    change ρ (s * x.1) _ = _
    rw [map_mul, mul_apply_eq_comp]
    rfl
  have hΦU (c) : Φ c ∈ U := by
    refine Submodule.finsuppSum_mem _ _ _ _ fun x _ => U.smul_mem _ (hU _ _ (hu _))
  have hker : LinearMap.ker Φ = ⊥ := by
    by_contra hne
    obtain ⟨c, hc, hc0, hcs⟩ := exists_fixed_ne_zero hS (LinearMap.ker Φ)
      (fun s c hc => by rw [LinearMap.mem_ker, hΦs, LinearMap.mem_ker.1 hc, map_zero]) hne
    have hval (s : S) (i : Fin r) : c (s, i) = c (1, i) := by
      have h1 := permRep_apply_smul s c (1, i)
      rw [hcs s, show s • ((1, i) : S × Fin r) = (s * 1, i) from rfl, mul_one] at h1
      exact h1
    have h1 : ∑ i, c (1, i) • b i = 0 := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum, Submodule.coe_zero, ← LinearMap.mem_ker.1 hc]
      refine Eq.trans ?_ ((Finsupp.linearCombination_apply k c).trans
        (Finsupp.sum_fintype c _ fun _ => zero_smul _ _)).symm
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, ← hub i, normEnd_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hval s i]
    have h2 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h1
    exact hc0 (Finsupp.ext fun x => (hval x.1 x.2).trans (h2 x.2))
  have h3 := LinearMap.finrank_le_finrank_of_injective (f := Φ.codRestrict U hΦU)
    (LinearMap.ker_eq_bot.1 (by rw [LinearMap.ker_codRestrict, hker]))
  rwa [Module.finrank_finsupp_self, Fintype.card_prod, Fintype.card_fin,
    ← Nat.card_eq_fintype_card] at h3

omit [Finite k] in
/-- For a finite set with a free action the dimension of the permutation module is at most the order
of the group times the dimension of the image of the norm. -/
theorem natCard_le_mul_finrank_range_norm (X : Type*) [Finite X] [MulAction S X]
    (hX : ∀ x : X, stabilizer S x = ⊥) :
    Nat.card X ≤ Nat.card S * Module.finrank k (LinearMap.range (normEnd (permRep k S X))) := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient S X)
  let n (ω : orbitRel.Quotient S X) : X →₀ k := normEnd (permRep k S X) (Finsupp.single ω.out 1)
  have h2 (ω' ω : orbitRel.Quotient S X) : n ω' ω.out = if ω' = ω then 1 else 0 := by
    change normEnd (permRep k S X) (Finsupp.single ω'.out 1) ω.out = _
    rw [normEnd_apply, Finsupp.finsetSum_apply]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single 1, map_one, one_apply_eq_self, Finsupp.single_eq_same]
      · intro s _ hs
        rw [permRep_single, Finsupp.single_eq_of_ne]
        exact fun h => hs (Subgroup.mem_bot.1 (hX ω'.out ▸ mem_stabilizer_iff.2 h.symm))
      · exact fun h => (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [permRep_single, Finsupp.single_eq_of_ne]
      intro h'
      refine h ?_
      rw [← Quotient.out_eq ω', ← Quotient.out_eq ω]
      have h4 : ω.out ∈ orbit S ω'.out := ⟨s, h'.symm⟩
      exact (Quotient.sound h4).symm
  have hn : LinearIndependent k n := by
    refine Fintype.linearIndependent_iff.2 fun a ha ω => ?_
    have h1 := congrArg (fun c : X →₀ k => c ω.out) ha
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, h2, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finsupp.coe_zero,
      Pi.zero_apply] at h1
    exact h1
  have h1 : Fintype.card (orbitRel.Quotient S X) ≤
      Module.finrank k (LinearMap.range (normEnd (permRep k S X))) := by
    rw [← finrank_span_eq_card hn]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨ω, rfl⟩
    exact LinearMap.mem_range_self _ _
  rw [Nat.card_congr (selfEquivOrbitsQuotientProd hX), Nat.card_prod, mul_comm,
    Nat.card_eq_fintype_card (α := orbitRel.Quotient S X)]
  exact Nat.mul_le_mul_left _ h1

end Norm

/-! ### Projective representations -/

section Projective

/-- The set `G × α` with the action of `G` by left multiplication on the first factor. -/
def FreeGSet (G α : Type*) : Type _ := G × α

instance (G α : Type*) [Group G] : MulAction G (FreeGSet G α) where
  smul g x := (g * x.1, x.2)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul g h x := Prod.ext (mul_assoc g h x.1) rfl

instance (G α : Type*) [Finite G] [Finite α] : Finite (FreeGSet G α) :=
  inferInstanceAs (Finite (G × α))

theorem stabilizer_freeGSet {G α : Type*} [Group G] (S : Subgroup G) (x : FreeGSet G α) :
    stabilizer S x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun s hs => Subtype.ext ?_
  have h : s • x = x := hs
  exact mul_eq_right.1 (congrArg Prod.fst h)

variable {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [CharP k p] [Finite k] [Group G] [Finite G]

omit [Fact p.Prime] [CharP k p] [Finite k] [Finite G] in
/-- Projective representations are direct summands of permutation modules of free `G`-sets. -/
theorem exists_retract_freeGSet (V : Rep.{u} k G) (hV : Projective V) :
    ∃ (i : V ⟶ Rep.of (permRep k G (FreeGSet G V.V)))
      (q : Rep.of (permRep k G (FreeGSet G V.V)) ⟶ V), i ≫ q = 𝟙 V := by
  let q : Rep.of (permRep k G (FreeGSet G V.V)) ⟶ V :=
    Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (Finsupp.linearCombination k fun x : FreeGSet G V.V => V.ρ x.1 x.2) fun g c => by
        refine LinearMap.congr_fun (f := Finsupp.linearCombination k _ ∘ₗ permRep k G _ g)
          (g := V.ρ g ∘ₗ Finsupp.linearCombination k _) ?_ c
        refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
        refine (congrArg (Finsupp.linearCombination k _) (permRep_single g x 1)).trans
          ((Finsupp.linearCombination_single ..).trans ?_)
        refine Eq.trans ?_ (congrArg (V.ρ g) (Finsupp.linearCombination_single ..)).symm
        rw [one_smul, one_smul]
        change V.ρ (g * x.1) _ = _
        rw [map_mul, mul_apply_eq_comp]
        rfl)
  have hq : Epi q := (Rep.epi_iff_surjective q).2 fun v => ⟨Finsupp.single (1, v) 1, by
    refine (Finsupp.linearCombination_single ..).trans ?_
    rw [one_smul, map_one]
    rfl⟩
  exact ⟨Projective.factorThru (𝟙 V) q, q, Projective.factorThru_comp _ _⟩

/-- **The dimension of a projective representation.** Let `k` be a finite field of characteristic
`p` and let `S` be a `p`-subgroup of a finite group `G`. The order of `S` divides the dimension of
every finite-dimensional projective representation of `G` over `k`. -/
theorem natCard_dvd_finrank_of_projective {S : Subgroup G} (hS : IsPGroup p S) (V : Rep.{u} k G)
    [Module.Finite k V.V] (hV : Projective V) : Nat.card S ∣ Module.finrank k V.V := by
  classical
  have := Fintype.ofFinite S
  have : Finite V.V := Module.finite_of_finite k
  have := Fintype.ofFinite (FreeGSet G V.V)
  obtain ⟨i, q, hiq⟩ := exists_retract_freeGSet V hV
  let i' : V.V →ₗ[k] (FreeGSet G V.V →₀ k) := i.hom.toLinearMap
  let q' : (FreeGSet G V.V →₀ k) →ₗ[k] V.V := q.hom.toLinearMap
  have hiq' (v : V.V) : q' (i' v) = v := congrArg (fun f => f.hom v) hiq
  let U := LinearMap.range i'
  let W := LinearMap.ker q'
  have hUW : IsCompl U W := by
    refine IsCompl.of_eq ((Submodule.eq_bot_iff _).2 ?_) (eq_top_iff.2 fun c _ => ?_)
    · rintro _ ⟨⟨v, rfl⟩, hv⟩
      rw [← hiq' v, LinearMap.mem_ker.1 hv, map_zero]
    · rw [← add_sub_cancel (i' (q' c)) c]
      refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _) ?_
      rw [LinearMap.mem_ker, map_sub, hiq', sub_self]
  let ν := normEnd (permRep k S (FreeGSet G V.V))
  have hU : Nat.card S * Module.finrank k (U.map ν) ≤ Module.finrank k U :=
    natCard_mul_finrank_map_norm_le hS (permRep k S (FreeGSet G V.V)) U (by
    rintro s _ ⟨v, rfl⟩
    exact ⟨V.ρ s.1 v, Rep.hom_comm_apply i s.1 v⟩)
  have hW : Nat.card S * Module.finrank k (W.map ν) ≤ Module.finrank k W :=
    natCard_mul_finrank_map_norm_le hS (permRep k S (FreeGSet G V.V)) W (by
    intro s c hc
    refine LinearMap.mem_ker.2 ((Rep.hom_comm_apply q s.1 c).trans ?_)
    exact (congrArg (V.ρ s.1) (LinearMap.mem_ker.1 hc)).trans (map_zero _))
  have hF : Nat.card (FreeGSet G V.V) ≤ Nat.card S * Module.finrank k (LinearMap.range ν) :=
    natCard_le_mul_finrank_range_norm (k := k) (S := S) (FreeGSet G V.V)
    fun x => stabilizer_freeGSet S x
  have h1 := Submodule.finrank_add_eq_of_isCompl hUW
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card] at h1
  have h2 : Module.finrank k (LinearMap.range ν) ≤
      Module.finrank k (U.map ν) + Module.finrank k (W.map ν) := by
    rw [LinearMap.range_eq_map, ← hUW.sup_eq_top, Submodule.map_sup]
    exact Submodule.finrank_add_le_finrank_add_finrank _ _
  have h3 : Module.finrank k U = Module.finrank k V.V :=
    LinearMap.finrank_range_of_inj (Function.LeftInverse.injective hiq')
  have h4 := hF.trans (Nat.mul_le_mul_left _ h2)
  rw [mul_add] at h4
  exact ⟨Module.finrank k (U.map ν), by rw [← h3]; exact le_antisymm (by omega) hU⟩

end Projective

/-! ### Brown's theorem -/

section Brown

attribute [local instance] Abelian.hasFiniteBiproducts

section Finrank

variable {k G : Type u} [Field k] [Group G]

theorem finrank_biprod (X Y : Rep.{u} k G) [Module.Finite k X.V] [Module.Finite k Y.V] :
    Module.finrank k (X ⊞ Y).V = Module.finrank k X.V + Module.finrank k Y.V := by
  let f₁ := (biprod.fst : X ⊞ Y ⟶ X).hom.toLinearMap
  let f₂ := (biprod.snd : X ⊞ Y ⟶ Y).hom.toLinearMap
  let g₁ := (biprod.inl : X ⟶ X ⊞ Y).hom.toLinearMap
  let g₂ := (biprod.inr : Y ⟶ X ⊞ Y).hom.toLinearMap
  have h₁ (x) : f₁ (g₁ x) = x :=
    congrArg (fun f : X ⟶ X => f.hom x) (biprod.inl_fst (X := X) (Y := Y))
  have h₂ (x) : f₂ (g₁ x) = 0 :=
    congrArg (fun f : X ⟶ Y => f.hom x) (biprod.inl_snd (X := X) (Y := Y))
  have h₃ (y) : f₁ (g₂ y) = 0 :=
    congrArg (fun f : Y ⟶ X => f.hom y) (biprod.inr_fst (X := X) (Y := Y))
  have h₄ (y) : f₂ (g₂ y) = y :=
    congrArg (fun f : Y ⟶ Y => f.hom y) (biprod.inr_snd (X := X) (Y := Y))
  let e : (X ⊞ Y).V ≃ₗ[k] X.V × Y.V := LinearEquiv.ofLinearMap (f₁.prod f₂) (g₁.coprod g₂)
    (LinearMap.ext fun v => Prod.ext
      ((map_add f₁ (g₁ v.1) (g₂ v.2)).trans (by rw [h₁, h₃, add_zero]; rfl))
      ((map_add f₂ (g₁ v.1) (g₂ v.2)).trans (by rw [h₂, h₄, zero_add]; rfl)))
    (LinearMap.ext fun v =>
      congrArg (fun f : X ⊞ Y ⟶ X ⊞ Y => f.hom v) (biprod.total (X := X) (Y := Y)))
  rw [e.finrank_eq, Module.finrank_prod]

theorem finrank_finBiproduct {N : ℕ} (X : Fin N → Rep.{u} k G) [∀ i, Module.Finite k (X i).V] :
    Module.finrank k (⨁ X).V = ∑ i, Module.finrank k (X i).V :=
  have (i : Fin N) : Module.Finite k ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).obj (X i)) :=
    inferInstanceAs (Module.Finite k (X i).V)
  finrank_map_eq_sum (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)) (fun i => biproduct.π X i)
    (fun i => biproduct.ι X i) (fun i => biproduct.ι_π_self X i)
    (fun _ _ h => biproduct.ι_π_ne X h) biproduct.total

theorem finite_finBiproduct {N : ℕ} (X : Fin N → Rep.{u} k G) [∀ i, Module.Finite k (X i).V] :
    Module.Finite k (⨁ X).V := by
  refine Module.Finite.of_injective (LinearMap.pi fun i => (biproduct.π X i).hom.toLinearMap) ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := congrArg (fun f : ⨁ X ⟶ ⨁ X => f.hom.toLinearMap v) (biproduct.total (f := X))
  refine h1.symm.trans ?_
  rw [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact (congrArg (biproduct.ι X i).hom (congrFun hv i)).trans (map_zero _)

end Finrank

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G] {P : Type u} [PartialOrder P]
  [Finite P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]

/-- The Euler characteristic of the order complex of a finite poset in terms of the numbers of the
chains with `n` elements, including the empty chain. -/
theorem sum_neg_one_pow_mul_natCard_posetChain (P : Type*) [PartialOrder P] [Finite P] {N : ℕ}
    (hN : Nat.card P < N) :
    ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Nat.card (PosetChain P n) =
      1 - (orderComplex P).eulerChar := by
  classical
  have := Fintype.ofFinite P
  let A : Finset (Finset P) := Finset.univ.filter fun s => IsChain (· ≤ ·) (s : Set P)
  have h1 : ∑ s ∈ A, (-1 : ℤ) ^ s.card =
      ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Nat.card (PosetChain P n) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range N) fun s _ =>
      Finset.mem_range.2 (((Finset.card_le_univ s).trans_eq Nat.card_eq_fintype_card.symm).trans_lt
        hN)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_congr rfl fun s hs => congrArg ((-1 : ℤ) ^ ·) (Finset.mem_filter.1 hs).2,
      Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have h2 : (orderComplex P).eulerChar = ∑ s ∈ A.erase ∅, (-1 : ℤ) ^ (s.card + 1) := by
    rw [AbstractSimplicialComplex.eulerChar_def, PreAbstractSimplicialComplex.eulerChar_def]
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_bij (fun σ _ => σ.1) (fun σ _ => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun s hs => ?_) fun _ _ => rfl
    · have := mem_orderComplex_iff.1 σ.2
      exact Finset.mem_erase.2 ⟨this.1.ne_empty, Finset.mem_filter.2 ⟨Finset.mem_univ _, this.2⟩⟩
    · have hs' := Finset.mem_erase.1 hs
      exact ⟨⟨s, mem_orderComplex_iff.2 ⟨Finset.nonempty_iff_ne_empty.2 hs'.1,
        (Finset.mem_filter.1 hs'.2).2⟩⟩, Finset.mem_univ _, rfl⟩
  rw [← h1, h2, ← Finset.add_sum_erase A _ (a := ∅) (by simp [A])]
  simp [pow_succ]

/-- **Brown's theorem as a corollary of Webb's theorem.** Let `P` be a finite poset with an action
of a finite group `G` such that the fixed points of all `p`-subgroups `H ≠ 1` are contractible. The
Euler characteristic of the order complex of `P` is congruent to one modulo the order of every
`p`-subgroup of `G`. The alternating sum of the dimensions of the modules of chains is that of the
projective modules in Webb's theorem, and the order of the subgroup divides their dimensions. -/
theorem natCard_dvd_eulerChar_sub_one_of_hasContractibleFixedPoints
    (hP : HasContractibleFixedPoints p G P) {S : Subgroup G} (hS : IsPGroup p S) :
    (Nat.card S : ℤ) ∣ (orderComplex P).eulerChar - 1 := by
  let k := ULift.{u} (ZMod p)
  have : CharP k p := inferInstance
  obtain ⟨Q, A, hQ, ⟨h⟩, ⟨e⟩⟩ := exists_iso_biprod_projective_posetChainComplex
    (isPLocal_of_charP p k) (hasFiniteExchange_of_isArtinianRing k) hP
  let C := posetChainComplex k G P
  have hC (n : ℕ) : Module.Finite k (C.X n).V :=
    inferInstanceAs (Module.Finite k (PosetChain P n →₀ k))
  have hdim (n : ℕ) : Module.finrank k (C.X n).V = Nat.card (PosetChain P n) := by
    have := Fintype.ofFinite (PosetChain P n)
    rw [Nat.card_eq_fintype_card]
    exact Module.finrank_finsupp_self k
  have hQfin (n : ℕ) : Module.Finite k (Q.X n).V := by
    have h1 : (biprod.inl ≫ e.inv).f n ≫ (e.hom ≫ biprod.fst).f n = 𝟙 (Q.X n) := by
      rw [← HomologicalComplex.comp_f, Category.assoc, e.inv_hom_id_assoc, biprod.inl_fst,
        HomologicalComplex.id_f]
    exact Module.Finite.of_injective ((biprod.inl ≫ e.inv).f n).hom.toLinearMap
      (Function.LeftInverse.injective (g := ((e.hom ≫ biprod.fst).f n).hom)
        fun v => congrArg (fun f => f.hom v) h1)
  let N := Nat.card P + 1
  obtain ⟨E⟩ := nonempty_iso_even_odd_of_iso_biprod e h (N := N) fun n hn => by
    have h1 : IsEmpty (PosetChain P n) := ⟨fun s => by
      have h2 := Nat.card_le_card_of_injective (Subtype.val : s.1 → P) Subtype.val_injective
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, s.2.2] at h2
      omega⟩
    exact Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
      (Finsupp.lhom_ext' fun s => h1.elim s))
  have h1 := ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapIso E).toLinearEquiv.finrank_eq
  have hf1 : Module.Finite k (evenPart C N).V := finite_finBiproduct _
  have hf2 : Module.Finite k (oddPart C N).V := finite_finBiproduct _
  have hf3 : Module.Finite k (evenPart Q N).V := finite_finBiproduct _
  have hf4 : Module.Finite k (oddPart Q N).V := finite_finBiproduct _
  have h2 : Module.finrank k (evenPart C N).V + Module.finrank k (oddPart Q N).V =
      Module.finrank k (oddPart C N).V + Module.finrank k (evenPart Q N).V :=
    (finrank_biprod _ _).symm.trans (h1.trans (finrank_biprod _ _))
  have hd1 : Nat.card S ∣ Module.finrank k (evenPart Q N).V :=
    natCard_dvd_finrank_of_projective hS _ (projective_finBiproduct _ fun _ => hQ _)
  have hd2 : Nat.card S ∣ Module.finrank k (oddPart Q N).V :=
    natCard_dvd_finrank_of_projective hS _ (projective_finBiproduct _ fun _ => hQ _)
  have h3 := sum_neg_one_pow_mul_natCard_posetChain P (N := 2 * N) (by omega)
  have h4 : ∑ n ∈ Finset.range (2 * N), (-1 : ℤ) ^ n * Nat.card (PosetChain P n) =
      Module.finrank k (evenPart C N).V - Module.finrank k (oddPart C N).V := by
    rw [sum_range_two_mul, finrank_finBiproduct, finrank_finBiproduct,
      Fin.sum_univ_eq_sum_range (fun i => Module.finrank k (C.X (2 * i)).V) N,
      Fin.sum_univ_eq_sum_range (fun i => Module.finrank k (C.X (2 * i + 1)).V) N]
    have h7 (x : ℕ) : (-1 : ℤ) ^ (2 * x) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    simp only [hdim, pow_succ, h7, one_mul, neg_mul, Finset.sum_neg_distrib, Nat.cast_sum,
      sub_eq_add_neg]
  have h5 : (orderComplex P).eulerChar - 1 =
      Module.finrank k (oddPart Q N).V - Module.finrank k (evenPart Q N).V := by
    have h6 : (Module.finrank k (evenPart C N).V : ℤ) + Module.finrank k (oddPart Q N).V =
      Module.finrank k (oddPart C N).V + Module.finrank k (evenPart Q N).V := by exact_mod_cast h2
    linarith
  rw [h5]
  exact dvd_sub (Int.natCast_dvd_natCast.2 hd2) (Int.natCast_dvd_natCast.2 hd1)

end Brown

end TopComb.SubgroupComplexes
