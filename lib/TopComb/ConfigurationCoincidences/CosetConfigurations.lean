module

public import TopComb.ConfigurationCohomology.Decomposition
public import TopComb.Index.FadellHusseini.VolovikovIndex

/-!
# Families that are injective on the cosets of a subgroup

Let `H` be a subgroup of a finite group `G`. The space `cosetConfiguration V H` of the families
`x : G → V` that are injective on every left coset of `H` contains the configuration space of the
injective families. It is the space of the partition of `G` into the left cosets of `H`, and `G`
acts on it by `(g • x) a = x (g⁻¹ * a)`.

* `subsingleton_cohomology_cosetConfiguration`: if `V` has dimension `d ≥ 2`, the cohomology
  vanishes above the degree `(d - 1) (|G| - |G/H|)`.
* `cosetCoeff χ l x = ∑ a, l (x a) ζ^{χ a}`: the Fourier coefficients of a family; they transform by
  characters.
* `exists_cosetCoeff_ne_zero`: for an elementary abelian group `G` and `H ≠ 1` every family that is
  injective on the cosets of `H` has a nonzero Fourier coefficient for a character that is not
  trivial on `H`.
* `volovikovIndex_cosetConfiguration_le`: so the index of the `G`-space `cosetConfiguration V H` is
  at most `d (|G| - |G/H|)`.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Section 7, where the spaces for the subgroups of order `p` of
`(ℤ/p)^k` are used.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb.ConfigurationCohomology TopComb.Volovikov Finset

namespace TopComb.ConfigurationCoincidences

/-! ### The space and the action -/

section Action

variable {V : Type} {G : Type} [Group G]

variable (V) in
/-- The families `x : G → V` whose restriction to every left coset `a H` of the subgroup `H` is
injective. -/
abbrev cosetConfiguration (H : Subgroup G) : Set (G → V) :=
  blockConfiguration V (QuotientGroup.leftRel H)

variable {H : Subgroup G}

theorem mem_cosetConfiguration {x : G → V} :
    x ∈ cosetConfiguration V H ↔ ∀ a, ∀ h ∈ H, x (a * h) = x a → h = 1 := by
  refine ⟨fun hx a h hh he ↦ ?_, fun hx a b hab he ↦ ?_⟩
  · have h₁ := hx (a * h) a (QuotientGroup.leftRel_apply.2 (by simpa using hh)) he
    exact mul_eq_left.1 h₁
  · have h₁ := hx a (a⁻¹ * b) (QuotientGroup.leftRel_apply.1 hab)
      (by rw [mul_inv_cancel_left]; exact he.symm)
    exact inv_mul_eq_one.1 h₁

/-- **The action on the families that are injective on the left cosets of `H`**:
`(g • x) a = x (g⁻¹ * a)`. -/
instance cosetConfigurationAction : MulAction G (cosetConfiguration V H) where
  smul g x := ⟨fun a ↦ x.1 (g⁻¹ * a), mem_cosetConfiguration.2 fun a h hh he ↦
    mem_cosetConfiguration.1 x.2 (g⁻¹ * a) h hh (by rwa [mul_assoc])⟩
  one_smul x := Subtype.ext (funext fun a ↦ congrArg x.1 (by simp))
  mul_smul g h x := Subtype.ext (funext fun a ↦ congrArg x.1 (by simp [mul_assoc]))

theorem coe_smul_cosetConfiguration (g : G) (x : cosetConfiguration V H) (a : G) :
    (g • x).1 a = x.1 (g⁻¹ * a) := rfl

variable [TopologicalSpace V]

instance continuousConstSMul_cosetConfiguration :
    ContinuousConstSMul G (cosetConfiguration V H) :=
  ⟨fun g ↦ (continuous_reindex fun a ↦ g⁻¹ * a).subtype_mk _⟩

instance continuousSMul_cosetConfiguration [TopologicalSpace G] [DiscreteTopology G] :
    ContinuousSMul G (cosetConfiguration V H) :=
  ⟨continuous_prod_of_discrete_left.2 fun g ↦ continuous_const_smul g⟩

end Action

/-! ### The dimension -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- **The cohomology of the space of the families that are injective on the left cosets of `H`**
vanishes above the degree `(d - 1) (|G| - |G/H|)`, if `V` has dimension `d ≥ 2`. -/
theorem subsingleton_cohomology_cosetConfiguration (R : Type) [CommRing R] {G : Type} [Group G]
    [Finite G] (H : Subgroup G) (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) {i : ℕ}
    (hi : (d - 1) * (Nat.card G - H.index) < i) :
    Subsingleton (CohomologyGroup R (TopCat.of (cosetConfiguration V H)) i) := by
  refine subsingleton_cohomology_blockConfiguration R hd hV _ fun k hk h ↦ ?_
  have h₁ : k + H.index ≤ Nat.card G := hk
  have h₂ : (d - 1) * k ≤ (d - 1) * (Nat.card G - H.index) := Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### Fourier coefficients -/

section Fourier

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [NeZero p]

/-- The Fourier coefficient `∑ a, l (x a) ζ^{χ a}` of the function `a ↦ l (x a)` for a linear
form `l` on `V` and a character `χ : G → ℤ/p`. -/
def cosetCoeff (χ : G →* Multiplicative (ZMod p)) (l : V →L[ℝ] ℝ) (x : G → V) : ℂ :=
  ∑ a : G, (l (x a) : ℂ) * ZMod.stdAddChar (Multiplicative.toAdd (χ a))

theorem continuous_cosetCoeff (χ : G →* Multiplicative (ZMod p)) (l : V →L[ℝ] ℝ) :
    Continuous (cosetCoeff χ l) := by
  unfold cosetCoeff
  fun_prop

/-- Translations multiply the Fourier coefficients by the values of the character. -/
theorem cosetCoeff_translate (χ : G →* Multiplicative (ZMod p)) (l : V →L[ℝ] ℝ) (x : G → V)
    (g : G) : cosetCoeff χ l (fun a ↦ x (g⁻¹ * a)) =
      ζ p ^ (Multiplicative.toAdd (χ g)).val * cosetCoeff χ l x := by
  rw [cosetCoeff, cosetCoeff, ζ_pow_val, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_).symm
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, toAdd_mul, AddChar.map_add_eq_mul]
  ring

/-- Right translations multiply the Fourier coefficients by the inverse values of the character. -/
theorem cosetCoeff_translate_right (χ : G →* Multiplicative (ZMod p)) (l : V →L[ℝ] ℝ) (x : G → V)
    (h : G) : cosetCoeff χ l (fun a ↦ x (a * h)) =
      ZMod.stdAddChar (-Multiplicative.toAdd (χ h)) * cosetCoeff χ l x := by
  rw [cosetCoeff, cosetCoeff, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun a ↦ ?_
  have h₁ : Multiplicative.toAdd (χ a) =
      -Multiplicative.toAdd (χ h) + Multiplicative.toAdd (χ (a * h)) := by
    rw [map_mul, toAdd_mul]
    ring
  rw [h₁, AddChar.map_add_eq_mul, Equiv.coe_mulRight]
  ring

/-- The Fourier coefficients for `χ⁻¹` are the conjugates of those for `χ`. -/
theorem cosetCoeff_inv (χ : G →* Multiplicative (ZMod p)) (l : V →L[ℝ] ℝ) (x : G → V) :
    cosetCoeff χ⁻¹ l x = starRingEnd ℂ (cosetCoeff χ l x) := by
  rw [cosetCoeff, cosetCoeff, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, MonoidHom.inv_apply, toAdd_inv, AddChar.map_neg_eq_conj]

/-- For `p = 2` the Fourier coefficients are real. -/
theorem cosetCoeff_im_eq_zero (hp : p = 2) (χ : G →* Multiplicative (ZMod p)) (l : V →L[ℝ] ℝ)
    (x : G → V) : (cosetCoeff χ l x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← cosetCoeff_inv, hom_inv_eq_self hp]

/-- **A nonzero Fourier coefficient.** Let the characters `G → ℤ/p` separate the points of `G` and
let `H ≠ 1` be a subgroup. A family that is injective on the left cosets of `H` has a nonzero
Fourier coefficient for a character that is not trivial on `H`. -/
theorem exists_cosetCoeff_ne_zero
    (hsep : ∀ g : G, g ≠ 1 → ∃ χ : G →* Multiplicative (ZMod p), χ g ≠ 1)
    {H : Subgroup G} (hH : H ≠ ⊥) {T : Type} (l : T → V →L[ℝ] ℝ)
    (hl : ∀ v, (∀ t, l t v = 0) → v = 0) {x : G → V} (hx : x ∈ cosetConfiguration V H) :
    ∃ χ : G →* Multiplicative (ZMod p), (∃ h ∈ H, χ h ≠ 1) ∧ ∃ t, cosetCoeff χ (l t) x ≠ 0 := by
  have := Fintype.ofFinite (G →* Multiplicative (ZMod p))
  obtain ⟨⟨h, hh⟩, hh'⟩ := H.ne_bot_iff_exists_ne_one.1 hH
  replace hh' : h ≠ 1 := fun h' ↦ hh' (Subtype.ext h')
  by_contra! hcon
  refine hh' (mem_cosetConfiguration.1 hx 1 h hh (sub_eq_zero.1 (hl _ fun t ↦ ?_)))
  have h₁ := eq_zero_of_forall_sum_eq_zero hsep
    (f := fun a : G ↦ (l t (x (a * h)) : ℂ) - (l t (x a) : ℂ)) fun χ ↦ by
      have h₂ : cosetCoeff χ (l t) (fun a ↦ x (a * h)) - cosetCoeff χ (l t) x = 0 := by
        rw [cosetCoeff_translate_right]
        by_cases hχ : χ h = 1
        · rw [hχ, toAdd_one, neg_zero, AddChar.map_zero_eq_one, one_mul, sub_self]
        · rw [hcon χ ⟨h, hh, hχ⟩ t, mul_zero, sub_zero]
      rw [cosetCoeff, cosetCoeff, ← Finset.sum_sub_distrib] at h₂
      simpa only [sub_mul] using h₂
  have h₂ := congrFun h₁ 1
  rw [map_sub]
  exact Complex.ofReal_eq_zero.1 ((Complex.ofReal_sub _ _).trans h₂)

end Fourier

/-! ### Counting characters -/

section Count

variable {G : Type} [CommGroup G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- The number of characters `G → ℤ/p` that are trivial on `H` is the index of `H`, for an
elementary abelian `p`-group `G`. -/
theorem card_hom_trivial_on (hexp : ∀ g : G, g ^ p = 1) (H : Subgroup G) :
    Nat.card {χ : G →* Multiplicative (ZMod p) // ∀ h ∈ H, χ h = 1} = H.index := by
  have h₁ : ∀ q : G ⧸ H, q ^ p = 1 := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (congrArg (QuotientGroup.mk (s := H)) (hexp g))
  refine Eq.trans (Nat.card_congr ?_) (card_hom_eq (p := p) h₁)
  exact
    { toFun χ := QuotientGroup.lift H χ.1 χ.2
      invFun f := ⟨f.comp (QuotientGroup.mk' H), fun h hh ↦ by
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h).2 hh,
          map_one]⟩
      left_inv χ := rfl
      right_inv f := QuotientGroup.monoidHom_ext H rfl }

/-- **Representatives of the characters that are not trivial on `H`**, modulo `χ ~ χ⁻¹`: a set of
`|G| - |G/H|` characters for `p = 2`, and of half as many for odd `p`. -/
theorem exists_character_representatives (hexp : ∀ g : G, g ^ p = 1) (H : Subgroup G) :
    ∃ S : Finset (G →* Multiplicative (ZMod p)), (∀ χ ∈ S, ∃ h ∈ H, χ h ≠ 1) ∧
      (∀ χ : G →* Multiplicative (ZMod p), (∃ h ∈ H, χ h ≠ 1) → χ ∈ S ∨ χ⁻¹ ∈ S) ∧
      #S * periodicityDegree p = Nat.card G - H.index := by
  classical
  have := Fintype.ofFinite (G →* Multiplicative (ZMod p))
  let e := Fintype.equivFin (G →* Multiplicative (ZMod p))
  let T : Finset (G →* Multiplicative (ZMod p)) := univ.filter fun χ ↦ ∃ h ∈ H, χ h ≠ 1
  have hT (χ) : χ ∈ T ↔ ∃ h ∈ H, χ h ≠ 1 := by simp [T]
  have hinv (χ) : χ⁻¹ ∈ T ↔ χ ∈ T := by simp [hT]
  have hcard : #T = Nat.card G - H.index := by
    have h₁ := Finset.card_filter_add_card_filter_not (s := univ)
      (fun χ : G →* Multiplicative (ZMod p) ↦ ∃ h ∈ H, χ h ≠ 1)
    have h₂ : #(univ.filter fun χ : G →* Multiplicative (ZMod p) ↦ ¬ ∃ h ∈ H, χ h ≠ 1) =
        H.index := by
      rw [← card_hom_trivial_on hexp H, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg Finset.card (Finset.filter_congr fun χ _ ↦ ?_)
      push Not
      rfl
    rw [card_univ, ← Nat.card_eq_fintype_card, card_hom_eq hexp, h₂] at h₁
    exact Nat.eq_sub_of_add_eq h₁
  refine ⟨T.filter fun χ ↦ e χ ≤ e χ⁻¹, fun χ hχ ↦ (hT χ).1 (mem_filter.1 hχ).1, fun χ hχ ↦ ?_, ?_⟩
  · rcases le_total (e χ) (e χ⁻¹) with h | h
    · exact Or.inl (mem_filter.2 ⟨(hT χ).2 hχ, h⟩)
    · exact Or.inr (mem_filter.2 ⟨(hinv χ).2 ((hT χ).2 hχ), by rwa [inv_inv]⟩)
  rw [← hcard]
  by_cases hp : p = 2
  · have h₁ : (T.filter fun χ ↦ e χ ≤ e χ⁻¹) = T :=
      Finset.filter_true_of_mem fun χ _ ↦ by rw [hom_inv_eq_self hp]
    rw [h₁, periodicityDegree, ite_eq_left hp, mul_one]
  · have hsplit := Finset.card_filter_add_card_filter_not (s := T) fun χ ↦ e χ ≤ e χ⁻¹
    have hbij : #(T.filter fun χ ↦ ¬ e χ ≤ e χ⁻¹) = #(T.filter fun χ ↦ e χ ≤ e χ⁻¹) := by
      refine Finset.card_nbij' (fun χ ↦ χ⁻¹) (fun χ ↦ χ⁻¹) (fun χ hχ ↦ ?_) (fun χ hχ ↦ ?_)
        (fun χ _ ↦ inv_inv χ) fun χ _ ↦ inv_inv χ
      · obtain ⟨h₁, h₂⟩ := mem_filter.1 hχ
        exact mem_filter.2 ⟨(hinv χ).2 h₁, by rw [inv_inv]; exact (not_le.1 h₂).le⟩
      · obtain ⟨h₁, h₂⟩ := mem_filter.1 hχ
        refine mem_filter.2 ⟨(hinv χ).2 h₁, ?_⟩
        rw [inv_inv, not_le]
        obtain ⟨h, -, hh⟩ := (hT χ).1 h₁
        exact lt_of_le_of_ne h₂ fun h' ↦ hom_inv_ne_self Fact.out hp
          (fun h' ↦ hh (DFunLike.congr_fun h' h)) (e.injective h').symm
    rw [periodicityDegree, ite_eq_right hp]
    omega

end Count

/-! ### The index -/

section Index

variable {G : Type} [CommGroup G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- **The index of the space of the families that are injective on the cosets of `H`.** Let `G` be a
finite elementary abelian `p`-group, `H ≠ 1` a subgroup and `V` a real vector space of dimension
`d`. Then `H^s(BG; 𝔽_p) → H^s(Z_G; 𝔽_p)`, `Z = cosetConfiguration V H`, is not injective for some
`s ≤ d (|G| - |G/H|)`. The Fourier coefficients define a `G`-map from `Z` to the nonzero vectors of
a representation without trivial summands. -/
theorem volovikovIndex_cosetConfiguration_le (hexp : ∀ g : G, g ^ p = 1) {H : Subgroup G}
    (hH : H ≠ ⊥) [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = d) :
    volovikovIndex p G (cosetConfiguration V H) ≤
      ((d * (Nat.card G - H.index) : ℕ) : ℕ∞) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨S, hS, hS', hcard⟩ := exists_character_representatives hexp H
  let b := Module.finBasisOfFinrankEq ℝ V hV
  let l (t : Fin d) : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord t)
  have hl (v : V) (h : ∀ t, l t v = 0) : v = 0 := b.forall_coord_eq_zero_iff.1 h
  have h₁ := volovikovIndex_le_of_characters (p := p) (X := cosetConfiguration V H) mul_comm hexp
    (ι := S × Fin d) (fun j ↦ j.1.1) (fun j hj ↦ by
      obtain ⟨h, -, hh⟩ := hS _ j.1.2
      exact hh (DFunLike.congr_fun hj h))
    (fun j x ↦ cosetCoeff j.1.1 (l j.2) x.1)
    (fun j ↦ (continuous_cosetCoeff _ _).comp continuous_subtype_val)
    (fun j g x ↦ cosetCoeff_translate _ _ x.1 g)
    (fun hp j x ↦ cosetCoeff_im_eq_zero hp _ _ _) fun x ↦ by
      obtain ⟨χ, hχ, t, ht⟩ := exists_cosetCoeff_ne_zero (p := p)
        (fun g hg ↦ exists_hom_ne_one hexp hg) hH l hl x.2
      rcases hS' χ hχ with h | h
      · exact ⟨⟨⟨χ, h⟩, t⟩, ht⟩
      · refine ⟨⟨⟨χ⁻¹, h⟩, t⟩, fun h' ↦ ht ?_⟩
        rw [cosetCoeff_inv] at h'
        exact (map_eq_zero _).1 h'
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_right_comm, hcard,
    mul_comm _ d] at h₁

end Index

end TopComb.ConfigurationCoincidences
