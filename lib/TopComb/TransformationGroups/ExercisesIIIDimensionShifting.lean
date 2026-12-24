module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Coinduced
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Dimension shifting along a cochain complex with one intermediate cohomology group

For Exercise III.11 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 168. Let `G` be a finite group and let `C⁰ → C¹ → ⋯` be a cochain complex of
`G`-modules without cohomology of `G` in positive degrees, with `H⁰(C) = ℤ` and `Hⁿ(C) = L` as the
only cohomology groups. If the complex of invariants is exact in degrees `> n`, then
`Hʲ(G; L) ≅ Hʲ⁺ⁿ⁺¹(G; ℤ)` for `j > 0`.

* `isZero_groupCohomology_succ_of_sum`: a `G`-module with an endomorphism of trace `1` has no
  cohomology in positive degrees;
* `isZero_groupCohomology_one_of_invariants`: `H¹(G; A) = 0` for `0 → A → B → C → 0` with
  `H¹(G; B) = 0` and `Bᴳ → Cᴳ` surjective;
* `nonempty_groupCohomology_linearEquiv_of_complex`: the statement on complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Function Module

namespace TopComb.GroupCohomology

variable {k G : Type} [CommRing k] [Group G]

/-- **Modules with an endomorphism of trace one.** If `φ` is an endomorphism of the module `A` with
`∑ g φ g⁻¹ = 1`, then `Hʲ(G; A) = 0` for `j > 0`: `A` is a direct summand of a coinduced module. -/
theorem isZero_groupCohomology_succ_of_sum [Fintype G] (A : Rep.{0} k G) (φ : A →ₗ[k] A)
    (hφ : ∀ a : A, ∑ g : G, A.ρ g⁻¹ (φ (A.ρ g a)) = a) (j : ℕ) :
    IsZero (groupCohomology A (j + 1)) := by
  let i : A ⟶ Rep.coindBot k G A :=
    Rep.coindBotUnit A ≫ (Rep.coindBotFunctor k G).map (ModuleCat.ofHom φ)
  let r : Rep.coindBot k G A ⟶ A := Rep.ofHom
    { toLinearMap := ∑ g : G, A.ρ g⁻¹ ∘ₗ LinearMap.proj g ∘ₗ Submodule.subtype _
      isIntertwining' := fun h => by
        refine LinearMap.ext fun F => ?_
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_
        change A.ρ g⁻¹ (((Rep.coindBot k G A).ρ h F).1 g) = A.ρ h (A.ρ (g * h)⁻¹ (F.1 (g * h)))
        have h1 : ((Rep.coindBot k G A).ρ h F).1 g = F.1 (g * h) := rfl
        rw [h1, ← mul_apply_eq_comp, ← map_mul, mul_inv_rev, mul_inv_cancel_left] }
  have h : i ≫ r = 𝟙 A := by
    ext a
    refine Eq.trans ?_ (hφ a)
    change (∑ g : G, A.ρ g⁻¹ ∘ₗ LinearMap.proj g ∘ₗ Submodule.subtype _) _ = _
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact congrArg (fun b => A.ρ g⁻¹ (φ b)) (Rep.coindBotUnit_hom_apply_coe A a g)
  have h1 : (groupCohomology.functor k G (j + 1)).map i ≫
      (groupCohomology.functor k G (j + 1)).map r = 𝟙 _ := by
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  have h2 : IsZero ((groupCohomology.functor k G (j + 1)).obj (Rep.coindBot k G A)) :=
    groupCohomology.isZero_coindBot_succ _ _
  refine (IsZero.iff_id_eq_zero _).2 (h1.symm.trans ?_)
  rw [h2.eq_zero_of_src ((groupCohomology.functor k G (j + 1)).map r), comp_zero]

/-- **First cohomology of a kernel.** For a short exact sequence `0 → A → B → C → 0` with
`H¹(G; B) = 0` for which every invariant element of `C` is the image of an invariant element of `B`,
`H¹(G; A) = 0`. -/
theorem isZero_groupCohomology_one_of_invariants {S : ShortComplex (Rep.{0} k G)}
    (hS : S.ShortExact) (h1 : IsZero (groupCohomology S.X₂ 1))
    (hinv : ∀ c ∈ S.X₃.ρ.invariants, ∃ b ∈ S.X₂.ρ.invariants, S.g.hom b = c) :
    IsZero (groupCohomology S.X₁ 1) := by
  have h2 := groupCohomology.epi_δ_of_isZero hS 0 h1
  have h3 : Epi (groupCohomology.map (MonoidHom.id G) S.g 0) := by
    rw [← epi_comp_iff_of_epi (groupCohomology.H0Iso S.X₂).inv,
      ← epi_comp_iff_of_isIso _ (groupCohomology.H0Iso S.X₃).hom, Category.assoc,
      groupCohomology.map_id_comp_H0Iso_hom, Iso.inv_hom_id_assoc, ModuleCat.epi_iff_surjective]
    rintro ⟨c, hc⟩
    obtain ⟨b, hb, rfl⟩ := hinv c hc
    exact ⟨⟨b, hb⟩, rfl⟩
  have h4 : groupCohomology.map (MonoidHom.id G) S.g 0 ≫ groupCohomology.δ hS 0 1 rfl = 0 :=
    (groupCohomology.mapShortComplex₃ hS rfl).zero
  have h5 : groupCohomology.δ hS 0 1 rfl = 0 := by
    rwa [← cancel_epi (groupCohomology.map (MonoidHom.id G) S.g 0), comp_zero]
  exact IsZero.of_epi_eq_zero _ h5

/-- Compositions which vanish on elements. -/
theorem comp_eq_zero_of_forall {A B C : Rep.{0} k G} (f : A ⟶ B) (g : B ⟶ C)
    (h : ∀ a : A, g.hom (f.hom a) = 0) : f ≫ g = 0 := by
  ext a
  exact h a

/-- Short exact sequences of representations, on elements. -/
theorem shortExact_of_forall {A B C : Rep.{0} k G} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hf : Injective f.hom) (hg : Surjective g.hom)
    (h : ∀ b : B, g.hom b = 0 → ∃ a : A, f.hom a = b) :
    (ShortComplex.mk f g w).ShortExact where
  exact := by
    refine ((ShortComplex.mk f g w).exact_map_iff_of_faithful
      (forget₂ (Rep k G) (ModuleCat k))).1 ?_
    rw [ShortComplex.moduleCat_exact_iff]
    exact h
  mono_f := (Rep.mono_iff_injective _).2 hf
  epi_g := (Rep.epi_iff_surjective _).2 hg

/-! ### Complexes -/

section Complex

variable {C : ℕ → Rep.{0} k G} (d : ∀ q, C q ⟶ C (q + 1)) (hdd : ∀ q, d q ≫ d (q + 1) = 0)

/-- The cocycles of degree `q`. -/
abbrev cocycles (q : ℕ) : Rep.{0} k G :=
  Rep.subrepresentation (C q) (LinearMap.ker (d q).hom.toLinearMap) fun g x hx => by
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    exact (Rep.hom_comm_apply (d q) g x).trans (by
      rw [show (d q).hom x = 0 from hx, map_zero])

/-- The coboundaries of degree `q + 1`. -/
abbrev coboundaries (q : ℕ) : Rep.{0} k G :=
  Rep.subrepresentation (C (q + 1)) (LinearMap.range (d q).hom.toLinearMap) fun g => by
    rintro _ ⟨x, rfl⟩
    exact ⟨(C q).ρ g x, Rep.hom_comm_apply (d q) g x⟩

/-- The differential as a surjection onto the coboundaries. -/
def toCoboundaries (q : ℕ) : C q ⟶ coboundaries d q := Rep.ofHom
  { toLinearMap := (d q).hom.toLinearMap.rangeRestrict
    isIntertwining' := fun g => LinearMap.ext fun x =>
      Subtype.ext (Rep.hom_comm_apply (d q) g x) }

/-- The inclusion of the cocycles. -/
def cocyclesι (q : ℕ) : cocycles d q ⟶ C q := Rep.subtype _ _ _

/-- The inclusion of the coboundaries. -/
def coboundariesι (q : ℕ) : coboundaries d q ⟶ C (q + 1) := Rep.subtype _ _ _

/-- `0 → Zᵠ → Cᵠ → Bᵠ⁺¹ → 0` is short exact. -/
theorem shortExact_cocycles (q : ℕ) :
    ∃ w, (ShortComplex.mk (cocyclesι d q) (toCoboundaries d q) w).ShortExact := by
  refine ⟨comp_eq_zero_of_forall _ _ fun x => Subtype.ext x.2, ?_⟩
  exact shortExact_of_forall _ _ _ Subtype.val_injective (LinearMap.surjective_rangeRestrict _)
    fun b hb => ⟨⟨b, congrArg Subtype.val hb⟩, rfl⟩

include hdd

/-- `0 → Bᵠ⁺¹ → Cᵠ⁺¹ → Bᵠ⁺² → 0` is short exact if the complex is exact in degree `q + 1`. -/
theorem shortExact_coboundaries (q : ℕ)
    (h : ∀ x : C (q + 1), (d (q + 1)).hom x = 0 → ∃ y, (d q).hom y = x) :
    ∃ w, (ShortComplex.mk (coboundariesι d q) (toCoboundaries d (q + 1)) w).ShortExact := by
  refine ⟨?_, ?_⟩
  · refine comp_eq_zero_of_forall _ _ ?_
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (congrArg (fun f : C q ⟶ C (q + 2) => f.hom y) (hdd q))
  · refine shortExact_of_forall _ _ _ Subtype.val_injective (LinearMap.surjective_rangeRestrict _)
      fun b hb => ?_
    obtain ⟨y, hy⟩ := h b (congrArg Subtype.val hb)
    exact ⟨⟨b, y, hy⟩, rfl⟩

omit hdd in
/-- The connecting isomorphism `Hʲ(G; X₃) ≅ Hʲ⁺¹(G; X₁)`, `j > 0`, for a middle term without
cohomology. -/
theorem nonempty_linearEquiv_of_shortExact {S : ShortComplex (Rep.{0} k G)} (hS : S.ShortExact)
    (h : ∀ j, IsZero (groupCohomology S.X₂ (j + 1))) (j : ℕ) :
    Nonempty (groupCohomology S.X₃ (j + 1) ≃ₗ[k] groupCohomology S.X₁ (j + 1 + 1)) :=
  have := groupCohomology.isIso_δ_of_isZero hS (j + 1) (h j) (h (j + 1))
  ⟨(asIso (groupCohomology.δ hS (j + 1) (j + 1 + 1) rfl)).toLinearEquiv⟩

variable (hac : ∀ q j, IsZero (groupCohomology (C q) (j + 1)))

include hac

/-- **The coboundaries below the intermediate degree**: `Hʲ(G; Bᵠ⁺¹) ≅ Hʲ⁺ᵠ⁺¹(G; A)` for `j > 0` if
`0 → A → C⁰ → ⋯ → Cᵠ⁺¹` is exact. -/
theorem nonempty_linearEquiv_coboundaries {A : Rep.{0} k G} (ι : A ⟶ C 0)
    (hι : Injective ι.hom) (hιd : ι ≫ d 0 = 0)
    (h0 : ∀ x : C 0, (d 0).hom x = 0 → ∃ a, ι.hom a = x) (q : ℕ)
    (h1 : ∀ i, i < q → ∀ x : C (i + 1), (d (i + 1)).hom x = 0 → ∃ y, (d i).hom y = x) (j : ℕ) :
    Nonempty (groupCohomology (coboundaries d q) (j + 1) ≃ₗ[k]
      groupCohomology A (j + 1 + q + 1)) := by
  induction q generalizing j with
  | zero =>
    have w : ι ≫ toCoboundaries d 0 = 0 := comp_eq_zero_of_forall _ _ fun a =>
      Subtype.ext (congrArg (fun f : A ⟶ C 1 => f.hom a) hιd)
    exact nonempty_linearEquiv_of_shortExact (S := .mk ι (toCoboundaries d 0) w)
      (shortExact_of_forall _ _ _ hι (LinearMap.surjective_rangeRestrict _)
        fun b hb => h0 b (congrArg Subtype.val hb)) (hac 0) j
  | succ q ih =>
    obtain ⟨w, hw⟩ := shortExact_coboundaries d hdd q (h1 q (Nat.lt_succ_self q))
    obtain ⟨e⟩ := nonempty_linearEquiv_of_shortExact hw (hac (q + 1)) j
    obtain ⟨e'⟩ := ih (fun i hi => h1 i (hi.trans (Nat.lt_succ_self q))) (j + 1)
    rw [show j + 1 + (q + 1) + 1 = j + 1 + 1 + q + 1 by omega]
    exact ⟨e.trans e'⟩

/-- **The cocycles from the intermediate degree on** have no cohomology in positive degrees. -/
theorem isZero_groupCohomology_cocycles {n : ℕ}
    (h2 : ∀ q, n ≤ q → ∀ x : C (q + 1), (d (q + 1)).hom x = 0 → ∃ y, (d q).hom y = x)
    (h3 : ∀ q, n ≤ q → ∀ x ∈ (C (q + 1)).ρ.invariants, (d (q + 1)).hom x = 0 →
      ∃ y ∈ (C q).ρ.invariants, (d q).hom y = x) (j q : ℕ) (hq : n ≤ q) :
    IsZero (groupCohomology (cocycles d q) (j + 1)) := by
  induction j generalizing q with
  | zero =>
    obtain ⟨w, hw⟩ := shortExact_cocycles d q
    refine isZero_groupCohomology_one_of_invariants hw (hac q 0) fun c hc => ?_
    obtain ⟨y, hy, hyc⟩ := h3 q hq c.1 (fun g => congrArg Subtype.val (hc g)) (by
      obtain ⟨_, y, rfl⟩ := c
      exact congrArg (fun f : C q ⟶ C (q + 2) => f.hom y) (hdd q))
    exact ⟨y, hy, Subtype.ext hyc⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := shortExact_cocycles d q
    obtain ⟨e⟩ := nonempty_linearEquiv_of_shortExact hw (hac q) j
    have h4 : LinearMap.range (d q).hom.toLinearMap =
        LinearMap.ker (d (q + 1)).hom.toLinearMap := by
      refine le_antisymm ?_ fun x hx => h2 q hq x hx
      rintro _ ⟨y, rfl⟩
      exact congrArg (fun f : C q ⟶ C (q + 2) => f.hom y) (hdd q)
    have h5 : coboundaries d q = cocycles d (q + 1) := by
      unfold coboundaries cocycles
      congr 1
    have h6 := ih (q + 1) (hq.trans (Nat.le_succ q))
    rw [← h5] at h6
    exact h6.of_iso e.symm.toModuleIso

/-- **Dimension shifting along a complex with one intermediate cohomology group** (Bredon,
*Introduction to Compact Transformation Groups*, Exercise III.11, p. 168). Let
`0 → A → C⁰ → C¹ → ⋯` be a complex of `G`-modules `Cᵠ` without cohomology in positive degrees which
is exact except in degree `n > 0`, where its cohomology is `L`, and let the complex of the
invariants be exact in degrees `> n`. Then `Hʲ(G; L) ≅ Hʲ⁺ⁿ⁺¹(G; A)` for `j > 0`. -/
theorem nonempty_groupCohomology_linearEquiv_of_complex {A L : Rep.{0} k G} (ι : A ⟶ C 0)
    (hι : Injective ι.hom) (hιd : ι ≫ d 0 = 0)
    (h0 : ∀ x : C 0, (d 0).hom x = 0 → ∃ a, ι.hom a = x) (m : ℕ)
    (h1 : ∀ i, i < m → ∀ x : C (i + 1), (d (i + 1)).hom x = 0 → ∃ y, (d i).hom y = x)
    (h2 : ∀ q, m + 1 ≤ q → ∀ x : C (q + 1), (d (q + 1)).hom x = 0 → ∃ y, (d q).hom y = x)
    (h3 : ∀ q, m + 1 ≤ q → ∀ x ∈ (C (q + 1)).ρ.invariants, (d (q + 1)).hom x = 0 →
      ∃ y ∈ (C q).ρ.invariants, (d q).hom y = x)
    (p : cocycles d (m + 1) ⟶ L) (hp : Surjective p.hom)
    (hpd : ∀ z : cocycles d (m + 1), p.hom z = 0 ↔ ∃ y, (d m).hom y = z.1) (j : ℕ) :
    Nonempty (groupCohomology L (j + 1) ≃ₗ[k] groupCohomology A (j + 1 + (m + 1) + 1)) := by
  have hle : LinearMap.range (d m).hom.toLinearMap ≤
      LinearMap.ker (d (m + 1)).hom.toLinearMap := by
    rintro _ ⟨y, rfl⟩
    exact congrArg (fun f : C m ⟶ C (m + 2) => f.hom y) (hdd m)
  let i : coboundaries d m ⟶ cocycles d (m + 1) := Rep.ofHom
    { toLinearMap := Submodule.inclusion hle
      isIntertwining' := fun g => rfl }
  have w : i ≫ p = 0 := by
    refine comp_eq_zero_of_forall _ _ ?_
    rintro ⟨_, y, rfl⟩
    exact (hpd _).2 ⟨y, rfl⟩
  have hS : (ShortComplex.mk i p w).ShortExact := by
    refine shortExact_of_forall _ _ _ (Submodule.inclusion_injective hle) hp
      fun b hb => ?_
    obtain ⟨y, hy⟩ := (hpd b).1 hb
    exact ⟨⟨b.1, y, hy⟩, rfl⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_of_shortExact hS
    (fun j => isZero_groupCohomology_cocycles d hdd hac h2 h3 j (m + 1) le_rfl) j
  obtain ⟨e'⟩ := nonempty_linearEquiv_coboundaries d hdd hac ι hι hιd h0 m h1 (j + 1)
  rw [show j + 1 + (m + 1) + 1 = j + 1 + 1 + m + 1 by omega]
  exact ⟨e.trans e'⟩

end Complex

end TopComb.GroupCohomology
