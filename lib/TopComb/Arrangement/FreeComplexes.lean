module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.PrincipalIdealRing

/-!
# Complexes of free modules with isomorphic homology

Let `R` be a principal ideal domain. If the terms of the complex `K` are free, then every family of
homomorphisms `H_i(K) → H_i(L)` is induced by a map of complexes `K → L`
(`TopComb.exists_homologyMap_eq`). Hence two chain complexes of free modules, indexed by `ℕ`, are
homotopy equivalent if their homology modules are isomorphic
(`TopComb.nonempty_homotopyEquiv_of_homology`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v

namespace TopComb

variable {R : Type v} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

section Realize

variable {ι : Type*} {c : ComplexShape ι} (K L : HomologicalComplex (ModuleCat.{v} R) c)
  [∀ i, Module.Free R (K.X i)]

/-- **Homomorphisms of homology modules are induced by maps of complexes**, if the terms of the
first complex are free modules over a principal ideal domain. -/
theorem exists_homologyMap_eq (φ : ∀ i, K.homology i ⟶ L.homology i) :
    ∃ f : K ⟶ L, ∀ i, homologyMap f i = φ i := by
  have hX : ∀ i, Projective (K.X i) := fun i => inferInstance
  have hZ : ∀ i, Projective (K.cycles i) := fun i => by
    have := free_cycles_of_isPrincipalIdealRing K i
    infer_instance
  have hr : ∀ i, ∃ r : K.X i ⟶ K.cycles i, K.iCycles i ≫ r = 𝟙 _ := fun i => by
    have := isSplitMono_iCycles_of_isPrincipalIdealRing K i
    exact ⟨retraction (K.iCycles i), IsSplitMono.id _⟩
  choose r hr using hr
  have ha : ∀ i, ∃ a : K.cycles i ⟶ L.cycles i,
      a ≫ L.homologyπ i = K.homologyπ i ≫ φ i := fun i =>
    ⟨Projective.factorThru (K.homologyπ i ≫ φ i) (L.homologyπ i), Projective.factorThru_comp _ _⟩
  choose a ha using ha
  have hb : ∀ i, ∃ b : K.X i ⟶ L.X i, b ≫ L.toCycles i (c.next i) =
      K.toCycles i (c.next i) ≫ a (c.next i) := by
    intro i
    by_cases hi : c.Rel i (c.next i)
    · let S : ShortComplex (ModuleCat.{v} R) :=
        ShortComplex.mk (L.toCycles i (c.next i)) (L.homologyπ (c.next i))
          (L.toCycles_comp_homologyπ i (c.next i))
      have hS : S.Exact := S.exact_of_g_is_cokernel
        (L.homologyIsCokernel i (c.next i) (c.prev_eq' hi))
      have h : (K.toCycles i (c.next i) ≫ a (c.next i)) ≫ S.g = 0 := by
        change (K.toCycles i (c.next i) ≫ a (c.next i)) ≫ L.homologyπ (c.next i) = 0
        rw [Category.assoc, ha, toCycles_comp_homologyπ_assoc, zero_comp]
      exact ⟨hS.liftFromProjective _ h, hS.liftFromProjective_comp _ h⟩
    · exact ⟨0, by rw [K.toCycles_eq_zero hi, zero_comp, zero_comp]⟩
  choose b hb using hb
  have hι : ∀ i, K.iCycles i ≫ (r i ≫ a i ≫ L.iCycles i +
      (𝟙 _ - r i ≫ K.iCycles i) ≫ b i) = a i ≫ L.iCycles i := by
    intro i
    rw [Preadditive.comp_add, reassoc_of% (hr i), Preadditive.sub_comp, Preadditive.comp_sub,
      Category.assoc, reassoc_of% (hr i), Category.id_comp, sub_self, add_zero]
  let f : K ⟶ L :=
    { f := fun i => r i ≫ a i ≫ L.iCycles i + (𝟙 _ - r i ≫ K.iCycles i) ≫ b i
      comm' := by
        intro i j hij
        obtain rfl : c.next i = j := c.next_eq' hij
        have h₁ : K.d i (c.next i) = K.toCycles i (c.next i) ≫ K.iCycles _ :=
          (K.toCycles_i i _).symm
        have h₂ : L.d i (c.next i) = L.toCycles i (c.next i) ≫ L.iCycles _ :=
          (L.toCycles_i i _).symm
        have h₃ : K.iCycles i ≫ K.toCycles i (c.next i) = 0 := by
          rw [← cancel_mono (K.iCycles _), Category.assoc, K.toCycles_i, K.iCycles_d, zero_comp]
        rw [h₁, Category.assoc, hι, Preadditive.add_comp, Category.assoc, Category.assoc,
          L.iCycles_d, comp_zero, comp_zero, zero_add, h₂, Category.assoc,
          reassoc_of% (hb i), Preadditive.sub_comp, Category.assoc, reassoc_of% h₃, zero_comp,
          comp_zero, sub_zero, Category.id_comp] }
  refine ⟨f, fun i => ?_⟩
  have h : cyclesMap f i = a i := by
    rw [← cancel_mono (L.iCycles i), cyclesMap_i]
    exact hι i
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, h, ha]

end Realize

/-- **Chain complexes of free modules with isomorphic homology are homotopy equivalent**, over a
principal ideal domain. -/
theorem nonempty_homotopyEquiv_of_homology (K L : ChainComplex (ModuleCat.{v} R) ℕ)
    [∀ i, Module.Free R (K.X i)] [∀ i, Module.Free R (L.X i)]
    (h : ∀ i, Nonempty (K.homology i ≅ L.homology i)) : Nonempty (HomotopyEquiv K L) := by
  obtain ⟨f, hf⟩ := exists_homologyMap_eq K L fun i => (h i).some.hom
  have : QuasiIso f := ⟨fun i => by
    rw [quasiIsoAt_iff_isIso_homologyMap, hf]
    infer_instance⟩
  obtain ⟨e, -⟩ := (ChainComplex.quasiIso_iff_of_projective f).1 this
  exact ⟨e⟩

end TopComb
