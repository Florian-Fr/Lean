module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Unit

/-!
# Periodicity classes in Tate cohomology

The connecting map of a short exact sequence with projective middle term
carries a periodicity class to a periodicity class one degree higher. We
keep all integral coefficient representations, so the splitting used here
is only a splitting over the integers. The sign in the Tate product rule
for the connecting map has no effect on bijectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti.TateCohomology

namespace TopComb.SpherePeriod

variable {G : Type} [Group G] [Fintype G] {N P : Rep ℤ G} {q : ℤ}

/-- Right cup product by this class is an isomorphism in every integer
degree and for every coefficient representation. -/
def IsPeriod (e : tateCohomology N q) : Prop :=
  ∀ (M : Rep ℤ G) (p r : ℤ) (h : p + q = r),
    Function.Bijective (fun x => cup M N p q r h x e)

/-- A coefficient module whose tensor product with every representation
has vanishing Tate cohomology. -/
def Acyclic (N : Rep ℤ G) : Prop :=
  ∀ (M : Rep ℤ G) (p : ℤ), IsZero (tateCohomology (M ⊗ N) p)

/-- A projective representation is a retract of one induced from the identity. -/
theorem acyclic_projective (N : Rep ℤ G) [Projective N] : Acyclic N := by
  intro M p
  let h := ((Retract.mk _ _ (Projective.factorThru_comp (𝟙 N) (Rep.indBotCounit N))).map
    (tensorLeft M)).map (tateCohomologyFunctor p)
  have hz := isZero_tensor_indBot (G := G) N.V M p
  exact (IsZero.iff_id_eq_zero _).mpr
    (h.retract.symm.trans (by rw [hz.eq_zero_of_tgt h.i, zero_comp]))

theorem Acyclic.of_iso (h : Acyclic N) (e : P ≅ N) : Acyclic P :=
  fun M p => (h M p).of_iso ((tateCohomologyFunctor p).mapIso ((tensorLeft M).mapIso e))

/-- The Tate class of one starts the successive connecting maps. -/
theorem isPeriod_unit : IsPeriod (cupUnit (k := ℤ) (G := G)) := by
  intro M p r h
  have hp : p = r := by omega
  cases hp
  let u := (tateCohomologyFunctor p).map (ρ_ M).hom
  refine (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso u) _).mp ?_
  rw [cup_zero_right]
  have he : (fun x => u (cupH0 M (𝟙_ (Rep ℤ G)) p x cupUnit)) = id :=
    funext fun x => cup_right_unit M p x
  change Function.Bijective (fun x => u (cupH0 M (𝟙_ (Rep ℤ G)) p x cupUnit))
  rw [he]
  exact Function.bijective_id

/-- Transport along a map inducing isomorphisms after tensoring. -/
theorem IsPeriod.map {e : tateCohomology N q} (he : IsPeriod e) (f : N ⟶ P)
    (hf : ∀ (M : Rep ℤ G) (p : ℤ),
      Function.Bijective ((tateCohomologyFunctor p).map (M ◁ f))) :
    IsPeriod ((tateCohomologyFunctor q).map f e) := by
  intro M p r h
  simp_rw [cup_map_right]
  exact (hf M r).comp (he M p r h)

theorem IsPeriod.iso {e : tateCohomology N q} (he : IsPeriod e) (f : N ≅ P) :
    IsPeriod ((tateCohomologyFunctor q).map f.hom e) :=
  he.map f.hom fun M p => ConcreteCategory.bijective_of_isIso
    ((tateCohomologyFunctor p).mapIso ((tensorLeft M).mapIso f)).hom

variable {S : ShortComplex (Rep ℤ G)}

omit [Fintype G] in
private theorem retraction (hS : S.ShortExact) [Module.Free ℤ S.X₃.V] :
    ∃ r : S.X₂.V →ₗ[ℤ] S.X₁.V, Function.LeftInverse r S.f.hom := by
  have := hS.mono_f
  obtain ⟨s, hs⟩ := Module.projective_lifting_property S.g.hom.toLinearMap LinearMap.id
    ((Rep.epi_iff_surjective _).mp hS.epi_g)
  exact Rep.exists_leftInverse_of_rightInverse hS.exact
    (s := s) (fun x => LinearMap.congr_fun hs x)

/-- A short exact sequence with acyclic middle term shifts periodicity up by one. -/
theorem IsPeriod.connect (hS : S.ShortExact) [Module.Free ℤ S.X₃.V]
    (h₂ : Acyclic S.X₂) {e : tateCohomology S.X₃ q} (he : IsPeriod e) :
    IsPeriod (TateCohomology.δ hS q e) := by
  intro M p r h
  obtain ⟨s, hs⟩ := retraction hS
  have := hS.epi_g
  have hm := Rep.shortExact_map_tensorLeft_of_leftInverse hS.exact M hs
  have hd := δ_bijective_of_isZero_X₂ hm (p + q) (h₂ M _) (h₂ M _)
  obtain rfl : r = p + q + 1 := by omega
  simp_rw [cup_δ_of_leftInverse M hS hs (p := p) (q := q) rfl]
  exact (MulAction.bijective p.negOnePow).comp (hd.comp (he M p _ rfl))

/-- Factoring out an acyclic submodule preserves periodicity. -/
theorem IsPeriod.quotient (hS : S.ShortExact) [Module.Free ℤ S.X₃.V]
    (h₁ : Acyclic S.X₁) {e : tateCohomology S.X₂ q} (he : IsPeriod e) :
    IsPeriod ((tateCohomologyFunctor q).map S.g e) := by
  refine he.map S.g fun M p => ?_
  obtain ⟨s, hs⟩ := retraction hS
  have := hS.epi_g
  have hm := Rep.shortExact_map_tensorLeft_of_leftInverse hS.exact M hs
  exact ⟨(ModuleCat.mono_iff_injective _).mp
      ((TateCohomology.exact₂ hm p).mono_g ((h₁ M p).eq_zero_of_src _)),
    (ModuleCat.epi_iff_surjective _).mp
      ((TateCohomology.exact₃ hm p).epi_f ((h₁ M (p + 1)).eq_zero_of_tgt _))⟩

/-- An extension through two acyclic terms has acyclic quotient. -/
theorem acyclic_quotient (hS : S.ShortExact) [Module.Free ℤ S.X₃.V]
    (h₁ : Acyclic S.X₁) (h₂ : Acyclic S.X₂) : Acyclic S.X₃ := by
  intro M p
  obtain ⟨s, hs⟩ := retraction hS
  have := hS.epi_g
  exact isZero_X₃_of_isZero_X₂_of_isZero_X₁
    (Rep.shortExact_map_tensorLeft_of_leftInverse hS.exact M hs)
    p (p + 1) rfl (h₂ M _) (h₁ M _)

end TopComb.SpherePeriod
