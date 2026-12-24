module

public import TopComb.Algebra.CategoryModuleProducts.FreeRank
public import TopComb.BurnsideRing.Basic
public import TopComb.TransformationGroups.OrbitCategoryOrder.EndomorphismsIso

/-!
# Free modules over the orbit category and the Burnside ring

Let `G` be a finite group and `R` a nontrivial commutative ring. By (11.44), Exercise 8, of Chapter
I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), the Grothendieck group of finitely
generated free `R Or(G)`-modules is isomorphic to the additive group of the Burnside ring `A(G)`,
`[R Hom(?, G/H)] ↦ [G/H]`: this is `orbitCatFreeKZeroEquiv`. Under this isomorphism the splitting
of `K₀(R Or(G), free)` at `G/H`, followed by the rank, is the coefficient of `[G/H]`
(`coeff_orbitCatFreeKZeroEquiv`), and the rank is an isomorphism from the free `K₀`-group at one
object onto `ℤ` (`EIKGroup.freeRank_pointCat_bijective`).
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace TopComb

/-- The full subcategory on one object of an EI-category is an EI-category. -/
instance isEICategory_pointCat {Γ : Type u} [SmallCategory Γ] [IsEICategory Γ] (x : Γ) :
    IsEICategory (PointCat x) where
  isIso_of_endo f := by
    have : IsIso ((pointInclusion x).map f) :=
      IsEICategory.isIso_of_endo ((pointInclusion x).map f)
    exact isIso_of_fully_faithful (pointInclusion x) f

/-- For an object `x` of an EI-category the rank is an isomorphism `K₀(R[x], free) ≅ ℤ`. -/
theorem EIKGroup.freeRank_pointCat_bijective (R : Type u) [CommRing R] [Nontrivial R]
    {Γ : Type u} [SmallCategory Γ] [IsEICategory Γ] (x : Γ) :
    Function.Bijective (freeRank R (PointCat x)) := by
  let v : Unit → PointCat x := fun _ => pointObj x
  have hu (i j : Unit) (_ : Nonempty (v i ≅ v j)) : i = j := rfl
  have hc (z : PointCat x) : ∃ i, Nonempty (v i ≅ z) := ⟨(), ⟨Iso.refl _⟩⟩
  let e := freeKZeroEquiv R v hu hc
  have key (a : Unit →₀ ℤ) : freeRank R (PointCat x) (e a) = a () := by
    have h1 : a = Finsupp.single () (a ()) := Finsupp.unique_single a
    have h2 : e a = a () • cls (yonedaGen .free R (pointObj x)) :=
      (congrArg e h1).trans (yonedaSum_single (R := R) v () (a ()))
    rw [h2, map_zsmul, freeRank_yoneda, smul_eq_mul, mul_one]
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [key, key] at h
    exact congrArg e (Finsupp.unique_ext h)
  · exact fun n => ⟨e (Finsupp.single () n), (key _).trans (Finsupp.single_eq_same)⟩

variable (R : Type u) [CommRing R] [Nontrivial R] (G : Type u) [Group G] [TopologicalSpace G]
  [DiscreteTopology G] [IsTopologicalGroup G]

variable {G} in
/-- The homogeneous space `G/H` as an object of the orbit category of a discrete group. -/
abbrev discreteOrbit (H : Subgroup G) : OrbitCat G := ⟨H, isClosed_discrete _⟩

omit [IsTopologicalGroup G] in
variable {G} in
theorem nonempty_discreteOrbit_iso_iff [IsTopologicalGroup G] {H K : Subgroup G} :
    Nonempty (discreteOrbit H ≅ discreteOrbit K) ↔ OrbitType.mk H = OrbitType.mk K := by
  rw [OrbitCat.nonempty_iso_iff, OrbitType.mk_eq_mk_iff]
  refine exists_congr fun g => ⟨fun h => ?_, fun h k => ?_⟩
  · ext k
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply]
    refine (h _).trans ?_
    simp [mul_assoc]
  · change k ∈ H ↔ g * k * g⁻¹ ∈ K
    rw [← h, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply]
    simp [mul_assoc]

/-- Different conjugacy classes of subgroups give homogeneous spaces which are not isomorphic. -/
theorem discreteOrbit_out_unique (o o' : OrbitType G)
    (h : Nonempty (discreteOrbit o.out ≅ discreteOrbit o'.out)) : o = o' := by
  rw [← OrbitType.mk_out o, ← OrbitType.mk_out o']
  exact nonempty_discreteOrbit_iso_iff.1 h

/-- Every homogeneous space is isomorphic to the one of the chosen representative. -/
theorem discreteOrbit_out_covers (K : OrbitCat G) :
    ∃ o : OrbitType G, Nonempty (discreteOrbit o.out ≅ K) :=
  ⟨OrbitType.mk K.sub, nonempty_discreteOrbit_iso_iff.2 (OrbitType.mk_out _)⟩

/-- **`K₀(R Or(G), free)` and the Burnside ring**: for a finite group `G` an isomorphism onto the
additive group of `A(G)`, with `[R Hom(?, G/H)] ↦ [G/H]`. -/
def orbitCatFreeKZeroEquiv [Finite G] : categoryFreeKZero R (OrbitCat G) ≃+ BurnsideRing G :=
  (EIKGroup.freeKZeroEquiv R (fun o : OrbitType G => discreteOrbit o.out)
    (discreteOrbit_out_unique G) (discreteOrbit_out_covers G)).symm.trans
    BurnsideRing.coeffEquiv.symm

/-- The coefficient of `[G/H]` in the image of `a` is the rank of the splitting of `a` at `G/H`. -/
theorem coeff_orbitCatFreeKZeroEquiv [Finite G] (a : categoryFreeKZero R (OrbitCat G))
    (H : Subgroup G) :
    BurnsideRing.coeff (orbitCatFreeKZeroEquiv R G a) (OrbitType.mk H) =
      EIKGroup.rankAt R (discreteOrbit H) a := by
  refine (EIKGroup.freeKZeroEquiv_symm_apply (R := R)
    (fun o : OrbitType G => discreteOrbit o.out) (discreteOrbit_out_unique G)
    (discreteOrbit_out_covers G) a (OrbitType.mk H)).trans ?_
  exact EIKGroup.rankAt_congr (nonempty_discreteOrbit_iso_iff.2 (OrbitType.mk_out _)) a

/-- The isomorphism `K₀(R Or(G), free) ≅ A(G)` maps the class of `R Hom(?, G/H)` to `[G/H]`. -/
theorem orbitCatFreeKZeroEquiv_yoneda [Finite G] (H : Subgroup G) :
    orbitCatFreeKZeroEquiv R G (EIKGroup.cls (EIKGroup.yonedaGen .free R (discreteOrbit H))) =
      BurnsideRing.classOf (G ⧸ H) := by
  classical
  rw [BurnsideRing.classOf_quotient]
  refine BurnsideRing.coeffEquiv.injective (Finsupp.ext fun o => ?_)
  obtain ⟨K, rfl⟩ : ∃ K, OrbitType.mk K = o := ⟨o.out, OrbitType.mk_out o⟩
  refine (coeff_orbitCatFreeKZeroEquiv R G _ K).trans ?_
  change _ = Finsupp.single (OrbitType.mk H) (1 : ℤ) (OrbitType.mk K)
  by_cases h : OrbitType.mk K = OrbitType.mk H
  · rw [EIKGroup.rankAt_yoneda (nonempty_discreteOrbit_iso_iff.2 h), h, Finsupp.single_eq_same]
  · rw [EIKGroup.rankAt_yoneda_other
      (not_nonempty_iff.1 fun e => h (nonempty_discreteOrbit_iso_iff.1 e)),
      Finsupp.single_eq_of_ne h]

/-- For a finite `G`-set `S`, the splitting at `G/H` of the class corresponding to `[S]` has rank
the number of orbits of `S` of type `G/H`. -/
theorem rankAt_orbitCatFreeKZeroEquiv_symm [Finite G] (S : Type*) [MulAction G S] [Finite S]
    (H : Subgroup G) :
    EIKGroup.rankAt R (discreteOrbit H)
        ((orbitCatFreeKZeroEquiv R G).symm (BurnsideRing.classOf S)) =
      Nat.card {ω : MulAction.orbitRel.Quotient G S //
        OrbitType.mk (MulAction.stabilizer G ω.out) = OrbitType.mk H} := by
  rw [← coeff_orbitCatFreeKZeroEquiv, AddEquiv.apply_symm_apply, BurnsideRing.coeff_classOf_apply]

end TopComb
