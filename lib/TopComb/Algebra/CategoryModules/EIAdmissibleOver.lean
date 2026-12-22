module

public import TopComb.Algebra.CategoryModules.EIRestrictionFixed
public import TopComb.Algebra.CategoryModules.EIRestrictionOrbits

/-!
# The module formulation of admissibility

T. tom Dieck, *Transformation Groups*, Definition I.(11.38) and Proposition
I.(11.39)(i). The module formulation asks for finite support up to isomorphism
and finite freeness of each module of irreducible arrows. A finite presentation
by generators gives a finite orbit set by taking coinvariants. The permutation
trace theorem then shows that the action on the arrows themselves is free.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {Γ Λ : Type u} [SmallCategory Γ] [SmallCategory Λ]
  {R : Type u} [CommRing R] {F : Γ ⥤ Λ} {x : Γ} {y : Λ}

namespace IrrRank

/-- On a point category we can replace a missing generator by a redundant one. -/
theorem point_family_epi {M : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R}
    (h : IsFinitelyGeneratedCategoryModule M) :
    ∃ (ι : Type u) (_ : Finite ι) (p : familyModule R (fun _ : ι => pointObj x) ⟶ M), Epi p := by
  obtain ⟨ι, D, hι, hD, p, hp⟩ := h
  let Y := fun _ : ι => freeYoneda R (pointObj x)
  have hi (i : ι) : ∃ f : Y i ⟶ D i, Epi f := by
    rcases hD i with hz | ⟨z, _, ⟨e⟩⟩
    · exact ⟨0, hz.epi _⟩
    have he : z = pointObj x := rfl
    subst z
    exact ⟨e.inv, inferInstance⟩
  choose f hf using hi
  have he : Epi (Limits.Sigma.map f) := by
    constructor
    intro Z a b hab
    apply Sigma.hom_ext
    intro i
    apply (cancel_epi (f i)).mp
    rw [← Category.assoc, ← Category.assoc, ← Limits.Sigma.ι_map, Category.assoc,
      Category.assoc, hab]
  refine ⟨ι, hι, (familySumIso R _).hom ≫ Limits.Sigma.map f ≫ p, ?_⟩
  infer_instance

variable [IsEICategory Γ] [Nontrivial R]

/-- Passing to the orbit basis after a surjection from a free family gives
a generating set for the free module on the orbit set. -/
theorem orbit_le_of_epi {ι : Type u}
    (p : familyModule R (fun _ : ι => pointObj x) ⟶ irreducibleModule R F x y) [Epi p] :
    Cardinal.mk (Quotient (irreducibleOrbit F x y)) ≤ Cardinal.mk ι := by
  let q := Quotient.mk (irreducibleOrbit F x y)
  let d : (Arrows x ι →₀ R) →ₗ[R] (irreducibleArrows F x y →₀ R) :=
    (p.app (op (pointObj x))).hom
  let L := Finsupp.lmapDomain R R q ∘ₗ d
  let A := Finsupp.lmapDomain R R (generator x (ι := ι))
  let B := Finsupp.lmapDomain R R (fun a : Arrows x ι => a.1)
  have he : L ∘ₗ A ∘ₗ B = L := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    obtain ⟨i, g⟩ := a
    let v := Finsupp.single (generator x i) (1 : R)
    have hn := ConcreteCategory.congr_hom (p.naturality g.op) v
    change d (Finsupp.mapDomain (fun u : Arrows x ι => (⟨u.1, g ≫ u.2⟩ : Arrows x ι)) v) =
      Finsupp.mapDomain (irrPre F x y g.hom) (d v) at hn
    have hn' : d (Finsupp.single ⟨i, g⟩ 1) = Finsupp.mapDomain (irrPre F x y g.hom) (d v) := by
      simpa [v, generator] using hn
    have hq : q ∘ irrPre F x y g.hom = q := by
      funext u
      have := IsEICategory.isIso_of_endo g.hom
      exact (Quotient.sound (s := irreducibleOrbit F x y) (a := u)
        (b := irrPre F x y g.hom u) ⟨asIso g.hom, rfl⟩).symm
    change L (A (B (Finsupp.single ⟨i, g⟩ 1))) = Finsupp.mapDomain q (d (Finsupp.single ⟨i, g⟩ 1))
    rw [hn', ← Finsupp.mapDomain_comp, hq]
    simp only [A, B, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hs : Function.Surjective L :=
    (Finsupp.mapDomain_surjective Quotient.mk_surjective).comp
      ((ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi (p.app (op (pointObj x))))))
  have h : Function.Surjective (L ∘ₗ A) := by
    intro w
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨B v, LinearMap.congr_fun he v⟩
  have hr := LinearMap.rank_le_of_surjective _ h
  rw [rank_finsupp_self', rank_finsupp_self'] at hr
  exact hr

/-- Finite generation of the irreducible module implies finite orbit count. -/
theorem finite_orbits_of_fg (h : IsFinitelyGeneratedCategoryModule (irreducibleModule R F x y)) :
    Finite (Quotient (irreducibleOrbit F x y)) := by
  obtain ⟨ι, hι, p, hp⟩ := point_family_epi h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (orbit_le_of_epi p)
  exact Finite.of_injective _ e.injective

end IrrRank

variable [IsEICategory Γ]

/-- The coefficient-ring definition in (11.38). The first clause counts
isomorphism classes of source objects admitting an irreducible arrow. -/
structure KAdmissibleOver (R : Type u) [CommRing R] (F : Γ ⥤ Λ) : Prop where
  finite (y : Λ) {ι : Type u} (v : ι → Γ) (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) :
    Finite {i // Nonempty (irreducibleArrows F (v i) y)}
  free (x : Γ) (y : Λ) : IsFinitelyGeneratedCategoryModule (irreducibleModule R F x y) ∧
    IsFreeCategoryModule (irreducibleModule R F x y)
  factor {z : Γ} {y : Λ} (f : F.obj z ⟶ y) :
    ∃ (x : Γ) (a : irreducibleArrows F x y) (g : z ⟶ x), F.map g ≫ a.val = f
  unique {z x x' : Γ} {y : Λ} (a : irreducibleArrows F x y)
    (b : irreducibleArrows F x' y) (g : z ⟶ x) (h : z ⟶ x') :
    F.map g ≫ a.val = F.map h ≫ b.val →
    ∃ e : x ≅ x', F.map e.hom ≫ b.val = a.val ∧ g ≫ e.hom = h

/-- A basis of irreducible arrows yields the module conditions over every ring. -/
theorem KAdmissible.over (h : KAdmissible F) (R : Type u) [CommRing R] :
    KAdmissibleOver R F := by
  refine ⟨?_, h.irreducibleModule_finite_free R, h.factor, h.unique⟩
  intro y ι v hv
  have := h.finite y v hv
  apply Finite.of_injective (fun i => (⟨i.val, Quotient.mk _ i.property.some⟩ : irrIndices F y v))
  exact fun _ _ he => Subtype.ext (congrArg Sigma.fst he)

variable [Nontrivial R]

/-- Finite free irreducible modules detect freeness of the action on the actual
irreducible arrows. The simultaneous finiteness of the orbit sets follows
from finite support and finite generation at each source. -/
theorem KAdmissibleOver.admissible (h : KAdmissibleOver R F) : KAdmissible F := by
  have hf (x : Γ) (y : Λ) := IrrRank.finite_orbits_of_fg (h.free x y).1
  refine ⟨?_, ?_, h.factor, h.unique⟩
  · intro y ι v hv
    let I := {i // Nonempty (irreducibleArrows F (v i) y)}
    have : Finite I := h.finite y v hv
    let P := Σ i : I, Quotient (irreducibleOrbit F (v i.val) y)
    apply Finite.of_surjective (fun p : P => (⟨p.1.val, p.2⟩ : irrIndices F y v))
    rintro ⟨i, a⟩
    exact ⟨⟨⟨i, ⟨a.out⟩⟩, a⟩, rfl⟩
  · intro x y a g k e
    have := IsEICategory.isIso_of_endo k
    have hm : F.map (inv k ≫ g) ≫ a.val = a.val := by
      rw [F.map_comp, Category.assoc, e]
      simp
    have he := IrrRank.stabilizer_of_free (h.free x y).2 a _ hm
    simpa using congrArg (k ≫ ·) he

/-- **(11.38)** Agreement of the module and set formulations over one fixed
nonzero coefficient ring. -/
theorem kAdmissibleOver_iff : KAdmissibleOver R F ↔ KAdmissible F :=
  ⟨KAdmissibleOver.admissible, fun h => h.over R⟩

/-- **(11.39)(i)** The module definition over one ring detects preservation
of finitely generated free modules over that same ring. -/
theorem kAdmissibleOver_iff_restriction :
    KAdmissibleOver R F ↔ PreservesFiniteFreeRestriction R F :=
  kAdmissibleOver_iff.trans (kAdmissible_iff_fixed_ring R)

end TopComb
