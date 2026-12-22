module

public import TopComb.Algebra.CategoryModules.EIRestrictionModules

/-!
# Finite covers by irreducible arrows

To prove the converse in (11.39), we first pass from arbitrary module generators of a
restricted representable to a finite set of actual generating arrows. A maximal generating
object for a given arrow supplies an irreducible factor.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] [Nontrivial R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ] {F : Γ ⥤ Λ} {y : Λ}

namespace RestrictionCover

/-- The arrows obtained by precomposition from one given arrow. -/
def factors {z : Γ} (p : Σ x, F.obj x ⟶ y) (g : F.obj z ⟶ y) : Prop :=
  ∃ f : z ⟶ p.1, F.map f ≫ p.2 = g

omit [Nontrivial R] in
theorem single_support {Y : Γᵒᵖ ⥤ ModuleCat.{u} R} (h : IsFreeSummandIn Set.univ Y)
    (q : Y ⟶ (restrictionFunctor R F).obj (freeYoneda R y)) :
    ∃ s : Set (Σ x, F.obj x ⟶ y), s.Finite ∧ ∀ (z : Γ) (m : Y.obj (op z)) (g : F.obj z ⟶ y),
      Finsupp.lapply (R := R) g (q.app (op z) m) ≠ (0 : R) → ∃ p ∈ s, factors p g := by
  classical
  rcases h with hz | ⟨x, _, ⟨e⟩⟩
  · refine ⟨∅, Set.finite_empty, fun z m g hn => ?_⟩
    rw [hz.eq_of_src q 0] at hn
    exact (hn rfl).elim
  let f := e.inv ≫ q
  let n : (F.obj x ⟶ y) →₀ R := freeYonedaHomEquiv _ x f
  refine ⟨(fun u => (⟨x, u⟩ : Σ x, F.obj x ⟶ y)) '' (n.support : Set _),
    n.support.finite_toSet.image _, fun z m g hn => ?_⟩
  by_contra hg
  have hzero (a : (z ⟶ x) →₀ R) : Finsupp.lapply (R := R) g (f.app (op z) a) = (0 : R) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single u r =>
      have e : f.app (op z) (Finsupp.single u 1) =
          Finsupp.mapDomain (fun t => F.map u ≫ t) n := by
        have hf := ConcreteCategory.congr_hom (f.naturality u.op) (Finsupp.single (𝟙 x) 1)
        simpa [n, restrictionFunctor, freeYoneda] using hf
      have hzero : (Finsupp.mapDomain (fun t => F.map u ≫ t) n) g = 0 := by
        by_contra hne
        obtain ⟨t, ht, he⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
          (Finsupp.mem_support_iff.2 hne))
        exact hg ⟨⟨x, t⟩, ⟨t, ht, rfl⟩, u, he⟩
      have er := congrArg (fun t : (F.obj z ⟶ y) →₀ R => r • t) e
      change r • f.app (op z) (Finsupp.single u 1) = _ at er
      erw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at er
      rw [er]
      rw [map_smul]
      exact smul_eq_zero_of_right _ hzero
  have he : f.app (op z) (e.hom.app (op z) m) = q.app (op z) m :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom_inv_id_assoc q) _) m
  exact hn ((congrArg (fun a : (F.obj z ⟶ y) →₀ R => a g) he.symm).trans (hzero _))

/-- Finite linear generation implies generation by finitely many arrows. -/
theorem finite_support
    (h : IsFinitelyGeneratedCategoryModule ((restrictionFunctor R F).obj (freeYoneda R y))) :
    ∃ s : Set (Σ x, F.obj x ⟶ y), s.Finite ∧
      ∀ (z : Γ) (g : F.obj z ⟶ y), ∃ p ∈ s, factors p g := by
  obtain ⟨ι, D, hι, hD, p, hp⟩ := h
  choose s hs hq using fun i => single_support (hD i) (Sigma.ι D i ≫ p)
  refine ⟨⋃ i, s i, Set.finite_iUnion hs, fun z g => ?_⟩
  by_contra hg
  let V := (evaluation _ (ModuleCat.{u} R)).obj (op z)
  let q : V.obj ((restrictionFunctor R F).obj (freeYoneda R y)) ⟶ ModuleCat.of R R :=
    ModuleCat.ofHom (Finsupp.lapply g)
  have he : Epi (V.map p) := (NatTrans.epi_iff_epi_app p).1 hp _
  have hz : V.map p ≫ q = 0 := by
    rw [← cancel_epi (sigmaComparison V D)]
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison_assoc, comp_zero, comp_zero]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun m => ?_
    by_contra hn
    obtain ⟨a, ha, hu⟩ := hq i z m g hn
    exact hg ⟨a, Set.mem_iUnion.mpr ⟨i, ha⟩, hu⟩
  have hq' : q = 0 := (cancel_epi (V.map p)).1 (by rw [hz, comp_zero])
  have h₁ : (Finsupp.single g (1 : R)) g = 0 :=
    ConcreteCategory.congr_hom hq' (Finsupp.single g 1)
  simp at h₁

variable [IsEICategory Γ]

/-- The finitely many arrows may all be taken irreducible. -/
theorem irreducible_cover
    (h : IsFinitelyGeneratedCategoryModule ((restrictionFunctor R F).obj (freeYoneda R y))) :
    ∃ s : Set (Σ x, F.obj x ⟶ y), s.Finite ∧
      (∀ p ∈ s, p.2 ∈ irreducibleArrows F p.1 y) ∧
      ∀ (z : Γ) (g : F.obj z ⟶ y), ∃ p ∈ s, factors p g := by
  obtain ⟨s, hs, hg⟩ := finite_support h
  refine ⟨{p ∈ s | p.2 ∈ irreducibleArrows F p.1 y}, hs.subset (fun _ hp => hp.1),
    fun _ hp => hp.2, fun z g => ?_⟩
  let t := {p ∈ s | factors p g}
  have ht : t.Finite := hs.subset fun _ hp => hp.1
  have hne : t.Nonempty := by obtain ⟨p, hp⟩ := hg z g; exact ⟨p, hp⟩
  obtain ⟨x, ⟨p, hp, rfl⟩, hx⟩ := exists_isMaximalIn (ht.image Sigma.fst) (hne.image _)
  refine ⟨p, ⟨hp.1, ?_⟩, hp.2⟩
  intro w f u hu
  obtain ⟨q, hq, k, hk⟩ := hg w u
  obtain ⟨d, hd⟩ := hp.2
  have hqt : q ∈ t := ⟨hq, d ≫ f ≫ k, by simp [hk, hu, hd]⟩
  exact IsEICategory.isIso_of_isIso_comp f k (hx _ ⟨q, hqt, rfl⟩ (f ≫ k))

/-- Equivalence of generators by an isomorphism of their sources. -/
def sameOrbit (s : Set (Σ x, F.obj x ⟶ y)) : Setoid s where
  r p q := ∃ e : p.val.1 ≅ q.val.1, F.map e.hom ≫ q.val.2 = p.val.2
  iseqv := by
    constructor
    · exact fun p => ⟨Iso.refl _, by simp⟩
    · rintro p q ⟨e, he⟩
      exact ⟨e.symm, by rw [← he]; simp⟩
    · rintro p q r ⟨e, he⟩ ⟨d, hd⟩
      exact ⟨e ≪≫ d, by simp [hd, he]⟩

end RestrictionCover

/-- A finite irredundant set of irreducible generators of a restricted representable. -/
structure RestrictionCover (F : Γ ⥤ Λ) (y : Λ) where
  ι : Type u
  finite : Finite ι
  v : ι → Γ
  a : ∀ i, F.obj (v i) ⟶ y
  irr (i : ι) : a i ∈ irreducibleArrows F (v i) y
  different (i j : ι) (g : v i ⟶ v j) : F.map g ≫ a j = a i → i = j
  cover (z : Γ) : Function.Surjective (restrictionBasisMap F y v a z)

namespace RestrictionCover

variable [IsEICategory Γ]

theorem exists_cover
    (h : IsFinitelyGeneratedCategoryModule ((restrictionFunctor R F).obj (freeYoneda R y))) :
    Nonempty (RestrictionCover F y) := by
  obtain ⟨s, hs, hi, hg⟩ := irreducible_cover h
  have := hs.to_subtype
  let I := Quotient (sameOrbit s)
  refine ⟨⟨I, inferInstance, fun i => i.out.val.1, fun i => i.out.val.2,
    fun i => hi _ i.out.property, ?_, ?_⟩⟩
  · intro i j g he
    have := hi _ i.out.property _ g _ he
    have h : (sameOrbit s).r i.out j.out := ⟨asIso g, he⟩
    exact i.out_eq.symm.trans ((Quotient.sound h).trans j.out_eq)
  · intro z f
    obtain ⟨p, hp, g, he⟩ := hg z f
    let q : s := ⟨p, hp⟩
    let i := Quotient.mk (sameOrbit s) q
    have hr : (sameOrbit s).r q i.out := Quotient.exact i.out_eq.symm
    obtain ⟨d, hd⟩ := hr
    exact ⟨⟨i, g ≫ d.hom⟩, by
      change F.map (g ≫ d.hom) ≫ i.out.val.2 = f
      rw [F.map_comp, Category.assoc, hd]; exact he⟩

end RestrictionCover

end TopComb
