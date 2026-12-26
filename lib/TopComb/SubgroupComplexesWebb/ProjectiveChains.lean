module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RepresentationTheory.Rep.Iso
public import TopComb.SubgroupComplexesWebb.FittingSplitting
public import TopComb.SubgroupComplexesWebb.PartialContraction

/-!
# Complexes of permutation modules that are projective up to a contractible summand

Let `G` be a finite group and let `C = (⋯ → k[X₁] → k[X₀])` be a complex of permutation modules in
the category of representations as in `TopComb.SubgroupComplexes.IsPermComplex`. Let `Q` be a
subgroup whose index is a unit in `k`, such that for all subgroups `H ≠ 1` of `Q` the complex of the
elements fixed by `H` is acyclic. For the augmented chain complex of a poset this holds if the fixed
point posets of the subgroups `H` are contractible.

* `TopComb.SubgroupComplexes.exists_homotopy_zero_factor_projective`: there is an endomorphism `φ`
  of `C` that is homotopic to zero such that `1 - φ` factors in every degree through a free module
  over the group algebra.
* `TopComb.SubgroupComplexes.exists_homotopy_map_zero`: every additive functor that vanishes on
  projective modules maps `C` to a contractible complex. This holds for all commutative rings `k`.
* `TopComb.SubgroupComplexes.exists_iso_biprod_projective_permComplex`: if `k` is a field or a
  complete Noetherian local ring and `C` is a finite complex of finitely generated modules, then `C`
  is the direct sum of a complex of projective modules and a contractible complex.

## References

* P. J. Webb, *A local method in group cohomology*, Comment. Math. Helv. 62 (1987), 135–167.
* P. J. Webb, *A split exact sequence of Mackey functors*, Comment. Math. Helv. 66 (1991), 34–69.
-/

@[expose] public section

universe u v w

noncomputable section

open CategoryTheory CategoryTheory.Limits MulAction

namespace TopComb.SubgroupComplexes

/-! ### Traces factor through free modules -/

section Factor

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {X : Type u} [MulAction G X]

/-- The inclusion of the chains in the free module on `X`, in the component of `g`. -/
def chainToFree (k : Type u) [CommRing k] {G : Type u} [Group G] (X : Type u) (g : G) :
    (X →₀ k) →ₗ[k] (Rep.free k G X).V :=
  Finsupp.linearCombination k fun x => Finsupp.single x (MonoidAlgebra.single g 1)

omit [Fintype G] [MulAction G X] in
theorem chainToFree_single (g : G) (x : X) :
    chainToFree k X g (Finsupp.single x 1) = Finsupp.single x (MonoidAlgebra.single g 1) := by
  rw [chainToFree, Finsupp.linearCombination_single, one_smul]

omit [Fintype G] [MulAction G X] in
theorem free_chainToFree (h g : G) (c : X →₀ k) :
    (Rep.free k G X).ρ h (chainToFree k X g c) = chainToFree k X (h * g) c := by
  suffices H : (Rep.free k G X).ρ h ∘ₗ chainToFree k X g = chainToFree k X (h * g) from
    LinearMap.congr_fun H c
  ext x : 2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    chainToFree_single, chainToFree_single]
  exact Representation.free_single_single h g x 1

omit [Fintype G] in
theorem freeLift_chainToFree (g : G) (c : X →₀ k) :
    Representation.freeLift (permRep k G X) (fun x : X => Finsupp.single x 1)
      (chainToFree k X g c) = permRep k G X g c := by
  let L : (X →₀ MonoidAlgebra k G) →ₗ[k] (X →₀ k) :=
    (Representation.freeLift (permRep k G X) fun x : X => Finsupp.single x 1).toLinearMap
  have H : L ∘ₗ chainToFree k X g = permRep k G X g := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine (congrArg L (chainToFree_single g x)).trans ?_
    exact (Representation.freeLift_single_single _ x g 1 _).trans (one_smul _ _)
  exact LinearMap.congr_fun H c

/-- **Traces factor through free modules** (Higman's criterion): an endomorphism of a permutation
module of the form `∑ g, g θ g⁻¹` with a `k`-linear map `θ` is a composition of maps to and from the
free module over the group algebra on the same set. -/
theorem exists_factor_free (θ : (X →₀ k) →ₗ[k] (X →₀ k))
    (f : Rep.of (permRep k G X) ⟶ Rep.of (permRep k G X))
    (hf : f.hom.toLinearMap = ∑ g : G, conjMap (permRep k G X) (permRep k G X) g θ) :
    ∃ (a : Rep.of (permRep k G X) ⟶ Rep.free k G X)
      (b : Rep.free k G X ⟶ Rep.of (permRep k G X)), f = a ≫ b := by
  let a : (X →₀ k) →ₗ[k] (Rep.free k G X).V :=
    ∑ g : G, chainToFree k X g ∘ₗ θ ∘ₗ permRep k G X g⁻¹
  have ha (c : X →₀ k) : a c = ∑ g : G, chainToFree k X g (θ (permRep k G X g⁻¹ c)) := by
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ a fun h c => ?_),
    Rep.freeLift k G _ fun x => Finsupp.single x 1, ?_⟩
  · rw [ha, ha, map_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [free_chainToFree, Equiv.coe_mulLeft, mul_inv_rev, map_mul, mul_apply_eq_comp,
      permRep_inv_apply]
  · refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ (hf.trans ?_))
    refine LinearMap.ext fun c => ?_
    refine Eq.trans ?_ (congrArg (Representation.freeLift (permRep k G X) fun x : X =>
      Finsupp.single x 1) (ha c)).symm
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun g _ => (freeLift_chainToFree g _).symm

end Factor

/-! ### The complex in the category of representations -/

section Complex

variable {k G : Type u} [CommRing k] [Group G] {X : ℕ → Type u} [∀ n, MulAction G (X n)]
  {d : ∀ n, (X (n + 1) →₀ k) →ₗ[k] (X n →₀ k)}

/-- A complex of permutation modules as a chain complex in the category of representations. -/
def permComplex (h : IsPermComplex G d) : ChainComplex (Rep.{u} k G) ℕ :=
  ChainComplex.of (fun n => Rep.of (permRep k G (X n)))
    (fun n => Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (d n)
      (h.equivariant n))) fun n => by
    refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
    exact LinearMap.ext (h.comp_zero n)

theorem permComplex_X (h : IsPermComplex G d) (n : ℕ) :
    (permComplex h).X n = Rep.of (permRep k G (X n)) := rfl

theorem permComplex_d (h : IsPermComplex G d) (n : ℕ) :
    (permComplex h).d (n + 1) n = Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (d n) (h.equivariant n)) := by
  exact ChainComplex.of_d (fun n => Rep.of (permRep k G (X n))) (fun n => Rep.ofHom
    (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (d n) (h.equivariant n))) n

omit [∀ n, MulAction G (X n)] in
theorem fixedChains_map_subtype {X : Type u} [MulAction G X] (Q : Subgroup G) (H : Subgroup Q) :
    fixedChains k X (H.map Q.subtype) = fixedChains k X H := by
  refine congrArg (Finsupp.supported k k) (Set.ext fun x => ?_)
  constructor
  · exact fun h g hg => h (Subgroup.mem_map_of_mem Q.subtype hg)
  · rintro h _ ⟨g, hg, rfl⟩
    exact h hg

theorem IsFixedAcyclic.of_map_subtype {Q : Subgroup G} {H : Subgroup Q}
    (h : IsFixedAcyclic d (H.map Q.subtype)) : IsFixedAcyclic d H := by
  intro n z hz hz'
  obtain ⟨y, hy, hyz⟩ := h n z ((fixedChains_map_subtype Q H).ge hz) hz'
  exact ⟨y, (fixedChains_map_subtype Q H).le hy, hyz⟩

/-- **Projective up to homotopy.** Let `C` be a complex of permutation modules over `k` for a finite
group `G`, as in `IsPermComplex`. Let `Q` be a subgroup whose index is a unit in `k`, such that for
all subgroups `H ≠ 1` of `Q` the complex of the elements fixed by `H` is acyclic. Then there is an
endomorphism `φ` of `C` that is homotopic to zero, such that `1 - φ` factors in every degree through
a projective module. -/
theorem exists_homotopy_zero_factor_projective [Finite G] (h : IsPermComplex G d) (Q : Subgroup G)
    (hQ : IsUnit (Q.index : k)) (hac : ∀ H ≤ Q, H ≠ ⊥ → IsFixedAcyclic d H) :
    ∃ φ : permComplex h ⟶ permComplex h, Nonempty (Homotopy φ 0) ∧
      ∀ n, ∃ (F : Rep.{u} k G) (_ : Projective F) (a : (permComplex h).X n ⟶ F)
        (b : F ⟶ (permComplex h).X n), (𝟙 (permComplex h) - φ).f n = a ≫ b := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨s, hs, ⟨θ₀, h0⟩, h1⟩ := exists_contraction_modulo_trace h Q hQ fun n x hx =>
    IsFixedAcyclic.of_map_subtype (hac _ (Subgroup.map_subtype_le _) fun h' =>
      hx ((Subgroup.map_eq_bot_iff_of_injective _ Q.subtype_injective).1 h'))
  let S (n : ℕ) : (permComplex h).X n ⟶ (permComplex h).X (n + 1) :=
    Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (s n) (hs n))
  let S' : ∀ i j, (ComplexShape.down ℕ).Rel j i →
      ((permComplex h).X i ⟶ (permComplex h).X j) := fun i j hij =>
    S i ≫ eqToHom (congrArg (permComplex h).X hij)
  have hS (n : ℕ) : S' n (n + 1) rfl = S n := Category.comp_id _
  refine ⟨Homotopy.nullHomotopicMap' S', ⟨Homotopy.nullHomotopy' S'⟩, fun n => ?_⟩
  refine ⟨Rep.free k G (X n), inferInstance, ?_⟩
  cases n with
  | zero =>
    refine exists_factor_free θ₀ _ ?_
    rw [HomologicalComplex.sub_f_apply, Homotopy.nullHomotopicMap'_f_of_not_rel_left
      (k₁ := 1) (k₀ := 0) rfl (by simp), hS, permComplex_d]
    exact sub_eq_iff_eq_add'.2 h0.symm
  | succ n =>
    obtain ⟨θ, hθ⟩ := h1 n
    refine exists_factor_free θ _ ?_
    rw [HomologicalComplex.sub_f_apply, Homotopy.nullHomotopicMap'_f
      (k₂ := n + 2) (k₁ := n + 1) (k₀ := n) rfl rfl, hS, hS, permComplex_d, permComplex_d]
    refine sub_eq_iff_eq_add'.2 (hθ.symm.trans ?_)
    rw [add_comm (d (n + 1) ∘ₗ s (n + 1))]
    rfl

/-- **Webb's split exact sequences.** In the situation of
`TopComb.SubgroupComplexes.exists_homotopy_zero_factor_projective`, every additive functor `F` that
vanishes on projective modules maps the complex to a contractible complex. Examples of such functors
are the group cohomology in positive degrees `Ext ^ n (-, M)` and the Tate cohomology. There is no
assumption on the commutative ring `k`, except that the index of `Q` is a unit. -/
theorem exists_homotopy_map_zero [Finite G] (h : IsPermComplex G d) (Q : Subgroup G)
    (hQ : IsUnit (Q.index : k)) (hac : ∀ H ≤ Q, H ≠ ⊥ → IsFixedAcyclic d H)
    {𝒟 : Type v} [Category.{w} 𝒟] [Preadditive 𝒟] (F : Rep.{u} k G ⥤ 𝒟) [F.Additive]
    (hF : ∀ A : Rep.{u} k G, Projective A → 𝟙 (F.obj A) = 0) :
    Nonempty (Homotopy
      (𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (permComplex h))) 0) := by
  obtain ⟨φ, ⟨H⟩, hφ⟩ := exists_homotopy_zero_factor_projective h Q hQ hac
  have key : 𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (permComplex h)) =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ := by
    rw [← sub_eq_zero, ← CategoryTheory.Functor.map_id, ← Functor.map_sub]
    ext n
    obtain ⟨A, hA, a, b, hab⟩ := hφ n
    rw [Functor.mapHomologicalComplex_map_f, hab, F.map_comp, ← Category.id_comp (F.map b), hF A hA,
      zero_comp, comp_zero]
    rfl
  exact ⟨(Homotopy.ofEq key).trans ((F.mapHomotopy H).trans (Homotopy.ofEq (Functor.map_zero ..)))⟩

/-- An endomorphism of a finite complex of finitely generated permutation modules is integral. -/
theorem isIntegral_permComplex [∀ n, Finite (X n)] (N : ℕ) (hN : ∀ n, N ≤ n → IsEmpty (X n))
    (h : IsPermComplex G d) (φ : permComplex h ⟶ permComplex h) : IsIntegral k (End.of φ) := by
  let F (n : ℕ) : End (permComplex h) →ₐ[k] Module.End k (X n →₀ k) :=
    { toFun := fun f => (f.asHom.f n).hom.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hint (n : ℕ) : ∃ q : Polynomial k, q.Monic ∧ Polynomial.aeval (F n (End.of φ)) q = 0 := by
    have : Algebra.IsIntegral k (Module.End k (X n →₀ k)) := .of_finite k _
    obtain ⟨q, hq, hq'⟩ := this.isIntegral (F n (End.of φ))
    exact ⟨q, hq, hq'⟩
  choose q hq hq' using hint
  refine ⟨∏ n ∈ Finset.range N, q n, Polynomial.monic_prod_of_monic _ _ fun n _ => hq n, ?_⟩
  change Polynomial.aeval (End.of φ) _ = 0
  refine End.ext (HomologicalComplex.hom_ext _ _ fun n => ?_)
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  change F n (Polynomial.aeval (End.of φ) _) = 0
  rw [← Polynomial.aeval_algHom_apply]
  by_cases hn : n < N
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hn), map_mul, hq' n, zero_mul]
  · have := hN n (not_lt.1 hn)
    exact Subsingleton.elim _ _

/-- **Complexes of permutation modules that are projective up to a contractible summand.** Let `k`
be a commutative ring with the finite exchange property, for instance a field or a complete
Noetherian local ring. Let `C` be a finite complex of finitely generated permutation modules over
`k` for a finite group `G`, as in `IsPermComplex`, and let `Q` be a subgroup whose index is a unit
in `k`, such that for all subgroups `H ≠ 1` of `Q` the complex of the elements fixed by `H` is
acyclic. Then `C` is the direct sum of a complex of projective modules and a contractible complex.
-/
theorem exists_iso_biprod_projective_permComplex (hk : HasFiniteExchange k) [Finite G]
    [∀ n, Finite (X n)] (N : ℕ) (hN : ∀ n, N ≤ n → IsEmpty (X n)) (h : IsPermComplex G d)
    (Q : Subgroup G) (hQ : IsUnit (Q.index : k)) (hac : ∀ H ≤ Q, H ≠ ⊥ → IsFixedAcyclic d H) :
    ∃ P A : ChainComplex (Rep.{u} k G) ℕ, (∀ n, Projective (P.X n)) ∧
      Nonempty (Homotopy (𝟙 A) 0) ∧ Nonempty (permComplex h ≅ P ⊞ A) := by
  obtain ⟨φ, ⟨H⟩, hφ⟩ := exists_homotopy_zero_factor_projective h Q hQ hac
  exact exists_iso_biprod_projective_contractible hk _ φ H (isIntegral_permComplex N hN h φ) hφ

end Complex

end TopComb.SubgroupComplexes
