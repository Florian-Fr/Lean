module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import TauCeti.Topology.CWComplex.Classical.CompactSupport
public import TopComb.Trisp.CWComplex
public import TopComb.Trisp.ChainPoints

/-!
# Subdivisions of simplicial sets

A homeomorphism `h : |X| ≃ₜ |Y|` between the realizations of two simplicial sets makes `X` a
*subdivision* of `Y` (`TopComb.IsSubdivision`) if it maps every closed simplex of `X` into a closed
simplex of `Y` by an affine map. Then every closed simplex of `Y` is the union of the images of
finitely many closed simplices of `X` (`TopComb.IsSubdivision.exists_finite_iUnion_eq`).

The main tool is `TopComb.isHomeomorph_of_forall_nonDegenerate`: a continuous map `|X| → |Y|` is a
homeomorphism if over every nondegenerate simplex of `Y` it is given by a subdivision of the simplex
by the order complex of a finite poset.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 10.4 and 10.5.
-/

@[expose] public noncomputable section

universe u u' u''

open CategoryTheory Opposite Convexity Topology SSet

open scoped Simplicial

namespace TopComb

variable {X : SSet.{u}} {Y : SSet.{u'}} {Z : SSet.{u''}}

/-- A map between the realizations of two simplicial sets is **linear on simplices** if it maps
every closed simplex of `X` into a closed simplex of `Y` by an affine map. -/
def IsLinearOnSimplices (h : |X| → |Y|) : Prop :=
  ∀ (n : ℕ) (x : X _⦋n⦌), ∃ (m : ℕ) (y : Y _⦋m⦌) (v : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))),
    ∀ t, h (SSet.toTopObjMk x t) = SSet.toTopObjMk y (StdSimplex.affineMapMk v t)

/-- **Subdivisions.** A homeomorphism of realizations makes `X` a subdivision of `Y` if it is linear
on simplices. -/
def IsSubdivision (h : |X| ≃ₜ |Y|) : Prop := IsLinearOnSimplices h

/-- The realization of a simplicial map is linear on simplices. -/
theorem isLinearOnSimplices_map {Y : SSet.{u}} (f : X ⟶ Y) :
    IsLinearOnSimplices (SSet.toTop.map f) :=
  fun n x => ⟨n, f.app _ x, StdSimplex.single, fun t => by
    rw [SSet.toTop_map_toTopObjMk]
    refine congrArg _ (StdSimplex.ext (Finsupp.ext fun i => ?_))
    simp [Finsupp.single_apply]⟩

theorem IsLinearOnSimplices.comp {g : |Y| → |Z|} {f : |X| → |Y|} (hg : IsLinearOnSimplices g)
    (hf : IsLinearOnSimplices f) : IsLinearOnSimplices (g ∘ f) := by
  intro n x
  obtain ⟨m, y, v, hv⟩ := hf n x
  obtain ⟨k, z, w, hw⟩ := hg m y
  refine ⟨k, z, fun i => StdSimplex.affineMapMk w (v i), fun t => ?_⟩
  rw [Function.comp_apply, hv, hw]
  refine congrArg _ (StdSimplex.ext (Finsupp.ext fun i => ?_))
  simp only [StdSimplex.weights_affineMapMk_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem IsSubdivision.trans {f : |X| ≃ₜ |Y|} {g : |Y| ≃ₜ |Z|} (hf : IsSubdivision f)
    (hg : IsSubdivision g) : IsSubdivision (f.trans g) :=
  show IsLinearOnSimplices (g ∘ f) from IsLinearOnSimplices.comp hg hf

/-- An isomorphism of simplicial sets is a subdivision. -/
theorem isSubdivision_of_iso {Y : SSet.{u}} (e : X ≅ Y) :
    IsSubdivision (TopCat.homeoOfIso (SSet.toTop.mapIso e)) := isLinearOnSimplices_map e.hom

/-- A map out of the realization of a simplicial set, given by compatible maps on the simplices. In
contrast to `descRealization` the values may lie in any universe. -/
def realizationDesc {T : Type*} (g : ∀ n : ℕ, X _⦋n⦌ → StdSimplex ℝ (Fin (n + 1)) → T) (z : |X|) :
    T :=
  g _ ((realizationPointEquiv X).symm z).2.1.1 ((realizationPointEquiv X).symm z).2.2.1

theorem realizationDesc_mk {T : Type*} {g : ∀ n : ℕ, X _⦋n⦌ → StdSimplex ℝ (Fin (n + 1)) → T}
    (hg : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : _),
      g m (X.map θ.op x) t = g n x (t.map θ.toOrderHom)) {n : ℕ} (x : X _⦋n⦌)
    (t : StdSimplex ℝ (Fin (n + 1))) : realizationDesc g (SSet.toTopObjMk x t) = g n x t := by
  obtain ⟨m, f, _, u, hu, rfl⟩ := exists_isInterior_map t
  obtain ⟨l, p, _, y, hy⟩ := X.exists_nonDegenerate (X.map f.op x)
  have hp := isInterior_map_of_surjective hu (SimplexCategory.epi_iff_surjective.mp ‹Epi p›)
  have h : (SSet.toTopObjMk x (u.map f.toOrderHom) : |X|) =
      realizationPointEquiv X ⟨l, y, u.map p.toOrderHom, hp⟩ :=
    (SSet.toTopObjMk_map f x u).symm.trans
      ((congrArg (SSet.toTopObjMk · u) hy).trans (SSet.toTopObjMk_map p y.1 u))
  rw [realizationDesc, h, Equiv.symm_apply_apply, ← hg, ← hy, hg]

theorem continuous_realizationDesc {T : Type*} [TopologicalSpace T]
    {g : ∀ n : ℕ, X _⦋n⦌ → StdSimplex ℝ (Fin (n + 1)) → T}
    (hg : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : _),
      g m (X.map θ.op x) t = g n x (t.map θ.toOrderHom))
    (hc : ∀ (n : ℕ) (x : X _⦋n⦌), Continuous (g n x)) : Continuous (realizationDesc g) :=
  realization_continuous_iff.mpr fun n x =>
    (hc n x).congr fun t => (realizationDesc_mk hg x t).symm

/-- If a map that is linear on simplices sends one interior point of a simplex `x` into the closed
simplex `y`, then it sends the whole closed simplex `x` into `y`. -/
theorem IsLinearOnSimplices.mem_range {h : |X| → |Y|} (hh : IsLinearOnSimplices h) {n m : ℕ}
    {x : X _⦋n⦌} {y : Y _⦋m⦌} {t : StdSimplex ℝ (Fin (n + 1))} (ht : IsInterior t)
    (hy : h (SSet.toTopObjMk x t) ∈ Set.range (SSet.toTopObjMk y))
    (t' : StdSimplex ℝ (Fin (n + 1))) :
    h (SSet.toTopObjMk x t') ∈ Set.range (SSet.toTopObjMk y) := by
  obtain ⟨m', y', v, hv⟩ := hh n x
  obtain ⟨k, f, _, u, hu, hfu⟩ := exists_isInterior_map (StdSimplex.affineMapMk v t)
  have hsub : ((StdSimplex.affineMapMk v t').weights.support : Set (Fin (m' + 1))) ⊆
      Set.range f.toOrderHom := by
    intro j hj
    by_contra hj'
    have h0 : (StdSimplex.affineMapMk v t).weights j = 0 := by
      rw [← hfu]
      exact Finsupp.mapDomain_of_notMem_range _ _ hj'
    rw [StdSimplex.weights_affineMapMk_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (StdSimplex.weights_nonneg _) (StdSimplex.weights_nonneg _)] at h0
    refine Finsupp.mem_support_iff.mp hj ?_
    rw [StdSimplex.weights_affineMapMk_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(mul_eq_zero.mp (h0 i hi)).resolve_left (ht i).ne', mul_zero]
  have hf : Function.Injective f.toOrderHom := SimplexCategory.mono_iff_injective.mp ‹_›
  obtain ⟨u', hu'⟩ : ∃ u', StdSimplex.map f.toOrderHom u' = StdSimplex.affineMapMk v t' :=
    ⟨_, StdSimplex.map_comap hf _ hsub⟩
  obtain ⟨l, p, _, y₀, hy₀⟩ := Y.exists_nonDegenerate (Y.map f.op y')
  have key (w : StdSimplex ℝ (Fin (k + 1))) :
      (SSet.toTopObjMk y' (w.map f.toOrderHom) : |Y|) =
        SSet.toTopObjMk y₀.1 (w.map p.toOrderHom) :=
    (SSet.toTopObjMk_map f y' w).symm.trans
      ((congrArg (SSet.toTopObjMk · w) hy₀).trans (SSet.toTopObjMk_map p y₀.1 w))
  obtain ⟨s, hs⟩ := hy
  obtain ⟨l', y₁, s₁, hs₁, h₁, ⟨g, hg⟩, -⟩ := exists_nonDegenerate_isInterior y s
  have h2 := toTopObjMk_injective_of_isInterior hs₁
    (isInterior_map_of_surjective hu (SimplexCategory.epi_iff_surjective.mp ‹Epi p›))
    (h₁.trans (hs.trans ((hv t).trans ((congrArg _ hfu.symm).trans (key u)))))
  obtain rfl : l' = l := congrArg Sigma.fst h2
  obtain rfl : y₁ = y₀ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
  refine ⟨(u'.map p.toOrderHom).map g.toOrderHom, ?_⟩
  rw [hv, ← hu', key, ← hg]
  exact (SSet.toTopObjMk_map g y _).symm

/-- **The usual description of a subdivision.** Every closed simplex of `Y` is the union of the
images of finitely many closed simplices of `X`. -/
theorem IsSubdivision.exists_finite_iUnion_eq {h : |X| ≃ₜ |Y|} (hh : IsSubdivision h) {m : ℕ}
    (y : Y _⦋m⦌) : ∃ S : Set (Σ n, X.nonDegenerate n), S.Finite ∧
      Set.range (SSet.toTopObjMk y) =
        ⋃ s ∈ S, h '' Set.range (SSet.toTopObjMk s.2.1) := by
  have hK : IsCompact (h ⁻¹' Set.range (SSet.toTopObjMk y)) :=
    h.isCompact_preimage.mpr (isCompact_range (SSet.continuous_toTopObjMk y))
  let S : Set (Σ n, X.nonDegenerate n) := {s | ∃ t, IsInterior t ∧
    h (SSet.toTopObjMk s.2.1 t) ∈ Set.range (SSet.toTopObjMk y)}
  refine ⟨S, ?_, Set.Subset.antisymm ?_ ?_⟩
  · refine (TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact
      (C := (Set.univ : Set |X|)) (D := ∅) hK).subset ?_
    rintro ⟨n, x⟩ ⟨t, ht, hy⟩
    refine ⟨SSet.toTopObjMk x.1 t, hy, ?_⟩
    exact (openCell_realization x).symm ▸ ⟨t, ht, rfl⟩
  · rintro z hz
    obtain ⟨n, x, t, ht, hx⟩ := exists_toTopObjMk_nonDegenerate (h.symm z)
    have hz' : h (SSet.toTopObjMk x.1 t) = z := by rw [hx, h.apply_symm_apply]
    exact Set.mem_biUnion (x := (⟨n, x⟩ : Σ n, X.nonDegenerate n)) ⟨t, ht, hz'.symm ▸ hz⟩
      ⟨_, ⟨t, rfl⟩, hz'⟩
  · refine Set.iUnion₂_subset fun s hs => ?_
    obtain ⟨t, ht, hy⟩ := hs
    rintro _ ⟨_, ⟨t', rfl⟩, rfl⟩
    exact hh.mem_range ht hy t'

/-- **A criterion for homeomorphisms.** Let `Ψ : |X| → |Y|` be continuous, where `Y` is nonsingular.
Assume that for every nondegenerate simplex `y` of `Y` there are a finite poset `P` and a map of the
nerve of `P` to `X` such that `Ψ` identifies the order complex of `P` with the simplex `y`, by the
affine extension of a map `v` on the elements of `P`, and such that all points over the interior of
`y` come from `P`. Then `Ψ` is a homeomorphism. -/
theorem isHomeomorph_of_forall_nonDegenerate [Y.Nonsingular] {Ψ : |X| → |Y|} (hc : Continuous Ψ)
    (H : ∀ (n : ℕ) (y : Y.nonDegenerate n), ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P)
      (α : PosetSimplices P X) (v : P → StdSimplex ℝ (Fin (n + 1))),
      (Function.Bijective fun x : ChainPoint P => StdSimplex.affineMapMk v x.1) ∧
      (∀ x : ChainPoint P,
        Ψ (α.toRealization x) = SSet.toTopObjMk y.1 (StdSimplex.affineMapMk v x.1)) ∧
      ∀ (z : |X|) (s : StdSimplex ℝ (Fin (n + 1))), IsInterior s → Ψ z = SSet.toTopObjMk y.1 s →
        z ∈ Set.range α.toRealization) : IsHomeomorph Ψ := by
  have hsec (n : ℕ) (y : Y.nonDegenerate n) : ∃ σ : StdSimplex ℝ (Fin (n + 1)) → |X|,
      Continuous σ ∧ ∀ s, Ψ (σ s) = SSet.toTopObjMk y.1 s := by
    obtain ⟨P, _, _, α, v, hv, hα, -⟩ := H n y
    let e : ChainPoint P ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hv)
        ((StdSimplex.continuous_affineMapMk v).comp ChainPoint.continuous_val)
    refine ⟨α.toRealization ∘ e.symm, α.continuous_toRealization.comp e.symm.continuous,
      fun s => (hα _).trans (congrArg _ (e.apply_symm_apply s))⟩
  have hsurj : Function.Surjective Ψ := by
    intro z
    obtain ⟨n, y, s, -, rfl⟩ := exists_toTopObjMk_nonDegenerate z
    obtain ⟨σ, -, hσ⟩ := hsec n y
    exact ⟨σ s, hσ s⟩
  have hinj : Function.Injective Ψ := by
    intro z z' h
    obtain ⟨n, y, s, hs, hz⟩ := exists_toTopObjMk_nonDegenerate (Ψ z)
    obtain ⟨P, _, _, α, v, hv, hα, hr⟩ := H n y
    obtain ⟨x, rfl⟩ := hr z s hs hz.symm
    obtain ⟨x', rfl⟩ := hr z' s hs (h.symm.trans hz.symm)
    rw [hα, hα] at h
    rw [hv.1 (toTopObjMk_injective y.2 h)]
  let e := Equiv.ofBijective Ψ ⟨hinj, hsurj⟩
  refine (Homeomorph.mk e hc ?_).isHomeomorph
  refine realization_continuous_iff.mpr fun n x => ?_
  obtain ⟨m, p, _, y, rfl⟩ := Y.exists_nonDegenerate x
  obtain ⟨σ, hσ, hσ'⟩ := hsec m y
  refine (hσ.comp (StdSimplex.continuous_map ℝ p.toOrderHom)).congr fun t => ?_
  refine (e.symm_apply_eq.mpr ?_).symm
  exact (SSet.toTopObjMk_map p y.1 t).trans (hσ' _).symm

end TopComb
