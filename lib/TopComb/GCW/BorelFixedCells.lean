module

public import TopComb.Cohomology.ElementaryRelative
public import TopComb.GCW.BorelCellLocalization
public import TopComb.GCW.RelSubcomplex
public import TopComb.GCW.Whitehead

/-!
# Localization at a subgroup on a bounded-dimensional G-complex

For a finite elementary abelian group the subgroup fixed space is an
invariant subcomplex. The relative cells all have isotropy in the family
of character denominators, so tom Dieck III.(3.8) applies directly to
III.(3.13) and (4.36). No tautness or covering hypotheses remain.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set AlgebraicTopology TauCeti

namespace TopComb.ElementaryLocalization

variable {G X : Type} [CommGroup G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (K : GCWComplex G (univ : Set X)) (H : Subgroup G)

omit [ContinuousSMul G X] in
/-- The fixed space is a subcomplex by the closed-family criterion. -/
theorem fixed_subcomplex : K.IsSubcomplex (fixed H X : Set X) ∅ := by
  let F : Set (Subgroup G) := {L | H ≤ L}
  have he : RelGCWComplex.isotropyIn (X := X) F = (fixed H X : Set X) :=
    Set.ext fun x => (mem_fixed H x).symm
  have hc (L : Subgroup G) (hL : L ∈ F) (g : G) :
      L.map (MulAut.conj g).toMonoidHom ∈ F := by
    change H ≤ L.map _
    exact fun x hx => ⟨x, hL hx, by simp [MulAut.conj_apply]⟩
  have hs (L : Subgroup G) (hL : L ∈ F) (L' : Subgroup G) (hl : L ≤ L') :
      L' ∈ F := (show H ≤ L from hL).trans hl
  have h := K.isSubcomplex_isotropyIn hc hs (by simp)
  rwa [univ_inter, empty_inter, he] at h

variable [Finite G] [IsTopologicalGroup G] [DiscreteTopology G] {p : ℕ} [Fact p.Prime]

/-- Subgroup localization on a complex of bounded dimension. -/
theorem cellular (hexp : ∀ g : G, g ^ p = 1) {d : ℕ} (hd : K.skeletonLT d = univ)
    (M : ModuleCat.{0} (ZMod p)) :
    IsBorelLocalIso M (denominators p H) (Volovikov.subMulActionIncl (fixed H X)) := by
  let L := (fixed_subcomplex K H).rel
  have he : L.skeletonLT d = univ := by
    change (fixed H X : Set X) ∪ K.skeletonLT d = univ
    rw [hd, union_univ]
  apply OrbitCover.localization L (multiplicative p H) M he (Set.toFinite _)
  intro n j
  rw [mem_family hexp, ← L.stabilizer_charMap_center]
  exact fun h => (L.charMap_center_mem n j).2
    (L.base_subset_skeletonLT n ((mem_fixed H _).mpr h))

/-- The relative version when the ambient space and subspace both carry
bounded-dimensional equivariant CW structures. They need not be compatible. -/
theorem cellular_pair (hexp : ∀ g : G, g ^ p = 1) {d : ℕ} (hd : K.skeletonLT d = univ)
    (A : SubMulAction G X) (L : GCWComplex G (univ : Set A)) {e : ℕ}
    (he : L.skeletonLT e = univ) (M : ModuleCat.{0} (ZMod p)) :
    PairLocalization.Relative M (denominators p H)
      (TopCat.ofHom (borelBaseProj G X)) (fixedIncl H A) :=
  PairLocalization.of_absolute _ _ _ _ (multiplicative p H)
    (cellular K H hexp hd M) (cellular L H hexp he M)

end TopComb.ElementaryLocalization
