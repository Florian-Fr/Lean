module

public import TopComb.SerreGeneralGroups.LerayHirsch
public import TopComb.SerreGeneralGroups.CupProducts
public import TopComb.SerreGeneralGroups.BorelColumn

/-!
# The Leray–Hirsch theorem for Borel pairs of topological groups

Let `G` be a topological group, `F` a `G`-space, `A ⊆ F` an invariant subset and `k` a commutative
ring.

* `TopComb.ChartSystem.bijective_pairLerayHirsch`: for a pair over a space with a chart system,
  classes that restrict to bases of the cohomology of the fibre, finitely many in every degree, give
  bijective Leray–Hirsch maps;
* `TopComb.JoinBorel.degenerates_serreTower`, `TopComb.JoinBorel.exists_basis_fiberAt`: if classes
  of `(F_G, A_G)` restrict to a basis of `H*(F, A; k)`, the Leray–Serre spectral sequence
  degenerates and the classes are a basis of `H*(F_G, A_G; k)` over `H*(BG; k)`;
* `TopComb.JoinBorel.surjective_fiberAt_iff_degenerates`: if `H*(F, A; k)` is free and finitely
  generated in every degree, `(F, A)` is totally non-homologous to zero if and only if `G` acts
  trivially on `H*(F, A; k)` and the spectral sequence degenerates.

No homology groups and no principal ideal domains are needed: the proof works with the filtration of
the cochains by the skeleta of the singular complex of `BG`.

References: T. tom Dieck, *Transformation Groups*, III.(1.18), p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Module

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

namespace ChartSystem

variable {P : TopPair.{0}} {Y : TopCat.{0}} {g : P.fst ⟶ Y} {Q : SSetPair.{0}} {G : Type}
  {act : G → (Q ⟶ Q)}
  (S : ChartSystem (P := TopPair.toSSetPair.obj P) k (TopCat.toSSet.map g) act)
  {e₀ : S.total _⦋0⦌} {j : Q ⟶ TopPair.toSSetPair.obj P} (hj : S.IsFibre e₀ j) {ι : ℕ → Type}
  [∀ q, Fintype (ι q)] (β : ∀ q, Basis (ι q) k ((relCochains k Q).homology q))
  (c : ∀ q : ℕ, ι q → P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q)

include S hj in
/-- **The Leray–Hirsch theorem.** If classes `c q i` of `P`, finitely many in every degree, restrict
to bases of the cohomology of the fibre, the Leray–Hirsch maps
`(a_{q,p,i}) ↦ ∑ g^* a_{q,p,i} ⌣ c q i` are bijective. The coefficients form an arbitrary
commutative ring. -/
theorem bijective_pairLerayHirsch (hβ : ∀ q i, β q i = relPullback k j q (c q i))
    (m : ℕ) :
    Function.Bijective (pairLerayHirsch kk P g c m) := by
  classical
  choose z hz using fun q (i : ι q) ↦ surjective_relClass (P := TopPair.toSSetPair.obj P) (c q i)
  have hβ' (q : ℕ) (i : ι q) : β q i = relPullback k j q (relClass k _ q (z q i)) := by
    rw [hβ, ← hz]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    choose a ha ha' hau using fun i : LHIndex ι m ↦ exists_values_of_class (u i)
    let s : relCocycles k (TopPair.toSSetPair.obj P) m := ∑ i : LHIndex ι m,
      ⟨_, baseProduct_mem_relCocycles (P := TopPair.toSSetPair.obj P)
        (π := TopCat.toSSet.map g) i.add_eq (ha' i) (z i.1.1.1 i.2).2⟩
    have hs : relClass k _ m s = 0 := by
      refine Eq.trans ?_ hu
      rw [pairLerayHirsch_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hz]
      exact (pullbackCup_relClass g i.add_eq (hau i) (ha' i) (z i.1.1.1 i.2)).symm
    have hs' : s.1 = productSum z (TopCat.toSSet.map g) a := Submodule.coe_sum _ _ _
    funext i
    refine (hau i).eq_zero (S.isRelCobd_of_productSum β hj z hβ' a ha ha' ?_ i)
    exact hs' ▸ (relClass_eq_zero_iff s).1 hs
  · intro w
    refine S.mem_of_baseProduct_mem β hj z hβ' (LinearMap.range (pairLerayHirsch kk P g c m))
      (fun p q h i a _ ha ↦ ?_) w
    obtain ⟨u, hu⟩ := exists_isClassOfValues ha
    let j₀ : LHIndex ι m := ⟨⟨(q, p), (add_comm q p).trans h⟩, i⟩
    refine ⟨Pi.single j₀ u, ?_⟩
    rw [pairLerayHirsch_apply, Finset.sum_eq_single j₀ (fun b _ hb ↦ by
      rw [Pi.single_eq_of_ne hb, map_zero]) (by simp), Pi.single_eq_same]
    refine Eq.trans ?_ (pullbackCup_relClass g h hu ha (z q i))
    rw [hz]

end ChartSystem

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (A : SubMulAction G F)

section Basis

variable {ι : ℕ → Type} [∀ q, Fintype (ι q)] (β : ∀ q, Basis (ι q) k (pairCohomology A k q))
  (c : ∀ q : ℕ, ι q → (pair A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q)
  (e : MilnorJoin G)

/-- **The Leray–Serre spectral sequence of a Borel pair degenerates** if classes of `(F_G, A_G)`,
finitely many in every degree, restrict to a basis of `H*(F, A; k)`. -/
theorem degenerates_serreTower
    (hβ : ∀ q i, β q i = TopPair.singularCohomologyMap (fiberAt A e) q (c q i)) :
    (serreTower A k).Degenerates := by
  choose z hz using fun q (i : ι q) ↦ surjective_relClass (P := singularPair A) (c q i)
  refine (chartSystem A k).degenerates_of_basis (e₀ := pointSimplex e)
    (j := TopPair.toSSetPair.map (fiberAt A e)) β (isFibre_fiberAt (k := k) A e) z fun q i ↦ ?_
  rw [hz]
  exact hβ q i

/-- **Bases of the equivariant cohomology of a pair**, for a topological group `G` and a commutative
ring `k`. Classes `c q i` of `(F_G, A_G)`, finitely many in every degree, whose restrictions to the
fibre form a basis of `H*(F, A; k)` are a basis of `H*(F_G, A_G; k)` over `H*(BG; k)`. -/
theorem exists_basis_fiberAt
    (hβ : ∀ q i, β q i = TopPair.singularCohomologyMap (fiberAt A e) q (c q i)) :
    letI := SerrePages.pairPullbackModule (K := k) (P := pair A)
      (Y := TopCat.of (MilnorJoin.Base G)) (projHom G F)
    ∃ b : Basis (Σ q, ι q) (CohomologyRing k (TopCat.of (MilnorJoin.Base G)))
        (PairCohomology.Total k (pair A)), ∀ s, b s = PairCohomology.of s.1 (c s.1 s.2) :=
  SerrePages.exists_basis_pairPullbackModule (P := pair A)
    (Y := TopCat.of (MilnorJoin.Base G)) _ c fun m ↦
    (chartSystem A k).bijective_pairLerayHirsch (e₀ := pointSimplex e)
      (j := TopPair.toSSetPair.map (fiberAt A e)) (isFibre_fiberAt (k := k) A e) β c hβ m

end Basis

/-! ### Free cohomology of the fibre -/

variable (hfree : ∀ q, Module.Free k (pairCohomology A k q))
  (hfin : ∀ q, Module.Finite k (pairCohomology A k q)) (e : MilnorJoin G)
include hfree hfin

/-- **Totally non-homologous to zero and degeneration.** Let `H*(F, A; k)` be free and finitely
generated in every degree. The restriction `H*(F_G, A_G; k) → H*(F, A; k)` to the fibre is
surjective if and only if `G` acts trivially on `H*(F, A; k)` and the Leray–Serre spectral sequence
of `(F_G, A_G) → BG` degenerates. -/
theorem surjective_fiberAt_iff_degenerates :
    (∀ q, Function.Surjective (TopPair.singularCohomologyMap (R := kk) (k := k) (M := kk)
      (fiberAt A e) q)) ↔
    (∀ q (u : pairCohomology A k q) (g : G),
        TopPair.singularCohomologyMap (smulPairMap A g) q u = u) ∧
      (serreTower A k).Degenerates := by
  refine ⟨fun h ↦ ⟨((surjective_fiberAt_iff_columnDegenerates A e).1 h).1, ?_⟩,
    fun h ↦ (surjective_fiberAt_iff_columnDegenerates A e).2 ⟨h.1, h.2.column 0⟩⟩
  let β (q : ℕ) := Module.Free.chooseBasis k (pairCohomology A k q)
  choose c hc using fun q i ↦ h q (β q i)
  exact degenerates_serreTower A β c e fun q i ↦ (hc q i).symm

/-- Let `H*(F, A; k)` be free and finitely generated in every degree. If the restriction to the
fibre is surjective, there are classes `c q i` of `(F_G, A_G)`, `i < rank H^q(F, A; k)`, that
restrict to a basis of `H*(F, A; k)` and form a basis of `H*(F_G, A_G; k)` over `H*(BG; k)`. -/
theorem exists_basis_of_surjective_fiberAt [Nontrivial k]
    (h : ∀ q, Function.Surjective (TopPair.singularCohomologyMap (R := kk) (k := k) (M := kk)
      (fiberAt A e) q)) :
    letI := SerrePages.pairPullbackModule (K := k) (P := pair A)
      (Y := TopCat.of (MilnorJoin.Base G)) (projHom G F)
    ∃ (c : ∀ q, Fin (finrank k (pairCohomology A k q)) → PairCohomology.Group k (pair A) q)
      (b : Basis (Σ q, Fin (finrank k (pairCohomology A k q)))
        (CohomologyRing k (TopCat.of (MilnorJoin.Base G))) (PairCohomology.Total k (pair A))),
      (∀ s, b s = PairCohomology.of s.1 (c s.1 s.2)) ∧
        ∀ q, ∃ β : Basis (Fin (finrank k (pairCohomology A k q))) k (pairCohomology A k q),
          ∀ i, β i = TopPair.singularCohomologyMap (fiberAt A e) q (c q i) := by
  let β (q : ℕ) := Module.finBasis k (pairCohomology A k q)
  choose c hc using fun q i ↦ h q (β q i)
  obtain ⟨b, hb⟩ := exists_basis_fiberAt A β c e fun q i ↦ (hc q i).symm
  exact ⟨c, b, hb, fun q ↦ ⟨β q, fun i ↦ (hc q i).symm⟩⟩

end JoinBorel

end TopComb
