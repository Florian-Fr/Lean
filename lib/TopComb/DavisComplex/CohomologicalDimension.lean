module

public import TopComb.DavisComplex.RationalHomology
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# The cohomological dimension of Coxeter groups and their subgroups

Let `cs : CoxeterSystem M W` be a Coxeter system whose spherical sets have at most `d` elements. So
the Davis complex has dimension at most `d`.

* `TopComb.DavisComplex.isZero_groupCohomology_of_card_le`: a group with a regular action on an
  acyclic complex of dimension at most `d` has no homology and cohomology above the degree `d`, if
  the orders of the stabilizers are finite and invertible.
* `TopComb.DavisComplex.isZero_groupCohomology_of_isUnit`: the cohomology of a subgroup of `W` with
  coefficients in any representation over `k` vanishes above the degree `d`, if the orders of the
  finite standard parabolic subgroups are units of `k`. So the rational cohomological dimension of
  `W` is at most `d`.
* `TopComb.DavisComplex.isZero_groupCohomology_of_torsionFree`: **the cohomological dimension of a
  torsion-free subgroup is at most `d`**, for all rings of coefficients. As there are such subgroups
  of finite index, the virtual cohomological dimension of `W` is at most `d`.

## References

* J.-P. Serre, *Cohomologie des groupes discrets*, 1971.
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MulAction TauCeti AbstractSimplicialComplex TopComb.Smith

universe u v

namespace TopComb.DavisComplex

section General

variable {V : Type u} (K : AbstractSimplicialComplex V) (G : Type u) [Group G] [MulAction G V]
  (k : Type u) [CommRing k] {d n : ℕ}

theorem isZero_chainComplexRep_X [LinearOrder V] [K.IsSimplicialAction G]
    (hd : ∀ σ ∈ K, σ.card ≤ d + 1) (hn : d < n) : IsZero ((chainComplexRep K G k).X n) := by
  have : IsEmpty (RelCell K ⊥ n) := ⟨fun c => by
    have h₁ := hd _ c.cell.1.2
    have h₂ := c.cell.2
    omega⟩
  refine (IsZero.iff_id_eq_zero _).mpr <| Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    LinearMap.ext fun x => ?_
  exact Subsingleton.elim (α := RelChain K ⊥ k n) _ _

variable [IsRegularAction K G] [ContractibleSpace K.Realization]

/-- A group with a regular action on a contractible complex of dimension at most `d` has a
projective resolution of length at most `d`, if the orders of the stabilizers are finite and
invertible. -/
theorem exists_projectiveResolution (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hst : ∀ v : V, Finite (stabilizer G v) ∧ IsUnit (Nat.card (stabilizer G v) : k)) :
    ∃ P : ProjectiveResolution (Rep.trivial k G k), ∀ n, d < n → IsZero (P.complex.X n) := by
  let _ := orbitQuotientLinearOrder G V
  let _ := orbitLinearOrder G V
  have := isOrbitOrder_orbitLinearOrder G V
  exact ⟨chainResolution G k (isAcyclic_of_contractibleSpace K k) hst,
    fun n hn => isZero_chainComplexRep_X K G k hd hn⟩

/-- The homology of a group with a regular action on a contractible complex of dimension at most `d`
vanishes above the degree `d`, if the orders of the stabilizers are finite and invertible. -/
theorem isZero_groupHomology_of_card_le (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hst : ∀ v : V, Finite (stabilizer G v) ∧ IsUnit (Nat.card (stabilizer G v) : k))
    (A : Rep.{u} k G) (hn : d < n) : IsZero (groupHomology A n) := by
  obtain ⟨P, hP⟩ := exists_projectiveResolution K G k hd hst
  refine IsZero.of_iso ?_ (groupHomologyIso A n P)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (((Rep.coinvariantsTensor k G).obj A).map_isZero (hP n hn))

/-- The cohomology of a group with a regular action on a contractible complex of dimension at most
`d` vanishes above the degree `d`, if the orders of the stabilizers are finite and invertible. -/
theorem isZero_groupCohomology_of_card_le (hd : ∀ σ ∈ K, σ.card ≤ d + 1)
    (hst : ∀ v : V, Finite (stabilizer G v) ∧ IsUnit (Nat.card (stabilizer G v) : k))
    (A : Rep.{u} k G) (hn : d < n) : IsZero (groupCohomology A n) := by
  obtain ⟨P, hP⟩ := exists_projectiveResolution K G k hd hst
  refine IsZero.of_iso ?_ (groupCohomologyIso A n P)
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_iff_subsingleton.mpr ?_)
  exact ⟨fun f g => (hP n hn).eq_of_src f g⟩

end General

/-! ### Coxeter groups -/

variable {B : Type v} {W : Type u} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {d : ℕ}

open SphericalCoset

attribute [local instance] isSimplicialAction_orderComplex_of_covariant

/-- **The rational cohomological dimension of a Coxeter group**: if the spherical sets have at most
`d` elements and the orders of the finite standard parabolic subgroups are units of `k`, then the
cohomology of every subgroup with coefficients in a representation over `k` vanishes above the
degree `d`. -/
theorem isZero_groupCohomology_of_isUnit (hd : ∀ T : Set B, IsSpherical cs T → T.ncard ≤ d)
    (Γ : Subgroup W) (k : Type u) [CommRing k]
    (hk : ∀ T, IsSpherical cs T → IsUnit (Nat.card (cs.parabolic T) : k)) (A : Rep.{u} k Γ) {n : ℕ}
    (hn : d < n) : IsZero (groupCohomology A n) :=
  have := contractibleSpace_davisComplex cs
  isZero_groupCohomology_of_card_le (davisComplex cs) Γ k
    (fun _ => card_le_of_mem_davisComplex cs hd) (isUnit_natCard_stabilizer hk Γ) A hn

/-- **The cohomological dimension of a torsion-free subgroup of a Coxeter group** is at most the
dimension of the Davis complex. -/
theorem isZero_groupCohomology_of_torsionFree
    (hd : ∀ T : Set B, IsSpherical cs T → T.ncard ≤ d) {Γ : Subgroup W}
    (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) (k : Type u) [CommRing k] (A : Rep.{u} k Γ) {n : ℕ}
    (hn : d < n) : IsZero (groupCohomology A n) := by
  have := contractibleSpace_davisComplex cs
  refine isZero_groupCohomology_of_card_le (davisComplex cs) Γ k
    (fun _ => card_le_of_mem_davisComplex cs hd) (fun C => ?_) A hn
  have : Subsingleton (stabilizer Γ C) := ⟨fun x y => by
    have h (x : stabilizer Γ C) : x = 1 :=
      Subtype.ext (Subtype.ext (eq_one_of_smul_eq (hΓ _ x.1.2) (C := C) x.2))
    rw [h x, h y]⟩
  exact ⟨inferInstance, by rw [Nat.card_unique, Nat.cast_one]; exact isUnit_one⟩

end TopComb.DavisComplex
