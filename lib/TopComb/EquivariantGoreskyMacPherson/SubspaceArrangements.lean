module

public import TopComb.Arrangement.Formula
public import TopComb.EquivariantGoreskyMacPherson.FullFormula

/-!
# Arrangements of linear subspaces with a linear group action

Let `A` be a finite family of linear subspaces of a finite-dimensional real vector space `V`, and
let a group `G` act linearly on `V` by `ρ` such that every `g` maps the members of `A` to members of
`A`. Then `G` acts on the partially ordered set of the intersections of members, and on the
cohomology of the complement `M` of the union of the members. The family is a `c`-arrangement if all
members have codimension `c` and the codimensions of all intersections are multiples of `c`. For a
`c`-arrangement with `c ≥ 2` and every commutative ring `R` there are isomorphisms of
representations

`H^i(M; R) ≅ ⨁_K Ind (det (V ⧸ K) ⊗ H̃_{codim K - i - 2}(Δ(K, V); R))`, `i ≥ 1`,

where `K` runs over representatives of the orbits of the proper subspaces that are intersections of
members, and `Δ(K, V)` is the order complex of the intersections strictly between `K` and `V`.

* `TopComb.IsCArrangement`: `c`-arrangements.
* `TopComb.arrangementSymmetry`: the action on the system of the intersections.
* `TopComb.complementRep`: the action on the cohomology of the complement.
* `TopComb.exists_sum_ind_equiv_arrangementComplement`: **the equivariant formula of Goresky and
  MacPherson for `c`-arrangements**.
* `TopComb.complementRep_zero`: the action in degree `0` is trivial.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 2.
* M. Goresky, R. MacPherson, *Stratified Morse Theory*, Springer, 1988, Part III.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopologicalSpace SSet Module TauCeti Representation MulAction
open TopComb.PolyhedralProducts TopComb.MomentAngleRing TopComb.ConfigurationCohomology
open TopComb.PartitionRep

namespace TopComb

open EquivariantGM

variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A `c`-arrangement**: all members have codimension `c`, and the codimension of every
intersection of members is a multiple of `c`. The second condition is equivalent to the condition
that the codimension of `K` in `K'` is a multiple of `c` for all intersections `K ⊆ K'` of members,
because the whole space is the intersection of the empty family. -/
structure IsCArrangement (A : ι → Submodule ℝ V) (c : ℕ) : Prop where
  /-- the members have codimension `c` -/
  codim_eq : ∀ i, finrank ℝ (V ⧸ A i) = c
  /-- the codimensions of the intersections are multiples of `c` -/
  dvd_codim : ∀ K ∈ intersections A, c ∣ finrank ℝ (V ⧸ K)

section Lattice

variable [Finite ι] [FiniteDimensional ℝ V] {A : ι → Submodule ℝ V} {c : ℕ}

instance finite_intersections : Finite (intersections A) :=
  finite_range fun I : Set ι => ⨅ i ∈ I, A i

theorem codim_arrangementFlatSystem_eq (K : intersections A) :
    (arrangementFlatSystem A).codim K = finrank ℝ (V ⧸ K.1) :=
  codim_arrangementFlatSystem A K

namespace IsCArrangement

variable (h : IsCArrangement A c) (hc : 0 < c)

include h hc

omit [Finite ι] [FiniteDimensional ℝ V] in
theorem ne_top (i : ι) : A i ≠ ⊤ := fun hi => by
  have h₁ := h.codim_eq i
  rw [hi, finrank_zero_of_subsingleton] at h₁
  exact hc.ne h₁

omit [Finite ι] hc in
theorem eq_of_le {i j : ι} (hij : A i ≤ A j) : A i = A j := by
  refine Submodule.eq_of_le_of_finrank_eq hij ?_
  have h₁ := (A i).finrank_quotient_add_finrank
  have h₂ := (A j).finrank_quotient_add_finrank
  rw [h.codim_eq] at h₁ h₂
  lia

omit [Finite ι] [FiniteDimensional ℝ V] h hc in
/-- A proper intersection of members is contained in a member. -/
theorem _root_.TopComb.exists_le_of_lt_top {K : intersections A} (hK : K < ⊤) : ∃ i, K.1 ≤ A i := by
  obtain ⟨I, hI⟩ := K.2
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · refine absurd (Subtype.ext ?_) hK.ne
    rw [show (⊤ : intersections A).1 = ⊤ from IntersectionLattice.toSubmodule_bot (A := A), ← hI]
    simp
  · exact ⟨i, hI ▸ iInf₂_le i hi⟩

omit [Finite ι] in
/-- The members are the maximal proper elements of the lattice. -/
theorem isCoatom_iff (K : intersections A) : IsCoatom K ↔ ∃ i, K.1 = A i := by
  have htop : (⊤ : intersections A).1 = ⊤ := IntersectionLattice.toSubmodule_bot (A := A)
  have hlt : ∀ i, (⟨A i, apply_mem_intersections i⟩ : intersections A) < ⊤ := fun i =>
    lt_top_iff_ne_top.2 fun h' => h.ne_top hc i ((congrArg Subtype.val h').trans htop)
  constructor
  · intro hK
    obtain ⟨i, hi⟩ := exists_le_of_lt_top (lt_top_iff_ne_top.2 hK.1)
    refine ⟨i, ?_⟩
    by_contra hne
    exact (hlt i).ne (hK.2 ⟨A i, apply_mem_intersections i⟩
      (lt_of_le_of_ne hi fun h' => hne (congrArg Subtype.val h')))
  · rintro ⟨i, hi⟩
    obtain rfl : K = ⟨A i, apply_mem_intersections i⟩ := Subtype.ext hi
    refine ⟨(hlt i).ne, fun K' hK' => ?_⟩
    by_contra hne
    obtain ⟨j, hj⟩ := exists_le_of_lt_top (lt_top_iff_ne_top.2 hne)
    have h₁ : A i = A j := h.eq_of_le (le_trans (b := K'.1) hK'.le hj)
    exact hK'.not_ge (hj.trans h₁.symm.le)

omit [Finite ι] in
theorem isCoatomistic : IsCoatomistic (intersections A) := by
  refine ⟨fun K => ?_⟩
  obtain ⟨I, hI⟩ := K.2
  refine ⟨{a | ∃ i ∈ I, a.1 = A i}, ⟨?_, fun K' hK' => ?_⟩, ?_⟩
  · rintro a ⟨i, hi, ha⟩
    change K.1 ≤ a.1
    rw [ha, ← hI]
    exact iInf₂_le i hi
  · change K'.1 ≤ K.1
    rw [← hI]
    refine le_iInf₂ fun i hi => ?_
    exact hK' (show (⟨A i, apply_mem_intersections i⟩ : intersections A) ∈ _ from ⟨i, hi, rfl⟩)
  · rintro a ⟨i, hi, ha⟩
    exact (h.isCoatom_iff hc a).2 ⟨i, ha⟩

/-- The system of the intersections of a `c`-arrangement is a `c`-arrangement. -/
theorem isCArrangement_flatSystem : (arrangementFlatSystem A).IsCArrangement c where
  codim_eq K hK := by
    obtain ⟨i, hi⟩ := (h.isCoatom_iff hc K).1 hK
    rw [codim_arrangementFlatSystem_eq, hi, h.codim_eq]
  dvd_codim K := by
    rw [codim_arrangementFlatSystem_eq]
    exact h.dvd_codim K.1 K.2

end IsCArrangement

end Lattice

/-! ### Group actions -/

/-- The composition of an equivariant isomorphism with an equivariant isomorphism. -/
theorem exists_equivariant_trans {R D M M' G : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {a : G → D → D} {b : G → M → M}
    {b' : G → M' → M'} (h : ∃ e : D ≃ₗ[R] M, ∀ g z, e (a g z) = b g (e z)) (T : M ≃ₗ[R] M')
    (hT : ∀ g z, T (b g z) = b' g (T z)) :
    ∃ e : D ≃ₗ[R] M', ∀ g z, e (a g z) = b' g (e z) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e ≪≫ₗ T, fun g z => (congrArg T (he g z)).trans (hT g (e z))⟩

section Action

variable {G : Type} [Group G] (ρ : Representation ℝ G V) {A : ι → Submodule ℝ V}

/-- The family is invariant if the image of every member under an element of `G` is a member. -/
def IsInvariantArrangement (A : ι → Submodule ℝ V) : Prop := ∀ g i, ∃ j, (A i).map (ρ g) = A j

theorem rep_inv_apply_self (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
  rfl

theorem rep_apply_inv_self (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  have h := rep_inv_apply_self ρ g⁻¹ v
  rwa [inv_inv] at h

theorem comap_rep_inv (g : G) (K : Submodule ℝ V) : K.comap (ρ g⁻¹) = K.map (ρ g) := by
  ext v
  constructor
  · exact fun hv => ⟨_, hv, rep_apply_inv_self ρ g v⟩
  · rintro ⟨w, hw, rfl⟩
    change ρ g⁻¹ (ρ g w) ∈ K
    rwa [rep_inv_apply_self]

variable {ρ}

/-- The image of an intersection of members is an intersection of members. -/
theorem IsInvariantArrangement.comap_mem (hA : IsInvariantArrangement ρ A) (g : G)
    {K : Submodule ℝ V} (hK : K ∈ intersections A) : K.comap (ρ g⁻¹) ∈ intersections A := by
  obtain ⟨I, rfl⟩ := hK
  choose f hf using fun i => hA g i
  refine ⟨f '' I, ?_⟩
  rw [iInf_image, Submodule.comap_iInf]
  refine iInf_congr fun i => ?_
  rw [Submodule.comap_iInf]
  exact iInf_congr fun _ => (hf i).symm.trans (comap_rep_inv ρ g _).symm

/-- The action of `G` on the intersections of members, `K ↦ g K`. -/
def IsInvariantArrangement.order (hA : IsInvariantArrangement ρ A) :
    G →* (intersections A ≃o intersections A) where
  toFun g :=
    { toFun := fun K => ⟨K.1.comap (ρ g⁻¹), hA.comap_mem g K.2⟩
      invFun := fun K => ⟨K.1.comap (ρ g⁻¹⁻¹), hA.comap_mem g⁻¹ K.2⟩
      left_inv := fun K => Subtype.ext (Submodule.ext fun v => by
        change ρ g⁻¹ (ρ g⁻¹⁻¹ v) ∈ K.1 ↔ _
        rw [rep_apply_inv_self])
      right_inv := fun K => Subtype.ext (Submodule.ext fun v => by
        change ρ g⁻¹⁻¹ (ρ g⁻¹ v) ∈ K.1 ↔ _
        rw [rep_inv_apply_self])
      map_rel_iff' := fun {K K'} => by
        refine ⟨fun h v hv => ?_, fun h => Submodule.comap_mono h⟩
        have h₁ := h (x := ρ g v) (show ρ g⁻¹ (ρ g v) ∈ K.1 by rwa [rep_inv_apply_self])
        change ρ g⁻¹ (ρ g v) ∈ K'.1 at h₁
        rwa [rep_inv_apply_self] at h₁ }
  map_one' := OrderIso.ext (funext fun K => Subtype.ext (Submodule.ext fun v => by
    change ρ 1⁻¹ v ∈ K.1 ↔ _
    rw [inv_one, map_one]
    rfl))
  map_mul' g g' := OrderIso.ext (funext fun K => Subtype.ext (Submodule.ext fun v => by
    change ρ (g * g')⁻¹ v ∈ K.1 ↔ ρ g'⁻¹ (ρ g⁻¹ v) ∈ K.1
    rw [mul_inv_rev, map_mul]
    rfl))

theorem IsInvariantArrangement.coe_order (hA : IsInvariantArrangement ρ A) (g : G)
    (K : intersections A) : (hA.order g K).1 = K.1.map (ρ g) := comap_rep_inv ρ g K.1

variable [FiniteDimensional ℝ V]

variable (ρ) in
/-- The linear automorphisms of a representation on a finite-dimensional space, as continuous linear
automorphisms. -/
def repContinuous : G →* (V ≃L[ℝ] V) where
  toFun g := (LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹) (LinearMap.ext (rep_apply_inv_self ρ g))
    (LinearMap.ext (rep_inv_apply_self ρ g))).toContinuousLinearEquiv
  map_one' := ContinuousLinearEquiv.ext (funext fun v => by
    change ρ 1 v = v
    rw [map_one]
    rfl)
  map_mul' g g' := ContinuousLinearEquiv.ext (funext fun v => by
    change ρ (g * g') v = ρ g (ρ g' v)
    rw [map_mul]
    rfl)

theorem repContinuous_apply (g : G) (v : V) : repContinuous ρ g v = ρ g v := rfl

variable [Finite ι]

/-- **The action on the system of the intersections** of an invariant arrangement. -/
def arrangementSymmetry (hA : IsInvariantArrangement ρ A) :
    (arrangementFlatSystem A).Symmetry G where
  order := hA.order
  linear := repContinuous ρ
  mem_iff g K v := by
    change v ∈ K.1 ↔ ρ g⁻¹ (ρ g v) ∈ K.1
    rw [rep_inv_apply_self]

/-! ### The action on the complement -/

omit [FiniteDimensional ℝ V] [Finite ι] in
theorem IsInvariantArrangement.apply_mem_complement (hA : IsInvariantArrangement ρ A) (g : G)
    {v : V} (hv : v ∈ arrangementComplement A) : ρ g v ∈ arrangementComplement A := by
  rw [mem_arrangementComplement] at hv ⊢
  intro i hi
  obtain ⟨j, hj⟩ := hA g⁻¹ i
  refine hv j (hj ▸ ⟨ρ g v, hi, rep_inv_apply_self ρ g v⟩)

/-- The action of `g` on the complement of an invariant arrangement. -/
def complementMap (hA : IsInvariantArrangement ρ A) (g : G) :
    C(arrangementComplement A, arrangementComplement A) :=
  ⟨fun v => ⟨ρ g v, hA.apply_mem_complement g v.2⟩, by
    have h : Continuous (ρ g) := (repContinuous ρ g).continuous
    fun_prop⟩

variable (R : Type) [CommRing R]

omit [Finite ι] in
/-- **The representation of `G` on the cohomology of the complement of an invariant arrangement**:
`g` acts as the pullback along `g⁻¹`. -/
def complementRep (hA : IsInvariantArrangement ρ A) (n : ℕ) :
    Representation R G (CohomologyGroup R (TopCat.of (arrangementComplement A)) n) where
  toFun g := degPull R (complementMap hA g⁻¹) n
  map_one' := LinearMap.ext fun z => by
    refine Eq.trans ?_ (degPull_id R n z)
    refine congrArg (fun f => degPull R f n z) (ContinuousMap.ext fun v => Subtype.ext ?_)
    change ρ 1⁻¹ v.1 = v.1
    rw [inv_one, map_one]
    rfl
  map_mul' g g' := LinearMap.ext fun z => by
    refine Eq.trans ?_ (degPull_comp R _ _ n z)
    refine congrArg (fun f => degPull R f n z) (ContinuousMap.ext fun v => Subtype.ext ?_)
    change ρ (g * g')⁻¹ v.1 = ρ g'⁻¹ (ρ g⁻¹ v.1)
    rw [mul_inv_rev, map_mul]
    rfl

omit [Finite ι] in
theorem complementRep_apply (hA : IsInvariantArrangement ρ A) (n : ℕ) (g : G)
    (z : CohomologyGroup R (TopCat.of (arrangementComplement A)) n) :
    complementRep R hA n g z = degPull R (complementMap hA g⁻¹) n z := rfl

variable [Fintype (intersections A)]

/-- The cohomology of the complement of an arrangement and of the system of the intersections. -/
theorem exists_complementRep_equiv (hA : IsInvariantArrangement ρ A) (htop : ∀ i, A i ≠ ⊤) (n : ℕ) :
    ∃ T : CohomologyGroup R (TopCat.of ((arrangementFlatSystem A).upperOpen ⊥)) n ≃ₗ[R]
      CohomologyGroup R (TopCat.of (arrangementComplement A)) n,
      ∀ g z, T ((arrangementSymmetry hA).cohomologyRep R n g z) =
        complementRep R hA n g (T z) := by
  let φ : arrangementComplement A ≃ₜ (arrangementFlatSystem A).upperOpen ⊥ :=
    Homeomorph.setCongr ((complement_arrangementFlatSystem A htop).symm.trans
      (arrangementFlatSystem A).coe_upperOpen_bot.symm)
  refine ⟨degPullEquiv R φ.toHomotopyEquiv n, fun g z => ?_⟩
  exact (degPull_comp R _ φ.toHomotopyEquiv.toFun n z).symm.trans
    (degPull_comp R φ.toHomotopyEquiv.toFun (complementMap hA g⁻¹) n z)

variable {c : ℕ}

/-- **The equivariant formula of Goresky and MacPherson for `c`-arrangements.** Let `A` be a finite
`c`-arrangement of linear subspaces of a finite-dimensional real vector space `V` with `c ≥ 2`, let
a group `G` act linearly on `V` and permute the members of `A`, let `R` be a commutative ring, and
let `i ≥ 1`. The representation of `G` on `H^i(M; R)`, where `M` is the complement of the union of
the members, is the direct sum of the representations that are induced from the stabilizers of the
proper subspaces `K` that are intersections of members, one for every orbit. The representation of
the stabilizer of `K` is the reduced homology of the order complex of the intersections strictly
between `K` and `V` in degree `codim K - i - 2`, multiplied with the sign of the determinant on
`V ⧸ K`.

This is the formula for the cohomology of the complement in Section 2 of P. V. M. Blagojević,
W. Lück and G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015),
arXiv:1207.2852. There the group is finite and acts by orthogonal maps, and the sign is the product
of the character of `V` and the character of the homology of the unit sphere of `K`. -/
theorem exists_sum_ind_equiv_arrangementComplement (h : IsCArrangement A c) (hc : 2 ≤ c)
    (hA : IsInvariantArrangement ρ A) {i : ℕ} (hi : i ≠ 0)
    [DecidableEq (orbitRel.Quotient G ((arrangementSymmetry hA).Flats (Ioi 0)))] :
    ∃ e : (DirectSum (orbitRel.Quotient G ((arrangementSymmetry hA).Flats (Ioi 0))) fun ω =>
        IndV (stabilizer G (PermutedProjections.orbitRep ω)).subtype
          (characterTwist ((arrangementSymmetry hA).normalSign (PermutedProjections.orbitRep ω))
            ((arrangementSymmetry hA).intervalRep R (PermutedProjections.orbitRep ω)
              ((arrangementFlatSystem A).codim (PermutedProjections.orbitRep ω).point
                - i - 2 : ℤ)))) ≃ₗ[R]
        CohomologyGroup R (TopCat.of (arrangementComplement A)) i,
      ∀ g z, e (Representation.directSum
        (fun ω : orbitRel.Quotient G ((arrangementSymmetry hA).Flats (Ioi 0)) =>
          ind (stabilizer G (PermutedProjections.orbitRep ω)).subtype
            (characterTwist ((arrangementSymmetry hA).normalSign (PermutedProjections.orbitRep ω))
              ((arrangementSymmetry hA).intervalRep R (PermutedProjections.orbitRep ω)
                ((arrangementFlatSystem A).codim (PermutedProjections.orbitRep ω).point
                  - i - 2 : ℤ)))) g z) =
          complementRep R hA i g (e z) := by
  have hc' : 0 < c := by lia
  have := h.isCoatomistic hc'
  obtain ⟨T, hT⟩ := exists_complementRep_equiv R hA (h.ne_top hc') i
  exact exists_equivariant_trans ((arrangementSymmetry hA).exists_sum_ind_equiv_proper R
    (h.isCArrangement_flatSystem hc') (arrangementFlatSystem_space_top A) hc hi) T hT

omit [Fintype (intersections A)] in
/-- The action of `G` on `H⁰(M; R)` is trivial for the complement of a `c`-arrangement, `c ≥ 2`. -/
theorem complementRep_zero (h : IsCArrangement A c) (hc : 2 ≤ c) (hA : IsInvariantArrangement ρ A)
    (g : G) (z : CohomologyGroup R (TopCat.of (arrangementComplement A)) 0) :
    complementRep R hA 0 g z = z := by
  have := Fintype.ofFinite (intersections A)
  have hc' : 0 < c := by lia
  have := h.isCoatomistic hc'
  obtain ⟨T, hT⟩ := exists_complementRep_equiv R hA (h.ne_top hc') 0
  obtain ⟨w, rfl⟩ := T.surjective z
  rw [← hT, (arrangementSymmetry hA).cohomologyRep_zero R (h.isCArrangement_flatSystem hc')
    (arrangementFlatSystem_space_top A) hc]

end Action

end TopComb
