module

public import TopComb.AdditiveInvariant.GComplex.Cone
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Additive invariants of pointed finite `G`-complexes and the universal group `U(G)`

Let `G` be a locally compact topological group.

* `TopComb.PointedAdditiveInvariant G M`: an additive invariant of pointed finite
  `G`-complexes with values in an abelian group `M` (T. tom Dieck, *Transformation Groups*,
  IV(1.5)): pointed `G`-homotopy equivalent complexes have the same value, and
  `b(A) - b(X) + b(X/A) = 0` for a pointed subcomplex `A` of `X`.
* `TopComb.PointedAdditiveInvariant.eq_cellSum`: **counting cells**. The value `b(X)`
  is the sum `∑ (-1)ⁿ b(G/H⁺)` over the cells `G/H × Dⁿ` of `X` outside the base point.
  In particular two additive invariants with the same values on the `G/H⁺` agree (`ext_orbit`).
* `TopComb.UniversalAdditiveGroup G`: the group `U(G)`, the free abelian group on the pointed
  `G`-homotopy classes of pointed finite `G`-complexes modulo the elements `[A] - [X] + [X/A]`, with
  its additive invariant `UniversalAdditiveGroup.of`, and its universal property
  (`UniversalAdditiveGroup.lift`, `lift_of`, `hom_ext`).

Universes. For a group `G : Type u` the complexes have underlying spaces in `Type u`; they form a
type in `Type (u + 1)`, on which pointed `G`-homotopy equivalence is an equivalence relation. The
quotient is a type of pointed `G`-homotopy types, with no choice of representatives, and `U(G)` is a
group in `Type (u + 1)`; an additive invariant has values in a group of an arbitrary universe, and
`lift` covers all of them. (By IV(1.8), `U(G)` is free abelian on the conjugacy classes of closed
subgroups, a type in `Type u`, so that it is in fact isomorphic to a group in `Type u`.)
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped Pointwise

namespace TopComb

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

namespace PointedFiniteGComplex

omit [LocallyCompactSpace G] in
/-- Two complexes which are points are pointed `G`-homotopy equivalent. -/
theorem HomotopyEquivalent.of_points {X P : PointedFiniteGComplex G} (hX : ∀ z : X.space, z = X.pt)
    (hP : ∀ z : P.space, z = P.pt) : HomotopyEquivalent X P :=
  .of_contraction hP ⟨Prod.snd, continuous_snd⟩ (fun _ ↦ rfl) (fun x ↦ hX x) (fun _ _ _ ↦ rfl)
    fun _ ↦ rfl

omit [LocallyCompactSpace G] in
/-- The whole complex is a subcomplex. -/
theorem isSubcomplex_univ (X : PointedFiniteGComplex G) : X.complex.IsSubcomplex univ {X.pt} :=
  ⟨Subset.rfl, univ_inter _, X.complex.isClosed_base, fun _ _ _ ↦ trivial,
    fun _ _ _ ↦ subset_univ _⟩

theorem quot_univ_eq_pt (X : PointedFiniteGComplex G) (z : (quot X.isSubcomplex_univ).space) :
    z = (quot X.isSubcomplex_univ).pt := by
  rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
  · exact Collapse.mk_of_mem (mem_univ x)
  · rfl

end PointedFiniteGComplex

open PointedFiniteGComplex

variable (G) in
/-- An **additive invariant** of pointed finite `G`-complexes with values in the abelian group `M`
(tom Dieck, IV(1.5)). -/
structure PointedAdditiveInvariant (M : Type v) [AddCommGroup M] where
  /-- The value on a complex. -/
  toFun : PointedFiniteGComplex G → M
  /-- (i) Pointed `G`-homotopy equivalent complexes have the same value. -/
  congr' : ∀ {X Y : PointedFiniteGComplex G}, HomotopyEquivalent X Y → toFun X = toFun Y
  /-- (ii) `b(A) - b(X) + b(X/A) = 0` for a pointed subcomplex `A` of `X`. -/
  additive' : ∀ {X : PointedFiniteGComplex G} {A : Set X.space}
    (hA : X.complex.IsSubcomplex A {X.pt}), toFun (sub hA) - toFun X + toFun (quot hA) = 0

namespace PointedAdditiveInvariant

variable {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]

instance : CoeFun (PointedAdditiveInvariant G M) fun _ ↦ PointedFiniteGComplex G → M := ⟨toFun⟩

@[ext]
theorem ext {b c : PointedAdditiveInvariant G M} (h : ∀ X, b X = c X) : b = c := by
  cases b
  cases c
  congr
  exact funext h

variable (b : PointedAdditiveInvariant G M)

theorem congr {X Y : PointedFiniteGComplex G} (h : HomotopyEquivalent X Y) : b X = b Y := b.congr' h

theorem eq_add {X : PointedFiniteGComplex G} {A : Set X.space}
    (hA : X.complex.IsSubcomplex A {X.pt}) : b X = b (sub hA) + b (quot hA) := by
  have := b.additive' hA
  rw [sub_add_eq_add_sub, sub_eq_zero] at this
  exact this.symm

/-- The composition of an additive invariant with a homomorphism. -/
@[simps]
def map (φ : M →+ N) : PointedAdditiveInvariant G N where
  toFun X := φ (b X)
  congr' h := congrArg φ (b.congr h)
  additive' hA := by rw [← map_sub, ← map_add, b.additive' hA, map_zero]

/-- An additive invariant vanishes on a point. -/
theorem eq_zero_of_point {P : PointedFiniteGComplex G} (hP : ∀ z : P.space, z = P.pt) :
    b P = 0 := by
  have hA := P.isSubcomplex_univ
  have h1 : b (sub hA) = b P := b.congr (.of_points (fun z ↦ Subtype.ext (hP z.1)) hP)
  have h2 : b (quot hA) = b P := b.congr (.of_points P.quot_univ_eq_pt hP)
  have := b.eq_add hA
  rwa [h1, h2, left_eq_add] at this

/-- The value of an additive invariant on `G/H⁺`, for a type `(H)` of closed subgroups; for other
types the value is `0`. -/
def orbitValue [IsTopologicalGroup G] (o : OrbitType G) : M := by
  classical
  exact if h : IsClosed (o.out : Set G) then b (FiniteGComplex.orbit o.out h).plus else 0

end PointedAdditiveInvariant

section Generation

variable [IsTopologicalGroup G]

omit [LocallyCompactSpace G] in
theorem isClosed_of_orbitType_eq {H K : Subgroup G}
    (h : OrbitType.mk H = OrbitType.mk K) (hH : IsClosed (H : Set G)) : IsClosed (K : Set G) := by
  obtain ⟨g, rfl⟩ := OrbitType.mk_eq_mk_iff.1 h
  have : ((MulAut.conj g • H : Subgroup G) : Set G) = (fun x ↦ g⁻¹ * x * g) ⁻¹' H := by
    ext x
    change x ∈ MulAut.conj g • H ↔ _
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv]
    rfl
  rw [this]
  exact hH.preimage (by fun_prop)

variable (G) in
/-- The conjugacy classes of closed subgroups of `G`. -/
def ClosedOrbitType : Type u := {o : OrbitType G // IsClosed (o.out : Set G)}

/-- The class of a closed subgroup. -/
def ClosedOrbitType.mk (H : Subgroup G) (hH : IsClosed (H : Set G)) : ClosedOrbitType G :=
  ⟨OrbitType.mk H, isClosed_of_orbitType_eq (Quotient.out_eq _).symm hH⟩

namespace PointedFiniteGComplex

omit [LocallyCompactSpace G] [IsTopologicalGroup G] in
theorem _root_.TopComb.RelGCWComplex.Cells.exists_isClosed_type {X : PointedFiniteGComplex G}
    (p : X.complex.Cells) : ∃ H : Subgroup G, IsClosed (H : Set G) ∧ p.type = OrbitType.mk H :=
  ⟨_, (X.complex.cells p.1).isClosed_isotropy p.2, rfl⟩

omit [LocallyCompactSpace G] in
theorem HasSingleCell.isClosed_out {X : PointedFiniteGComplex G} {n : ℕ} {o : OrbitType G}
    (h : X.HasSingleCell n o) : IsClosed (o.out : Set G) := by
  obtain ⟨p, -, -, rfl⟩ := h
  obtain ⟨H, hH, h⟩ := p.exists_isClosed_type
  exact isClosed_of_orbitType_eq (h.symm.trans (Quotient.out_eq _).symm) hH

/-- For a type of closed subgroups there are complexes with one cell in each dimension: the
suspensions `Sⁿ ∧ G/H⁺`. -/
theorem exists_hasSingleCell {o : OrbitType G} (h : IsClosed (o.out : Set G)) (n : ℕ) :
    ∃ X : PointedFiniteGComplex G, X.HasSingleCell n o := by
  induction n with
  | zero =>
    have := hasSingleCell_plus_orbit o.out h
    rw [show OrbitType.mk o.out = o from Quotient.out_eq _] at this
    exact ⟨_, this⟩
  | succ n ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨A, hA, -, h⟩ := hX.exists_cone
    exact ⟨_, h⟩

end PointedFiniteGComplex

namespace PointedAdditiveInvariant

variable {M : Type v} [AddCommGroup M] (b : PointedAdditiveInvariant G M)

/-- The value on a complex with one cell of dimension `n` and type `(H)` is `(-1)ⁿ b(G/H⁺)`. -/
theorem eq_of_hasSingleCell {n : ℕ} {o : OrbitType G} {X : PointedFiniteGComplex G}
    (hX : X.HasSingleCell n o) : b X = (-1 : ℤ) ^ n • b.orbitValue o := by
  have ho := hX.isClosed_out
  induction n generalizing X with
  | zero =>
    have h := hasSingleCell_plus_orbit o.out ho
    rw [show OrbitType.mk o.out = o from Quotient.out_eq _] at h
    rw [pow_zero, one_smul, orbitValue, dite_eq_left ho, b.congr (hX.homotopyEquivalent h)]
  | succ n ih =>
    obtain ⟨Y, hY⟩ := exists_hasSingleCell ho n
    obtain ⟨A, hA, h1, h2⟩ := hY.exists_cone
    have h3 := b.eq_add hA
    have h4 : b Y.cone = 0 := (b.congr (Y.cone_homotopyEquivalent_point Y.quot_univ_eq_pt)).trans
      (b.eq_zero_of_point Y.quot_univ_eq_pt)
    rw [h4, ih h1, b.congr (h2.homotopyEquivalent hX)] at h3
    rw [← neg_eq_of_add_eq_zero_right h3.symm, pow_succ, mul_neg_one, neg_smul]

/-- **Additive invariants count cells** (tom Dieck, IV(1.2) for pointed complexes, and the first
part of the proof of IV(1.8)): `b(X) = ∑ (-1)ⁿ b(G/H⁺)`, the sum over the cells `G/H × Dⁿ`
of `X` outside the base point. -/
theorem eq_cellSum (X : PointedFiniteGComplex G) : b X = X.cellSum b.orbitValue := by
  induction hn : Nat.card X.complex.Cells using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    rcases isEmpty_or_nonempty X.complex.Cells with hX | hX
    · rw [b.eq_zero_of_point fun z ↦ eq_pt_of_isEmpty z, cellSum, RelGCWComplex.cellSum,
        finsum_of_isEmpty]
    · obtain ⟨A, hA, p, hp, hlt⟩ := X.exists_removeCell
      have h := hasSingleCell_quot hA p hp
      rw [b.eq_add hA, cellSum_eq_sub_add_quot hA, h.cellSum_eq, b.eq_of_hasSingleCell h,
        ih _ (hn ▸ hlt) (sub hA) rfl]

/-- Two additive invariants which agree on the complexes `G/H⁺` are equal. -/
theorem ext_orbit {b c : PointedAdditiveInvariant G M}
    (h : ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)),
      b (FiniteGComplex.orbit H hH).plus = c (FiniteGComplex.orbit H hH).plus) : b = c := by
  ext X
  have : b.orbitValue = c.orbitValue := by
    funext o
    unfold orbitValue
    split_ifs
    exacts [h _ _, rfl]
  rw [b.eq_cellSum, c.eq_cellSum, this]

theorem orbitValue_mk (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    b.orbitValue (OrbitType.mk H) = b (FiniteGComplex.orbit H hH).plus := by
  rw [b.eq_of_hasSingleCell (hasSingleCell_plus_orbit H hH), pow_zero, one_smul]

end PointedAdditiveInvariant

end Generation

/-! ### The universal group -/

variable (G) in
/-- Pointed finite `G`-complexes up to pointed `G`-homotopy equivalence. -/
def PointedFiniteGComplex.homotopySetoid : Setoid (PointedFiniteGComplex G) :=
  ⟨HomotopyEquivalent, homotopyEquivalent_equivalence⟩

variable (G) in
/-- The subgroup generated by the elements `[A] - [X] + [X/A]`, for the pointed subcomplexes `A` of
pointed finite `G`-complexes `X`. -/
def additivityRelations :
    AddSubgroup (FreeAbelianGroup (Quotient (PointedFiniteGComplex.homotopySetoid G))) :=
  AddSubgroup.closure {z | ∃ (X : PointedFiniteGComplex G) (A : Set X.space)
    (hA : X.complex.IsSubcomplex A {X.pt}),
      z = .of (Quotient.mk _ (sub hA)) - .of (Quotient.mk _ X) + .of (Quotient.mk _ (quot hA))}

variable (G) in
/-- The group `U(G)` of tom Dieck, Section IV.1 (p. 229): the free abelian group generated by the
pointed `G`-homotopy types of pointed finite `G`-complexes, modulo the elements
`[A] - [X] + [X/A]`. -/
def UniversalAdditiveGroup : Type (u + 1) :=
  FreeAbelianGroup (Quotient (PointedFiniteGComplex.homotopySetoid G)) ⧸ additivityRelations G

namespace UniversalAdditiveGroup

instance : AddCommGroup (UniversalAdditiveGroup G) :=
  inferInstanceAs (AddCommGroup (_ ⧸ additivityRelations G))

variable (G) in
/-- The projection of the free abelian group onto `U(G)`. -/
def mkHom : FreeAbelianGroup (Quotient (PointedFiniteGComplex.homotopySetoid G)) →+
    UniversalAdditiveGroup G :=
  QuotientAddGroup.mk' (additivityRelations G)

variable (G) in
/-- The class `u(X)` of a complex, as an additive invariant with values in `U(G)`. -/
def of : PointedAdditiveInvariant G (UniversalAdditiveGroup G) where
  toFun X := mkHom G (.of (Quotient.mk _ X))
  congr' h := by rw [Quotient.sound (s := PointedFiniteGComplex.homotopySetoid G) h]
  additive' {X A} hA := by
    rw [← map_sub, ← map_add]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨X, A, hA, rfl⟩)

variable {M : Type v} [AddCommGroup M]

/-- The homomorphism `U(G) → M` defined by an additive invariant. -/
def lift (b : PointedAdditiveInvariant G M) : UniversalAdditiveGroup G →+ M :=
  QuotientAddGroup.lift (additivityRelations G)
    (FreeAbelianGroup.lift (Quotient.lift b fun _ _ h ↦ b.congr h)) (by
      rw [additivityRelations, AddSubgroup.closure_le]
      rintro _ ⟨X, A, hA, rfl⟩
      change FreeAbelianGroup.lift _ _ = 0
      rw [map_add, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of]
      exact b.additive' hA)

@[simp]
theorem lift_of (b : PointedAdditiveInvariant G M) (X : PointedFiniteGComplex G) :
    lift b (of G X) = b X :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Homomorphisms on `U(G)` are determined by their values on the classes of complexes. -/
@[ext]
theorem hom_ext {φ ψ : UniversalAdditiveGroup G →+ M} (h : ∀ X, φ (of G X) = ψ (of G X)) :
    φ = ψ := by
  have h' : φ.comp (mkHom G) = ψ.comp (mkHom G) := by
    ext x
    induction x using Quotient.inductionOn with
    | _ X => exact h X
  ext z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (additivityRelations G) z
  exact DFunLike.congr_fun h' y

/-- **Universality of `U(G)`**: an additive invariant `b` is `φ ∘ u` for exactly one homomorphism
`φ : U(G) → M`. -/
theorem existsUnique_lift (b : PointedAdditiveInvariant G M) :
    ∃! φ : UniversalAdditiveGroup G →+ M, ∀ X, b X = φ (of G X) :=
  ⟨lift b, fun X ↦ (lift_of b X).symm, fun φ h ↦ hom_ext fun X ↦ by rw [← h, lift_of]⟩

/-- Homomorphisms on `U(G)` are determined by their values on the `u(G/H⁺)`. -/
theorem hom_ext_orbit [IsTopologicalGroup G] {φ ψ : UniversalAdditiveGroup G →+ M}
    (h : ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)),
      φ (of G (FiniteGComplex.orbit H hH).plus) = ψ (of G (FiniteGComplex.orbit H hH).plus)) :
    φ = ψ :=
  hom_ext fun X ↦ congrArg (· X)
    (congrArg PointedAdditiveInvariant.toFun
      (PointedAdditiveInvariant.ext_orbit (b := (of G).map φ) (c := (of G).map ψ) h))

/-- The classes `u(G/H⁺)`, for the closed subgroups `H`, generate `U(G)`. -/
theorem closure_orbit [IsTopologicalGroup G] : AddSubgroup.closure
    {z | ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)),
      z = of G (FiniteGComplex.orbit H hH).plus} = ⊤ := by
  set S := AddSubgroup.closure {z | ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)),
      z = of G (FiniteGComplex.orbit H hH).plus}
  have h : QuotientAddGroup.mk' S = 0 := hom_ext_orbit fun H hH ↦
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨H, hH, rfl⟩)
  rw [← QuotientAddGroup.ker_mk' S, h, AddMonoidHom.ker_zero]

end UniversalAdditiveGroup

end TopComb
