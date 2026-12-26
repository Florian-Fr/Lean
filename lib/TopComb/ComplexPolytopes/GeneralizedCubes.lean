module

public import TopComb.ComplexPolytopes.GradedFamilies
public import TopComb.ComplexPolytopes.Transversals
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Generalized cubes and generalized cross polytopes

Let `n ≥ 1` and `m ≥ 2`, and let `ζ` be the primitive `m`-th root of unity `exp (2πi / m)`. The
*generalized cube* `γ_n^m` in `ℂ^n` has the `m ^ n` vertices whose coordinates are `m`-th roots of
unity; the faces are given by prescribing some of the coordinates. The *generalized cross polytope*
`β_n^m` has the `n * m` vertices `ζ ^ a • e_i`; the proper faces are the affine spans of the
vertices `ζ ^ a_i • e_i`, `i ∈ I`, for nonempty subsets `I` of the set of the coordinates. For
`m = 2` these are the cube and the cross polytope.

* `TopComb.ComplexPolytopes.isRegularComplexPolytope_generalizedCube`,
  `TopComb.ComplexPolytopes.isRegularComplexPolytope_generalizedCrossPolytope`: they are regular
  complex polytopes. The symmetries that are used are the monomial matrices whose entries are `m`-th
  roots of unity.
* `TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_generalizedCube`,
  `TopComb.ComplexPolytopes.isHomotopyCohenMacaulay_generalizedCrossPolytope`: **the flag complexes
  are homotopy Cohen–Macaulay**.
* `TopComb.ComplexPolytopes.crossFace_eq_affineSpan`: the faces of the generalized cross polytope as
  affine spans.

## References

* H. S. M. Coxeter, *Regular complex polytopes*, Cambridge University Press, 1974.
* G. C. Shephard, *Regular complex polytopes*, Proc. London Math. Soc. 2 (1952), 82–97.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb.ComplexPolytopes

variable {n m : ℕ} [NeZero m]

/-! ### Roots of unity and monomial matrices -/

/-- The root of unity `exp (2πi a / m)`. -/
noncomputable abbrev root (a : ZMod m) : ℂ := ZMod.stdAddChar a

theorem norm_root (a : ZMod m) : ‖root a‖ = 1 := by
  change ‖(ZMod.stdAddChar a : ℂ)‖ = 1
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem root_ne_zero (a : ZMod m) : root a ≠ 0 := fun h => by simpa [h] using norm_root a

theorem root_add (a b : ZMod m) : root (a + b) = root a * root b := AddChar.map_add_eq_mul _ a b

theorem root_neg_mul_self (a : ZMod m) : root (-a) * root a = 1 := by
  rw [← root_add, neg_add_cancel]
  exact AddChar.map_zero_eq_one _

theorem root_injective : Function.Injective (root : ZMod m → ℂ) := ZMod.injective_stdAddChar

/-- The unitary monomial matrix that maps `e_i` to `ζ ^ a_i • e_{σ i}`. -/
noncomputable def monomialIsometry (σ : Equiv.Perm (Fin n)) (a : Fin n → ZMod m) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x => WithLp.toLp 2 fun j => root (a (σ.symm j)) * x (σ.symm j)
      map_add' := fun x y => by
        ext j
        simp [mul_add]
      map_smul' := fun c x => by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      norm_map' := fun x => by
        rw [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [norm_mul, norm_root, one_mul]
        exact σ.symm.sum_comp fun j => ‖x j‖ ^ 2 } rfl

theorem monomialIsometry_apply (σ : Equiv.Perm (Fin n)) (a : Fin n → ZMod m)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    monomialIsometry σ a x (σ i) = root (a i) * x i := by
  change root (a (σ.symm (σ i))) * x (σ.symm (σ i)) = _
  rw [σ.symm_apply_apply]

/-- The permutation of the pairs that belongs to a monomial matrix. -/
def pairEquiv (σ : Equiv.Perm (Fin n)) (a : Fin n → ZMod m) : Fin n × ZMod m ≃ Fin n × ZMod m where
  toFun p := (σ p.1, p.2 + a p.1)
  invFun p := (σ.symm p.1, p.2 - a (σ.symm p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- The automorphism of the poset of the partial transversals that belongs to a monomial matrix. -/
def transversalIso (σ : Equiv.Perm (Fin n)) (a : Fin n → ZMod m) :
    Transversal n (ZMod m) ≃o Transversal n (ZMod m) where
  toFun C := ⟨C.1.map (pairEquiv σ a).toEmbedding, by
    simp only [mem_map_equiv]
    intro p hp q hq h
    exact (pairEquiv σ a).symm.injective (C.2 _ hp _ hq (congrArg σ.symm h))⟩
  invFun C := ⟨C.1.map (pairEquiv σ a).symm.toEmbedding, by
    simp only [mem_map_equiv, Equiv.symm_symm]
    intro p hp q hq h
    exact (pairEquiv σ a).injective (C.2 _ hp _ hq (congrArg σ h))⟩
  left_inv C := Subtype.ext (by simp [Finset.map_map])
  right_inv C := Subtype.ext (by simp [Finset.map_map])
  map_rel_iff' {C D} := Finset.map_subset_map

/-- The standard chain: the empty transversal, the transversals `{(0, 0), …, (k - 1, 0)}`, and the
greatest element. -/
def standardChain (n m : ℕ) : Set (WithTop (Transversal n (ZMod m))) :=
  insert ⊤ (Set.range fun k : ℕ => ((⟨(univ.filter fun i : Fin n => i.1 < k).map
    ⟨fun i => (i, 0), fun _ _ h => congrArg Prod.fst h⟩, by
      intro p hp q hq h
      obtain ⟨i, -, rfl⟩ := mem_map.1 hp
      obtain ⟨j, -, rfl⟩ := mem_map.1 hq
      exact congrArg (fun i => (i, (0 : ZMod m))) h⟩ : Transversal n (ZMod m)) :
        WithTop (Transversal n (ZMod m))))

omit [NeZero m] in
theorem isChain_standardChain : IsChain (· ≤ ·) (standardChain n m) := by
  refine IsChain.insert ?_ fun _ _ _ => .inr le_top
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ -
  refine (le_total k l).imp (fun h => WithTop.coe_le_coe.2 ?_) fun h => WithTop.coe_le_coe.2 ?_
  all_goals
    refine Finset.map_subset_map.2 fun i hi => ?_
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le h⟩

/-! ### The faces -/

/-- The face of the generalized cube on which the coordinates `x_i`, `(i, a) ∈ C`, are the roots of
unity `ζ ^ a`. -/
def cubeFace (C : Finset (Fin n × ZMod m)) : AffineSubspace ℂ (EuclideanSpace ℂ (Fin n)) where
  carrier := {x | ∀ p ∈ C, x p.1 = root p.2}
  smul_vsub_vadd_mem' c x y z hx hy hz p hp := by
    simp [hx p hp, hy p hp, hz p hp]

theorem mem_cubeFace {C : Finset (Fin n × ZMod m)} {x : EuclideanSpace ℂ (Fin n)} :
    x ∈ cubeFace C ↔ ∀ p ∈ C, x p.1 = root p.2 := Iff.rfl

/-- The point of a face of the generalized cube at which all free coordinates are `0`. -/
noncomputable def cubeCenter (C : Finset (Fin n × ZMod m)) : EuclideanSpace ℂ (Fin n) :=
  open scoped Classical in
  WithLp.toLp 2 fun i => if h : ∃ p ∈ C, p.1 = i then root h.choose.2 else 0

theorem cubeCenter_mem (C : Transversal n (ZMod m)) : cubeCenter C.1 ∈ cubeFace C.1 := by
  intro p hp
  have h : ∃ q ∈ C.1, q.1 = p.1 := ⟨p, hp, rfl⟩
  exact (dite_eq_left h).trans
    (congrArg (fun q : Fin n × ZMod m => root q.2) (C.2 _ h.choose_spec.1 _ hp h.choose_spec.2))

/-- The faces of the generalized cube are ordered by the reverse inclusion of the sets of the
prescribed coordinates. -/
theorem cubeFace_le_iff {C D : Transversal n (ZMod m)} :
    cubeFace C.1 ≤ cubeFace D.1 ↔ D ≤ C := by
  refine ⟨fun h p hp => ?_, fun h x hx p hp => hx p (h hp)⟩
  have h₁ : cubeCenter C.1 p.1 = root p.2 := h (cubeCenter_mem C) p hp
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ C.1, q.1 = p.1 := by
    by_contra hcon
    exact root_ne_zero p.2 (h₁.symm.trans (dite_eq_right hcon))
  have h₂ : cubeCenter C.1 q.1 = root q.2 := cubeCenter_mem C q hq
  rw [hqp, h₁] at h₂
  rwa [← show q = p from Prod.ext hqp (root_injective h₂).symm]

/-- The faces of the generalized cube, for the partial transversals and a greatest element, which
goes to the empty set. -/
noncomputable def cubeFun (x : WithTop (Transversal n (ZMod m))) :
    AffineSubspace ℂ (EuclideanSpace ℂ (Fin n)) :=
  x.recTopCoe ⊥ fun C => cubeFace C.1

theorem cubeFun_le_iff (x y : WithTop (Transversal n (ZMod m))) :
    cubeFun x ≤ cubeFun y ↔ y ≤ x := by
  induction x with
  | top => exact iff_of_true bot_le le_top
  | coe C =>
    induction y with
    | top =>
      exact iff_of_false (fun h => AffineSubspace.notMem_bot _ _ _ (h (cubeCenter_mem C)))
        (WithTop.not_top_le_coe C)
    | coe D => exact cubeFace_le_iff.trans WithTop.coe_le_coe.symm

/-- The face of the generalized cross polytope with the vertices `ζ ^ a • e_i`, `(i, a) ∈ C`, for a
partial transversal `C`. -/
def crossFace (C : Finset (Fin n × ZMod m)) : AffineSubspace ℂ (EuclideanSpace ℂ (Fin n)) where
  carrier := {x | (∀ i, (∀ p ∈ C, p.1 ≠ i) → x i = 0) ∧ ∑ p ∈ C, root (-p.2) * x p.1 = 1}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    refine ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi, hz.1 i hi], ?_⟩
    have h : ∀ p ∈ C, root (-p.2) * (c • (x -ᵥ y) +ᵥ z : EuclideanSpace ℂ (Fin n)) p.1 =
        c * (root (-p.2) * x p.1 - root (-p.2) * y p.1) + root (-p.2) * z p.1 := fun p _ => by
      simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      ring
    rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, sum_sub_distrib, hx.2, hy.2, hz.2]
    ring

theorem mem_crossFace {C : Finset (Fin n × ZMod m)} {x : EuclideanSpace ℂ (Fin n)} :
    x ∈ crossFace C ↔ (∀ i, (∀ p ∈ C, p.1 ≠ i) → x i = 0) ∧ ∑ p ∈ C, root (-p.2) * x p.1 = 1 :=
  Iff.rfl

/-- The vertex `ζ ^ a • e_i` of the generalized cross polytope. -/
noncomputable def crossVertex (p : Fin n × ZMod m) : EuclideanSpace ℂ (Fin n) :=
  EuclideanSpace.single p.1 (root p.2)

theorem crossVertex_apply (p : Fin n × ZMod m) (i : Fin n) :
    crossVertex p i = if i = p.1 then root p.2 else 0 := by
  simp [crossVertex]

/-- The vertices of a face. -/
theorem crossVertex_mem_crossFace_iff {C : Transversal n (ZMod m)} {p : Fin n × ZMod m} :
    crossVertex p ∈ crossFace C.1 ↔ p ∈ C.1 := by
  rw [mem_crossFace]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨q, hq, hqp⟩ : ∃ q ∈ C.1, q.1 = p.1 := by
      by_contra! hcon
      have := h₁ p.1 hcon
      rw [crossVertex_apply, ite_eq_left rfl] at this
      exact root_ne_zero _ this
    rw [sum_eq_single_of_mem q hq fun r hr hrq => by
      rw [crossVertex_apply, ite_eq_right fun h => hrq (C.2 r hr q hq (h.trans hqp.symm)),
        mul_zero],
      crossVertex_apply, ite_eq_left hqp, ← root_add] at h₂
    have h₃ : -q.2 + p.2 = 0 := root_injective (h₂.trans (AddChar.map_zero_eq_one _).symm)
    rwa [← show q = p from Prod.ext hqp (neg_add_eq_zero.1 h₃)]
  · refine fun hp => ⟨fun i hi => ?_, ?_⟩
    · rw [crossVertex_apply, ite_eq_right (hi p hp).symm]
    · rw [sum_eq_single_of_mem p hp fun r hr hrp => by
        rw [crossVertex_apply, ite_eq_right fun h => hrp (C.2 r hr p hp h), mul_zero],
        crossVertex_apply, ite_eq_left rfl, root_neg_mul_self]

theorem crossFace_mono {C D : Transversal n (ZMod m)} (h : C ≤ D) :
    crossFace C.1 ≤ crossFace D.1 := by
  intro x hx
  rw [mem_crossFace] at hx ⊢
  refine ⟨fun i hi => hx.1 i fun p hp => hi p (h hp), ?_⟩
  rw [← hx.2]
  refine (sum_subset h fun p hp hpC => ?_).symm
  rw [hx.1 p.1 fun q hq hqp => hpC (D.2 q (h hq) p hp hqp ▸ hq), mul_zero]

/-- **The faces of the generalized cross polytope** are the affine spans of their vertices. -/
theorem crossFace_eq_affineSpan (C : Transversal n (ZMod m)) :
    crossFace C.1 = affineSpan ℂ (crossVertex '' (C.1 : Set (Fin n × ZMod m))) := by
  refine le_antisymm (fun x hx => ?_) (affineSpan_le.2 ?_)
  · rw [mem_crossFace] at hx
    have h := affineCombination_mem_affineSpan (k := ℂ) (s := C.1.attach)
      (w := fun p => root (-p.1.2) * x p.1.1)
      (by rw [← hx.2]; exact C.1.sum_attach fun p => root (-p.2) * x p.1)
      (fun p : C.1 => crossVertex p.1)
    rw [C.1.attach.affineCombination_eq_linear_combination _ _
      (by rw [← hx.2]; exact C.1.sum_attach fun p => root (-p.2) * x p.1)] at h
    have hr : Set.range (fun p : C.1 => crossVertex p.1) =
        crossVertex '' (C.1 : Set (Fin n × ZMod m)) := by
      ext y
      simp
    rw [hr] at h
    convert h using 1
    rw [C.1.sum_attach fun p => (root (-p.2) * x p.1) • crossVertex p]
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hi : ∃ p ∈ C.1, p.1 = i
    · obtain ⟨p, hp, rfl⟩ := hi
      rw [sum_eq_single_of_mem p hp fun r hr hrp => by
        rw [PiLp.smul_apply, crossVertex_apply, ite_eq_right fun h => hrp (C.2 r hr p hp h.symm),
          smul_zero], PiLp.smul_apply, crossVertex_apply, ite_eq_left rfl, smul_eq_mul,
        mul_right_comm,        root_neg_mul_self, one_mul]
    · push Not at hi
      rw [hx.1 i hi, sum_eq_zero fun p hp => by
        rw [PiLp.smul_apply, crossVertex_apply, ite_eq_right (hi p hp).symm, smul_zero]]
  · rintro _ ⟨p, hp, rfl⟩
    exact crossVertex_mem_crossFace_iff.2 hp

variable (n m)

/-- The faces of the generalized cross polytope, indexed by the partial transversals and a greatest
element. -/
noncomputable def crossFamily [Fact (1 < m)] :
    GradedFamily (WithTop (Transversal n (ZMod m))) (EuclideanSpace ℂ (Fin n)) where
  toEmbedding := OrderEmbedding.ofMapLEIff
    (fun x => x.recTopCoe ⊤ fun C : Transversal n (ZMod m) => crossFace C.1) fun x y => by
      induction y with
      | top => exact iff_of_true le_top le_top
      | coe D =>
        induction x with
        | top =>
          refine iff_of_false (fun h => ?_) (WithTop.not_top_le_coe D)
          have h₁ : (0 : EuclideanSpace ℂ (Fin n)) ∈ crossFace D.1 :=
            h (AffineSubspace.mem_top _ _ _)
          simpa using (mem_crossFace.1 h₁).2
        | coe C =>
          refine ⟨fun h => WithTop.coe_le_coe.2 fun p hp => ?_, fun h =>
            crossFace_mono (WithTop.coe_le_coe.1 h)⟩
          exact crossVertex_mem_crossFace_iff.1 (h (crossVertex_mem_crossFace_iff.2 hp))
  rank := Transversal.rank
  map_bot := by
    rw [eq_bot_iff]
    intro x hx
    simpa using (mem_crossFace.1 hx).2
  map_top := rfl
  rank_bot := rfl
  rank_top := by simp
  rank_strictMono := Transversal.rank_strictMono
  exists_between x y h hr := by
    have := ZMod.nontrivial m
    obtain ⟨z, -, -, h, -⟩ := Transversal.exists_two h hr
    exact ⟨z, h⟩

/-- The faces of the generalized cube, indexed by the partial transversals and a greatest element,
with the opposite order. -/
noncomputable def cubeFamily [Fact (1 < m)] :
    GradedFamily (WithTop (Transversal n (ZMod m)))ᵒᵈ (EuclideanSpace ℂ (Fin n)) where
  toEmbedding := OrderEmbedding.ofMapLEIff (fun x => cubeFun (OrderDual.ofDual x)) fun x y =>
    cubeFun_le_iff (OrderDual.ofDual x) (OrderDual.ofDual y)
  rank x := n + 1 - Transversal.rank (OrderDual.ofDual x)
  map_bot := rfl
  map_top := by
    rw [eq_top_iff]
    exact fun x _ p hp => absurd hp (notMem_empty p)
  rank_bot := by
    change n + 1 - (n + 1) = 0
    omega
  rank_top := by
    change n + 1 - 0 = _
    simp
  rank_strictMono x y h := by
    have h₁ := Transversal.rank_strictMono (show OrderDual.ofDual y < OrderDual.ofDual x from h)
    have h₂ := Transversal.rank_strictMono.monotone
      (le_top : OrderDual.ofDual x ≤ (⊤ : WithTop (Transversal n (ZMod m))))
    rw [Transversal.rank_top] at h₂
    dsimp only
    omega
  exists_between x y h hr := by
    have := ZMod.nontrivial m
    obtain ⟨z, -, -, h, -⟩ := Transversal.exists_two
      (show OrderDual.ofDual y < OrderDual.ofDual x from h) (by omega)
    exact ⟨OrderDual.toDual z, h.2, h.1⟩

/-- **The generalized cross polytope** `β_n^m`: the empty set, the affine spans of the sets
`{ζ ^ a_i • e_i : i ∈ I}` for the nonempty sets `I` of coordinates, and the whole space. -/
noncomputable def generalizedCrossPolytope : Set (AffineSubspace ℂ (EuclideanSpace ℂ (Fin n))) :=
  insert ⊤ (Set.range fun C : Transversal n (ZMod m) => crossFace C.1)

/-- **The generalized cube** `γ_n^m`: the empty set and the subspaces given by prescribing `m`-th
roots of unity for some of the coordinates. -/
noncomputable def generalizedCube : Set (AffineSubspace ℂ (EuclideanSpace ℂ (Fin n))) :=
  insert ⊥ (Set.range fun C : Transversal n (ZMod m) => cubeFace C.1)

theorem faces_crossFamily [Fact (1 < m)] :
    (crossFamily n m).faces = generalizedCrossPolytope n m := by
  ext F
  constructor
  · rintro ⟨x, rfl⟩
    induction x with
    | top => exact .inl rfl
    | coe C => exact .inr ⟨C, rfl⟩
  · rintro (rfl | ⟨C, rfl⟩)
    exacts [⟨⊤, rfl⟩, ⟨(C : WithTop (Transversal n (ZMod m))), rfl⟩]

theorem faces_cubeFamily [Fact (1 < m)] : (cubeFamily n m).faces = generalizedCube n m := by
  ext F
  constructor
  · rintro ⟨x, rfl⟩
    induction x using OrderDual.rec with | _ x =>
    induction x with
    | top => exact .inl rfl
    | coe C => exact .inr ⟨C, rfl⟩
  · rintro (rfl | ⟨C, rfl⟩)
    exacts [⟨OrderDual.toDual ⊤, rfl⟩,
      ⟨OrderDual.toDual (C : WithTop (Transversal n (ZMod m))), rfl⟩]

variable {n m}

/-! ### Symmetries -/

theorem monomialIsometry_mem_cubeFace_iff (σ : Equiv.Perm (Fin n)) (a : Fin n → ZMod m)
    (C : Transversal n (ZMod m)) (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ cubeFace C.1 ↔ monomialIsometry σ a x ∈ cubeFace (transversalIso σ a C).1 := by
  rw [mem_cubeFace, mem_cubeFace]
  change _ ↔ ∀ p ∈ C.1.map (pairEquiv σ a).toEmbedding, _
  rw [forall_mem_map]
  refine forall₂_congr fun p _ => ?_
  change _ ↔ monomialIsometry σ a x (σ p.1) = root (p.2 + a p.1)
  rw [monomialIsometry_apply, root_add, mul_comm, mul_left_inj' (root_ne_zero _)]

theorem monomialIsometry_mem_crossFace_iff (σ : Equiv.Perm (Fin n)) (a : Fin n → ZMod m)
    (C : Transversal n (ZMod m)) (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ crossFace C.1 ↔ monomialIsometry σ a x ∈ crossFace (transversalIso σ a C).1 := by
  rw [mem_crossFace, mem_crossFace]
  change _ ↔ (∀ i, (∀ p ∈ C.1.map (pairEquiv σ a).toEmbedding, _) → _) ∧
    ∑ p ∈ C.1.map (pairEquiv σ a).toEmbedding, _ = _
  refine and_congr ?_ ?_
  · rw [← σ.forall_congr_right (q := fun i => (∀ p ∈ C.1.map (pairEquiv σ a).toEmbedding, p.1 ≠ i) →
      monomialIsometry σ a x i = 0)]
    refine forall_congr' fun i => ?_
    rw [forall_mem_map, monomialIsometry_apply, mul_eq_zero, or_iff_right (root_ne_zero _)]
    refine imp_congr_left (forall₂_congr fun p _ => ?_)
    exact σ.injective.ne_iff.symm
  · rw [sum_map]
    refine Eq.congr_left (sum_congr rfl fun p _ => ?_)
    change _ = root (-(p.2 + a p.1)) * monomialIsometry σ a x (σ p.1)
    rw [monomialIsometry_apply, neg_add, root_add, ← mul_assoc, mul_assoc (root (-p.2)),
      root_neg_mul_self, mul_one]

/-- Every maximal chain is contained in the image of the standard chain under the automorphism of a
monomial matrix. -/
theorem exists_subset_image_standardChain [Fact (1 < m)]
    {D : Set (WithTop (Transversal n (ZMod m)))} (hD : IsMaxChain (· ≤ ·) D) :
    ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → ZMod m),
      D ⊆ (transversalIso σ a).withTopCongr '' standardChain n m := by
  let f := crossFamily n m
  -- the transversals of the chain
  have hex (k : ℕ) (hk : k ≤ n) : ∃ C : Transversal n (ZMod m),
      (C : WithTop (Transversal n (ZMod m))) ∈ D ∧ C.1.card = k := by
    obtain ⟨x, hx, hxk⟩ := f.exists_mem_rank_eq hD (k := k)
      (by simpa using hk.trans (Nat.le_succ n))
    change Transversal.rank x = k at hxk
    induction x with
    | top =>
      rw [Transversal.rank_top] at hxk
      omega
    | coe C => exact ⟨C, hx, hxk⟩
  choose! c hcD hck using hex
  have hsub {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) : c k ≤ c l :=
    WithTop.coe_le_coe.1 (f.le_of_rank_le hD.1 (hcD k (hkl.trans hl)) (hcD l hl) (by
      change (c k).1.card ≤ (c l).1.card
      rwa [hck k (hkl.trans hl), hck l hl]))
  have hp (i : Fin n) : ∃ p, p ∉ (c i.1).1 ∧ insert p (c i.1).1 = (c (i.1 + 1)).1 := by
    have h := Finset.exists_eq_insert_iff.2 ⟨hsub (Nat.le_succ i.1) i.2, by
      rw [hck _ i.2.le, hck _ i.2]⟩
    exact h.imp fun p hp => hp
  choose p hpn hp using hp
  have hpmem (i : Fin n) {k : ℕ} (hik : i.1 < k) (hk : k ≤ n) : p i ∈ (c k).1 :=
    hsub hik hk ((hp i).subset (mem_insert_self _ _))
  have hinj : Function.Injective fun i => (p i).1 := by
    intro i j hij
    have h : p i = p j := (c n).2 _ (hpmem i i.2 le_rfl) _ (hpmem j j.2 le_rfl) hij
    rcases lt_trichotomy i j with hlt | hlt | hlt
    · exact absurd (h ▸ hpmem i hlt j.2.le) (hpn j)
    · exact hlt
    · exact absurd (h ▸ hpmem j hlt i.2.le) (hpn i)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨σ, fun i => (p i).2, fun x hx => ?_⟩
  induction x with
  | top => exact ⟨⊤, .inl rfl, rfl⟩
  | coe C =>
    refine ⟨_, .inr ⟨C.1.card, rfl⟩, ?_⟩
    have hCc : C = c C.1.card := by
      have h := hD.1.total hx (hcD _ C.card_le)
      have hc := hck _ C.card_le
      rcases h with h | h
      · exact Subtype.ext (eq_of_subset_of_card_le (show C ≤ _ from WithTop.coe_le_coe.1 h) hc.le)
      · exact Subtype.ext
          (eq_of_subset_of_card_le (show _ ≤ C from WithTop.coe_le_coe.1 h) hc.ge).symm
    refine congrArg (fun C : Transversal n (ZMod m) => (C : WithTop (Transversal n (ZMod m))))
      (Subtype.ext (eq_of_subset_of_card_le (fun q hq => ?_) ?_))
    · obtain ⟨r, hr, rfl⟩ := mem_map.1 hq
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hr
      have h := hpmem i (mem_filter.1 hi).2 C.card_le
      rw [← hCc] at h
      change (σ i, 0 + (p i).2) ∈ C.1
      rwa [zero_add]
    · change _ ≤ (((univ.filter fun i : Fin n => i.1 < C.1.card).map _).map _).card
      rw [card_map, card_map, Fin.card_filter_val_lt, min_eq_right C.card_le]

variable (n m)

/-- **The generalized cross polytopes are regular complex polytopes.** -/
theorem isRegularComplexPolytope_generalizedCrossPolytope [Fact (1 < m)] :
    IsRegularComplexPolytope (generalizedCrossPolytope n m) := by
  classical
  have := ZMod.nontrivial m
  rw [← faces_crossFamily]
  refine (crossFamily n m).isRegularComplexPolytope_of_base
    ((crossFamily n m).isComplexPolytope_of_isHomotopyCohenMacaulay
      (fun x y h hr => Transversal.exists_two h hr.ge) (isHomotopyCohenMacaulay_transversal n _))
    isChain_standardChain fun D hD => ?_
  obtain ⟨σ, a, h⟩ := exists_subset_image_standardChain hD
  refine ⟨(monomialIsometry σ a).toAffineIsometryEquiv, _, fun x => ?_, h⟩
  refine map_eq_of_forall_mem_iff _ fun y => ?_
  induction x with
  | top => exact iff_of_true (AffineSubspace.mem_top _ _ _) (AffineSubspace.mem_top _ _ _)
  | coe C => exact monomialIsometry_mem_crossFace_iff σ a C y

/-- **The generalized cubes are regular complex polytopes.** -/
theorem isRegularComplexPolytope_generalizedCube [Fact (1 < m)] :
    IsRegularComplexPolytope (generalizedCube n m) := by
  classical
  have := ZMod.nontrivial m
  rw [← faces_cubeFamily]
  refine (cubeFamily n m).isRegularComplexPolytope_of_base
    (C₀ := OrderDual.ofDual ⁻¹' standardChain n m)
    ((cubeFamily n m).isComplexPolytope_of_isHomotopyCohenMacaulay (fun x y h hr => ?_)
      (isHomotopyCohenMacaulay_transversal_dual n _))
    (fun x hx y hy h => (isChain_standardChain hx hy h).symm) fun D hD => ?_
  · have h' : OrderDual.ofDual y < OrderDual.ofDual x := h
    change n + 1 - Transversal.rank (OrderDual.ofDual y) =
      n + 1 - Transversal.rank (OrderDual.ofDual x) + 2 at hr
    obtain ⟨z, w, hzw, ⟨h₁, h₂⟩, h₃, h₄⟩ := Transversal.exists_two h' (by omega)
    exact ⟨OrderDual.toDual z, OrderDual.toDual w, hzw, ⟨h₂, h₁⟩, h₄, h₃⟩
  · have hD' : IsMaxChain (· ≤ ·) (OrderDual.toDual ⁻¹' D) := hD.symm
    obtain ⟨σ, a, h⟩ := exists_subset_image_standardChain hD'
    refine ⟨(monomialIsometry σ a).toAffineIsometryEquiv, (transversalIso σ a).withTopCongr.dual,
      fun x => ?_, h⟩
    refine map_eq_of_forall_mem_iff _ fun y => ?_
    induction x using OrderDual.rec with | _ x =>
    induction x with
    | top => exact iff_of_false (AffineSubspace.notMem_bot _ _ _) (AffineSubspace.notMem_bot _ _ _)
    | coe C => exact monomialIsometry_mem_cubeFace_iff σ a C y

/-- **The flag complexes of the generalized cross polytopes are homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_generalizedCrossPolytope [Fact (1 < m)]
    [DecidableEq (ProperFace (generalizedCrossPolytope n m))] :
    IsHomotopyCohenMacaulay (flagComplex (generalizedCrossPolytope n m)) := by
  classical
  have h := (crossFamily n m).isHomotopyCohenMacaulay_flagComplex_iff.2
    (isHomotopyCohenMacaulay_transversal n _)
  convert h <;> rw [faces_crossFamily]

/-- **The flag complexes of the generalized cubes are homotopy Cohen–Macaulay.** -/
theorem isHomotopyCohenMacaulay_generalizedCube [Fact (1 < m)]
    [DecidableEq (ProperFace (generalizedCube n m))] :
    IsHomotopyCohenMacaulay (flagComplex (generalizedCube n m)) := by
  classical
  have h := (cubeFamily n m).isHomotopyCohenMacaulay_flagComplex_iff.2
    (isHomotopyCohenMacaulay_transversal_dual n _)
  convert h <;> rw [faces_cubeFamily]

end TopComb.ComplexPolytopes
