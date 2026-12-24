module

public import Mathlib.Algebra.Order.Group.End
public import TopComb.Morse.PartitionLatticeCohomology
public import TopComb.Trisp.Quotient

/-!
# The quotient of an order complex by a group of automorphisms

Let a group `G` act on a poset `P` by automorphisms, given by a homomorphism `φ : G →* (P ≃o P)`.
Then `G` acts on the nerve of `P`, that is, on the trisp `Δ(P)`. This file describes the quotient
trisp `Δ(P)/G` by the orbits of the nonempty finite chains of `P`.

* `TopComb.posetNerveAction φ`: the action on the nerve; the quotient trisp is
  `orbitSSet (posetNerveAction φ)`.
* `TopComb.ChainOrbit φ`: the orbits of the nonempty finite chains, ordered by `[c] ≤ [d]` if `g c`
  is a subset of `d` for a group element `g`.
* `TopComb.chainOrbitIsoN`: the poset `ChainOrbit φ` is the poset of the nondegenerate simplices of
  the quotient trisp. A chain with `n + 1` elements gives a simplex of dimension `n`.
* `TopComb.nonsingular_orbitSSet_posetNerveAction`: if `x ≤ g x` implies `g x = x`, for instance if
  `P` is finite, then the quotient trisp is regular.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 9.3, pp. 145–147.
-/

@[expose] public section

noncomputable section

universe u w

open CategoryTheory Opposite SSet TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open PreAbstractSimplicialComplex
open scoped Simplicial

namespace TopComb

variable {P : Type u} [PartialOrder P] {G : Type w} [Group G]

/-! ### The action on the nerve -/

/-- A simplex of the nerve of a poset is determined by its vertices. -/
theorem nerveSimplex_ext {n : ℕ} {s t : (nerve P) _⦋n⦌} (h : ∀ i : Fin (n + 1), s.obj i = t.obj i) :
    s = t := nerve.ext_of_isThin (funext h)

/-- The action on the nerve of a poset given by an action on the poset. -/
def posetNerveAction (φ : G →* (P ≃o P)) : G →* End (nerve P) where
  toFun g := End.of (nerveMap (φ g).monotone.functor)
  map_one' := by
    refine congrArg End.of (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_))
    refine nerveSimplex_ext (n := n.unop.len) fun i => ?_
    change φ 1 (s.obj i) = s.obj i
    rw [map_one]
    rfl
  map_mul' g h := by
    refine congrArg End.of (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_))
    refine nerveSimplex_ext (n := n.unop.len) fun i => ?_
    change φ (g * h) (s.obj i) = φ g (φ h (s.obj i))
    rw [map_mul]
    rfl

variable (φ : G →* (P ≃o P))

@[simp]
theorem posetNerveAction_app_obj (g : G) {n : ℕ} (s : (nerve P) _⦋n⦌) (i : Fin (n + 1)) :
    ((posetNerveAction φ g).asHom.app _ s).obj i = φ g (s.obj i) := rfl

/-- **The quotient of an order complex is regular** if no element is mapped to a larger one. -/
theorem nonsingular_orbitSSet_posetNerveAction (hφ : ∀ (g : G) (x : P), x ≤ φ g x → φ g x = x) :
    (orbitSSet (posetNerveAction φ)).Nonsingular := by
  refine nonsingular_orbits _ fun g n x i j h => ?_
  have h' : φ g (x.obj i) = x.obj j := congrArg (fun s : (nerve P) _⦋0⦌ => s.obj 0) h
  refine nerveSimplex_ext fun k => ?_
  change φ g (x.obj j) = x.obj j
  rcases le_total i j with hij | hij
  · have h₁ := hφ g (x.obj i) (h'.symm ▸ leOfHom (x.map (homOfLE hij)))
    rw [← h', h₁, h₁]
  · have hle : x.obj j ≤ φ g⁻¹ (x.obj j) := by
      rw [← h', ← RelIso.mul_apply, ← map_mul, inv_mul_cancel, map_one, RelIso.one_apply, h']
      exact leOfHom (x.map (homOfLE hij))
    have := congrArg (φ g) (hφ _ _ hle)
    rwa [← RelIso.mul_apply, ← map_mul, mul_inv_cancel, map_one, RelIso.one_apply, eq_comm] at this

/-- An automorphism of a finite poset maps no element to a larger one. -/
theorem apply_eq_of_le_apply [Finite P] (g : G) (x : P) (h : x ≤ φ g x) : φ g x = x := by
  refine (h.antisymm ?_).symm
  have hmono : Monotone fun n : ℕ => φ (g ^ n) x := monotone_nat_of_le_succ fun n => by
    rw [pow_succ, map_mul, RelIso.mul_apply]
    exact (φ (g ^ n)).monotone h
  obtain ⟨k, hk, hk'⟩ : ∃ k, 0 < k ∧ φ (g ^ k) x = x := by
    obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => φ (g ^ n) x
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm he.symm (by omega)
    refine ⟨n - m, by omega, (φ (g ^ m)).injective ?_⟩
    rw [← RelIso.mul_apply, ← map_mul, ← pow_add, Nat.add_sub_cancel' hlt.le]
    exact he.symm
  have := hmono (show 1 ≤ k by omega)
  dsimp only at this
  rwa [hk', pow_one] at this

/-! ### Orbits of chains -/

variable {φ}

/-- The image of a nonempty finite chain under a group element. -/
def chainAct (φ : G →* (P ≃o P)) (g : G)
    (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    Face (orderComplex P).toPreAbstractSimplicialComplex :=
  ⟨c.1.map (φ g).toEquiv.toEmbedding, by
    obtain ⟨h₁, h₂⟩ := mem_orderComplex_iff.1 c.2
    refine mem_orderComplex_iff.2 ⟨h₁.map, ?_⟩
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact (h₂ hx hy fun e => hne (e ▸ rfl)).imp (fun h => (φ g).monotone h)
      fun h => (φ g).monotone h⟩

theorem mem_chainAct {g : G} {c : Face (orderComplex P).toPreAbstractSimplicialComplex} {x : P} :
    x ∈ (chainAct φ g c).1 ↔ φ g⁻¹ x ∈ c.1 := by
  refine Finset.mem_map_equiv.trans ?_
  have : (φ g).toEquiv.symm x = φ g⁻¹ x := (φ g).symm_apply_eq.2 (by
    rw [← RelIso.mul_apply, ← map_mul, mul_inv_cancel, map_one, RelIso.one_apply])
  rw [this]

theorem apply_mem_chainAct {g : G} {c : Face (orderComplex P).toPreAbstractSimplicialComplex}
    {x : P} : φ g x ∈ (chainAct φ g c).1 ↔ x ∈ c.1 := by
  rw [mem_chainAct, ← RelIso.mul_apply, ← map_mul, inv_mul_cancel, map_one, RelIso.one_apply]

@[simp]
theorem card_chainAct (g : G) (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    (chainAct φ g c).1.card = c.1.card := Finset.card_map _

theorem chainAct_one (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    chainAct φ 1 c = c := by
  refine Subtype.ext (Finset.ext fun x => ?_)
  rw [mem_chainAct, inv_one, map_one, RelIso.one_apply]

theorem chainAct_mul (g h : G) (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    chainAct φ (g * h) c = chainAct φ g (chainAct φ h c) := by
  refine Subtype.ext (Finset.ext fun x => ?_)
  rw [mem_chainAct, mem_chainAct, mem_chainAct, mul_inv_rev, map_mul, RelIso.mul_apply]

theorem chainAct_mono (g : G) {c d : Face (orderComplex P).toPreAbstractSimplicialComplex}
    (h : c ≤ d) : chainAct φ g c ≤ chainAct φ g d := Finset.map_subset_map.2 h

variable (φ)

/-- The equivalence relation of the orbits of the nonempty finite chains. -/
@[instance_reducible]
def chainOrbitSetoid : Setoid (Face (orderComplex P).toPreAbstractSimplicialComplex) where
  r c d := ∃ g : G, chainAct φ g c = d
  iseqv := by
    refine ⟨fun c => ⟨1, chainAct_one c⟩, ?_, ?_⟩
    · rintro c _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [← chainAct_mul, inv_mul_cancel, chainAct_one]⟩
    · rintro c _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, chainAct_mul h g c⟩

/-- **The orbits of the nonempty finite chains** of a poset under a group of automorphisms. -/
def ChainOrbit : Type u := Quotient (chainOrbitSetoid φ)

namespace ChainOrbit

/-- The orbit of a chain. -/
def mk (c : Face (orderComplex P).toPreAbstractSimplicialComplex) : ChainOrbit φ :=
  Quotient.mk (chainOrbitSetoid φ) c

variable {φ}
variable {c d : Face (orderComplex P).toPreAbstractSimplicialComplex}

theorem mk_surjective : Function.Surjective (mk φ) := Quotient.mk_surjective

theorem mk_eq_mk_iff : mk φ c = mk φ d ↔ ∃ g : G, chainAct φ g c = d :=
  Quotient.eq (r := chainOrbitSetoid φ)

@[simp]
theorem mk_chainAct (g : G) : mk φ (chainAct φ g c) = mk φ c :=
  (mk_eq_mk_iff.2 ⟨g, rfl⟩).symm

/-- The number of elements of the chains of an orbit. -/
def card : ChainOrbit φ → ℕ :=
  Quotient.lift (fun c => c.1.card) (by rintro c _ ⟨g, rfl⟩; exact (card_chainAct g c).symm)

@[simp] theorem card_mk : (mk φ c).card = c.1.card := rfl

theorem card_pos (x : ChainOrbit φ) : 0 < x.card := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  exact Finset.card_pos.2 (mem_orderComplex_iff.1 c.2).1

/-- The order of the orbits: `[c] ≤ [d]` if a group element maps `c` into `d`. -/
instance : LE (ChainOrbit φ) where
  le := Quotient.lift₂ (fun c d => ∃ g : G, chainAct φ g c ≤ d) (by
    rintro c d _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    refine propext ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      refine ⟨h * k * g⁻¹, ?_⟩
      rw [← chainAct_mul, inv_mul_cancel_right, chainAct_mul]
      exact chainAct_mono h hk
    · rintro ⟨k, hk⟩
      refine ⟨h⁻¹ * k * g, ?_⟩
      have := chainAct_mono (φ := φ) h⁻¹ hk
      rw [← chainAct_mul, ← chainAct_mul, ← chainAct_mul, inv_mul_cancel, chainAct_one] at this
      exact this)

theorem mk_le_mk_iff : mk φ c ≤ mk φ d ↔ ∃ g : G, chainAct φ g c ≤ d := Iff.rfl

theorem mk_mono (h : c ≤ d) : mk φ c ≤ mk φ d := ⟨1, by rwa [chainAct_one]⟩

instance : PartialOrder (ChainOrbit φ) where
  le_refl x := by
    obtain ⟨c, rfl⟩ := mk_surjective x
    exact mk_mono le_rfl
  le_trans x y z := by
    obtain ⟨c, rfl⟩ := mk_surjective x
    obtain ⟨d, rfl⟩ := mk_surjective y
    obtain ⟨e, rfl⟩ := mk_surjective z
    rintro ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨h * g, (chainAct_mul h g c).trans_le ((chainAct_mono h hg).trans hh)⟩
  le_antisymm x y := by
    obtain ⟨c, rfl⟩ := mk_surjective x
    obtain ⟨d, rfl⟩ := mk_surjective y
    rintro ⟨g, hg⟩ ⟨h, hh⟩
    refine mk_eq_mk_iff.2 ⟨g, Subtype.ext (Finset.eq_of_subset_of_card_le hg ?_)⟩
    have := Finset.card_le_card (show (chainAct φ h d).1 ⊆ c.1 from hh)
    rw [card_chainAct] at this ⊢
    exact this

theorem card_strictMono : StrictMono (card : ChainOrbit φ → ℕ) := by
  intro x y hxy
  obtain ⟨c, rfl⟩ := mk_surjective x
  obtain ⟨d, rfl⟩ := mk_surjective y
  obtain ⟨g, hg⟩ := hxy.le
  have h := Finset.card_le_card (show (chainAct φ g c).1 ⊆ d.1 from hg)
  rw [card_mk, card_mk, ← card_chainAct (φ := φ) g c]
  refine h.lt_of_ne fun e => hxy.ne (mk_eq_mk_iff.2 ⟨g, Subtype.ext ?_⟩)
  exact Finset.eq_of_subset_of_card_le hg e.ge

/-- Adding one element to a chain gives a cover in the poset of orbits. -/
theorem mk_covBy_mk (h : c ≤ d) (hcard : d.1.card = c.1.card + 1) : mk φ c ⋖ mk φ d := by
  refine ⟨(mk_mono h).lt_of_ne fun e => ?_, fun z h₁ h₂ => ?_⟩
  · have := congrArg card e
    rw [card_mk, card_mk] at this
    omega
  · have h₁ := card_strictMono h₁
    have h₂ := card_strictMono h₂
    rw [card_mk] at h₁ h₂
    omega

instance [Finite P] : Finite (ChainOrbit φ) :=
  Finite.of_surjective _ mk_surjective

end ChainOrbit

/-! ### The nondegenerate simplices of the quotient -/

/-- The orbit of a nondegenerate simplex. -/
def simplexOrbit {X : SSet.{u}} (ρ : G →* End X) (x : X.N) : (orbitSSet ρ).N :=
  N.mk ((orbitsπ ρ).app _ x.simplex) ((orbitsπ_mem_nonDegenerate_iff _ _).2 x.nonDegenerate)

/-- The nondegenerate simplex of the quotient trisp that is given by a chain. -/
def chainOrbitSimplex (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    (orbitSSet (posetNerveAction φ)).N :=
  simplexOrbit (posetNerveAction φ) ((nerveNOrderIsoFace P).symm c)

theorem dim_chainOrbitSimplex (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    (chainOrbitSimplex φ c).dim + 1 = c.1.card := by
  have h := card_nerveNEquivFace ((nerveNOrderIsoFace P).symm c)
  rw [show nerveNEquivFace P ((nerveNOrderIsoFace P).symm c) = c from
    (nerveNOrderIsoFace P).apply_symm_apply c] at h
  exact h.symm

theorem coe_eq_range_simplex (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    (c.1 : Set P) = Set.range ((nerveNOrderIsoFace P).symm c).simplex.obj := by
  have h := coe_nerveNEquivFace ((nerveNOrderIsoFace P).symm c)
  rwa [show nerveNEquivFace P ((nerveNOrderIsoFace P).symm c) = c from
    (nerveNOrderIsoFace P).apply_symm_apply c] at h

theorem chainOrbitSimplex_surjective : Function.Surjective (chainOrbitSimplex φ) := by
  intro x
  obtain ⟨n, ⟨z, hz⟩, rfl⟩ := x.mk_surjective
  obtain ⟨s, rfl⟩ := orbitsπ_surjective _ _ z
  have hs := (orbitsπ_mem_nonDegenerate_iff _ _).1 hz
  exact ⟨nerveNOrderIsoFace P (N.mk s hs), congrArg (simplexOrbit (posetNerveAction φ))
    ((nerveNOrderIsoFace P).symm_apply_apply _)⟩

theorem chainOrbitSimplex_le_iff {c d : Face (orderComplex P).toPreAbstractSimplicialComplex} :
    chainOrbitSimplex φ c ≤ chainOrbitSimplex φ d ↔ ∃ g : G, chainAct φ g c ≤ d := by
  set x := (nerveNOrderIsoFace P).symm c with hx
  set y := (nerveNOrderIsoFace P).symm d with hy
  have hc := coe_eq_range_simplex c
  have hd := coe_eq_range_simplex d
  rw [← hx] at hc
  rw [← hy] at hd
  refine N.le_iff_exists_mono.trans ⟨?_, ?_⟩
  · rintro ⟨f, _, hf⟩
    obtain ⟨g, hg⟩ := (orbitsπ_eq_iff (posetNerveAction φ)
      (x := (nerve P).map f.op y.simplex) (y := x.simplex)).1 hf
    refine ⟨g, fun p hp => ?_⟩
    have hp' : φ g⁻¹ p ∈ (c.1 : Set P) := mem_chainAct.1 hp
    rw [hc] at hp'
    obtain ⟨i, hi⟩ := hp'
    have h₁ : φ g (x.simplex.obj i) = y.simplex.obj (f.toOrderHom i) :=
      congrArg (fun s : (nerve P) _⦋x.dim⦌ => s.obj i) hg
    rw [hi, ← RelIso.mul_apply, ← map_mul, mul_inv_cancel, map_one, RelIso.one_apply] at h₁
    exact Finset.mem_coe.1 (hd ▸ ⟨_, h₁.symm⟩)
  · rintro ⟨g, hg⟩
    let s : (nerve P) _⦋x.dim⦌ := (posetNerveAction φ g).asHom.app _ x.simplex
    have hs : s ∈ (nerve P).nonDegenerate x.dim :=
      (AcyclicCat.mem_nonDegenerate_iff_injective s).2 fun i j h =>
        (AcyclicCat.mem_nonDegenerate_iff_injective _).1 x.nonDegenerate ((φ g).injective h)
    have hle : N.mk s hs ≤ y := by
      refine nerveNEquivFace_le_iff.1 fun p hp => ?_
      have hp' : p ∈ ((nerveNEquivFace P (N.mk s hs)).1 : Set P) := hp
      rw [coe_nerveNEquivFace] at hp'
      obtain ⟨i, rfl⟩ := hp'
      have h₁ : φ g (x.simplex.obj i) ∈ (chainAct φ g c).1 :=
        apply_mem_chainAct.2 (Finset.mem_coe.1 (hc ▸ ⟨i, rfl⟩))
      have h₂ : nerveNEquivFace P y = d := (nerveNOrderIsoFace P).apply_symm_apply d
      rw [h₂]
      exact hg h₁
    obtain ⟨f, hf, h⟩ := N.le_iff_exists_mono.1 hle
    exact ⟨f, hf, (orbitsπ_eq_iff (posetNerveAction φ)
      (x := (nerve P).map f.op y.simplex) (y := x.simplex)).2 ⟨g, h.symm⟩⟩

/-- **The nondegenerate simplices of the quotient trisp** `Δ(P)/G` are the orbits of the nonempty
finite chains of `P`, with the same order. -/
def chainOrbitIsoN : ChainOrbit φ ≃o (orbitSSet (posetNerveAction φ)).N :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (Quotient.lift (chainOrbitSimplex φ) (by
      rintro c _ ⟨g, rfl⟩
      refine le_antisymm ((chainOrbitSimplex_le_iff φ).2 ⟨g, le_rfl⟩)
        ((chainOrbitSimplex_le_iff φ).2 ⟨g⁻¹, ?_⟩)
      rw [← chainAct_mul, inv_mul_cancel, chainAct_one])) (by
      intro x y
      obtain ⟨c, rfl⟩ := ChainOrbit.mk_surjective x
      obtain ⟨d, rfl⟩ := ChainOrbit.mk_surjective y
      exact chainOrbitSimplex_le_iff φ)) (by
    intro x
    obtain ⟨c, rfl⟩ := chainOrbitSimplex_surjective φ x
    exact ⟨ChainOrbit.mk φ c, rfl⟩)

theorem chainOrbitIsoN_mk (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    chainOrbitIsoN φ (ChainOrbit.mk φ c) = chainOrbitSimplex φ c := rfl

/-- An orbit of chains with `n + 1` elements is a simplex of dimension `n`. -/
theorem dim_chainOrbitIsoN (x : ChainOrbit φ) : (chainOrbitIsoN φ x).dim + 1 = x.card := by
  obtain ⟨c, rfl⟩ := ChainOrbit.mk_surjective x
  exact dim_chainOrbitSimplex φ c

end TopComb
