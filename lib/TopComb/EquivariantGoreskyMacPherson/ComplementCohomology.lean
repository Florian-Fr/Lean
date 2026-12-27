module

public import TopComb.ConfigurationCohomology.Decomposition
public import TopComb.EquivariantGoreskyMacPherson.ConstantCodimension

/-!
# The cohomology of the complement of a `c`-arrangement as an internal direct sum

Let `A` be a `c`-arrangement of subspaces of `V`, `c ≥ 2`, with the complement `M`, and let `R` be a
commutative ring. For an element `x` of the lattice let `M_x = A.upperOpen x` be the complement of
the union of the proper subspaces `W a` with `a ≥ x`. In degree `q = (c - 1) r` the cohomology of
`M` is the internal direct sum of the images of the injective homomorphisms
`H^q(M_x; R) → H^q(M; R)`, where `x` runs over the elements with `codim (W x) = c r`, and
`H^q(M; R)` is zero in the other degrees.

* `TopComb.EquivariantGM.bijective_toModule_of_evaluation`: a dual statement of linear algebra.
* `TopComb.FlatSystem.IsCArrangement.bijective_evaluation`: the cohomology of `M_x` consists of the
  homomorphisms from the integral homology to `R`.
* `TopComb.FlatSystem.IsCArrangement.bijective_toModule_inclusion`,
  `TopComb.FlatSystem.IsCArrangement.isInternal_cohomology`: **the direct sum**.
* `TopComb.FlatSystem.IsCArrangement.subsingleton_cohomology`: the other degrees.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopologicalSpace SSet Module TauCeti
open TopComb.PolyhedralProducts TopComb.MomentAngleRing TopComb.ConfigurationCohomology

namespace TopComb

namespace EquivariantGM

/-- **A finite product decomposition gives a direct sum of the modules of homomorphisms.** Let `H`
be isomorphic to the product of the groups `B i` by homomorphisms `ρ i`. If `D` is identified with
`Hom(H, N)`, the modules `C i` with `Hom(B i, N)`, and `p i : C i → D` is the restriction along
`ρ i`, then `D` is the direct sum of the modules `C i`. -/
theorem bijective_toModule_of_evaluation {R I : Type} [CommRing R] [Finite I] [DecidableEq I]
    {N H D : Type} {B C : I → Type} [AddCommGroup N] [Module R N] [AddCommGroup H]
    [∀ i, AddCommGroup (B i)] [AddCommGroup D] [Module R D] [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (C i)] (ev : D →ₗ[R] (H →+ N)) (hev : Function.Bijective ev)
    (ev' : ∀ i, C i →ₗ[R] (B i →+ N)) (hev' : ∀ i, Function.Bijective (ev' i))
    (ρ : ∀ i, H →+ B i) (hρ : Function.Bijective fun z i => ρ i z) (p : ∀ i, C i →ₗ[R] D)
    (hp : ∀ i u z, ev (p i u) z = ev' i u (ρ i z)) :
    Function.Bijective (DirectSum.toModule R I D p) := by
  have := Fintype.ofFinite I
  have key : ∀ f z, ev (DirectSum.toModule R I D p f) z = ∑ i, ev' i (f i) (ρ i z) := by
    intro f z
    have h₁ : DirectSum.toModule R I D p f = ∑ i, p i (f i) := by
      conv_lhs => rw [← DirectSum.sum_univ_of f, map_sum]
      exact Finset.sum_congr rfl fun i _ => DirectSum.toModule_lof R i (f i)
    rw [h₁, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => hp i (f i) z
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => DFinsupp.ext fun i => ?_
    refine (injective_iff_map_eq_zero _).1 (hev' i).1 _ (AddMonoidHom.ext fun b => ?_)
    obtain ⟨z, hz⟩ := hρ.2 (Pi.single i b)
    have h₁ := key f z
    rw [hf, map_zero, Finset.sum_eq_single i (fun j _ hj => by
      rw [show ρ j z = 0 from (congrFun hz j).trans (Pi.single_eq_of_ne hj b), map_zero])
      (fun hi => absurd (Finset.mem_univ i) hi),
      show ρ i z = b from (congrFun hz i).trans (Pi.single_eq_same i b)] at h₁
    exact h₁.symm
  · intro d
    let r : H ≃+ ∀ i, B i := AddEquiv.ofBijective (AddMonoidHom.pi ρ) hρ
    choose u hu using fun i => (hev' i).2
      (((ev d).comp r.symm.toAddMonoidHom).comp (AddMonoidHom.single B i))
    refine ⟨∑ i, DirectSum.lof R I C i (u i), hev.1 (AddMonoidHom.ext fun z => ?_)⟩
    have h₁ : ∀ i, (∑ j, DirectSum.lof R I C j (u j)) i = u i := fun i => by
      rw [DirectSum.sum_apply, Finset.sum_eq_single i]
      · exact DirectSum.lof_apply R i (u i)
      · exact fun j _ hj => DirectSum.of_eq_of_ne j i (u j) (Ne.symm hj)
      · exact fun hi => absurd (Finset.mem_univ i) hi
    have h₂ : ∑ i, Pi.single i (ρ i z) = r z := Finset.univ_sum_single (r z)
    rw [key]
    simp only [h₁, hu]
    change ∑ i, ev d (r.symm (Pi.single i (ρ i z))) = ev d z
    rw [← map_sum, ← map_sum, h₂, r.symm_apply_apply]

end EquivariantGM

namespace FlatSystem

open EquivariantGM AlexanderDuality

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : FlatSystem L V) (R : Type) [CommRing R]

omit [Fintype L] in
/-- The homomorphism `Hⁿ(A.upperOpen y; R) → Hⁿ(A.upperOpen x; R)` of the inclusion, `x ≤ y`. -/
def restrictCohomology [Finite L] (n : ℕ) {x y : L} (h : x ≤ y) :
    CohomologyGroup R (TopCat.of (A.upperOpen y)) n →ₗ[R]
      CohomologyGroup R (TopCat.of (A.upperOpen x)) n :=
  degPull R (openIncl (A.upperOpen_mono h)) n

omit [Fintype L] in
/-- The evaluation of the cohomology of `A.upperOpen x` on the integral homology. -/
def evalUpper [Finite L] (n : ℕ) (x : L) : CohomologyGroup R (TopCat.of (A.upperOpen x)) n →ₗ[R]
    (singularHomology (ModuleCat.of ℤ ℤ) n (TopCat.of (A.upperOpen x)) →+ R) :=
  evaluation R R (TopCat.of (A.upperOpen x)) n

omit [Fintype L] in
theorem evalUpper_restrict [Finite L] (n : ℕ) {x y : L} (h : x ≤ y)
    (z : CohomologyGroup R (TopCat.of (A.upperOpen y)) n)
    (c : singularHomology (ModuleCat.of ℤ ℤ) n (TopCat.of (A.upperOpen x))) :
    A.evalUpper R n x (A.restrictCohomology R n h z) c =
      A.evalUpper R n y z (A.restrictHomology (ModuleCat.of ℤ ℤ) n h c) :=
  evaluation_naturality R R (TopCat.ofHom (openIncl (A.upperOpen_mono h))) n z c

namespace IsCArrangement

variable {A} {c : ℕ} [IsCoatomistic L] (h : A.IsCArrangement c) (htop : A.space ⊤ = ⊤)

include h htop

/-- **The cohomology of the complement of a `c`-arrangement** consists of the homomorphisms from the
integral homology to the coefficients. -/
theorem bijective_evaluation (n : ℕ) (x : L) : Function.Bijective (A.evalUpper R n x) := by
  cases n with
  | zero => exact bijective_evaluation_zero (TopCat.of (A.upperOpen x))
  | succ n =>
    exact bijective_evaluation_succ (TopCat.of (A.upperOpen x)) n
      (free_of_free_int (h.free_homology htop n x))

/-- **The cohomology of the complement of a `c`-arrangement as a direct sum**: for `c ≥ 2` and
`q = (c - 1) r` the group `H^q(M; R)` is the direct sum of the groups `H^q(A.upperOpen x; R)` over
the elements `x` with `codim (W x) = c r`, by the homomorphisms of the inclusions. -/
theorem bijective_toModule_inclusion (hc : 2 ≤ c) {q r : ℕ} (hq : q + r = c * r)
    [DecidableEq {x : L // A.codim x = c * r}] : Function.Bijective
      (DirectSum.toModule R {x : L // A.codim x = c * r}
        (CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) q)
        fun x => A.restrictCohomology R q (bot_le (a := x.1))) := by
  refine bijective_toModule_of_evaluation (N := R)
    (H := singularHomology (ModuleCat.of ℤ ℤ) q (TopCat.of (A.upperOpen ⊥)))
    (D := CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) q)
    (B := fun x : {x : L // A.codim x = c * r} =>
      singularHomology (ModuleCat.of ℤ ℤ) q (TopCat.of (A.upperOpen x.1)))
    (C := fun x => CohomologyGroup R (TopCat.of (A.upperOpen x.1)) q) (A.evalUpper R q ⊥)
    ?_ (fun x => A.evalUpper R q x.1) ?_
    (fun x => (A.restrictHomology (ModuleCat.of ℤ ℤ) q (bot_le (a := x.1))).toAddMonoidHom) ?_
    (fun x => A.restrictCohomology R q (bot_le (a := x.1))) ?_
  · exact h.bijective_evaluation R htop q ⊥
  · exact fun x => h.bijective_evaluation R htop q x.1
  · exact h.bijective_restrictHomology htop hc ℤ hq
  · exact fun x u z => A.evalUpper_restrict R q (bot_le (a := x.1)) u z

/-- **The internal direct sum**: for `c ≥ 2` and `q = (c - 1) r` the cohomology `H^q(M; R)` of the
complement of a `c`-arrangement is the internal direct sum of the images of the cohomology groups of
the spaces `A.upperOpen x`, where `x` runs over the elements with `codim (W x) = c r`. -/
theorem isInternal_cohomology (hc : 2 ≤ c) {q r : ℕ} (hq : q + r = c * r)
    [DecidableEq {x : L // A.codim x = c * r}] :
    DirectSum.IsInternal fun x : {x : L // A.codim x = c * r} =>
      LinearMap.range (A.restrictCohomology R q (bot_le (a := x.1))) :=
  isInternal_range_of_bijective_toModule _ (h.bijective_toModule_inclusion R htop hc hq)

/-- For `codim (W x) = c r` the homomorphism `H^q(A.upperOpen x; R) → H^q(M; R)` is injective. -/
theorem injective_restrictCohomology (hc : 2 ≤ c) {q r : ℕ} (hq : q + r = c * r) {x : L}
    (hx : A.codim x = c * r) :
    Function.Injective (A.restrictCohomology R q (bot_le (a := x))) := by
  classical
  let i : {x : L // A.codim x = c * r} := ⟨x, hx⟩
  let f := fun x : {x : L // A.codim x = c * r} => A.restrictCohomology R q (bot_le (a := x.1))
  have h₁ : ∀ z, DirectSum.toModule R {x : L // A.codim x = c * r} _ f
      (DirectSum.lof R _ _ i z) = f i z := fun z => DirectSum.toModule_lof R (φ := f) i z
  intro z z' hz
  refine DirectSum.of_injective (β := fun x : {x : L // A.codim x = c * r} =>
    CohomologyGroup R (TopCat.of (A.upperOpen x.1)) q) i
      ((h.bijective_toModule_inclusion R htop hc hq).1 ?_)
  exact (h₁ z).trans (hz.trans (h₁ z').symm)

/-- The cohomology of the complement of a `c`-arrangement vanishes in the degrees that are not of
the form `(c - 1) r` for the codimension `c r` of a subspace of the system. -/
theorem subsingleton_cohomology (hc : 0 < c) {q : ℕ}
    (hq : ∀ x r, A.codim x = c * r → q + r ≠ c * r) :
    Subsingleton (CohomologyGroup R (TopCat.of (A.upperOpen ⊥)) q) := by
  have := h.subsingleton_homology htop hc ℤ hq
  have : Subsingleton
      (singularHomology (ModuleCat.of ℤ ℤ) q (TopCat.of (A.upperOpen ⊥)) →+ R) :=
    ⟨fun f g => AddMonoidHom.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  exact (h.bijective_evaluation R htop q ⊥).1.subsingleton

end IsCArrangement

end FlatSystem

end TopComb
