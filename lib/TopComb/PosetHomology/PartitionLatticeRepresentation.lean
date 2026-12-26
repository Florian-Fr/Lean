module

public import TopComb.Morse.PartitionLatticeHomology
public import TopComb.PosetHomology.GroupAction

/-!
# The representation of the symmetric group on the homology of the partition lattice

Let `V` be a set with `n = m + 3` points. The symmetric group of `V` acts on the reduced homology in
degree `m = n - 3` of the order complex of the partitions of `V` different from `⊥` and `⊤`.

* `TopComb.partitionHomologyRep R V m`: the representation, over a commutative ring `R`.
* `TopComb.partitionHomologyRep_wordCycle`: the permutation `σ` maps the class of the cycle `ρ_w` of
  a word `w` to the class of `ρ_{σ w}`, where `σ w` is the word `σ(w₀), σ(w₁), …`.
* `TopComb.partitionHomologyRepStabilizerEquiv`: **the restriction to the stabilizer of a point `v`,
  a symmetric group on `n - 1` points, is the regular representation.** The basis of the homology by
  the words that begin with `v` corresponds to the group elements.

For the character see `TopComb.PosetHomology.PartitionLatticeCharacter`.

## References

* R. P. Stanley, *Some aspects of groups acting on finite posets*, J. Combin. Theory Ser. A 32
  (1982), 132–161.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226.
-/

@[expose] public section

noncomputable section

open Finset TauCeti.AbstractSimplicialComplex TopComb.SetChain

namespace TopComb

/-- The image of a face under a vertex map that is strictly monotone on the face. -/
theorem chainMap_single_of_strictMonoOn {α β : Type*} [LinearOrder α] [LinearOrder β] (R : Type*)
    [CommRing R] {f : α → β} {s : Finset α} (hf : StrictMonoOn f s) (r : R) :
    chainMap R f (Finsupp.single s r) = Finsupp.single (s.image f) r := by
  have hs : ((s.sort (· ≤ ·)).map f).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.sortedLT_iff_pairwise.1 (sortedLT_sort s)).imp_of_mem fun ha hb h =>
      hf ((mem_sort _).1 ha) ((mem_sort _).1 hb) h
  have he : ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by
    ext
    simp
  rw [chainMap_single, oriented_of_pairwise R hs, he, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A representation of a group `H` with a basis that is indexed by `H`, such that `H` acts by left
translation of the indices, is isomorphic to the regular representation. -/
def leftRegularEquivOfBasis {R H W : Type*} [CommRing R] [Group H] [AddCommGroup W] [Module R W]
    (ρ : Representation R H W) (b : Module.Basis H R W) (h : ∀ σ τ, ρ σ (b τ) = b (σ * τ)) :
    (Representation.leftRegular R H).Equiv ρ :=
  Representation.Equiv.mk ((MonoidAlgebra.basis H R).equiv b (Equiv.refl H)) fun σ => by
    refine (MonoidAlgebra.basis H R).ext fun τ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      MonoidAlgebra.basis_apply, Representation.ofMulAction_single, ← MonoidAlgebra.basis_apply,
      Module.Basis.equiv_apply, Equiv.refl_apply, Equiv.refl_apply, h, smul_eq_mul]

theorem leftRegularEquivOfBasis_single {R H W : Type*} [CommRing R] [Group H] [AddCommGroup W]
    [Module R W] (ρ : Representation R H W) (b : Module.Basis H R W)
    (h : ∀ σ τ, ρ σ (b τ) = b (σ * τ)) (σ : H) :
    leftRegularEquivOfBasis ρ b h (MonoidAlgebra.single σ 1) = b σ := by
  change (MonoidAlgebra.basis H R).equiv b (Equiv.refl H) (MonoidAlgebra.single σ 1) = _
  rw [← MonoidAlgebra.basis_apply, Module.Basis.equiv_apply, Equiv.refl_apply]

section Rep

variable {V : Type}

attribute [local instance] properPartitionMulAction

theorem covariantClass_properPartition (G : Type*) [Group G] (V : Type*) [MulAction G V] :
    CovariantClass G (ProperPartition V) (· • ·) (· ≤ ·) :=
  ⟨fun g _ _ h => (properPartitionCongr (MulAction.toPerm g)).monotone h⟩

attribute [local instance] covariantClass_properPartition

/-- **The representation of the symmetric group** of `V` on the reduced homology in degree `m` of
the order complex of the partitions of `V` different from `⊥` and `⊤`. -/
def partitionHomologyRep (R : Type) [CommRing R] (V : Type) (m : ℕ) :
    Representation R (Equiv.Perm V)
    (RedHom R (cxFaces (partitionComplex V)) m) :=
  posetHomologyRep R (Equiv.Perm V) (ProperPartition V) m

variable (R : Type) [CommRing R] {m : ℕ}

theorem smul_wordPartition (σ : Equiv.Perm V) (w : Fin (m + 3) ≃ V)
    (τ : Equiv.Perm (Fin (m + 2))) (j : Fin (m + 1)) :
    σ • wordPartition w τ j = wordPartition (w.trans σ) τ j := rfl

/-- A permutation maps the cycle of the word `w` to the cycle of the word `σ(w₀), σ(w₁), …`. -/
theorem chainMap_wordCycle (σ : Equiv.Perm V) (w : Fin (m + 3) ≃ V) :
    chainMap R (fun r : PartitionVertex V => σ • r) (wordCycle R w) =
      wordCycle R (w.trans σ) := by
  rw [wordCycle, wordCycle, map_sum]
  refine sum_congr rfl fun τ _ => ?_
  have hmono : StrictMonoOn (fun r : PartitionVertex V => σ • r) (wordChain w τ) := by
    intro a ha b hb hab
    obtain ⟨i, rfl⟩ := mem_wordChain.1 (mem_coe.1 ha)
    obtain ⟨j, rfl⟩ := mem_wordChain.1 (mem_coe.1 hb)
    have hij : i < j := (wordEmbedding w τ).lt_iff_lt.1 hab
    exact (wordEmbedding (w.trans σ) τ).lt_iff_lt.2 hij
  have himg : (wordChain w τ).image (fun r : PartitionVertex V => σ • r) =
      wordChain (w.trans σ) τ := by
    refine Finset.ext fun r => mem_image.trans (Iff.trans ?_ mem_wordChain.symm)
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨j, rfl⟩ := mem_wordChain.1 hr
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, mem_wordChain.2 ⟨j, rfl⟩, rfl⟩
  rw [map_smul, chainMap_single_of_strictMonoOn R hmono, himg]

/-- **The action on the classes of the cycles of words**: `σ` maps the class of `ρ_w` to the class
of `ρ_{σ w}`. -/
theorem partitionHomologyRep_wordCycle (σ : Equiv.Perm V) (w : Fin (m + 3) ≃ V) :
    partitionHomologyRep R V m σ (homClass R _ m ⟨wordCycle R w, wordCycle_mem_cycles R w⟩) =
      homClass R _ m ⟨wordCycle R (w.trans σ), wordCycle_mem_cycles R (w.trans σ)⟩ :=
  (RedHom.map_homClass (MulAction.injective σ)
    (image_smul_mem_linearOrderComplex (P := ProperPartition V) σ) _).trans
      (congrArg (homClass R (cxFaces (partitionComplex V)) m)
        (Subtype.ext (chainMap_wordCycle R σ w)))

/-- The words that begin with `v` correspond to the permutations that fix `v`, for a given word `w`
that begins with `v`. -/
def stabilizerEquivPointedWord {v : V} (w : PointedWord V m v) :
    MulAction.stabilizer (Equiv.Perm V) v ≃ PointedWord V m v where
  toFun σ := ⟨w.1.trans σ.1, by
    rw [Equiv.trans_apply, w.2]
    exact σ.2⟩
  invFun w' := ⟨w.1.symm.trans w'.1, by
    change w'.1 (w.1.symm v) = v
    rw [w.1.symm_apply_eq.2 w.2.symm, w'.2]⟩
  left_inv σ := Subtype.ext (by
    ext x
    simp)
  right_inv w' := Subtype.ext (by
    ext x
    simp)

variable [Finite V]

/-- **The restriction to the symmetric group on `n - 1` points is the regular representation.** Let
`V` have `n = m + 3` points, and let `w` be a word that begins with `v ∈ V`. The restriction of the
representation on the homology of the partition lattice to the stabilizer of `v` is isomorphic to
the regular representation, by the map that sends the group element `σ` to the class of the cycle
`ρ_{σ w}`. -/
def partitionHomologyRepStabilizerEquiv (hV : Nat.card V = m + 3) {v : V} (w : PointedWord V m v) :
    (Representation.leftRegular R (MulAction.stabilizer (Equiv.Perm V) v)).Equiv
      ((partitionHomologyRep R V m).comp (MulAction.stabilizer (Equiv.Perm V) v).subtype) :=
  leftRegularEquivOfBasis _
    ((partitionHomologyBasis R hV v).reindex (stabilizerEquivPointedWord w).symm) fun σ τ => by
      rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, partitionHomologyBasis_apply,
        partitionHomologyBasis_apply]
      exact partitionHomologyRep_wordCycle R σ.1 _

theorem partitionHomologyRepStabilizerEquiv_single (hV : Nat.card V = m + 3) {v : V}
    (w : PointedWord V m v) (σ : MulAction.stabilizer (Equiv.Perm V) v) :
    partitionHomologyRepStabilizerEquiv R hV w (MonoidAlgebra.single σ 1) =
      homClass R _ m ⟨wordCycle R (w.1.trans σ.1), wordCycle_mem_cycles R (w.1.trans σ.1)⟩ := by
  rw [partitionHomologyRepStabilizerEquiv, leftRegularEquivOfBasis_single,
    Module.Basis.reindex_apply, partitionHomologyBasis_apply]
  rfl

end Rep

end TopComb
