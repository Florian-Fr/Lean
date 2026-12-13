module

public import TopComb.Nerve.Circular.Clique
public import TopComb.OddMaps.RipsUpper
public import TopComb.Volovikov.Representation
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import TopComb.Connectivity.Bridge

@[expose] public section

/-!
# The cyclic symmetry of the clique complexes `N̄(n, k)`

* `TopComb.Nerve.Circular.image_add_mem_cliqueComplex`, `TopComb.Nerve.Circular.shiftAut`: the
  shift `i ↦ i + c` of `Fin n` is a simplicial automorphism of `N̄(n, k)`.
* `TopComb.Nerve.Circular.shiftAction p m`: the action of `ℤ/p` (as
  `Multiplicative (ZMod p)`) on `Fin (p * m)` whose generator adds `m`. It is simplicial on
  `N̄(p m, k)` (`TopComb.Nerve.Circular.isSimplicialAction_shiftAction`), so `ℤ/p` acts
  continuously on the realization (`AbstractSimplicialComplex.realizationMulAction`).
* `TopComb.OddMaps.affineExtension_smul`: the affine extension of a vertex map that is
  equivariant for a simplicial action and a linear representation is equivariant.
* `TopComb.Nerve.Circular.exists_mem_cliqueComplex_zero_mem_convexHull`: for
  `l/(2l+1) < k/(pm) < (l+1)/(2l+3)` and `2k < pm`, every vertex map `F : Fin (p m) → E` with
  `F (i + m) = ρ(1) (F i)`, for a representation `ρ` of `ℤ/p` on a space `E` of dimension at most
  `2l + 1` without nonzero fixed vectors, has the origin in the convex hull of its values on a
  face of `N̄(p m, k)`. The realization of `N̄(p m, k)` is homotopy equivalent to `S^{2l+1}`
  (Theorem 8.2 of arXiv:1410.4336), hence `2l`-connected, and Volovikov's theorem
  (`TopComb.exists_eq_zero_of_representation`) gives a zero of the affine extension of `F`.

This is the finite-sample form of the proof of Theorem 1.3 of arXiv:2503.19729 (F. Cantor,
J. D'Amico, F. Frick, E. Myzelev), with `N̄(p m, k)` in place of the Vietoris–Rips metric
thickening of the circle.
-/

noncomputable section

open AbstractSimplicialComplex Module

namespace TopComb.OddMaps

/-- **Equivariance of affine extensions.** If `G` acts simplicially on `K` and the vertex map
`F` satisfies `F (g • v) = ρ g (F v)` for a linear representation `ρ`, then its affine extension
satisfies `F̂ (g • x) = ρ g (F̂ x)` on the realization. -/
theorem affineExtension_smul {ι E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
    [MulAction G ι] (K : AbstractSimplicialComplex ι) [K.IsSimplicialAction G]
    (ρ : Representation ℝ G E) (F : ι → E) (hF : ∀ (g : G) (v : ι), F (g • v) = ρ g (F v))
    (g : G) (x : K.Realization) :
    letI := K.realizationMulAction G
    affineExtension K F (g • x) = ρ g (affineExtension K F x) := by
  let := K.realizationMulAction G
  rw [affineExtension_apply, affineExtension_apply, realizationMulAction_smul_val,
    Finsupp.sum_mapDomain_index (fun v => zero_smul ℝ (F v)) (fun v _ _ => add_smul _ _ (F v)),
    Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hF, map_smul]

end TopComb.OddMaps

namespace TopComb.Nerve.Circular

open Fin.NatCast

section Shift

variable {n k : ℕ} [NeZero n]

/-- The shift `i ↦ i + c` maps faces of `N̄(n, k)` to faces: it preserves cyclic distances. -/
theorem image_add_mem_cliqueComplex (c : Fin n) {s : Finset (Fin n)} (hs : s ∈ cliquePre n k) :
    s.image (· + c) ∈ cliquePre n k := by
  rw [mem_cliqueComplex] at hs ⊢
  refine ⟨hs.1.image _, ?_⟩
  simp only [Finset.mem_image]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact hs.2 i hi j hj

theorem map_addRight_mem_cliqueComplex_iff (c : Fin n) (s : Finset (Fin n)) :
    s.map (Equiv.addRight c).toEmbedding ∈ cliquePre n k ↔ s ∈ cliquePre n k := by
  classical
  have hmap : ∀ c : Fin n, ∀ s : Finset (Fin n),
      s.map (Equiv.addRight c).toEmbedding = s.image (· + c) := fun c s => by
    rw [Finset.map_eq_image]
    rfl
  refine ⟨fun h => ?_, fun h => hmap c s ▸ image_add_mem_cliqueComplex c h⟩
  have h' := image_add_mem_cliqueComplex (-c) (hmap c s ▸ h)
  rwa [Finset.image_image, show ((· + -c) ∘ (· + c) : Fin n → Fin n) = id from
    funext fun i => by simp, Finset.image_id] at h'

/-- The shift `i ↦ i + c` as a simplicial automorphism of `N̄(n, k)`. -/
def shiftAut (n k : ℕ) [NeZero n] (c : Fin n) :
    PreAbstractSimplicialComplex.SimplicialAut (cliquePre n k) where
  toEquiv := Equiv.addRight c
  map_mem_iff' := map_addRight_mem_cliqueComplex_iff c

@[simp] theorem shiftAut_apply (c i : Fin n) : shiftAut n k c i = i + c := rfl

end Shift

section Action

variable (p m : ℕ) [NeZero p] [NeZero m]

/-- The vertex `a · m` of `Fin (p * m)` for `a ∈ ℤ/p`. -/
def shiftVertex (a : ZMod p) : Fin (p * m) := ((a.val * m : ℕ) : Fin (p * m))

variable {p m}

theorem shiftVertex_zero : shiftVertex p m 0 = 0 := by
  simp [shiftVertex]

theorem shiftVertex_add (a b : ZMod p) :
    shiftVertex p m (a + b) = shiftVertex p m a + shiftVertex p m b := by
  unfold shiftVertex
  rw [← Nat.cast_add, ← add_mul]
  refine Fin.ext ?_
  rw [Fin.val_natCast, Fin.val_natCast, ZMod.val_add, Nat.mul_mod_mul_right,
    Nat.mul_mod_mul_right, Nat.mod_mod]

theorem shiftVertex_one (hp : 1 < p) : shiftVertex p m 1 = (m : Fin (p * m)) := by
  have : Fact (1 < p) := ⟨hp⟩
  simp [shiftVertex, ZMod.val_one]

variable (p m)

/-- The action of `ℤ/p` on `Fin (p * m)` by the shifts `i ↦ i + a m`; its generator adds `m`. -/
@[instance_reducible]
def shiftAction : MulAction (Multiplicative (ZMod p)) (Fin (p * m)) where
  smul g i := i + shiftVertex p m g.toAdd
  one_smul i := by
    change i + shiftVertex p m 0 = i
    rw [shiftVertex_zero, add_zero]
  mul_smul g h i := by
    change i + shiftVertex p m (g.toAdd + h.toAdd) = i + shiftVertex p m h.toAdd +
      shiftVertex p m g.toAdd
    rw [shiftVertex_add, add_comm (shiftVertex p m g.toAdd), add_assoc]

variable {p m}

theorem shiftAction_smul (g : Multiplicative (ZMod p)) (i : Fin (p * m)) :
    letI := shiftAction p m
    g • i = i + shiftVertex p m g.toAdd := rfl

/-- The shifts by multiples of `m` act simplicially on `N̄(p m, k)`. -/
theorem isSimplicialAction_shiftAction (k : ℕ) :
    letI := shiftAction p m
    (cliqueComplex (p * m) k).IsSimplicialAction (Multiplicative (ZMod p)) := by
  let := shiftAction p m
  refine ⟨fun g σ hσ => ?_⟩
  have h := image_add_mem_cliqueComplex (k := k) (shiftVertex p m g.toAdd) hσ
  classical
  rw [Finset.map_eq_image]
  exact h

end Action

/-- **Zeros of equivariant vertex maps on cliques.** Let `p` be prime, `2k < p m` and
`l/(2l+1) < k/(pm) < (l+1)/(2l+3)`. Let `ρ` be a linear representation of `ℤ/p` on a real
vector space `E` of dimension at most `2l + 1` without nonzero fixed vectors. Then every vertex
map `F : Fin (p m) → E` with `F (i + m) = ρ(1) (F i)` has the origin in the convex hull of its
values on a face of `N̄(p m, k)`, that is, on a nonempty set of vertices at pairwise cyclic
distance at most `k`. -/
theorem exists_mem_cliqueComplex_zero_mem_convexHull {p m k l : ℕ} [Fact p.Prime] [NeZero m]
    (h : 2 * k < p * m) (h₁ : l * (p * m) < k * (2 * l + 1))
    (h₂ : k * (2 * l + 3) < (l + 1) * (p * m)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ 2 * l + 1)
    (ρ : Representation ℝ (Multiplicative (ZMod p)) E) (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (F : Fin (p * m) → E) (hF : ∀ i, F (i + m) = ρ (Multiplicative.ofAdd 1) (F i)) :
    ∃ s ∈ cliquePre (p * m) k, (0 : E) ∈ convexHull ℝ (F '' s) := by
  classical
  have hp := (Fact.out : p.Prime)
  have : NeZero p := ⟨hp.ne_zero⟩
  let := shiftAction p m
  have := isSimplicialAction_shiftAction (p := p) (m := m) k
  let K := cliqueComplex (p * m) k
  let := K.realizationMulAction (Multiplicative (ZMod p))
  have := K.continuousConstSMul_realization (Multiplicative (ZMod p))
  -- the generator acts on `F` by `ρ(1)`, hence every `a ∈ ℤ/p` by `ρ(a)`
  have hFn : ∀ (r : ℕ) (i : Fin (p * m)),
      F (i + shiftVertex p m (r : ZMod p)) = ρ (Multiplicative.ofAdd (r : ZMod p)) (F i) := by
    intro r
    induction r with
    | zero => intro i; simp [shiftVertex_zero]
    | succ r ih =>
      intro i
      rw [Nat.cast_succ, shiftVertex_add, shiftVertex_one hp.one_lt, ← add_assoc, hF, ih,
        ofAdd_add, mul_comm, map_mul]
      rfl
  have hFe : ∀ (g : Multiplicative (ZMod p)) (i : Fin (p * m)), F (g • i) = ρ g (F i) := by
    intro g i
    have := hFn g.toAdd.val i
    rwa [ZMod.natCast_zmod_val, ofAdd_toAdd] at this
  -- connectivity of the realization
  obtain ⟨e⟩ := nonempty_homotopyEquiv_cliqueComplex_odd h l h₁ h₂
  have hS : TopologicalSpace.IsNConnected (2 * l) (Examples.Sphere (2 * l + 1)) :=
    TopologicalSpace.isNConnected_sphere (2 * l)
  have hK : TopologicalSpace.IsNConnected (finrank ℝ E - 1) K.Realization :=
    (isConnBelow_succ_iff_isNConnected'.1 ((TopologicalSpace.IsConnBelow.homotopyEquiv_iff e
      (2 * l + 1)).2 (isConnBelow_succ_iff_isNConnected'.2 hS))).mono (by omega)
  let Φ := OddMaps.affineExtension K F
  obtain ⟨x, hx⟩ := exists_eq_zero_of_representation (p := p)
    (fun g h => mul_comm g h) (fun g => by
      rw [← ofAdd_toAdd g, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero])
    ρ hfix hK Φ.continuous (fun g x => OddMaps.affineExtension_smul K ρ F hFe g x)
  refine ⟨x.1.support, support_mem K x, ?_⟩
  have hsum : ∑ v ∈ x.1.support, x.1 v = 1 := Realization.sum_eq_one K x
  have hval : ∑ v ∈ x.1.support, x.1 v • F v = 0 := hx
  rw [← hval]
  exact (convex_convexHull ℝ _).sum_mem (fun v _ => Realization.nonneg K x v) hsum
    fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

end TopComb.Nerve.Circular
