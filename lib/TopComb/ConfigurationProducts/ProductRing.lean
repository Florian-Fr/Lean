module

public import TopComb.ConfigurationCells.EuclideanHomology
public import TopComb.ConfigurationProducts.CrossProducts
public import TopComb.ConfigurationProducts.CubePairs
public import TopComb.ConfigurationProducts.Surjectivity
public import Mathlib.Algebra.DirectSum.Algebra

/-!
# The ring structure on the homology of the unordered configurations of little cubes

Let `d = k + 2 ≥ 2` and `W_n = C_d(n)/𝔖_n`. Let `T_d = ⨁_{n ≥ 0} H_*(W_n; 𝔽₂)` (`CubesRing k`). For
a pair `c = (c₁, c₂) ∈ C_d(2)` the product of `u ∈ H_*(W_a)` and `v ∈ H_*(W_b)` is the image of the
cross product `u × v` under `P_c : W_a × W_b → W_{a+b}` (`cubesProduct`). It does not depend on `c`
(`cubesProduct_eq`).

* `cubesGCommRing`, `cubesGAlgebra`: with this product `T_d` is a commutative graded algebra over
  `𝔽₂`; the unit is the generator of `H₀(W_0)` (`cubesUnit`);
* `bidegreeClass k n i`: the inclusion `H_i(W_n) → T_d`, and `bidegreePart k n i`: the projection
  `T_d → H_i(W_n)`.

See Section 4.3.2 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module DirectSum
open TopComb.Height
open TopComb.Postnikov (pull)
open TopComb.ConfigurationCells
open TopComb.Geometry (UnorderedEuclidean)

namespace TopComb.ConfigurationProducts

/-! ### Finiteness -/

/-- The groups `Hⁱ(C_d(n)/𝔖_n; 𝔽₂)` have finite dimension. -/
theorem finite_cohomology_cubes (d n i : ℕ) :
    Module.Finite F (H (UnorderedCubes (Fin d) n) i) :=
  have := finite_cohomology_unorderedEuclidean d n i
  Module.Finite.of_surjective (pull (unorderedCubesEquiv d n).toFun R i).hom
    (pull_homotopyEquiv_surjective _ i)

variable {k a b n : ℕ}

/-! ### The product -/

/-- The groups `H_*(C_d(n)/𝔖_n; 𝔽₂)` for `d = k + 2`, as a family indexed by `n`. -/
abbrev CubesHomology (k n : ℕ) : Type := HomologySum (UnorderedCubes (Fin (k + 2)) n)

/-- **The product `H_*(W_a) × H_*(W_b) → H_*(W_{a+b})`, `(u, v) ↦ (P_c)_*(u × v)`**, for the
pair `c` of the cubes `[0, 1/2]^d` and `[1/2, 1]^d`. -/
def cubesProduct (k a b : ℕ) :
    CubesHomology k a →ₗ[F] CubesHomology k b →ₗ[F] CubesHomology k (a + b) :=
  crossSum.compr₂ (pushSum (pairUnion a b (halfPair Set.univ)))

/-- **The product does not depend on the pair of cubes**: `u v = (P_c)_*(u × v)` for every
`c ∈ C_d(2)`. -/
theorem cubesProduct_eq (c : CubeConfiguration (Fin (k + 2)) 2) (u : CubesHomology k a)
    (v : CubesHomology k b) : cubesProduct k a b u v = pushSum (pairUnion a b c) (crossSum u v) :=
  LinearMap.congr_fun (pushSum_homotopic (homotopic_pairUnion _ c)) (crossSum u v)

variable (k) in
/-- The unit: the generator of `H₀(C_d(0)/𝔖_0; 𝔽₂)`. -/
def cubesUnit : CubesHomology k 0 := hcls 0 (pointClass _)

/-- Classes that correspond under the identification `W_n = W_m` for `n = m` are equal as elements
of the graded monoid. -/
theorem gradedMonoid_eq {m : ℕ} (h : n = m) {u : CubesHomology k n} {v : CubesHomology k m}
    (huv : pushSum (castCubes _ h) u = v) :
    GradedMonoid.mk (A := CubesHomology k) n u = GradedMonoid.mk m v := by
  subst h
  rw [← huv, castCubes_rfl, pushSum_id]

theorem cubesProduct_one_left (v : CubesHomology k n) :
    pushSum (castCubes _ (zero_add n)) (cubesProduct k 0 n (cubesUnit k) v) = v := by
  have c : CubeConfiguration (Fin (k + 2)) 2 := halfPair Set.univ
  have h : (castCubes _ (zero_add n)).comp (pairUnion 0 n c) =
      (insertCube n (c.cube 1)).comp .snd := ContinuousMap.ext fun ⟨x, y⟩ ↦ pairUnion_zero c x y
  rw [cubesProduct_eq c, ← pushSum_comp, h, pushSum_comp, cubesUnit, pushSum_snd_crossSum,
    pushSum_homotopic (homotopic_insertCube _), pushSum_id]

theorem cubesProduct_comm (u : CubesHomology k a) (v : CubesHomology k b) :
    pushSum (castCubes _ (add_comm a b)) (cubesProduct k a b u v) = cubesProduct k b a v u := by
  have c : CubeConfiguration (Fin (k + 2)) 2 := halfPair Set.univ
  have h : (castCubes _ (add_comm a b)).comp (pairUnion a b c) =
      (pairUnion b a ((-1 : ℤˣ) • c)).comp .prodSwap :=
    ContinuousMap.ext fun ⟨x, y⟩ ↦ pairUnion_swap c y x
  rw [cubesProduct_eq c, cubesProduct_eq ((-1 : ℤˣ) • c), ← pushSum_comp, h, pushSum_comp,
    pushSum_prodSwap_crossSum (finite_cohomology_cubes _ _)]

theorem cubesProduct_assoc {p : ℕ} (u : CubesHomology k a) (v : CubesHomology k b)
    (w : CubesHomology k p) :
    pushSum (castCubes _ (add_assoc a b p)) (cubesProduct k _ _ (cubesProduct k _ _ u v) w) =
      cubesProduct k _ _ u (cubesProduct k _ _ v w) := by
  have hf := finite_cohomology_cubes (k + 2)
  obtain ⟨c, c', e, e', h⟩ := pairUnion_assoc (ι := Fin (k + 2)) (a := a) (b := b) p
  have h' : ((castCubes _ (add_assoc a b p)).comp (pairUnion (a + b) p c)).comp
      ((pairUnion a b c').prodMap (.id _)) = ((pairUnion a (b + p) e).comp
        ((ContinuousMap.id _).prodMap (pairUnion b p e'))).comp (prodAssocMap _ _ _) :=
    ContinuousMap.ext fun ⟨⟨x, y⟩, z⟩ ↦ h x y z
  have h1 := pushSum_prodMap_crossSum (hf p) (pairUnion a b c') (.id _) (crossSum u v) w
  have h2 := pushSum_prodMap_crossSum (hf (b + p)) (.id _) (pairUnion b p e') u (crossSum v w)
  rw [pushSum_id] at h1 h2
  rw [cubesProduct_eq c, cubesProduct_eq c', cubesProduct_eq e, cubesProduct_eq e', ← h1, ← h2,
    ← pushSum_prodAssocMap_crossSum (hf b) (hf p), ← pushSum_comp, ← pushSum_comp, h',
    pushSum_comp, pushSum_comp]

/-! ### The graded ring -/

instance : GradedMonoid.GOne (CubesHomology k) where
  one := cubesUnit k

instance : GradedMonoid.GMul (CubesHomology k) where
  mul u v := cubesProduct k _ _ u v

theorem gradedMonoid_mul_comm (u v : GradedMonoid (CubesHomology k)) : u * v = v * u :=
  gradedMonoid_eq (add_comm _ _) (cubesProduct_comm u.2 v.2)

theorem gradedMonoid_one_mul (u : GradedMonoid (CubesHomology k)) : 1 * u = u :=
  gradedMonoid_eq (zero_add _) (cubesProduct_one_left u.2)

/-- **`T_d = ⨁ H_*(C_d(n)/𝔖_n; 𝔽₂)` is a commutative graded ring** with the product
`u v = (P_c)_*(u × v)`. -/
instance cubesGCommRing : DirectSum.GCommRing (CubesHomology k) where
  mul_zero u := map_zero (cubesProduct k _ _ u)
  zero_mul v := LinearMap.map_zero₂ (cubesProduct k _ _) v
  mul_add u v w := map_add (cubesProduct k _ _ u) v w
  add_mul u v w := LinearMap.map_add₂ (cubesProduct k _ _) u v w
  one_mul := gradedMonoid_one_mul
  mul_one u := (gradedMonoid_mul_comm u 1).trans (gradedMonoid_one_mul u)
  mul_assoc u v w := gradedMonoid_eq (add_assoc _ _ _) (cubesProduct_assoc u.2 v.2 w.2)
  mul_comm := gradedMonoid_mul_comm
  natCast n := n • cubesUnit k
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • cubesUnit k
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- The ring `T_d` is an algebra over `𝔽₂`. -/
instance cubesGAlgebra : DirectSum.GAlgebra F (CubesHomology k) where
  toFun := (LinearMap.toSpanSingleton F _ (cubesUnit k)).toAddMonoidHom
  map_one := one_smul F _
  map_mul r s := by
    refine (congrArg (GradedMonoid.mk 0) ?_).trans
      (gradedMonoid_one_mul (.mk 0 ((r * s) • cubesUnit k))).symm |>.trans ?_
    · rfl
    · refine congrArg (GradedMonoid.mk (0 + 0)) ?_
      change cubesProduct k 0 0 (cubesUnit k) ((r * s) • cubesUnit k) =
        cubesProduct k 0 0 (r • cubesUnit k) (s • cubesUnit k)
      rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  commutes r u := gradedMonoid_mul_comm _ u
  smul_def r u := by
    refine (congrArg (r • ·) (gradedMonoid_one_mul u)).symm.trans ?_
    refine congrArg (GradedMonoid.mk (0 + u.1)) ?_
    change r • cubesProduct k 0 _ (cubesUnit k) u.2 = cubesProduct k 0 _ (r • cubesUnit k) u.2
    rw [map_smul, LinearMap.smul_apply]

/-- **The ring `T_d = ⨁_{n ≥ 0} H_*(C_d(n)/𝔖_n; 𝔽₂)`** for `d = k + 2`. -/
abbrev CubesRing (k : ℕ) : Type := ⨁ n : ℕ, CubesHomology k n

/-- The inclusion `H_*(C_d(n)/𝔖_n) → T_d`. -/
def ofCubes (k n : ℕ) : CubesHomology k n →ₗ[F] CubesRing k := DirectSum.lof F ℕ (CubesHomology k) n

/-- The product of the ring `T_d`. -/
theorem ofCubes_mul_ofCubes (u : CubesHomology k a) (v : CubesHomology k b) :
    ofCubes k a u * ofCubes k b v = ofCubes k (a + b) (cubesProduct k a b u v) :=
  DirectSum.of_mul_of (A := CubesHomology k) u v

theorem ofCubes_cubesUnit : ofCubes k 0 (cubesUnit k) = 1 := rfl

theorem ofCubes_castCubes {m : ℕ} (h : n = m) (u : CubesHomology k n) :
    ofCubes k m (pushSum (castCubes _ h) u) = ofCubes k n u := by
  subst h
  rw [castCubes_rfl, pushSum_id]

/-! ### The two gradings -/

/-- The inclusion `H_i(C_d(n)/𝔖_n; 𝔽₂) → T_d`. -/
def bidegreeClass (k n i : ℕ) :
    HomologyGroup (UnorderedCubes (Fin (k + 2)) n) i →ₗ[F] CubesRing k := ofCubes k n ∘ₗ hcls i

/-- The projection `T_d → H_i(C_d(n)/𝔖_n; 𝔽₂)`. -/
def bidegreePart (k n i : ℕ) :
    CubesRing k →ₗ[F] HomologyGroup (UnorderedCubes (Fin (k + 2)) n) i :=
  DirectSum.component F ℕ (fun i ↦ HomologyGroup (UnorderedCubes (Fin (k + 2)) n) i) i ∘ₗ
    DirectSum.component F ℕ (CubesHomology k) n

@[simp] theorem bidegreePart_bidegreeClass (n i : ℕ)
    (u : HomologyGroup (UnorderedCubes (Fin (k + 2)) n) i) :
    bidegreePart k n i (bidegreeClass k n i u) = u :=
  (congrArg (fun w : CubesHomology k n ↦ w i) (DirectSum.of_eq_same n (hcls i u))).trans
    (hcls_apply_same i u)

theorem bidegreePart_bidegreeClass_of_ne {n i n' i' : ℕ} (h : (n, i) ≠ (n', i'))
    (u : HomologyGroup (UnorderedCubes (Fin (k + 2)) n) i) :
    bidegreePart k n' i' (bidegreeClass k n i u) = 0 := by
  by_cases hn : n' = n
  · subst hn
    refine (congrArg (fun w : CubesHomology k n' ↦ w i')
      (DirectSum.of_eq_same n' (hcls i u))).trans (hcls_apply_ne (fun hi ↦ h ?_) u)
    rw [hi]
  · have h2 : (ofCubes k n (hcls i u) : CubesRing k) n' = 0 :=
      DirectSum.of_eq_of_ne (β := CubesHomology k) n n' (hcls i u) hn
    exact congrArg (fun w : CubesHomology k n' ↦ w i') h2

/-- The elements of `T_d` are determined by their components. -/
theorem ext_bidegreePart {x y : CubesRing k} (h : ∀ n i, bidegreePart k n i x =
    bidegreePart k n i y) : x = y :=
  DFinsupp.ext fun n ↦ DFinsupp.ext fun i ↦ h n i

/-- The classes of the groups `H_i(C_d(n)/𝔖_n)` generate `T_d`. -/
theorem mem_of_bidegreeClass_mem {S : Submodule F (CubesRing k)}
    (h : ∀ n i u, bidegreeClass k n i u ∈ S) (x : CubesRing k) : x ∈ S := by
  induction x using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | of n w =>
    change ofCubes k n w ∈ S
    induction w using DirectSum.induction_on with
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
    | of i u => exact h n i u

/-- **The product respects the two gradings**: for `u ∈ H_p(W_a)` and `v ∈ H_q(W_b)` the product
`u v = (P_c)_*(u × v)` is an element of `H_{p+q}(W_{a+b})`. -/
theorem bidegreeClass_mul (c : CubeConfiguration (Fin (k + 2)) 2) {p q : ℕ}
    (u : HomologyGroup (UnorderedCubes (Fin (k + 2)) a) p)
    (v : HomologyGroup (UnorderedCubes (Fin (k + 2)) b) q) :
    bidegreeClass k a p u * bidegreeClass k b q v = bidegreeClass k (a + b) (p + q)
      (pushHomology (pairUnion a b c) (p + q) (homologyCross p q u v)) := by
  refine (ofCubes_mul_ofCubes _ _).trans (congrArg (ofCubes k (a + b)) ?_)
  rw [cubesProduct_eq c, crossSum_hcls, pushSum_hcls]

theorem bidegreeClass_pointClass : bidegreeClass k 0 0 (pointClass _) = 1 := rfl

end TopComb.ConfigurationProducts
