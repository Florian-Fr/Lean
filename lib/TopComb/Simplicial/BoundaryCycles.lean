module

public import TopComb.Simplicial.AlternatingCochains
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Boundaries of missing simplices as cycles

* `sum_succAbove_comp_succAbove`: the alternating sum over the faces of the faces of a tuple is
  zero.
* `boundaryCycle K w`: the sum `∑ (-1)^t [w₀, …, ŵ_t, …]` of the faces of a tuple `w`. It is a cycle
  of `K` if the faces are simplices of `K` (`boundary_boundaryCycle`); `w` need not be a simplex.
* `IsAlternating.cons`: the contraction `w ↦ Φ(v, w₀, w₁, …)` of an alternating function. If `Φ` is
  a cocycle on all tuples and vanishes on the simplices of `K`, the contraction is a cocycle of `K`,
  and its value on `boundaryCycle K w` is `Φ w`.
* `SimplicialComplexCat.pow_le_finrank_range_homology_map_of_subsingleton`: let the vertices be
  divided into `p` parts with at least `m + 1` vertices, and let the simplices be the nonempty sets
  with at most one vertex in at least one of the parts. Then the rank of `H_{2p-2}` is at least
  `m ^ p`. The statement is for a simplicial map that is compatible with the parts.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex Finset

universe u v

namespace TopComb

theorem sum_succAbove_comp_succAbove {V : Type*} {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] {n : ℕ} (T : (Fin n → V) → M) (w : Fin (n + 2) → V) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * (-1) ^ (j : ℕ)) •
      T ((w ∘ i.succAbove) ∘ j.succAbove) = 0 := by
  rw [← Fintype.sum_prod_type']
  refine sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) (fun x _ => ?_)
    (fun x _ _ h => Fin.succAbove_ne x.1 x.2 (congrArg Prod.fst h)) (fun _ _ => mem_univ _)
    fun x _ => ?_
  · obtain ⟨i, j⟩ := x
    have h₁ : (w ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (w ∘ i.succAbove) ∘ j.succAbove := by
      funext l
      exact congrArg w (Fin.succAbove_succAbove_succAbove_predAbove i j l)
    have h₂ : (-1 : R) ^ ((i.succAbove j : Fin (n + 2)) : ℕ) * (-1) ^ (j.predAbove i : ℕ) =
        -((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ)) := by
      rcases le_or_gt i j.castSucc with h | h
      · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
        simp [pow_succ]
        ring
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
        simp [pow_succ]
        ring
    simp only [h₁, h₂, neg_smul, add_neg_cancel]
  · obtain ⟨i, j⟩ := x
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

section BoundaryCycle

variable {V W : Type u} [LinearOrder V] [LinearOrder W] {K : AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W} {n : ℕ} {R : Type v} [CommRing R]

/-- The alternating sum of the faces of a tuple. -/
def boundaryCycle (K : AbstractSimplicialComplex V) (R : Type v) [CommRing R]
    (w : Fin (n + 2) → V) : OrderedSimplicialChain K R n :=
  ∑ t : Fin (n + 2), (-1 : R) ^ (t : ℕ) • OrderedSimplicialChain.tupleChain R (w ∘ t.succAbove)

theorem boundary_boundaryCycle {w : Fin (n + 3) → V}
    (h : ∀ t : Fin (n + 3), univ.image (w ∘ t.succAbove) ∈ K) :
    OrderedSimplicialChain.boundary R n (boundaryCycle K R w) = 0 := by
  rw [boundaryCycle, map_sum]
  simp only [map_smul, OrderedSimplicialChain.boundary_tupleChain (h _), smul_sum, smul_smul]
  exact sum_succAbove_comp_succAbove (OrderedSimplicialChain.tupleChain R) w

theorem map_boundaryCycle (f : SimplicialMap K.toPreAbstractSimplicialComplex
    L.toPreAbstractSimplicialComplex) {w : Fin (n + 2) → V}
    (h : ∀ t : Fin (n + 2), univ.image (w ∘ t.succAbove) ∈ K) :
    OrderedSimplicialChain.map R f n (boundaryCycle K R w) = boundaryCycle L R (f ∘ w) := by
  rw [boundaryCycle, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, OrderedSimplicialChain.map_tupleChain f (h t)]
  rfl

theorem IsAlternating.cochainPairing_boundaryCycle {F : (Fin (n + 1) → V) → R}
    (hF : IsAlternating F) {w : Fin (n + 2) → V}
    (h : ∀ t : Fin (n + 2), univ.image (w ∘ t.succAbove) ∈ K) :
    cochainPairing F (boundaryCycle K R w) =
      ∑ t : Fin (n + 2), (-1 : R) ^ (t : ℕ) * F (w ∘ t.succAbove) := by
  rw [boundaryCycle, map_sum]
  exact sum_congr rfl fun t _ => by rw [map_smul, hF.cochainPairing_tupleChain (h t), smul_eq_mul]

end BoundaryCycle

section Contraction

variable {V : Type u} {n : ℕ} {R : Type v} [CommRing R]

/-- The contraction of an alternating function with a vertex is alternating. -/
theorem IsAlternating.cons {F : (Fin (n + 1) → V) → R} (hF : IsAlternating F) (v : V) :
    IsAlternating fun w : Fin n → V => F (Fin.cons v w) where
  comp_perm w σ := by
    have h : (Fin.cons v (w ∘ σ) : Fin (n + 1) → V) =
        Fin.cons v w ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [h, hF.comp_perm]
    simp
  eq_zero w h := hF.eq_zero _ fun h' => h (Fin.cons_injective_iff.1 h').2

/-- The contraction formula: if `F` satisfies the cocycle condition on the tuple `(v, w₀, w₁, …)`,
then the alternating sum of the contraction over the faces of `w` is `F w`. -/
theorem sum_cons_comp_succAbove {F : (Fin (n + 1) → V) → R} (v : V) (w : Fin (n + 1) → V)
    (h : ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * F ((Fin.cons v w : Fin (n + 2) → V) ∘
      j.succAbove) = 0) :
    ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * F (Fin.cons v (w ∘ j.succAbove)) = F w := by
  rw [Fin.sum_univ_succ] at h
  have h₁ : (Fin.cons v w : Fin (n + 2) → V) ∘ (0 : Fin (n + 2)).succAbove = w := by
    funext i
    simp
  have h₂ (j : Fin (n + 1)) : (Fin.cons v w : Fin (n + 2) → V) ∘ j.succ.succAbove =
      Fin.cons v (w ∘ j.succAbove) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  simp only [h₁, h₂, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_mul, sum_neg_distrib] at h
  exact (add_neg_eq_zero.1 h).symm

end Contraction

namespace SimplicialComplexCat

attribute [local instance] vertexOrder

/-- The functions on the vertices for the determinants in
`pow_le_finrank_range_homology_map_of_subsingleton`: the indicator functions of the parts, and the
indicator functions of one vertex in each part. -/
def partFunction (k : Type v) [Field k] {V : Type u} {q : ℕ} (p : V → Fin q) (v : Fin q → V)
    (i : Fin 2 × Fin q) (w : V) : k :=
  open Classical in if i.1 = 0 then if p w = i.2 then 1 else 0 else if w = v i.2 then 1 else 0

theorem sum_partFunction (k : Type v) [Field k] {V : Type u} {q : ℕ} (p : V → Fin q)
    (v : Fin q → V) (w : V) :
    ∑ i, (if i.1 = 0 then 1 else 0) * partFunction k p v i w = 1 := by
  simp [Fintype.sum_prod_type, partFunction]

/-- The determinant is zero on the tuples that have at most one vertex in one of the parts. -/
theorem det_partFunction_eq_zero (k : Type v) [Field k] {V : Type u} {q N : ℕ} {p : V → Fin q}
    {v : Fin q → V} (hpv : ∀ j, p (v j) = j) (e : Fin 2 × Fin q ≃ Fin N) {w : Fin N → V} (l : Fin q)
    (h : ∀ i j, p (w i) = l → p (w j) = l → w i = w j) :
    (Matrix.of fun i j => partFunction k p v (e.symm i) (w j)).det = 0 := by
  classical
  by_cases hl : ∃ i, w i = v l
  · obtain ⟨i, hi⟩ := hl
    refine Matrix.det_zero_of_row_eq (i := e (0, l)) (j := e (1, l)) (by simp) ?_
    funext j
    have : p (w j) = l ↔ w j = v l :=
      ⟨fun hj => hi ▸ h j i hj (hi ▸ hpv l), fun hj => hj ▸ hpv l⟩
    simp [partFunction, this]
  · refine Matrix.det_eq_zero_of_row_eq_zero (e (1, l)) fun j => ?_
    simpa [partFunction] using fun h => hl ⟨j, h⟩

/-- The determinant at the tuple with the vertices `a j` and `b j` in the `j`-th part. -/
theorem det_partFunction (k : Type v) [Field k] {V : Type u} {q N : ℕ} {p : V → Fin q}
    {v : Fin q → V} (e : Fin 2 × Fin q ≃ Fin N) {a b : Fin q → V} (ha : ∀ j, p (a j) = j)
    (hb : ∀ j, p (b j) = j) (hav : ∀ j, a j ≠ v j) (hpv : ∀ j, p (v j) = j)
    [Decidable (v = b)] :
    (Matrix.of fun i j => partFunction k p v (e.symm i)
      (if (e.symm j).1 = 0 then a (e.symm j).2 else b (e.symm j).2)).det =
      if v = b then 1 else 0 := by
  classical
  let M (j : Fin q) : Matrix (Fin 2) (Fin 2) k := !![1, 1; 0, if v j = b j then 1 else 0]
  have h : (Matrix.of fun i j => partFunction k p v (e.symm i)
      (if (e.symm j).1 = 0 then a (e.symm j).2 else b (e.symm j).2)) =
        (Matrix.blockDiagonal M).submatrix e.symm e.symm := by
    ext i j
    rw [Matrix.of_apply, Matrix.submatrix_apply]
    generalize e.symm i = i
    generalize e.symm j = j
    obtain ⟨i, l⟩ := i
    obtain ⟨j, m⟩ := j
    rw [Matrix.blockDiagonal_apply]
    by_cases hlm : l = m
    · subst hlm
      fin_cases i <;> fin_cases j <;> simp [M, partFunction, ha, hb, hav, eq_comm]
    · have h₁ : a m ≠ v l := fun h => hlm (by rw [← hpv l, ← h, ha])
      have h₂ : b m ≠ v l := fun h => hlm (by rw [← hpv l, ← h, hb])
      fin_cases i <;> fin_cases j <;> simp [partFunction, ha, hb, h₁, h₂, hlm, Ne.symm hlm]
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp only [M, Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero, prod_ite_zero, mem_univ,
    forall_const, prod_const_one]
  exact if_congr funext_iff.symm rfl rfl

/-- **Homology of complexes of sets that are small in one part.** Let the vertices of `X` and `Y` be
divided into `q` parts. Let every nonempty set of vertices of `X` with at most one vertex in one of
the parts be a simplex, and let every simplex of `Y` have at most one vertex in one of the parts.
Let `f` be a map `X → Y` that is compatible with the parts, and let `v j c`, `0 ≤ c ≤ m`, be
vertices of the `j`-th part of `X` with distinct images. Then the map of `f` in `H_{2q-2}` has rank
at least `m ^ q`. -/
theorem pow_le_finrank_range_homology_map_of_subsingleton (k : Type v) [Field k] {n m q : ℕ}
    (hn : 2 * q = n + 3) {X Y : SimplicialComplexCat.{u}} [Finite X.carrier] (f : X ⟶ Y)
    (v : Fin q → Fin (m + 1) → X.carrier) (p : Y.carrier → Fin q)
    (hX : ∀ σ : Finset X.carrier, σ.Nonempty →
      (∃ l, ∀ a ∈ σ, ∀ b ∈ σ, p (vertexMap f a) = l → p (vertexMap f b) = l → a = b) →
        σ ∈ X.complex)
    (hY : ∀ σ ∈ Y.complex, ∃ l, ∀ a ∈ σ, ∀ b ∈ σ, p a = l → p b = l → a = b)
    (hp : ∀ j c, p (vertexMap f (v j c)) = j)
    (hv : ∀ j c d, vertexMap f (v j c) = vertexMap f (v j d) → c = d) :
    m ^ q ≤ Module.finrank k (LinearMap.range ((homology k (n + 1)).map f).hom) := by
  let e : Fin 2 × Fin q ≃ Fin (n + 3) := finProdFinEquiv.trans (finCongr hn)
  let w (x : Fin q → Fin m) (i : Fin (n + 3)) : X.carrier :=
    if (e.symm i).1 = 0 then v (e.symm i).2 0 else v (e.symm i).2 (x (e.symm i).2).succ
  have hpw (x i) : p (vertexMap f (w x i)) = (e.symm i).2 := by
    simp only [w]
    split_ifs <;> exact hp _ _
  have hmem (x) (t : Fin (n + 3)) : univ.image (w x ∘ t.succAbove) ∈ X.complex := by
    refine hX _ (univ_nonempty.image _) ⟨(e.symm t).2, ?_⟩
    have key (i : Fin (n + 2)) (h : (e.symm (t.succAbove i)).2 = (e.symm t).2) :
        e.symm (t.succAbove i) = (1 - (e.symm t).1, (e.symm t).2) := by
      refine Prod.ext (show _ = 1 - (e.symm t).1 from ?_) h
      have h₁ : (e.symm (t.succAbove i)).1 ≠ (e.symm t).1 := fun h' =>
        Fin.succAbove_ne t i (e.symm.injective (Prod.ext h' h))
      revert h₁
      generalize (e.symm (t.succAbove i)).1 = a
      generalize (e.symm t).1 = b
      revert a b
      decide
    intro a ha b hb hap hbp
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    have hi := key i ((hpw x _).symm.trans hap)
    have hj := key j ((hpw x _).symm.trans hbp)
    exact congrArg (w x) (e.symm.injective (hi.trans hj.symm))
  let g (x : Fin q → Fin m) (i : Fin (n + 3)) : Y.carrier → k :=
    partFunction k p (fun j => vertexMap f (v j (x j).succ)) (e.symm i)
  let Φ (x : Fin q → Fin m) (w : Fin (n + 3) → Y.carrier) : k :=
    (Matrix.of fun i j => g x i (w j)).det
  have hΦ (x) : IsAlternating (Φ x) := isAlternating_det (g x)
  have hq : 0 < q := by omega
  let v₀ : Y.carrier := vertexMap f (v ⟨0, hq⟩ 0)
  have hcone (x) (w : Fin (n + 3) → Y.carrier) :
      ∑ j : Fin (n + 3), (-1 : k) ^ (j : ℕ) * Φ x (Fin.cons v₀ (w ∘ j.succAbove)) = Φ x w :=
    sum_cons_comp_succAbove v₀ w (sum_neg_one_pow_mul_det (g x)
      (fun i => if (e.symm i).1 = 0 then 1 else 0)
      (fun a => (Equiv.sum_comp e.symm fun i => (if i.1 = 0 then 1 else 0) *
        partFunction k p (fun j => vertexMap f (v j (x j).succ)) i a).trans
          (sum_partFunction k p _ a)) _)
  have hcard : Fintype.card (Fin q → Fin m) = m ^ q := by simp
  rw [← hcard]
  refine card_le_finrank_range_homology_map (k := k) f n
    (fun x => boundaryCycle X.complex k (w x)) (fun x => boundary_boundaryCycle (hmem x))
    (fun x w => Φ x (Fin.cons v₀ w)) (fun x => (hΦ x).cons v₀)
    (fun x w hw hwL => ?_) fun x y => ?_
  · obtain ⟨l, hl⟩ := hY _ hwL
    rw [hcone]
    exact det_partFunction_eq_zero k (fun j => hp _ _) e l fun i j =>
      hl _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
  · rw [map_boundaryCycle (K := X.complex) (L := Y.complex) f (hmem y)]
    change cochainPairing _ (boundaryCycle Y.complex k (vertexMap f ∘ w y)) = _
    rw [((hΦ x).cons v₀).cochainPairing_boundaryCycle fun t => ?_]
    · refine (hcone x (vertexMap f ∘ w y)).trans ?_
      have h₁ : vertexMap f ∘ w y = fun i => if (e.symm i).1 = 0 then
          vertexMap f (v (e.symm i).2 0) else vertexMap f (v (e.symm i).2 (y (e.symm i).2).succ) :=
        funext fun i => apply_ite (vertexMap f) _ _ _
      rw [h₁]
      classical
      refine (det_partFunction k e (a := fun j => vertexMap f (v j 0))
        (b := fun j => vertexMap f (v j (y j).succ)) (fun _ => hp _ _) (fun _ => hp _ _)
        (fun j h => Fin.succ_ne_zero _ (hv _ _ _ h).symm) fun _ => hp _ _).trans ?_
      refine if_congr ⟨fun h => funext fun j => ?_, fun h => h ▸ rfl⟩ rfl rfl
      exact Fin.succ_injective _ (hv _ _ _ (congrFun h j))
    · have h₃ := (show Map X Y from f).image_mem (hmem y t)
      convert h₃ using 1
      rw [image_image]
      rfl

end SimplicialComplexCat

end TopComb
