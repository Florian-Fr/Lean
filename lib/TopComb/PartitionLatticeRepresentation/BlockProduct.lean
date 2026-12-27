module

public import TopComb.PartitionLatticeRepresentation.BlockSigns
public import TopComb.PartitionLatticeRepresentation.BlockTensor
public import TopComb.PartitionLatticeRepresentation.ForestCount

/-!
# Products over the blocks of a partition

Let `α i j` be elements of an algebra with the relations `IsArnoldSystem` for a partition `π` and
the sign `(-1)^m`. Words `u q` in the blocks `q` of `π` give the product
`∏ q, α (u q)₀ (u q)₁ * α (u q)₁ (u q)₂ * ⋯`, for an order of the blocks. This module defines the
linear map from the tensor product of the homology groups of the partition lattices of the blocks to
the algebra that has these products as values, and determines its behaviour under a permutation that
preserves the partition.

## Main definitions and results

* `blockToAlgebra`: the linear map.
* `blockSign`: the sign `sign(σ)^d sign(γ)^d sign(γ')`, where `γ` is the permutation of the blocks
  and `γ'` is the permutation of the blocks with an even number of elements.
* `apply_blockToAlgebra`: a ring homomorphism with `α i j ↦ α (σ i) (σ j)` corresponds to the action
  of `σ` on the tensor product, up to `blockSign`.
* `exists_forestProd_mem_span`: the product of a forest with the greatest number of edges is a
  combination of the products of words.
-/

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct

namespace TopComb.PartitionRep

variable (R : Type) [CommRing R] {ι : Type} [Fintype ι] {π : Setoid ι} {A : Type*} [Ring A]
  [Algebra R A] {j : ℕ}

/-- The product of the products along the words in the blocks, for an order `b` of the blocks. -/
def blockWordProd (α : ι → ι → A) (b : Fin j ≃ Quotient π) (u : BlockWords π) : A :=
  ((List.ofFn b).map fun q => wordProd α ((List.ofFn (u q)).map Subtype.val)).prod

open Classical in
/-- The linear map from the tensor product of the homology groups of the partition lattices of the
blocks to an algebra, given by products along words. The words `w₀` are used for the signs. -/
def blockToAlgebra (α : ι → ι → A) (m : ℕ) (b : Fin j ≃ Quotient π) (w₀ : BlockWords π) :
    (⨂[R] q, BlockHomology R π q) →ₗ[R] A :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin R j A).compLinearMap fun i =>
      latticeToAlgebra R (fun x y : Block π (b i) => α x.1 y.1) m (w₀ (b i))) ∘ₗ
    (PiTensorProduct.reindex R (BlockHomology R π) b.symm).toLinearMap

omit [Fintype ι] in
theorem wordProd_map {κ : Type*} (α : ι → ι → A) (f : κ → ι) (l : List κ) :
    wordProd (fun x y => α (f x) (f y)) l = wordProd α (l.map f) := by
  have h (l : List κ) : ∀ x, pathProd (fun x y => α (f x) (f y)) x l =
      pathProd α (f x) (l.map f) := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun x => congrArg (α (f x) (f a) * ·) (ih a)
  cases l with
  | nil => rfl
  | cons a l => exact h l a

theorem list_prod_smul {κ : Type*} (s : κ → ℤˣ) (x : κ → A) (l : List κ) :
    (l.map fun i => s i • x i).prod = (l.map s).prod • (l.map x).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- **The values of the linear map at the classes of words.** -/
theorem blockToAlgebra_blockTensorClass [Fintype (Quotient π)] {α : ι → ι → A} {m : ℕ}
    (h : IsArnoldSystem ((-1) ^ m) π α) (b : Fin j ≃ Quotient π) (w₀ u : BlockWords π) :
    blockToAlgebra R α m b w₀ (blockTensorClass R u) =
      (∏ q, numberingSign (w₀ q) (u q)) ^ (m + 1) • blockWordProd α b u := by
  classical
  have h₁ (q : Quotient π) : IsArnoldSystem ((-1) ^ m) (⊤ : Setoid (Block π q))
      fun x y : Block π q => α x.1 y.1 :=
    { comm := fun _ _ _ _ => h.comm _ _ _ _
      symm := fun _ _ => h.symm _ _
      arnold := fun {x a b} _ _ h₁ h₂ h₃ =>
        h.arnold (Quotient.exact (x.2.trans a.2.symm)) (Quotient.exact (x.2.trans b.2.symm))
          (fun e => h₁ (Subtype.ext e)) (fun e => h₂ (Subtype.ext e)) fun e => h₃ (Subtype.ext e) }
  rw [blockToAlgebra, LinearMap.comp_apply, blockTensorClass, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply]
  have h₂ : (List.ofFn fun i => latticeToAlgebra R (fun x y : Block π (b i) => α x.1 y.1) m
      (w₀ (b i)) (latticeClass R (u (b i)))) = (List.ofFn b).map fun q =>
        numberingSign (w₀ q) (u q) ^ (m + 1) •
          wordProd α ((List.ofFn (u q)).map Subtype.val) := by
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [latticeToAlgebra_latticeClass R (h₁ _) (fun _ _ => trivial), wordProd_map]
    rfl
  refine (congrArg List.prod h₂).trans ?_
  rw [list_prod_smul, List.map_ofFn, List.prod_ofFn, blockWordProd]
  congr 1
  rw [← Finset.prod_pow]
  exact Fintype.prod_equiv b _ _ fun _ => rfl

/-! ### Permutations -/

/-- **The sign of a permutation `σ` that preserves a partition `π`**, for the dimension `d`: the
product of `sign(σ)^d`, of `sign(γ)^d` for the permutation `γ` of the blocks, and of the sign of the
permutation of the blocks with an even number of elements. The factor `sign(σ)^d` is the determinant
of `σ` on `(ℝ^d)^ι`, and `sign(γ)^d` is the determinant of `σ` on the subspace of the families that
are constant on the blocks. -/
def blockSign [DecidableEq ι] [Fintype (Quotient π)] [DecidableEq (Quotient π)] (d : ℕ)
    (σ : Equiv.Perm ι) (hσ : ∀ i j, π i j ↔ π (σ i) (σ j)) : ℤˣ :=
  Equiv.Perm.sign σ ^ d * Equiv.Perm.sign (quotientPerm σ hσ) ^ d *
    Equiv.Perm.sign ((quotientPerm σ hσ).subtypePerm (p := fun q => Odd (blockRank π q))
      fun q => by rw [blockRank_quotientPerm])

omit [Fintype ι] in
theorem wordProd_comm_wordProd {α : ι → ι → A} {ε : ℤˣ} (h : IsArnoldSystem ε π α)
    (l l' : List ι) : wordProd α l * wordProd α l' =
      ε ^ ((l.length - 1) * (l'.length - 1)) • (wordProd α l' * wordProd α l) := by
  have h₁ (l : List ι) (x i j : ι) := h.mul_pathProd (i := i) (j := j) (l := l) (x := x)
  have h₂ (l l' : List ι) : ∀ x y, pathProd α x l * pathProd α y l' =
      ε ^ (l.length * l'.length) • (pathProd α y l' * pathProd α x l) := by
    induction l' with
    | nil => intro x y; simp [pathProd]
    | cons a l' ih =>
      intro x y
      rw [pathProd, ← mul_assoc, h.mul_pathProd, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
        smul_smul, ← pow_add, ← mul_assoc, List.length_cons, Nat.mul_succ, Nat.add_comm]
  cases l with
  | nil => simp [wordProd]
  | cons x l =>
    cases l' with
    | nil => simp [wordProd]
    | cons y l' => exact h₂ l l' x y

theorem units_pow_eq_aux {a b c g s : ℤˣ} (h : g = c * b) (m : ℕ) :
    s ^ (m + 1) * c ^ m = a ^ (m + 1) * g ^ (m + 1) * c * (a * b * s) ^ (m + 1) := by
  subst h
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [pow_succ, mul_comm]

/-- **The behaviour under permutations.** Let `F` be a ring homomorphism that maps `α i j` to
`α (σ i) (σ j)` for different elements `i`, `j` of one block, where `σ` preserves the partition `π`.
Then `F` corresponds to the action of `σ` on the tensor product over the blocks, up to the sign
`blockSign`. -/
theorem apply_blockToAlgebra [DecidableEq ι] [Fintype (Quotient π)] [DecidableEq (Quotient π)]
    {α : ι → ι → A} {m : ℕ} (h : IsArnoldSystem ((-1) ^ m) π α) (F : A →ₐ[R] A)
    (σ : Equiv.Perm ι) (hσ : ∀ i j, π i j ↔ π (σ i) (σ j))
    (hF : ∀ i j, π i j → i ≠ j → F (α i j) = α (σ i) (σ j)) (b : Fin j ≃ Quotient π)
    (w₀ : BlockWords π) (x : ⨂[R] q, BlockHomology R π q) :
    F (blockToAlgebra R α m b w₀ x) =
      blockSign (m + 1) σ hσ • blockToAlgebra R α m b w₀ (blockTensorMap R σ hσ x) := by
  suffices hs : F.toLinearMap ∘ₗ blockToAlgebra R α m b w₀ =
      ((blockSign (m + 1) σ hσ : ℤˣ) : ℤ) • blockToAlgebra R α m b w₀ ∘ₗ blockTensorMap R σ hσ from
    LinearMap.congr_fun hs x
  refine blockTensor_ext R fun u => ?_
  let γ := quotientPerm σ hσ
  let u' := moveWords σ hσ u
  let y : Quotient π → A := fun q => wordProd α ((List.ofFn (u' q)).map Subtype.val)
  have hpath (q : Quotient π) (l : List (Block π q)) : ∀ x : Block π q, (x :: l).Nodup →
      F (pathProd α x.1 (l.map Subtype.val)) =
        pathProd α (σ x.1) ((l.map Subtype.val).map σ) := by
    induction l with
    | nil => exact fun _ _ => map_one F
    | cons a l ih =>
      intro x hx
      rw [List.nodup_cons] at hx
      rw [List.map_cons, pathProd, map_mul, ih a hx.2, List.map_cons, pathProd,
        hF _ _ (Quotient.exact (x.2.trans a.2.symm)) fun e => hx.1 (Subtype.ext e ▸ by simp)]
  have hword (q : Quotient π) : F (wordProd α ((List.ofFn (u q)).map Subtype.val)) = y (γ q) := by
    have h₁ : F (wordProd α ((List.ofFn (u q)).map Subtype.val)) =
        wordProd α (((List.ofFn (u q)).map Subtype.val).map σ) := by
      have hn : (List.ofFn (u q)).Nodup := List.nodup_ofFn.2 (u q).injective
      rw [List.ofFn_succ] at hn ⊢
      exact hpath q _ _ hn
    rw [h₁]
    refine congrArg _ ?_
    rw [List.map_ofFn, List.map_ofFn, List.map_ofFn]
    refine List.ext_getElem (by simp [γ, blockRank_quotientPerm]) fun i hi hi' => ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact (moveWords_quotientPerm σ hσ u q _).symm
  have hprod : F (blockWordProd α b u) = (((List.ofFn b).map γ).map y).prod := by
    rw [blockWordProd, map_list_prod, List.map_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun q _ => hword q)
  let P : Quotient π → Prop := fun q => Odd (blockRank π q)
  have hP (q) : P (γ q) ↔ P q := by
    change Odd (blockRank π (quotientPerm σ hσ q)) ↔ _
    rw [blockRank_quotientPerm]
  let k : Quotient π → ℕ := fun q => b.symm q
  have hk : Function.Injective k := Fin.val_injective.comp b.symm.injective
  have hsort : (List.ofFn b).Pairwise fun q q' => k q < k q' := by
    rw [List.pairwise_ofFn]
    intro i i' hi
    simpa [k] using hi
  have hy (q q') : y q * y q' = (if P q ∧ P q' then ((-1) ^ m : ℤˣ) else 1) • (y q' * y q) := by
    refine (wordProd_comm_wordProd h _ _).trans ?_
    congr 1
    rw [List.length_map, List.length_map, List.length_ofFn, List.length_ofFn, Nat.add_sub_cancel,
      Nat.add_sub_cancel]
    have hsq : (((-1) ^ m : ℤˣ)) ^ 2 = 1 := Int.units_sq _
    by_cases hq : P q ∧ P q'
    · rw [ite_eq_left hq]
      obtain ⟨c, hc⟩ := hq.1.mul hq.2
      rw [hc, pow_succ, pow_mul, hsq, one_pow, one_mul]
    · rw [ite_eq_right hq]
      obtain ⟨c, hc⟩ : Even (blockRank π q * blockRank π q') := by
        rw [Nat.even_mul]
        rcases not_and_or.1 hq with hq | hq
        exacts [.inl (Nat.not_odd_iff_even.1 hq), .inr (Nat.not_odd_iff_even.1 hq)]
      rw [hc, ← two_mul, pow_mul, hsq, one_pow]
  have hreorder : (((List.ofFn b).map γ).map y).prod =
      Equiv.Perm.sign (γ.subtypePerm hP) ^ m • blockWordProd α b u' := by
    have hnodup : ((List.ofFn b).map γ).Nodup :=
      (List.nodup_ofFn.2 b.injective).map γ.injective
    have hperm : ((List.ofFn b).map γ).Perm (List.ofFn b) :=
      (List.perm_ext_iff_of_nodup hnodup (List.nodup_ofFn.2 b.injective)).2 fun q => by
        simp only [List.mem_map, List.mem_ofFn]
        exact ⟨fun _ => b.surjective q, fun _ => ⟨γ.symm q, b.surjective _, γ.apply_symm_apply q⟩⟩
    have h₁ := ordSign_filter_smul_prod_eq hk P hy hperm hnodup
    rw [ordSign_eq_one (hsort.filter _), one_smul, ordSign_pow, ordSign_filter_map P hP hsort
      fun q => List.mem_ofFn.2 (b.surjective q)] at h₁
    refine Eq.trans ?_ (congrArg (Equiv.Perm.sign (γ.subtypePerm hP) ^ m • ·) h₁)
    rw [smul_smul, Int.units_mul_self, one_smul]
  have hsign := prod_numberingSign_eq (n := fun q => blockRank π q + 1) w₀ u u' σ (γ := γ)
    (fun q => by rw [blockRank_quotientPerm]) (moveWords_quotientPerm σ hσ u)
  have hparity : Equiv.Perm.sign γ = Equiv.Perm.sign (γ.subtypePerm hP) * Equiv.Perm.sign
      (γ.subtypePerm (p := fun q => Odd (blockRank π q + 1)) fun q => by
        rw [blockRank_quotientPerm]) :=
    sign_eq_mul_sign_subtypePerm γ hP _ fun q => by rw [Nat.odd_add_one]
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    blockTensorMap_blockTensorClass, blockToAlgebra_blockTensorClass R h,
    blockToAlgebra_blockTensorClass R h]
  change F _ = blockSign (m + 1) σ hσ • _
  rw [Units.smul_def, map_zsmul, ← Units.smul_def, hprod, hreorder, smul_smul, smul_smul, hsign,
    blockSign]
  congr 1
  exact units_pow_eq_aux hparity m

/-! ### Products of forests -/

theorem exists_units_smul_prod_eq {κ : Type*} {x : κ → A}
    (hx : ∀ a b, ∃ s : ℤˣ, x a * x b = s • (x b * x a)) {l l' : List κ} (h : l.Perm l') :
    ∃ s : ℤˣ, (l.map x).prod = s • (l'.map x).prod := by
  induction h with
  | nil => exact ⟨1, (one_smul _ _).symm⟩
  | cons a _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, by rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hs,
      mul_smul_comm]⟩
  | swap a b l =>
    obtain ⟨s, hs⟩ := hx b a
    refine ⟨s, ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, ← mul_assoc, hs, smul_mul_assoc]
  | trans _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := ih'
    exact ⟨s * s', by rw [hs, hs', smul_smul]⟩

/-- A product of combinations is a combination of products. -/
theorem list_prod_mem_span {Q : Type*} {W : Q → Type*} [∀ q, Nonempty (W q)] (Y : ∀ q, W q → A)
    {x : Q → A} (hx : ∀ q, x q ∈ Submodule.span R (Set.range (Y q))) : ∀ l : List Q, l.Nodup →
    (l.map x).prod ∈
      Submodule.span R (Set.range fun y : ∀ q, W q => (l.map fun q => Y q (y q)).prod)
  | [], _ => Submodule.subset_span ⟨fun _ => Classical.arbitrary _, rfl⟩
  | a :: l, hl => by
    classical
    rw [List.nodup_cons] at hl
    have h := Submodule.mul_mem_mul (hx a) (list_prod_mem_span Y hx l hl.2)
    rw [Submodule.span_mul_span] at h
    rw [List.map_cons, List.prod_cons]
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    refine ⟨Function.update y a w, ?_⟩
    change ((a :: l).map fun q => Y q (Function.update y a w q)).prod = _
    rw [List.map_cons, List.prod_cons, Function.update_self]
    refine congrArg (Y a w * ·) (congrArg List.prod (List.map_congr_left fun q hq => ?_))
    have hqa : q ≠ a := by
      rintro rfl
      exact hl.1 hq
    rw [Function.update_of_ne hqa]

/-- **The product of a forest with the greatest number of edges** in the blocks of `π` is a
combination of the products over the blocks along words that begin with a given element of the
block. -/
theorem exists_forestProd_mem_span {n : ℕ} {ε : ℤˣ} {α : ι → ι → A} (h : IsArnoldSystem ε π α)
    (b : Fin j ≃ Quotient π) (f : Fin n ≃ ι) : ∃ v : ∀ q, Block π q,
      ∀ g : Fin n → Fin n, (∀ i, TopEdge (π.comap f) i (g i)) →
        ((List.finRange n).map (edgeFactor α f g)).prod ∈ Submodule.span R
          (Set.range fun w : ∀ q, RootedWord (Block π q) (blockRank π q) (v q) =>
            blockWordProd α b fun q => (w q).1) := by
  classical
  let B (q : Quotient π) : List (Fin n) :=
    (List.finRange n).filter fun i => Quotient.mk π (f i) = q
  have hB (q) (i) : i ∈ B q ↔ Quotient.mk π (f i) = q := by simp [B]
  have hne (q) : B q ≠ [] := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep q
    exact List.ne_nil_of_mem ((hB q (f.symm i)).2 (by rw [f.apply_symm_apply]; exact hi))
  have hlast (q) : (B q).dropLast ++ [(B q).getLast (hne q)] = B q :=
    List.dropLast_append_getLast (hne q)
  let v (q : Quotient π) : Block π q :=
    ⟨f ((B q).getLast (hne q)), (hB q _).1 (List.getLast_mem (hne q))⟩
  refine ⟨v, fun g hg => ?_⟩
  let Y (q : Quotient π) (w : RootedWord (Block π q) (blockRank π q) (v q)) : A :=
    wordProd α ((List.ofFn w.1).map Subtype.val)
  have hx (q) : ((B q).map (edgeFactor α f g)).prod ∈ Submodule.span R (Set.range (Y q)) := by
    have h₁ := blockProd_mem_pathSpan (R := R) h f hg (i₀ := (B q).getLast (hne q))
      (m := (B q).getLast (hne q)) (L := (B q).dropLast)
      (by rw [hlast]; exact (List.pairwise_lt_finRange n).filter _) fun i => by
        have hv : Quotient.mk π (f ((B q).getLast (hne q))) = q := (v q).2
        rw [hlast, hB, Setoid.comap_rel]
        exact ⟨fun hi => Quotient.exact (hv.trans hi.symm),
          fun hi => (Quotient.sound (s := π) hi).symm.trans hv⟩
    rw [hlast] at h₁
    refine Submodule.span_le.2 ?_ h₁
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.subset_span ?_
    have hperm : (f ((B q).getLast (hne q)) :: l).Perm ((B q).map f) := by
      conv_rhs => rw [← hlast q, List.map_append]
      exact (hl.cons _).trans (List.perm_append_singleton _ _).symm
    obtain ⟨l₀, h₀⟩ : ∃ l₀ : List (Block π q),
        l₀.map Subtype.val = f ((B q).getLast (hne q)) :: l :=
      CanLift.prf (β := List (Block π q)) _ fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hx)
        exact (hB q i).1 hi
    have hnodup : ((B q).map f).Nodup := ((List.nodup_finRange n).filter _).map f.injective
    have hnodup₀ : l₀.Nodup := List.Nodup.of_map Subtype.val (h₀ ▸ hperm.nodup_iff.2 hnodup)
    have hall (x : Block π q) : x ∈ l₀ := by
      have : x.1 ∈ l₀.map Subtype.val := h₀ ▸ hperm.mem_iff.2
        (List.mem_map.2 ⟨f.symm x.1, (hB q _).2 (by rw [f.apply_symm_apply]; exact x.2),
          f.apply_symm_apply _⟩)
      obtain ⟨y, hy, e⟩ := List.mem_map.1 this
      exact Subtype.ext e ▸ hy
    have hlen : l₀.length = blockRank π q + 1 := by
      rw [← card_block, Nat.card_congr (hnodup₀.getEquivOfForallMemList _ hall).symm, Nat.card_fin]
    obtain ⟨w, hw⟩ := exists_ofFn_eq hnodup₀ hall hlen
    refine ⟨⟨w, Subtype.ext ?_⟩, ?_⟩
    · rw [← hw, List.ofFn_succ, List.map_cons] at h₀
      exact (List.cons.inj h₀).1
    · change wordProd α ((List.ofFn w).map Subtype.val) = _
      rw [hw, h₀]
      rfl
  have hword (q : Quotient π) : Nonempty (RootedWord (Block π q) (blockRank π q) (v q)) := by
    let := Fintype.ofFinite (Block π q)
    exact exists_rootedWord (Nat.card_eq_fintype_card.symm.trans (card_block π q)) _
  have hcomm (i i' : Fin n) : ∃ s : ℤˣ, edgeFactor α f g i * edgeFactor α f g i' =
      s • (edgeFactor α f g i' * edgeFactor α f g i) := by
    unfold edgeFactor
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨ε, h.comm _ _ _ _⟩
  have hperm : (List.finRange n).Perm ((List.ofFn b).flatMap B) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n) ?_).2 fun i => ?_
    · refine List.nodup_flatMap.2 ⟨fun q _ => (List.nodup_finRange n).filter _, ?_⟩
      refine (List.nodup_ofFn.2 b.injective).imp fun {q q'} hq i hi hi' => ?_
      exact hq (((hB q i).1 hi).symm.trans ((hB q' i).1 hi'))
    · simp only [List.mem_finRange, true_iff, List.mem_flatMap, List.mem_ofFn]
      exact ⟨Quotient.mk π (f i), b.surjective _, (hB _ i).2 rfl⟩
  obtain ⟨s, hs⟩ := exists_units_smul_prod_eq hcomm hperm
  have hflat (l : List (Quotient π)) : ((l.flatMap B).map (edgeFactor α f g)).prod =
      (l.map fun q => ((B q).map (edgeFactor α f g)).prod).prod := by
    induction l with
    | nil => rfl
    | cons q l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
        List.prod_cons]
  rw [hs, hflat]
  exact units_smul_mem R _ _ (list_prod_mem_span R Y hx _ (List.nodup_ofFn.2 b.injective))

end TopComb.PartitionRep
