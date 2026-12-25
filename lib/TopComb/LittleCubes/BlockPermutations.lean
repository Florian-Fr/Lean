module

public import Mathlib.GroupTheory.SemidirectProduct
public import TopComb.LittleCubes.Operad

/-!
# Permutations of blocks and the structural map of an operad

Let `n₁, …, n_k ≥ 0`. The group `BlockPerm n` consists of the pairs of a permutation `π` of
`1, …, k` and bijections `σᵢ` of `nᵢ` letters with `n_{π(i)}` letters; so `n_{π(i)} = nᵢ`.

* `BlockPerm.equivWreath`: this group is the product, over the different values `v` of the numbers
  `nᵢ`, of the wreath products `𝔖_v ≀ 𝔖_{i(v)}`, where `i(v)` is the number of indices `i` with
  `nᵢ = v`;
* `BlockPerm.toPerm`: the homomorphism to the group `𝔖_n`, `n = n₁ + ⋯ + n_k`; it is injective if
  all `nᵢ` are positive;
* for an operad `O` the group acts from the right on `(O(n₁) × ⋯ × O(n_k)) × O(k)`;
* `TopOperad.comp_blockPerm`: **the structural map `(O(n₁) × ⋯ × O(n_k)) × O(k) → O(n)` is
  equivariant** along this homomorphism.

This is Lemma 7.2 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. In the text the
numbers `nᵢ` are in increasing order, `n₁ = ⋯ = n_{i₁} < n_{i₁ + 1} = ⋯ = n_{i₂} < ⋯`, and the
numbers `i(v)` are `i₁, i₂ - i₁, …`. The order is not needed here.
-/

@[expose] public section

open Equiv Topology
open MulOpposite (op)

universe w v

namespace TopComb

variable {k : ℕ} {n : Fin k → ℕ}

variable (n) in
/-- The group of the permutations of `n₁ + ⋯ + n_k` letters that permute the `k` blocks: a
permutation `π` of `1, …, k` with bijections `σᵢ` of the letters of the block `i` with those of the
block `π(i)`. This is the group `𝔖_{n₁,…,n_k;k}` in Lemma 7.2 of arXiv:2004.12350. -/
structure BlockPerm where
  /-- The permutation `π` of the blocks. -/
  base : Perm (Fin k)
  /-- The bijection `σᵢ` of the block `i` with the block `π(i)`. -/
  block (i : Fin k) : Fin (n i) ≃ Fin (n (base i))

namespace BlockPerm

theorem apply_base (p : BlockPerm n) (i : Fin k) : n (p.base i) = n i :=
  (Fin.equiv_iff_eq.1 ⟨p.block i⟩).symm

theorem val_block_congr (p : BlockPerm n) {i i' : Fin k} (h : i = i') {j : Fin (n i)}
    {j' : Fin (n i')} (hj : (j : ℕ) = j') : (p.block i j : ℕ) = p.block i' j' := by
  subst h
  rw [Fin.ext hj]

theorem ext' {p q : BlockPerm n} (h : ∀ i, p.base i = q.base i)
    (h' : ∀ i j, (p.block i j : ℕ) = q.block i j) : p = q := by
  obtain ⟨π, σ⟩ := p
  obtain ⟨π', σ'⟩ := q
  obtain rfl : π = π' := Equiv.ext h
  obtain rfl : σ = σ' := funext fun i ↦ Equiv.ext fun j ↦ Fin.ext (h' i j)
  rfl

instance : Mul (BlockPerm n) := ⟨fun p q ↦ ⟨p.base * q.base, fun i ↦
  (q.block i).trans (p.block (q.base i))⟩⟩

instance : One (BlockPerm n) := ⟨⟨1, fun _ ↦ .refl _⟩⟩

instance : Inv (BlockPerm n) := ⟨fun p ↦ ⟨p.base⁻¹, fun i ↦
  ((p.block (p.base⁻¹ i)).trans (finCongr (congrArg n (p.base.apply_symm_apply i)))).symm⟩⟩

theorem base_mul (p q : BlockPerm n) : (p * q).base = p.base * q.base := rfl

theorem block_mul (p q : BlockPerm n) (i : Fin k) :
    (p * q).block i = (q.block i).trans (p.block (q.base i)) := rfl

theorem base_one : (1 : BlockPerm n).base = 1 := rfl

theorem block_one (i : Fin k) : (1 : BlockPerm n).block i = .refl _ := rfl

/-- The pairs `(π, σ)` form a group: the product of `(π, σ)` and `(π', σ')` consists of `π ∘ π'` and
the bijections `σ_{π'(i)} ∘ σ'_i`. -/
instance : Group (BlockPerm n) where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel p := by
    refine ext' (fun i ↦ p.base.symm_apply_apply i) fun i j ↦ ?_
    have h : p.base⁻¹ (p.base i) = i := p.base.symm_apply_apply i
    change ((((p.block (p.base⁻¹ (p.base i))).trans (finCongr _)).symm (p.block i j) :
      Fin (n (p.base⁻¹ (p.base i)))) : ℕ) = j
    have key : (((p.block (p.base⁻¹ (p.base i))).trans
        (finCongr (congrArg n (p.base.apply_symm_apply (p.base i))))).symm (p.block i j)) =
          finCongr (congrArg n h.symm) j := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (p.val_block_congr h.symm rfl)
    exact congrArg Fin.val key

/-! ### The homomorphism to the symmetric group -/

/-- **The homomorphism `𝔖_{n₁,…,n_k;k} → 𝔖_n`**, `n = n₁ + ⋯ + n_k`. -/
def toPerm : BlockPerm n →* Perm (Fin (∑ i, n i)) where
  toFun p := blockEquiv p.base p.block
  map_one' := Equiv.ext fun x ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    exact blockEquiv_apply _ _ i j
  map_mul' p q := Equiv.ext fun x ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    rw [Perm.mul_apply, blockEquiv_apply, blockEquiv_apply, blockEquiv_apply]
    rfl

/-- The element `(π, σ)` maps the letter `j` of the block `i` to the letter `σᵢ(j)` of the block
`π(i)`. -/
theorem toPerm_apply (p : BlockPerm n) (i : Fin k) (j : Fin (n i)) :
    toPerm p (finSigmaFinEquiv ⟨i, j⟩) = finSigmaFinEquiv ⟨p.base i, p.block i j⟩ :=
  blockEquiv_apply _ _ i j

/-- If all `nᵢ` are positive, then the homomorphism `𝔖_{n₁,…,n_k;k} → 𝔖_n` is injective. -/
theorem toPerm_injective (hn : ∀ i, 0 < n i) : Function.Injective (toPerm (n := n)) := by
  intro p q h
  have key (i : Fin k) (j : Fin (n i)) : (⟨p.base i, p.block i j⟩ : (i : Fin k) × Fin (n i)) =
      ⟨q.base i, q.block i j⟩ := finSigmaFinEquiv.injective (by
    rw [← toPerm_apply, ← toPerm_apply, h])
  refine ext' (fun i ↦ congrArg Sigma.fst (key i ⟨0, hn i⟩)) fun i j ↦ ?_
  exact congrArg (fun x : (i : Fin k) × Fin (n i) ↦ (x.2 : ℕ)) (key i j)

/-! ### The group as a product of wreath products -/

variable (n) in
/-- The wreath product `𝔖_v ≀ 𝔖_{i(v)} = (𝔖_v)^{i(v)} ⋊ 𝔖_{i(v)}`, where `i(v)` is the number of
indices `i` with `nᵢ = v`. -/
abbrev BlockWreath (v : ℕ) : Type :=
  ({i // n i = v} → Perm (Fin v)) ⋊[mulAutArrow] Perm {i // n i = v}

/-- The component of a pair `(π, σ)` in the wreath product for the value `v`. -/
def wreathPart (v : ℕ) (p : BlockPerm n) : BlockWreath n v where
  left i := (finCongr (i.2.symm.trans ((congrArg n (p.base.apply_symm_apply i.1)).symm.trans
      (p.apply_base (p.base.symm i))))).trans ((p.block (p.base.symm i)).trans
        (finCongr ((congrArg n (p.base.apply_symm_apply i.1)).trans i.2)))
  right := p.base.subtypePerm fun i ↦ by rw [p.apply_base]

theorem val_wreathPart_left {v : ℕ} (p : BlockPerm n) (i i' : Fin k) (h : n i' = v)
    (hi : p.base i = i') (j : Fin v) (j' : Fin (n i)) (hj : (j : ℕ) = j') :
    ((p.wreathPart v).left ⟨i', h⟩ j : ℕ) = p.block i j' :=
  p.val_block_congr (p.base.symm_apply_eq.2 hi.symm) hj

theorem coe_wreathPart_right {v : ℕ} (p : BlockPerm n) (i : {i // n i = v}) :
    ((p.wreathPart v).right i : Fin k) = p.base i := rfl

/-- The projection to the wreath product for the value `v` is a homomorphism. -/
def wreathPartHom (v : ℕ) : BlockPerm n →* BlockWreath n v :=
  .mk' (wreathPart v) fun p q ↦ by
    refine SemidirectProduct.ext (funext fun ⟨i', h⟩ ↦ Equiv.ext fun j ↦ Fin.ext ?_)
      (Equiv.ext fun i ↦ rfl)
    obtain ⟨i, rfl⟩ := (p * q).base.surjective i'
    have h1 : v = n i := h.symm.trans ((p * q).apply_base i)
    rw [val_wreathPart_left (p * q) i _ h rfl j (finCongr h1 j) rfl]
    have h2 : n (q.base i) = v := (q.apply_base i).trans h1.symm
    have h3 : (p.wreathPart v).right⁻¹ ⟨(p * q).base i, h⟩ = ⟨q.base i, h2⟩ :=
      (Equiv.symm_apply_eq _).2 rfl
    change _ = ((p.wreathPart v).left ⟨(p * q).base i, h⟩
      ((q.wreathPart v).left ((p.wreathPart v).right⁻¹ ⟨(p * q).base i, h⟩) j) : ℕ)
    rw [h3]
    exact (val_wreathPart_left p (q.base i) _ h rfl _ (q.block i (finCongr h1 j))
      (val_wreathPart_left q i _ h2 rfl j _ rfl)).symm

theorem wreathPartHom_injective :
    Function.Injective (MonoidHom.pi fun v : Set.range n ↦ wreathPartHom (n := n) v) := by
  intro p q h
  have h (i : Fin k) : p.wreathPart (n i) = q.wreathPart (n i) := congrFun h ⟨n i, i, rfl⟩
  have h1 (i : Fin k) : p.base i = q.base i :=
    congrArg (fun x : BlockWreath n (n i) ↦ (x.right ⟨i, rfl⟩ : Fin k)) (h i)
  refine ext' h1 fun i j ↦ ?_
  have h2 := congrArg
    (fun x : BlockWreath n (n i) ↦ (x.left ⟨p.base i, p.apply_base i⟩ j : ℕ)) (h i)
  rwa [val_wreathPart_left p i _ _ rfl j j rfl, val_wreathPart_left q i _ _ (h1 i).symm j j rfl]
    at h2

theorem wreathPartHom_surjective :
    Function.Surjective (MonoidHom.pi fun v : Set.range n ↦ wreathPartHom (n := n) v) := by
  intro x
  let g (i : Fin k) : {i' // n i' = n i} := (x ⟨n i, i, rfl⟩).right ⟨i, rfl⟩
  have hg (v : Set.range n) (i : Fin k) (h : n i = v) : ((x v).right ⟨i, h⟩ : Fin k) = g i := by
    obtain ⟨v, hv⟩ := v
    simp only at h
    subst h
    rfl
  have hinj : Function.Injective fun i ↦ (g i : Fin k) := fun i i' h ↦ by
    have hi : n i = n i' := (g i).2.symm.trans ((congrArg n h).trans (g i').2)
    simp only at h
    rw [← hg ⟨n i', i', rfl⟩ i hi, ← hg ⟨n i', i', rfl⟩ i' rfl] at h
    exact congrArg Subtype.val ((x ⟨n i', i', rfl⟩).right.injective (Subtype.ext h))
  let p : BlockPerm n :=
    { base := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
      block := fun i ↦ ((x ⟨n i, i, rfl⟩).left (g i)).trans (finCongr (g i).2.symm) }
  refine ⟨p, funext fun v ↦ SemidirectProduct.ext (funext fun ⟨i', h⟩ ↦ Equiv.ext fun j ↦
    Fin.ext ?_) (Equiv.ext fun i ↦ Subtype.ext (hg v i.1 i.2).symm)⟩
  obtain ⟨i, rfl⟩ := p.base.surjective i'
  obtain ⟨v, hv⟩ := v
  have h1 : n i = v := (p.apply_base i).symm.trans h
  subst h1
  exact val_wreathPart_left p i _ h rfl j j rfl

variable (n) in
/-- **The group `𝔖_{n₁,…,n_k;k}` as a product of wreath products**: Lemma 7.2 (1) of
arXiv:2004.12350. The product is taken over the different values `v` of `n₁, …, n_k`, and the factor
for `v` is `𝔖_v ≀ 𝔖_{i(v)}`, where `i(v)` is the number of indices `i` with `nᵢ = v`. -/
noncomputable def equivWreath : BlockPerm n ≃* ∀ v : Set.range n, BlockWreath n v :=
  MulEquiv.ofBijective (MonoidHom.pi fun v : Set.range n ↦ wreathPartHom v)
    ⟨wreathPartHom_injective, wreathPartHom_surjective⟩

/-! ### The action on the source of the structural map -/

variable (O : TopOperad.{w, v})

/-- **The right action of `𝔖_{n₁,…,n_k;k}` on `(O(n₁) × ⋯ × O(n_k)) × O(k)`**: Lemma 7.2 (1) of
arXiv:2004.12350. The element `(π, σ)` maps `(b₁, …, b_k; a)` to
`(b_{π(1)} · σ₁, …, b_{π(k)} · σ_k; a · π)`. -/
instance : MulAction (BlockPerm n)ᵐᵒᵖ ((∀ i, O.obj (n i)) × O.obj k) where
  smul p x := (fun i ↦ O.relabel (p.unop.block i) (x.1 (p.unop.base i)), op p.unop.base • x.2)
  one_smul x := Prod.ext (funext fun _ ↦ SymmetricSequence.relabel_refl _) (one_smul _ x.2)
  mul_smul p q x := Prod.ext
    (funext fun i ↦ (SymmetricSequence.relabel_relabel (p.unop.block i)
      (q.unop.block (p.unop.base i)) (x.1 (q.unop.base (p.unop.base i)))).symm)
    (mul_smul (op p.unop.base) (op q.unop.base) x.2)

variable {O}

theorem op_smul_def (p : BlockPerm n) (b : ∀ i, O.obj (n i)) (a : O.obj k) :
    op p • (b, a) = (fun i ↦ O.relabel (p.block i) (b (p.base i)), op p.base • a) := rfl

instance : ContinuousConstSMul (BlockPerm n)ᵐᵒᵖ ((∀ i, O.obj (n i)) × O.obj k) where
  continuous_const_smul p := by
    refine .prodMk (continuous_pi fun i ↦ ?_) ?_
    · exact (SymmetricSequence.continuous_relabel _).comp
        ((continuous_apply (p.unop.base i)).comp continuous_fst)
    · exact (continuous_const_smul (op p.unop.base)).comp continuous_snd

/-- **The structural map of an operad is equivariant** with respect to the homomorphism
`𝔖_{n₁,…,n_k;k} → 𝔖_n`: Lemma 7.2 (2) of arXiv:2004.12350. -/
theorem _root_.TopComb.TopOperad.comp_blockPerm (p : BlockPerm n)
    (x : (∀ i, O.obj (n i)) × O.obj k) :
    O.comp n (op p • x).1 (op p • x).2 = op (toPerm p) • O.comp n x.1 x.2 :=
  TopOperad.comp_relabel p.base p.block x.1 x.2

end BlockPerm

end TopComb
